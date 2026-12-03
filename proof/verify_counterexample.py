"""STANDALONE verification of the counter-example.  Imports nothing from this
repository: the model, the algorithm, the schedule and the rendezvous predicate
are all spelled out here, so a reader can check this file on its own.

Verdict: the rule-set

    (W,W) -> ToHalf,  become B        (W,B) -> ToOther, keep W
    (B,W) -> Stay,    keep B          (B,B) -> ToOther, become W
    co-located (any colours) -> Stay, keep

does NOT solve rendezvous of two robots in ASYNC with non-rigid motion.

The execution below starts from both robots BLACK at 0 and 1 with delta = 1 and
never achieves rendezvous.  It uses:

  * no non-rigid freedom  -- the span never exceeds delta, so every move is
    forced to arrive exactly;
  * no regular-light ambiguity -- every Look reads a light whose write has not
    begun, so the counter-example applies to ATOMIC lights as well;
  * no co-located rule -- no Look is ever taken while the two observed
    positions coincide, so it holds for all 1296 ways of filling those rules.

The one ingredient is ASYNC itself: once per period, a Look catches the other
robot between its BeginMove and its EndMove and sees it at the midpoint of its
path.

Run:  python3 verify_counterexample.py        # verdict only
      python3 verify_counterexample.py -v     # every event of the first period
"""
import sys
from fractions import Fraction as F

WHITE, BLACK = 'W', 'B'
DELTA = F(1)

# ---------------------------------------------------------------- the algorithm
def rule(mycol, seencol, colocated):
    """returns (new colour, target) as a function of the observation;
    target is computed by the caller from the move name."""
    if colocated:
        return (mycol, 'Stay')
    if mycol == WHITE and seencol == WHITE:
        return (BLACK, 'ToHalf')
    if mycol == WHITE and seencol == BLACK:
        return (WHITE, 'ToOther')
    if mycol == BLACK and seencol == WHITE:
        return (BLACK, 'Stay')
    return (WHITE, 'ToOther')            # (B,B)


# ------------------------------------------------------------------- the model
# Each robot runs Look, BeginWrite, EndWrite, BeginMove, EndMove, repeatedly.
# `next_event` is the event it will perform next.
LOOK, BEGIN_WRITE, END_WRITE, BEGIN_MOVE, END_MOVE = \
    'Look', 'BeginWrite', 'EndWrite', 'BeginMove', 'EndMove'
ORDER = {LOOK: BEGIN_WRITE, BEGIN_WRITE: END_WRITE, END_WRITE: BEGIN_MOVE,
         BEGIN_MOVE: END_MOVE, END_MOVE: LOOK}


class Robot:
    def __init__(self, pos, col):
        self.pos = pos            # where it stands (updated at EndMove)
        self.col = col            # the colour its light currently shows
        self.next_event = LOOK
        self.newcol = col         # colour fixed at Look, published at EndWrite
        self.target = pos         # destination fixed at Look
        self.land = pos           # landing point fixed at BeginMove

    def in_flight(self):
        return self.next_event == END_MOVE and self.land != self.pos

    def writing(self):
        """light in transition: between BeginWrite and EndWrite"""
        return self.next_event == END_WRITE

    def readable_colours(self):
        if self.writing() and self.newcol != self.col:
            return {self.col, self.newcol}      # regular light: either value
        return {self.col}

    def observable_positions(self):
        """the set a Look may report for this robot"""
        if self.in_flight():
            lo, hi = sorted((self.pos, self.land))
            return (lo, hi)                     # the whole path
        return (self.pos, self.pos)

    def pending_destination(self):
        """where it still has to go, or None if it is idle"""
        if self.next_event == LOOK:
            return None
        if self.next_event == END_MOVE:
            return self.land
        return self.target


def rendezvous(rs):
    """both robots at the same point, neither with a move still to make"""
    if rs[0].pos != rs[1].pos:
        return False
    return all(r.pending_destination() in (None, r.pos) for r in rs)


class Illegal(Exception):
    pass


class Execution:
    def __init__(self, positions, colours, verbose=False):
        self.rs = [Robot(p, c) for p, c in zip(positions, colours)]
        self.verbose = verbose
        self.events = 0
        self.looks = 0
        self.interior_flight_reads = 0
        self.ambiguity_used = 0
        self.colocated_reads = 0
        self.max_span = self.span()

    def span(self):
        pts = []
        for r in self.rs:
            pts.append(r.pos)
            d = r.pending_destination()
            pts.append(r.pos if d is None else d)
        return max(pts) - min(pts)

    def fire(self, i, event, **kw):
        r, other = self.rs[i], self.rs[1 - i]
        if r.next_event != event:
            raise Illegal(f"robot {i} must do {r.next_event}, not {event}")
        if event == LOOK:
            seen_col, seen_pos = kw['colour'], kw['position']
            if seen_col not in other.readable_colours():
                raise Illegal(f"robot {i} cannot read {seen_col}; the other "
                              f"light offers {sorted(other.readable_colours())}")
            lo, hi = other.observable_positions()
            if not lo <= seen_pos <= hi:
                raise Illegal(f"robot {i} cannot see the other at {seen_pos}; "
                              f"it is on [{lo},{hi}]")
            if other.writing() and other.newcol != other.col and seen_col != other.col:
                self.ambiguity_used += 1
            if other.in_flight() and seen_pos != other.pos and seen_pos != other.land:
                self.interior_flight_reads += 1
            colocated = (seen_pos == r.pos)
            if colocated:
                self.colocated_reads += 1
            r.newcol, move = rule(r.col, seen_col, colocated)
            r.target = (r.pos if move == 'Stay' else
                        (r.pos + seen_pos) / 2 if move == 'ToHalf' else seen_pos)
            self.looks += 1
            note = f"sees ({seen_col} at {seen_pos}) -> {move}, target {r.target}"
        elif event == BEGIN_WRITE:
            note = "light starts changing"
        elif event == END_WRITE:
            r.col = r.newcol
            note = f"light now {r.col}"
        elif event == BEGIN_MOVE:
            gap = r.target - r.pos
            land = kw.get('land', r.target)
            lo, hi = sorted((r.pos, r.target))
            if not lo <= land <= hi:
                raise Illegal("landing point is not on the commanded segment")
            if abs(land - r.pos) < min(DELTA, abs(gap)):
                raise Illegal("non-rigid motion forbids stopping that early")
            r.land = land
            note = f"takes off for {land}"
        else:                                    # END_MOVE
            r.pos = r.land
            note = f"arrives at {r.pos}"
        r.next_event = ORDER[event]
        self.events += 1
        self.max_span = max(self.max_span, self.span())
        if rendezvous(self.rs):
            raise Illegal(f"RENDEZVOUS after robot {i} {event}")
        if self.verbose:
            print(f"   r{i} {event:<11s} {note}")
        return self

    # -------- one round of the schedule ---------------------------------
    def round(self, first, seen, fresh=False):
        """`first` (call it P) Looks first and sees the other (Q) at `seen`.

        P completes the move it fixed last round, then Looks; Q completes its
        own move and Looks while P's light is still the old one, so Q reads its
        own colour too and both robots flip.  Where `seen` falls decides how
        little of ASYNC the round needs:

            seen = Q's position   -> P simply Looks before Q starts moving
            seen = Q's target     -> P Looks after Q has arrived
            anything in between   -> P catches Q IN FLIGHT (movement takes time)
        """
        p, q = first, 1 - first
        c = self.rs[p].col
        assert self.rs[q].col == c, "both robots carry the same colour here"
        if fresh:                                   # nobody has a move pending
            self.fire(p, LOOK, colour=c, position=self.rs[q].pos)
            self.fire(q, LOOK, colour=c, position=self.rs[p].pos)
        else:
            self.fire(p, BEGIN_MOVE).fire(p, END_MOVE)
            if seen == self.rs[q].pos:              # Look before Q moves
                self.fire(p, LOOK, colour=c, position=seen)
                self.fire(q, BEGIN_MOVE).fire(q, END_MOVE)
            elif seen == self.rs[q].target:         # Look after Q arrives
                self.fire(q, BEGIN_MOVE).fire(q, END_MOVE)
                self.fire(p, LOOK, colour=c, position=seen)
            else:                                   # Look at Q in mid-flight
                self.fire(q, BEGIN_MOVE)
                self.fire(p, LOOK, colour=c, position=seen)
                self.fire(q, END_MOVE)
            self.fire(q, LOOK, colour=c, position=self.rs[p].pos)
        self.fire(p, BEGIN_WRITE).fire(q, BEGIN_WRITE)
        self.fire(p, END_WRITE).fire(q, END_WRITE)
        return self


# --------------------------------------------------------------- the schedule
PREAMBLE = (0, None)
PERIOD = [(0, F(1, 2)),          # <-- the only Look that catches a robot in flight
          (0, F(0)),
          (0, F(1, 2)),
          (0, F(3, 4)),
          (0, F(3, 8)),
          (0, F(1, 4)),
          (0, F(1, 2)),
          (0, F(13, 32))]
SCALE, SHIFT = F(1, 32), F(3, 8)          # the similarity closing the period


def summary(ex):
    a, b = ex.rs
    return (a.col, a.pos, a.target, b.col, b.pos, b.target)


def main(periods=8, verbose=False):
    ex = Execution([F(0), F(1)], [BLACK, BLACK], verbose=verbose)
    print(f"start: robot0 BLACK at 0, robot1 BLACK at 1, delta = {DELTA}")
    if verbose:
        print("-- preamble --")
    ex.round(*PREAMBLE, fresh=True)
    base = summary(ex)
    print(f"preamble done: both {base[0]}, robot0 {base[1]} -> {base[2]}, "
          f"robot1 {base[4]} -> {base[5]}")
    ok = True
    for k in range(periods):
        off = SHIFT * sum(SCALE ** j for j in range(k))
        if verbose and k == 0:
            print("-- period 1 --")
        for (first, seen) in PERIOD:
            ex.verbose = verbose and k == 0
            ex.round(first, off + SCALE ** k * seen)
        want_off = SHIFT * sum(SCALE ** j for j in range(k + 1))
        want = (base[0],) + tuple(
            want_off + SCALE ** (k + 1) * x if isinstance(x, F) else x
            for x in base[1:])
        got = summary(ex)
        ok &= (got == want)
        print(f"  period {k+1:2d}: robot0 {got[1]} -> {got[2]},  robot1 "
              f"{got[4]} -> {got[5]}   "
              + ("exact image under x -> 3/8 + x/32 of the previous period"
                 if got == want else "*** MISMATCH ***"))
    print()
    print(f"  events fired                          : {ex.events}")
    print(f"  Looks                                 : {ex.looks}")
    print(f"  Looks catching a robot strictly in flight: {ex.interior_flight_reads}"
          f"  ({ex.interior_flight_reads // periods} per period)")
    print(f"  Looks needing regular-light ambiguity  : {ex.ambiguity_used}"
          "   (so it also breaks ATOMIC lights)")
    print(f"  Looks taken while co-located           : {ex.colocated_reads}"
          "   (so the co-located rules are irrelevant)")
    print(f"  maximum span reached                   : {ex.max_span} <= delta"
          "   (so every move was forced to arrive)")
    print()
    print("Every event was legal and rendezvous never occurred.  The state at the"
          "\nend of each period is the image of the state at its start under the"
          "\nsimilarity x -> 3/8 + x/32, with the robots in their original roles."
          "\nEvery rule of the algorithm is affine in the positions, so the same"
          "\nschedule -- with every observation point carried over by the same"
          "\nsimilarity -- continues for ever.  Both robots complete 9 full cycles"
          "\nper period, so the execution is fair.  The robots converge to 12/31"
          "\nand never stand together with nothing pending.")
    print("\nVERDICT: the algorithm does NOT solve rendezvous."
          if ok else "\nVERDICT: verification FAILED")
    return ok


if __name__ == '__main__':
    sys.exit(0 if main(verbose=('-v' in sys.argv)) else 1)
