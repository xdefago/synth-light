"""An explicit, fair, gather-free execution for the last two-colour rule-set.

    (W,W) -> ToHalf,  become K        (W,K) -> ToOther, keep W
    (K,W) -> Stay,    keep K          (K,K) -> ToOther, become W
    co-located (any colours) -> Stay, keep colour

This file contains a self-contained exact simulator of the five-event model
(Look, BeginWrite, EndWrite, BeginMove, EndMove) written directly from the
problem statement, and one explicit schedule.  The schedule is periodic up to
translation, scaling and exchanging the two robots, and no state of it is ever a
rendezvous, so it is an infinite fair gather-free execution.

The one non-classical ingredient is a single Look per period that catches the
other robot IN FLIGHT and sees it at an INTERIOR point of its path.  Both
endpoints of that path are bad for the adversary -- the far end makes the two
robots compute the same midpoint and gather, the near end makes them co-located
-- so this is also a counter-example to "an interior observation is no better
than an endpoint one".

It uses no regular-light ambiguity (every colour read is the other robot's true
published colour at the instant of the Look) and no partial move (every move is
completed), so it is a counter-example for every delta > 0, and already for
rigid motion.

Run:   python3 flight_livelock.py
"""
from fractions import Fraction as F

# ---------------------------------------------------------------- the model

W, K = 0, 1                      # colours; W is the "meeting" colour
STAY, HALF, OTHER = 'Stay', 'ToHalf', 'ToOther'

LOOK, BW, EW, BM, EM = 'Look', 'BeginWrite', 'EndWrite', 'BeginMove', 'EndMove'
NEXT = {LOOK: BW, BW: EW, EW: BM, BM: EM, EM: LOOK}
CN = {W: 'W', K: 'K'}


class Gathered(Exception):
    pass


def rule(me, seen, colocated):
    """(new colour, move) for the candidate algorithm"""
    if colocated:
        return me, STAY
    if me == W and seen == W:
        return K, HALF
    if me == W and seen == K:
        return W, OTHER
    if me == K and seen == W:
        return K, STAY
    return W, OTHER                                   # (K,K)


class Robot:
    def __init__(self, pos, col, name):
        self.name = name
        self.pos = pos            # current position
        self.col = col            # published colour
        self.ncol = col           # colour fixed at the last Look
        self.dest = pos           # destination fixed at the last Look
        self.land = pos           # landing point fixed at BeginMove
        self.phase = LOOK         # the NEXT event this robot will execute

    def flying(self):
        """between BeginMove and EndMove"""
        return self.phase == EM and self.land != self.pos

    def ambiguous(self):
        """regular light: readable either way only inside the write window"""
        return self.phase == EW and self.ncol != self.col

    def visible_colours(self):
        return (self.col, self.ncol) if self.ambiguous() else (self.col,)

    def occupies(self):
        """the closed set of positions a Look may report for this robot"""
        if self.flying():
            return tuple(sorted((self.pos, self.land)))
        return (self.pos, self.pos)

    def pending_target(self):
        if self.phase == LOOK:
            return None
        return self.land if self.phase == EM else self.dest


def gathered(a, b):
    """both on the same point with no pending move"""
    if a.pos != b.pos:
        return False
    return all(r.pending_target() in (None, a.pos) for r in (a, b))


class Run:
    """one execution; every event is checked for legality and for rendezvous"""

    def __init__(self, a, b, delta, log=None):
        self.a, self.b, self.delta = a, b, delta
        self.log = log
        self.events = 0
        self.meetings = []
        self.ambiguous_reads = 0
        self.short_moves = 0
        self.check()

    def check(self):
        if gathered(self.a, self.b):
            raise Gathered(f"rendezvous after event {self.events}")
        if self.a.pos == self.b.pos:
            self.meetings.append((self.events, self.a.pos,
                                  self.a.pending_target(),
                                  self.b.pending_target()))

    def step(self, actor, event, seen_colour=None, seen_pos=None, land=None):
        other = self.b if actor is self.a else self.a
        assert actor.phase == event, \
            f"{actor.name}: next event is {actor.phase}, not {event}"

        if event == LOOK:
            lo, hi = other.occupies()
            assert lo <= seen_pos <= hi, (
                f"{actor.name} Look: {seen_pos} is not a point of "
                f"{other.name}'s current path [{lo},{hi}]")
            assert seen_colour in other.visible_colours(), (
                f"{actor.name} Look: colour {CN[seen_colour]} is not readable "
                f"({[CN[c] for c in other.visible_colours()]})")
            if other.ambiguous():
                self.ambiguous_reads += 1
            colocated = (seen_pos == actor.pos)
            ncol, mv = rule(actor.col, seen_colour, colocated)
            actor.ncol = ncol
            actor.dest = (actor.pos if mv == STAY else
                          (actor.pos + seen_pos) / 2 if mv == HALF else seen_pos)
            if self.log is not None:
                self.log.append(
                    f"  {actor.name}.Look   sees {other.name} at {seen_pos} "
                    f"colour {CN[seen_colour]}"
                    f"{'  [IN FLIGHT]' if other.flying() else ''}"
                    f"{'  [CO-LOCATED]' if colocated else ''}"
                    f"  ->  {mv} to {actor.dest}, become {CN[ncol]}")
        elif event == EW:
            actor.col = actor.ncol
        elif event == BM:
            gap = actor.dest - actor.pos
            if land is None:
                land = actor.dest                    # complete the move
            assert min(actor.pos, actor.dest) <= land <= max(actor.pos, actor.dest)
            assert abs(land - actor.pos) >= min(self.delta, abs(gap)), \
                f"{actor.name}: move shorter than the non-rigid bound"
            if land != actor.dest:
                self.short_moves += 1
            actor.land = land
        elif event == EM:
            actor.pos = actor.land
        actor.phase = NEXT[event]
        self.events += 1
        if self.log is not None and event != LOOK:
            self.log.append(f"  {actor.name}.{event:<11s} pos={actor.pos} "
                            f"col={CN[actor.col]} dest={actor.dest}")
        self.check()


# ------------------------------------------------------- the schedule

def period(run, x_frac=F(1, 2)):
    """One period, starting from a clean (K,K) configuration with both robots
    idle at phase Look.  `x_frac` in (0,1) is how far along its flight the
    right-hand robot is caught: 0 = not yet moved, 1 = already arrived.
    Both extremes are bad for the adversary; every interior value works."""
    L, R = (run.a, run.b) if run.a.pos < run.b.pos else (run.b, run.a)
    assert L.col == K and R.col == K
    assert L.phase == LOOK and R.phase == LOOK
    p, q = L.pos, R.pos
    x = q + x_frac * (p - q)

    run.step(L, LOOK, seen_colour=K, seen_pos=q)   # (K,K) -> ToOther q, become W
    run.step(R, LOOK, seen_colour=K, seen_pos=p)   # L has not written yet: reads K
    run.step(L, BW); run.step(L, EW)               # L publishes W
    run.step(R, BW); run.step(R, EW)               # R publishes W
    run.step(L, BM); run.step(L, EM)               # L lands on q, where R stands
    run.step(R, BM)                                # R takes off towards p
    run.step(L, LOOK, seen_colour=W, seen_pos=x)   # <<< catches R IN FLIGHT at x
    run.step(R, EM)                                # R lands on p
    run.step(R, LOOK, seen_colour=W, seen_pos=q)   # L has not written yet: reads W
    run.step(L, BW); run.step(L, EW)
    run.step(R, BW); run.step(R, EW)
    run.step(L, BM); run.step(L, EM)
    run.step(R, BM); run.step(R, EM)


def execute(periods=4, x_frac=F(1, 2), delta=F(1), start=(F(0), F(1)), log=None):
    run = Run(Robot(start[0], K, 'A'), Robot(start[1], K, 'B'), delta, log)
    gaps = []
    for _ in range(periods):
        period(run, x_frac)
        gaps.append(abs(run.a.pos - run.b.pos))
    return run, gaps


if __name__ == '__main__':
    print(__doc__)
    print("=" * 74)
    log = []
    run, gaps = execute(periods=2, log=log)
    for line in log:
        print(line)
    print()
    print(f"  {run.events} events, no rendezvous at any of them.")
    print(f"  colour reads needing the regular-light ambiguity : {run.ambiguous_reads}")
    print(f"  moves stopped short of their destination         : {run.short_moves}")
    print(f"  transient meetings (same point, a move pending)  :")
    for (e, pos, pa, pb) in run.meetings:
        print(f"      after event {e:>2d}: both at {pos}, pending {pa} and {pb}")
    print()

    print("-- the gap after each period, for several interior x --")
    for xf in (F(1, 1000), F(1, 7), F(1, 3), F(1, 2), F(2, 3), F(999, 1000)):
        run, gaps = execute(periods=4, x_frac=xf)
        print(f"   x_frac={str(xf):>9s}: {[str(g) for g in gaps]}"
              f"   ratio {gaps[1] / gaps[0]}")
    print()

    print("-- the two endpoints of the flight are BAD for the adversary --")
    for xf, what in ((F(1), "the far end (R already arrived)"),
                     (F(0), "the near end (R not yet moved)")):
        try:
            run, gaps = execute(periods=1, x_frac=xf)
            print(f"   x_frac={xf} -- {what}: no rendezvous, gap {gaps[0]}")
        except Gathered as g:
            print(f"   x_frac={xf} -- {what}: {g}  <= the algorithm WINS here")
        except AssertionError as g:
            print(f"   x_frac={xf} -- {what}: schedule illegal ({g})")
