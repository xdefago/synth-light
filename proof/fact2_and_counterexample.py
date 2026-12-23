"""Fact 2, formalised and pushed -- and the counter-example it points at.

Companion to counterexample.py (which exhibits an execution from the quiescent
(B,B) configuration).  This file is an INDEPENDENT re-implementation of the
model, and it does two things.

--------------------------------------------------------------------------
PART 1.  Fact 2+, a machine-checked invariant.
--------------------------------------------------------------------------
Fact 2 says an observer cannot exploit colour ambiguity and an in-flight
position at the same Look.  The sharper statement, proved in the report and
asserted here at every single Look, is GLOBAL:

    THEOREM (Fact 2+).  If robot r performs a Look at time t and the other
    robot r' is in flight at t, then NEITHER robot is mid-flip at t: the
    configuration immediately before t is CLEAN.

    Proof.  r' in flight means t lies in (BeginMove, EndMove) of r's current
    cycle, which is after that cycle's EndWrite and before its next Look, so
    r' is in no [Look, EndWrite] window: r' is not mid-flip.  And t = Look of
    r, so immediately before t the robot r lies in (EndMove of its previous
    cycle, t), which is likewise in no [Look, EndWrite] window: r is not
    mid-flip either.  QED

    COROLLARY.  In a PERMANENTLY UNCLEAN execution -- one in which some robot
    is mid-flip at every instant -- no Look ever catches the other robot in
    flight.  The set of executions that are both permanently unclean and use
    in-flight observation is EMPTY.

So the gap named in the problem statement ("permanently unclean COMBINED WITH
in-flight observation") closes: there is nothing there.  Permanently unclean
executions live entirely inside the write-window model with no in-flight
observation, which forced_regular.py exhausts (436 states, 0 fair gather-free
cycles) below delta.

--------------------------------------------------------------------------
PART 2.  Why that does not save the algorithm.
--------------------------------------------------------------------------
Fact 2+ says in-flight observation costs the adversary a CLEAN configuration.
Clean MIXED configurations gather (Lemma A, sound).  Clean AGREEMENT
configurations were supposed to be handled by Lemma B -- and Lemma B is FALSE.
Its sketch assumes the other robot "has not moved, the write precedes the
move"; but the other robot may be carrying a move committed in an EARLIER
cycle, and it is that flight the observer catches.  Two robots that both read
W then compute DIFFERENT midpoints and miss each other.

The execution below is built from exactly that: every round starts at a clean
AGREEMENT configuration with one robot idle and the other in flight, which is
precisely the state Fact 2+ permits and Lemma B mishandles.

Run:  python3 fact2_and_counterexample.py
      python3 fact2_and_counterexample.py --rounds 40 --trace
"""
from fractions import Fraction as F
import sys

W, B = 'W', 'B'
LOOK, BW, EW, BM, EM = 'Look', 'BeginWrite', 'EndWrite', 'BeginMove', 'EndMove'
NEXT = {LOOK: BW, BW: EW, EW: BM, BM: EM, EM: LOOK}


def rule(mine, other, colocated):
    """the algorithm: -> (new colour, move in {Stay, ToHalf, ToOther})"""
    if colocated:
        return mine, 'Stay'
    if mine == W and other == W:
        return B, 'ToHalf'
    if mine == W and other == B:
        return W, 'ToOther'
    if mine == B and other == W:
        return B, 'Stay'
    return W, 'ToOther'                      # (B,B)


class Robot:
    def __init__(self, pos, col, name):
        self.name, self.pos, self.col = name, pos, col
        self.phase = LOOK          # the NEXT event this robot will execute
        self.ncol, self.dest = col, pos
        self.src, self.land = pos, pos

    # --- the three windows that matter -----------------------------------
    def in_write_window(self):
        """strictly between BeginWrite and EndWrite"""
        return self.phase == EW

    def in_flight(self):
        """strictly between BeginMove and EndMove"""
        return self.phase == EM

    def mid_flip(self):
        """has Looked and decided to change colour, not yet published:
        the robot is DIRTY on [Look, EndWrite]"""
        return self.phase in (BW, EW) and self.ncol != self.col

    # --- what a Look may return ------------------------------------------
    def legal_colours(self):
        return {self.col, self.ncol} if self.in_write_window() else {self.col}

    def legal_position(self, p):
        if not self.in_flight():
            return p == self.pos
        lo, hi = min(self.src, self.land), max(self.src, self.land)
        return lo <= p <= hi

    def pending(self):
        if self.phase == LOOK:
            return None
        return self.land if self.phase == EM else self.dest

    def __repr__(self):
        s = f'{self.name}[{self.col} {self.phase} @{self.pos}'
        if self.phase == EM:
            s += f' ->{self.land} in flight from {self.src}'
        elif self.phase != LOOK:
            s += f' ->{self.dest}'
        if self.mid_flip():
            s += f' FLIP->{self.ncol}'
        return s + ']'


class Execution:
    def __init__(self, p0, c0, p1, c1, delta):
        self.r = (Robot(p0, c0, 'A'), Robot(p1, c1, 'B'))
        self.delta = delta
        self.errors, self.trace = [], []
        self.cycles = [0, 0]
        self.gathered_at = None
        self.n_looks = self.n_inflight = self.n_ambiguous = self.n_colo = 0
        self.n_partial = 0
        self.clean_instants = []          # (index, colour of A, colour of B)
        self.fact2_checks = 0
        self._observe('initial')

    def fail(self, m):
        self.errors.append(f'[event {len(self.trace)}] {m}')

    # ---- the two global predicates ---------------------------------------
    def is_clean(self):
        return not self.r[0].mid_flip() and not self.r[1].mid_flip()

    def is_gathered(self):
        a, b = self.r
        if a.in_flight() or b.in_flight() or a.pos != b.pos:
            return False
        p = a.pos
        return a.pending() in (None, p) and b.pending() in (None, p)

    def _observe(self, tag):
        if self.is_clean():
            self.clean_instants.append((len(self.trace), self.r[0].col,
                                        self.r[1].col))
        if self.is_gathered() and self.gathered_at is None:
            self.gathered_at = (len(self.trace), tag)

    # ---- one scheduler event ---------------------------------------------
    def step(self, i, ev, seen_col=None, seen_pos=None, land=None):
        me, you = self.r[i], self.r[1 - i]
        if me.phase != ev:
            self.fail(f'{me.name}: event {ev} out of cycle order '
                      f'(expected {me.phase})')
            return
        if ev == LOOK:
            self.n_looks += 1
            if me.pending() is not None:
                self.fail(f'{me.name}: Look with a destination still pending')

            # ---------- FACT 2, and its global sharpening --------------
            self.fact2_checks += 1
            if you.in_write_window() and you.in_flight():
                self.fail('FACT 2 VIOLATED: other robot mid-write AND in flight')
            if you.in_flight():
                # Fact 2+ : an in-flight reading forces a clean configuration
                if me.mid_flip() or you.mid_flip():
                    self.fail('FACT 2+ VIOLATED: in-flight reading at an '
                              'unclean configuration')
                if len(you.legal_colours()) != 1:
                    self.fail('FACT 2+ VIOLATED: in-flight reading with an '
                              'ambiguous colour')
            # -----------------------------------------------------------

            if seen_col not in you.legal_colours():
                self.fail(f'{me.name}: colour {seen_col} illegal for {you}')
            elif len(you.legal_colours()) > 1 and seen_col != you.col:
                self.n_ambiguous += 1
            if not you.legal_position(seen_pos):
                self.fail(f'{me.name}: position {seen_pos} illegal for {you}')
            if you.in_flight():
                self.n_inflight += 1
            colo = (me.pos == seen_pos)
            if colo:
                self.n_colo += 1
            ncol, mv = rule(me.col, seen_col, colo)
            me.ncol = ncol
            me.dest = (me.pos if mv == 'Stay' else
                       (me.pos + seen_pos) / 2 if mv == 'ToHalf' else seen_pos)
            me.phase = BW
            info = (f'reads ({me.col},{seen_col}) other@{seen_pos}'
                    f'{" [IN FLIGHT]" if you.in_flight() else ""} -> {mv} '
                    f'to {me.dest}, become {ncol}')
        elif ev == BW:
            me.phase = EW
            info = ''
        elif ev == EW:
            me.col = me.ncol
            me.phase = BM
            info = f'publishes {me.col}'
        elif ev == BM:
            t = me.dest if land is None else land
            lo, hi = min(me.pos, me.dest), max(me.pos, me.dest)
            if not (lo <= t <= hi):
                self.fail(f'{me.name}: landing {t} outside [{lo},{hi}]')
            need = min(self.delta, abs(me.dest - me.pos))
            if abs(t - me.pos) < need:
                self.fail(f'{me.name}: travels {abs(t-me.pos)} < '
                          f'min(delta,|t-p|) = {need}')
            if t != me.dest:
                self.n_partial += 1
            me.src, me.land, me.phase = me.pos, t, EM
            info = f'sets off {me.pos} -> {t} (target {me.dest})'
        elif ev == EM:
            me.pos, me.phase = me.land, LOOK
            self.cycles[i] += 1
            info = f'arrives at {me.pos}'
        else:
            self.fail(f'unknown event {ev}')
            return
        self.trace.append((me.name, ev, info, repr(self.r[0]), repr(self.r[1])))
        self._observe(f'{me.name}/{ev}')


# --------------------------------------------------------------- the schedule
#
# Round shape.  At the start of a round A is IDLE at a, B is IN FLIGHT from b0
# to b1, and both publish the same colour c.  By Fact 2+ this configuration is
# necessarily clean -- and it is a clean AGREEMENT configuration, the one case
# Lemma B was supposed to cover.
#
#    1  Look_A     A catches B in flight at x
#    2  EndMove_B  B lands at b1              (end of B's PREVIOUS cycle)
#    3  Look_B     B sees A standing at a, still publishing the old colour c
#                  (A is between its Look and its BeginWrite: truthful, so not
#                  even regular lights are needed)
#    4  BW_A   5  EW_A        A publishes not-c
#    6  BW_B   7  EW_B        B publishes not-c
#    8  BM_A   9  EM_A        A travels to its destination and lands
#   10  BM_B                  B sets off and is still flying when the next
#                             round's Look_A happens
#
# Each robot performs exactly one complete cycle per round, so the schedule is
# fair.  Between EW_A and EW_B the colours are MIXED but B is mid-flip, so the
# configuration is never clean mixed and Lemma A never gets a foothold.
#
# c = W  gives  A -> ToHalf (a+x)/2 and B -> ToHalf (b1+a)/2 : two DIFFERENT
#        midpoints, because A used B's in-flight position x and B used its own
#        landing point b1.  This is exactly the step Lemma B gets wrong.
# c = B  gives  A -> ToOther x and B -> ToOther a.

def round_body(ex, x):
    A, Bb = ex.r
    c = A.col
    ex.step(0, LOOK, seen_col=c, seen_pos=x)
    ex.step(1, EM)
    ex.step(1, LOOK, seen_col=c, seen_pos=A.pos)
    ex.step(0, BW); ex.step(0, EW)
    ex.step(1, BW); ex.step(1, EW)
    ex.step(0, BM); ex.step(0, EM)
    ex.step(1, BM)


AFFINE = lambda z: -z / 3 + F(7, 12)        # the exact double-round map
FIXPT = F(7, 16)


def build(rounds=12):
    """initial colours (W,W), robots at 0 and 1, delta = 1/4."""
    ex = Execution(F(0), W, F(1), W, delta=F(1, 4))
    # ---- prefix: both read W truthfully, both aim at the midpoint 1/2;
    #      A stops short (non-rigid motion, exactly delta) which breaks the
    #      symmetry, and B is held back so that it is still in flight when the
    #      first round begins.
    ex.step(1, LOOK, seen_col=W, seen_pos=F(0))
    ex.step(0, LOOK, seen_col=W, seen_pos=F(1))
    ex.step(1, BW); ex.step(1, EW)                  # B publishes B
    ex.step(0, BW); ex.step(0, EW)                  # A publishes B
    ex.step(0, BM, land=F(1, 4)); ex.step(0, EM)    # A travels exactly delta
    ex.step(1, BM)                                  # B sets off 1 -> 1/2
    # entry state: A idle at 1/4 (B); B in flight 1 -> 1/2 (B)
    x1, x2 = F(7, 12), F(5, 12)
    for _ in range(rounds):
        round_body(ex, x1)          # (B,B) -> ToOther
        round_body(ex, x2)          # (W,W) -> ToHalf
        x1, x2 = AFFINE(x1), AFFINE(x2)
    return ex


def main():
    rounds = 12
    if '--rounds' in sys.argv:
        rounds = int(sys.argv[sys.argv.index('--rounds') + 1])
    ex = build(rounds)
    a, b = ex.r
    print('PART 1 -- Fact 2+ checked at every Look')
    print(f'  Looks checked                        : {ex.fact2_checks}')
    print(f'  "mid-write AND in flight" violations : '
          f'{sum("FACT 2 VIOL" in e for e in ex.errors)}')
    print(f'  "in-flight reading while unclean"    : '
          f'{sum("FACT 2+ VIOL" in e for e in ex.errors)}')
    print()
    print('PART 2 -- the execution')
    print(f'  events replayed        : {len(ex.trace)}')
    print(f'  cycles completed       : A={ex.cycles[0]}  B={ex.cycles[1]}')
    print(f'  model violations       : {len(ex.errors)}')
    for e in ex.errors[:20]:
        print('    ', e)
    print(f'  RENDEZVOUS achieved    : {ex.gathered_at}')
    print(f'  Looks                  : {ex.n_looks}')
    print(f'    with in-flight reading            : {ex.n_inflight}')
    print(f'    needing regular-light ambiguity   : {ex.n_ambiguous}'
          '   <- zero: atomic lights suffice')
    print(f'    taken while co-located            : {ex.n_colo}'
          '   <- zero: co-located rules never consulted')
    print(f'  partial (non-rigid) moves           : {ex.n_partial}'
          '   <- one, in the prefix only')
    mixed = [c for c in ex.clean_instants if c[1] != c[2]]
    print(f'  clean instants         : {len(ex.clean_instants)}, '
          f'of which MIXED: {len(mixed)}   <- zero: Lemma A never applies')
    print(f'  separation at the end  : {abs(a.pos-b.pos)} '
          f'({float(abs(a.pos-b.pos)):.3e}), both converge to {FIXPT}')

    ok = True
    for n in (1, 2, 3, 4):
        e1, e2 = build(n), build(n + 1)
        same = all([
            AFFINE(e1.r[0].pos) == e2.r[0].pos,
            AFFINE(e1.r[1].pos) == e2.r[1].pos,
            AFFINE(e1.r[1].src) == e2.r[1].src,
            AFFINE(e1.r[1].land) == e2.r[1].land,
            AFFINE(e1.r[1].dest) == e2.r[1].dest,
            e1.r[0].col == e2.r[0].col, e1.r[1].col == e2.r[1].col,
            e1.r[0].phase == e2.r[0].phase, e1.r[1].phase == e2.r[1].phase])
        ok = ok and same
    print(f'  state after n+1 double rounds == (-1/3)*state(n) + 7/12, '
          f'n=1..4 : {ok}')
    print()
    good = ok and not ex.errors and ex.gathered_at is None
    print('VERDICT:', 'COUNTER-EXAMPLE VERIFIED -- the algorithm does NOT solve '
          'rendezvous' if good else 'FAILED')

    if '--trace' in sys.argv:
        print('\nfirst 27 events (7 of prefix, then the first two rounds)')
        for k, (who, ev, info, ra, rb) in enumerate(ex.trace[:27]):
            print(f'  {k:3d} {who} {ev:<11s} {info}')


if __name__ == '__main__':
    main()
