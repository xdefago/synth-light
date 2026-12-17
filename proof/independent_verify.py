"""INDEPENDENT verification of the counter-example.

Written from the problem statement alone: this file imports nothing from the
repository -- not `flight_model.py`, not `flight_livelock.py`, not the symbolic
machinery.  The model, the rules, the rendezvous predicate and the schedule are
all re-derived here, and the schedule is given as a bare list of events so that
it can be read off against the statement line by line.

    Colours W and K.  A robot's cycle is Look, BeginWrite, EndWrite, BeginMove,
    EndMove, in that order.  Colour and destination are both fixed at Look; the
    new colour becomes visible at EndWrite; the robot travels between BeginMove
    and EndMove.  A Look reports the other robot's CURRENT position -- an
    arbitrary point of its path if it is in flight -- and its colour, which is
    ambiguous only inside its write window.  A commanded move from p to t ends
    at some q in [p,t] with |q-p| >= min(delta,|t-p|).  Rendezvous = both robots
    on one point with no pending destination elsewhere.

        (W,W) -> ToHalf,  become K        (W,K) -> ToOther, keep W
        (K,W) -> Stay,    keep K          (K,K) -> ToOther, become W
        co-located (any colours) -> Stay, keep colour

Run:  python3 independent_verify.py
"""
from fractions import Fraction as F

W, K = 'W', 'K'
LOOK, BW, EW, BM, EM = 'Look', 'BeginWrite', 'EndWrite', 'BeginMove', 'EndMove'
ORDER = {LOOK: BW, BW: EW, EW: BM, BM: EM, EM: LOOK}


class Bot:
    def __init__(self, pos, col, name):
        self.name, self.pos, self.col = name, pos, col
        self.ncol = col            # colour fixed at the last Look
        self.dest = pos            # destination fixed at the last Look
        self.land = pos            # landing point fixed at BeginMove
        self.next = LOOK           # the next event this robot will execute

    # --- what an observer may see -------------------------------------------
    def path(self):
        """the set of positions a Look may report: a point, unless in flight"""
        if self.next == EM:                       # between BeginMove and EndMove
            return (min(self.pos, self.land), max(self.pos, self.land))
        return (self.pos, self.pos)

    def colours(self):
        """regular light: ambiguous exactly inside the write window"""
        if self.next == EW and self.ncol != self.col:
            return (self.col, self.ncol)
        return (self.col,)

    def pending(self):
        if self.next == LOOK:
            return None
        return self.land if self.next == EM else self.dest


def rule(mine, seen, colocated):
    if colocated:
        return mine, 'Stay'
    return {(W, W): (K, 'ToHalf'), (W, K): (W, 'ToOther'),
            (K, W): (K, 'Stay'),   (K, K): (W, 'ToOther')}[(mine, seen)]


def is_rendezvous(bots):
    a, b = bots
    return (a.pos == b.pos and a.pending() in (None, a.pos)
            and b.pending() in (None, a.pos))


class Fail(Exception):
    pass


class Exec:
    def __init__(self, a, b, delta):
        self.bots = (a, b)
        self.delta = delta
        self.n = 0
        self.flight_looks = 0
        self.ambiguous_reads = 0
        self.short_moves = 0
        self.colocated_looks = 0
        self.touches = []
        self.flight_look_states = []
        self.clean_instants = 0
        self.audit()

    @staticmethod
    def dirty(r):
        """a pending colour flip: decided at Look, not yet published"""
        return r.next in (BW, EW) and r.ncol != r.col

    def audit(self):
        if not (self.dirty(self.bots[0]) or self.dirty(self.bots[1])):
            self.clean_instants += 1
        if is_rendezvous(self.bots):
            raise Fail('RENDEZVOUS after event %d' % self.n)
        a, b = self.bots
        if a.pos == b.pos:
            self.touches.append((self.n, a.pos, a.pending(), b.pending()))

    def ev(self, who, what, seen=None, at=None, land=None):
        me = self.bots[who]
        other = self.bots[1 - who]
        if me.next != what:
            raise Fail('%s: next event is %s, not %s' % (me.name, me.next, what))
        if what == LOOK:
            lo, hi = other.path()
            if not (lo <= at <= hi):
                raise Fail('%s Look: %s is not on %s\'s current path [%s,%s]'
                           % (me.name, at, other.name, lo, hi))
            if seen not in other.colours():
                raise Fail('%s Look: colour %s not readable, only %s'
                           % (me.name, seen, other.colours()))
            if other.next == EM and lo != hi:
                self.flight_looks += 1
                # the structure theorem: a Look catching the other robot in
                # flight can only happen when the configuration is CLEAN
                self.flight_look_states.append(
                    (self.n, me.col, other.col,
                     self.dirty(me), self.dirty(other)))
            if len(other.colours()) > 1:
                self.ambiguous_reads += 1
            co = (at == me.pos)
            self.colocated_looks += co
            ncol, mv = rule(me.col, seen, co)
            me.ncol = ncol
            me.dest = (me.pos if mv == 'Stay' else
                       (me.pos + at) / 2 if mv == 'ToHalf' else at)
        elif what == EW:
            me.col = me.ncol
        elif what == BM:
            t = me.dest if land is None else land
            lo, hi = min(me.pos, me.dest), max(me.pos, me.dest)
            if not (lo <= t <= hi):
                raise Fail('%s: landing %s outside [%s,%s]' % (me.name, t, lo, hi))
            need = min(self.delta, abs(me.dest - me.pos))
            if abs(t - me.pos) < need:
                raise Fail('%s: move of %s is shorter than the non-rigid bound %s'
                           % (me.name, abs(t - me.pos), need))
            if t != me.dest:
                self.short_moves += 1
            me.land = t
        elif what == EM:
            me.pos = me.land
        me.next = ORDER[what]
        self.n += 1
        self.audit()

    def snapshot(self):
        return tuple((r.pos, r.col, r.ncol, r.dest, r.land, r.next) for r in self.bots)


# ------------------------------------------------------------------ schedule
def one_period(e, frac):
    """20 events: two complete cycles for each robot, from a clean (K,K) with
    both robots idle.  `frac` in (0,1) is how far along its flight the
    right-hand robot is caught by the left-hand robot's second Look."""
    a, b = e.bots
    l, r = (0, 1) if a.pos < b.pos else (1, 0)
    p, q = e.bots[l].pos, e.bots[r].pos
    if not (e.bots[l].col == K and e.bots[r].col == K):
        raise Fail('period must start from (K,K)')
    if e.bots[l].next != LOOK or e.bots[r].next != LOOK:
        raise Fail('period must start with both robots idle')
    x = q + frac * (p - q)            # a point of the right robot's coming flight

    e.ev(l, LOOK, seen=K, at=q)       # (K,K) -> ToOther q, become W
    e.ev(r, LOOK, seen=K, at=p)       # left has not begun writing: reads K
    e.ev(l, BW); e.ev(l, EW)          # left publishes W
    e.ev(r, BW); e.ev(r, EW)          # right publishes W
    e.ev(l, BM); e.ev(l, EM)          # left lands on q, where right still stands
    e.ev(r, BM)                       # right takes off towards p
    e.ev(l, LOOK, seen=W, at=x)       # <<< catches the right robot IN FLIGHT
    e.ev(r, EM)                       # right lands on p
    e.ev(r, LOOK, seen=W, at=q)       # left has not begun writing: reads W
    e.ev(l, BW); e.ev(l, EW)
    e.ev(r, BW); e.ev(r, EW)
    e.ev(l, BM); e.ev(l, EM)
    e.ev(r, BM); e.ev(r, EM)


def run(periods, frac, delta=F(1), start=(F(0), F(1))):
    e = Exec(Bot(start[0], K, 'A'), Bot(start[1], K, 'B'), delta)
    states = [tuple(r.pos for r in e.bots)]
    for _ in range(periods):
        one_period(e, frac)
        states.append(tuple(r.pos for r in e.bots))
    return e, states


def affine_closure(states):
    """is each period an exact affine image of the previous one?"""
    ratios = []
    for i in range(len(states) - 2):
        (a0, b0), (a1, b1), (a2, b2) = states[i], states[i + 1], states[i + 2]
        if a1 == b1 or a0 == b0:
            return None
        ratios.append((a2 - b2) / (a1 - b1) == (a1 - b1) / (a0 - b0))
        ratios.append((a2 - b2) / (a1 - b1))
    return ratios


def main():
    print(__doc__)
    print('=' * 72)
    e, states = run(6, F(1, 2))
    print('frac = 1/2, 6 periods, %d events, delta = 1, start (0,1)' % e.n)
    print('  positions after each period:',
          ' '.join('(%s,%s)' % s for s in states))
    print('  no rendezvous at any of the %d intermediate configurations' % (e.n + 1))
    print('  Looks catching the other robot in flight : %d' % e.flight_looks)
    print('  reads needing the regular-light ambiguity: %d' % e.ambiguous_reads)
    print('  moves stopped short of their destination : %d' % e.short_moves)
    print('  Looks taken while co-located             : %d' % e.colocated_looks)
    print('  CLEAN instants (no pending colour flip)  : %d of %d'
          % (e.clean_instants, e.n + 1))
    print('  every in-flight Look is taken at a CLEAN instant with equal colours:')
    for (n, mc, oc, dm, do) in e.flight_look_states:
        print('      event %3d: observer %s, observed %s, dirty? %s/%s'
              % (n, mc, oc, dm, do))
    print('  transient meetings (same point, move pending):')
    for (n, pos, pa, pb) in e.touches:
        print('      after event %2d: both at %s, pending %s and %s' % (n, pos, pa, pb))
    sig = [(a - b) for a, b in states]
    print('  signed gap after each period:', [str(g) for g in sig])
    print('  gap ratio period to period :',
          [str(sig[i + 1] / sig[i]) for i in range(len(sig) - 1)])

    print('\n-- the whole open interval of in-flight observations works --')
    for f in (F(1, 1000), F(1, 7), F(1, 3), F(1, 2), F(2, 3), F(9, 10), F(999, 1000)):
        try:
            e2, st = run(4, f)
            g = [a - b for a, b in st]
            print('   frac=%-9s ok, %d events, gap ratio %s'
                  % (f, e2.n, g[1] / g[0]))
        except Fail as x:
            print('   frac=%-9s FAILS: %s' % (f, x))

    print('\n-- both endpoints of the flight hand the gather to the algorithm --')
    for f, why in ((F(1), 'far end: the two robots compute the same midpoint'),
                   (F(0), 'near end: the observation is co-located')):
        try:
            run(1, f)
            print('   frac=%-3s survives (unexpected)' % f)
        except Fail as x:
            print('   frac=%-3s %s -> %s' % (f, why, x))

    print('\n-- other spans and other deltas (every move is complete, so delta '
          'is irrelevant) --')
    for delta in (F(1, 100), F(1), F(1000)):
        for span in (F(1), F(7, 3), F(100)):
            e3, st = run(4, F(1, 3), delta=delta, start=(F(0), span))
            g = [a - b for a, b in st]
            print('   delta=%-6s span=%-5s ok, gap ratio %s' % (delta, span, g[1] / g[0]))

    print('\n-- exact self-similarity: state_{n+1} = alpha * state_n + c --')
    e4, st = run(8, F(1, 2))
    ok = affine_closure(st)
    print('   ratios constant:', all(ok[i] for i in range(0, len(ok), 2)),
          ' alpha =', ok[1])
    print('\nVERDICT: an infinite, fair, gather-free execution of the candidate '
          'algorithm.\n         The algorithm does NOT solve rendezvous.')


if __name__ == '__main__':
    main()
