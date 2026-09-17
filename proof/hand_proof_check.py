#!/usr/bin/env python3
"""Verification harness for proof/HAND_PROOF.md.

Self-contained.  The five-event model, the candidate algorithm, the legality
conditions and the rendezvous predicate are transcribed here directly from the
problem statement; nothing is imported from the rest of proof/ except in the
optional cross-check of section 9, which replays the same executions through
the repository's independently written flight_model.py.

Everything is exact (fractions.Fraction, or affine forms over those).  No
floating point enters any decision.

Sections
    1  the model, with every adversary choice CHECKED rather than granted
    2  negative controls: the checker has teeth
    3  THEOREM 1 -- the 20-event block B(s), concrete runs and audits
    4  THEOREM 1 -- the same block verified symbolically for ALL s in (0,1)
    5  the two degeneracies s = 0 and s = 1 (both lose for the adversary)
    6  THEOREM 2 -- the blind schedule: no in-flight observation, one partial move
    7  the Flight-Clean Lemma, checked over all phase/colour combinations
    8  the continuous-time coincidence audit for both executions
    9  cross-check through the repository's own flight_model.py

Run:   python3 proof/hand_proof_check.py            (a few seconds)
       python3 proof/hand_proof_check.py -v         (with full event traces)
"""

import sys
from fractions import Fraction as F

VERBOSE = '-v' in sys.argv or '--verbose' in sys.argv

# --------------------------------------------------------------------------
# 1.  THE MODEL
# --------------------------------------------------------------------------

W, K = 0, 1                       # K is the statement's colour "B"
CN = {W: 'W', K: 'B'}
STAY, HALF, OTHER = 'Stay', 'ToHalf', 'ToOther'
LOOK, BW, EW, BM, EM = 'Look', 'BeginWrite', 'EndWrite', 'BeginMove', 'EndMove'
NEXT = {LOOK: BW, BW: EW, EW: BM, BM: EM, EM: LOOK}


def rule(me, seen, colocated):
    """The candidate algorithm, verbatim from the problem statement."""
    if colocated:
        return me, STAY                       # co-located: stay, keep colour
    if me == W and seen == W:
        return K, HALF                        # midpoint, become B
    if me == W and seen == K:
        return W, OTHER                       # the other's position, keep W
    if me == K and seen == W:
        return K, STAY                        # do not move, keep B
    return W, OTHER                           # (B,B): the other's position, become W


class Illegal(Exception):
    pass


class Rendezvous(Exception):
    pass


class Robot:
    def __init__(self, pos, col, name):
        self.name, self.pos, self.col = name, pos, col
        self.ncol = col            # colour fixed at the last Look
        self.dest = pos            # destination fixed at the last Look
        self.land = pos            # landing point fixed at BeginMove
        self.phase = LOOK          # the NEXT event this robot will execute
        self.cycles = 0

    # --- what a Look may observe of this robot ---------------------------
    def in_flight(self):
        """between BeginMove and EndMove"""
        return self.phase == EM

    def mid_write(self):
        """between BeginWrite and EndWrite"""
        return self.phase == EW

    def readable_colours(self):
        """regular lights: ambiguous only inside a FLIPPING write window"""
        if self.mid_write() and self.ncol != self.col:
            return (self.col, self.ncol)
        return (self.col,)

    def pending(self):
        """the destination this robot still owes, or None if it owes nothing"""
        if self.phase == LOOK:
            return None
        return self.land if self.phase == EM else self.dest


def gathered(a, b):
    """Rendezvous: both at the same point, with no pending move elsewhere.

    Deliberately GENEROUS to the algorithm: a robot whose pending destination
    is the common point counts as gathered there.
    """
    if not (a.pos == b.pos):
        return False
    p = a.pos
    for r in (a, b):
        t = r.pending()
        if t is not None and not (t == p):
            return False
    return True


def flagged(r):
    """r has decided to flip its colour and has not yet published it"""
    return r.phase in (BW, EW) and r.ncol != r.col


class Run:
    def __init__(self, a, b, delta, log=False, algo=rule):
        self.a, self.b, self.delta, self.algo = a, b, delta, algo
        self.log, self.n = log, 0
        self.trace = []
        self.coincidences = []     # (event index, point, pendings)
        self.flights = []          # (event index, robot, src, dst, other pos)
        self.amb_reads = 0         # Looks that used regular-light ambiguity
        self.flight_reads = 0      # Looks that caught the other in flight
        self.interior_reads = 0    # ... at a STRICTLY interior point
        self.coloc_reads = 0       # Looks taken while co-located
        self.short_moves = 0       # moves stopped short of their destination
        self.both_idle = 0         # instants at which neither robot owes a move
        self.own_colour_reads = 0  # Looks that read the looker's OWN colour
        self.rules_used = set()    # (co-located?, my colour, seen colour)
        self.clean_mixed = 0       # clean instants with the two colours differing
        self.clean_agree = 0       # clean instants with the two colours equal
        self.check()

    def other(self, r):
        return self.b if r is self.a else self.a

    def hull(self):
        pts = []
        for r in (self.a, self.b):
            pts.append(r.pos)
            t = r.pending()
            if t is not None:
                pts.append(t)
        lo = hi = pts[0]
        for p in pts[1:]:
            if p < lo:
                lo = p
            if p > hi:
                hi = p
        return lo, hi

    def check(self):
        lo, hi = self.hull()
        if getattr(self, '_hull', None) is not None:
            plo, phi = self._hull
            if lo < plo or hi > phi:
                raise Illegal('the hull grew at event %d: [%s,%s] -> [%s,%s]'
                              % (self.n, plo, phi, lo, hi))
        self._hull = (lo, hi)
        if gathered(self.a, self.b):
            raise Rendezvous('rendezvous after event %d' % self.n)
        if self.a.pos == self.b.pos:
            self.coincidences.append((self.n, self.a.pos,
                                      self.a.pending(), self.b.pending()))
        if self.a.phase == LOOK and self.b.phase == LOOK:
            self.both_idle += 1
        if not flagged(self.a) and not flagged(self.b):
            if self.a.col == self.b.col:
                self.clean_agree += 1
            else:
                self.clean_mixed += 1

    # -------------------------------------------------------------- events
    def ev(self, r, event, colour=None, frac=None, land=None):
        """One scheduler event.  Every adversary choice is validated."""
        o = self.other(r)
        if r.phase != event:
            raise Illegal('%s: next event is %s, not %s' % (r.name, r.phase, event))

        if event == LOOK:
            # ---- the observed colour
            readable = r_c = o.readable_colours()
            if colour is None:
                if len(readable) != 1:
                    raise Illegal('%s: colour is ambiguous, name it' % r.name)
                colour = readable[0]
            else:
                if colour not in readable:
                    raise Illegal('%s: colour %s not readable (readable %s)'
                                  % (r.name, CN[colour], [CN[c] for c in r_c]))
                if len(readable) > 1:
                    self.amb_reads += 1
            # ---- the observed position
            if frac is None:
                if o.in_flight() and not (o.land == o.pos):
                    raise Illegal('%s: the other is in flight, name the point' % r.name)
                seen = o.pos
            else:
                if not o.in_flight():
                    raise Illegal('%s: the other is not in flight' % r.name)
                if not (F(0) <= frac <= F(1)):
                    raise Illegal('%s: flight fraction out of range' % r.name)
                seen = o.pos + frac * (o.land - o.pos)
                self.flight_reads += 1
                if F(0) < frac < F(1) and not (o.land == o.pos):
                    self.interior_reads += 1
            # ---- the decision
            same = (r.pos == seen)
            if same:
                self.coloc_reads += 1
            if colour == r.col:
                self.own_colour_reads += 1
            self.rules_used.add((same, r.col, colour))
            r.ncol, mv = self.algo(r.col, colour, same)
            r.dest = (r.pos if mv == STAY else
                      (r.pos + seen) / 2 if mv == HALF else seen)
            r.phase = BW
            desc = ('%s.Look  sees %s at %s%s -> %s, dest %s, become %s'
                    % (r.name, CN[colour], seen,
                       ' (IN FLIGHT)' if frac is not None else '',
                       mv, r.dest, CN[r.ncol]))

        elif event == BW:
            r.phase = EW
            desc = '%s.BeginWrite' % r.name

        elif event == EW:
            r.col = r.ncol
            r.phase = BM
            desc = '%s.EndWrite  publishes %s' % (r.name, CN[r.col])

        elif event == BM:
            gap = r.dest - r.pos
            if land is None:
                land = r.dest                       # a complete move
            # q must lie in [p,t] ...
            if not ((r.pos <= land <= r.dest) or (r.dest <= land <= r.pos)):
                raise Illegal('%s: landing %s not on [%s,%s]'
                              % (r.name, land, r.pos, r.dest))
            # ... and satisfy |q-p| >= min(delta, |t-p|)
            if not (land == r.dest):
                self.short_moves += 1
                if self.delta is None:
                    raise Illegal('%s: rigid motion, cannot stop short' % r.name)
                need = min(self.delta, abs(gap))
                if abs(land - r.pos) < need:
                    raise Illegal('%s: moved %s < min(delta,|t-p|) = %s'
                                  % (r.name, abs(land - r.pos), need))
            if not (land == r.pos):
                self.flights.append((self.n + 1, r.name, r.pos, land, o.pos,
                                     o.in_flight()))
            r.land = land
            r.phase = EM
            desc = '%s.BeginMove %s -> %s' % (r.name, r.pos, land)

        elif event == EM:
            r.pos = r.land
            r.phase = LOOK
            r.cycles += 1
            desc = '%s.EndMove   lands at %s' % (r.name, r.pos)
        else:
            raise Illegal('unknown event ' + str(event))

        self.n += 1
        self.trace.append((self.n, desc, 0 if r is self.a else 1, self.snapshot()))
        if self.log:
            print('  %3d  %-58s   [%s | %s]  cols %s%s'
                  % (self.n, desc, self.a.pos, self.b.pos,
                     CN[self.a.col], CN[self.b.col]))
        self.check()

    def snapshot(self):
        return tuple((r.pos, r.col, r.phase, r.ncol, r.dest, r.land)
                     for r in (self.a, self.b))

    def audit(self):
        return dict(events=self.n, cycles=(self.a.cycles, self.b.cycles),
                    ambiguous_reads=self.amb_reads,
                    flight_reads=self.flight_reads,
                    interior_flight_reads=self.interior_reads,
                    colocated_looks=self.coloc_reads,
                    short_moves=self.short_moves,
                    coincident_instants=len(self.coincidences),
                    both_idle_instants=self.both_idle,
                    own_colour_reads=self.own_colour_reads,
                    clean_agreement_instants=self.clean_agree,
                    clean_mixed_instants=self.clean_mixed)


# --------------------------------------------------------------------------
#    affine forms  a + b*s ,  with comparisons universally quantified over
#    s in the OPEN interval (0,1).  Any comparison whose answer depends on s
#    raises Undecidable, so no branch can be taken that is not valid throughout.
# --------------------------------------------------------------------------

class Undecidable(Exception):
    pass


class Lin:
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Lin) else Lin(x)

    def __add__(self, o):
        o = Lin.lift(o)
        return Lin(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Lin(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Lin.lift(o))

    def __rsub__(self, o):
        return Lin.lift(o) + (-self)

    def __mul__(self, o):
        if isinstance(o, Lin):
            if o.b != 0 and self.b != 0:
                raise Undecidable('product of two non-constant forms')
            if o.b != 0:
                self, o = o, self
            o = o.a
        return Lin(self.a * o, self.b * o)
    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, Lin):
            if o.b != 0:
                raise Undecidable('division by a non-constant form')
            o = o.a
        return Lin(self.a / F(o), self.b / F(o))

    def sign(self):
        """sign of a + b*s for s in (0,1); raises if it is not constant there"""
        if self.b == 0:
            return (self.a > 0) - (self.a < 0)
        s0 = -self.a / self.b
        if F(0) < s0 < F(1):
            raise Undecidable('sign depends on s (root at %s)' % s0)
        v = self.a + self.b / 2
        return (v > 0) - (v < 0)

    def __eq__(self, o):
        if o is None:
            return False
        return (self - Lin.lift(o)).sign() == 0

    def __ne__(self, o):
        return not self.__eq__(o)

    def __lt__(self, o):
        return (self - Lin.lift(o)).sign() < 0

    def __le__(self, o):
        return (self - Lin.lift(o)).sign() <= 0

    def __gt__(self, o):
        return (self - Lin.lift(o)).sign() > 0

    def __ge__(self, o):
        return (self - Lin.lift(o)).sign() >= 0

    def __abs__(self):
        return self if self.sign() >= 0 else -self

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return '%s*s' % self.b
        return '%s %s %s*s' % (self.a, '+' if self.b > 0 else '-', abs(self.b))


S_SYM = Lin(0, 1)            # the symbol s itself


# --------------------------------------------------------------------------
# 3.  THEOREM 1 -- the block B(s)
# --------------------------------------------------------------------------

def block(run, frac, c0=K):
    """The 20-event block.

    Precondition  S(x,y): both robots idle (phase Look, nothing pending),
                  both of colour c0 (= B by default), at distinct positions x, y.
    Postcondition S(x',y') with x' = (y+u)/2, y' = (x+y)/2, u = y + frac*(x-y).
    """
    a, b = run.a, run.b
    assert a.phase == LOOK and b.phase == LOOK, 'precondition: both idle'
    assert a.col == c0 == b.col and a.ncol == c0 == b.ncol, 'precondition: colour'
    assert a.dest == a.pos and b.dest == b.pos, 'precondition: nothing pending'
    x, y = a.pos, b.pos
    assert not (x == y), 'precondition: apart'

    run.ev(a, LOOK)                     # 1   (B,B) -> ToOther y, become W
    run.ev(b, LOOK)                     # 2   (B,B) -> ToOther x, become W
    run.ev(a, BW)                       # 3
    run.ev(a, EW)                       # 4   a publishes W
    run.ev(b, BW)                       # 5
    run.ev(b, EW)                       # 6   b publishes W   <- clean (W,W)
    run.ev(a, BM)                       # 7   a takes off towards y
    run.ev(a, EM)                       # 8   a lands on y, where b stands
    run.ev(b, BM)                       # 9   b takes off from y towards x
    run.ev(a, LOOK, frac=frac)          # 10  *** catches b IN FLIGHT at u ***
    run.ev(b, EM)                       # 11  b lands at x
    run.ev(b, LOOK)                     # 12  sees a standing at y, colour W
    run.ev(a, BW)                       # 13
    run.ev(a, EW)                       # 14  a publishes B
    run.ev(b, BW)                       # 15
    run.ev(b, EW)                       # 16  b publishes B  <- clean (B,B)
    run.ev(a, BM)                       # 17
    run.ev(a, EM)                       # 18  a lands at (y+u)/2
    run.ev(b, BM)                       # 19
    run.ev(b, EM)                       # 20  b lands at (x+y)/2

    u = y + frac * (x - y)
    assert a.pos == (y + u) / 2, "postcondition x'"
    assert b.pos == (x + y) / 2, "postcondition y'"
    assert a.col == c0 == b.col, 'postcondition: colours back to the start'
    assert a.phase == LOOK == b.phase
    assert a.dest == a.pos and b.dest == b.pos, 'postcondition: both idle'
    assert not (a.pos == b.pos), 'postcondition: still apart'
    return a.pos, b.pos


def algo_from_table(D):
    """D[me][seen] = (new colour, move) for the four APART rules;
    co-located rules are supplied separately as C[me][seen]."""
    def f(me, seen, colocated, D=D):
        return D[me][seen]
    return f


def full_algo(D, C):
    def f(me, seen, colocated, D=D, C=C):
        return C[me][seen] if colocated else D[me][seen]
    return f


def theorem1_concrete(delta, frac, blocks, x=F(0), y=F(1), log=False):
    r = Run(Robot(x, K, 'r1'), Robot(y, K, 'r2'), delta, log=log)
    ends = []
    for _ in range(blocks):
        ends.append(block(r, frac))
    return r, ends


# --------------------------------------------------------------------------
# 6.  THEOREM 2 -- the blind schedule (no in-flight observation at all)
# --------------------------------------------------------------------------

def theorem2(delta=F(1), span=F(4), first_land=F(1), units=200, log=False):
    """Both robots start W and idle, at 0 and span.  ONE partial move; after
    that every move is complete.  Every Look falls inside the other robot's
    FLIPPING write window, so every colour reading is a free adversary choice
    and the adversary always shows the looker its OWN colour.  No Look ever
    catches a robot in flight."""
    a = Robot(F(0), W, 'r1')
    b = Robot(span, W, 'r2')
    r = Run(a, b, delta, log=log)

    # ---- start-up (7 events): the one partial move
    r.ev(a, LOOK)                        # truthful (b idle): (W,W) ToHalf span/2
    r.ev(a, BW)
    r.ev(b, LOOK, colour=W)              # a mid-write W->B, adversary shows W
    r.ev(b, BW)
    r.ev(a, EW)
    r.ev(a, BM, land=first_land)         # *** the partial move ***
    r.ev(a, EM)

    # ---- the ten-event unit, repeated
    r.ab = []                            # the pairs (a_k, b_k) of the write-up
    for _ in range(units):
        p, q_prev = a.pos, b.pos         # r1 idle at p_k, r2 standing at q_{k-1}
        r.ev(a, LOOK, colour=a.col)      # b mid-write: shown a's OWN colour
        r.ev(a, BW)
        r.ev(b, EW)
        r.ev(b, BM)
        r.ev(b, EM)
        r.ab.append((b.pos - p, q_prev - p))            # (a_k, b_k)
        r.ev(b, LOOK, colour=b.col)      # a mid-write: shown b's OWN colour
        r.ev(b, BW)
        r.ev(a, EW)
        r.ev(a, BM)
        r.ev(a, EM)
    return r


# --------------------------------------------------------------------------
# 7.  the Flight-Clean Lemma, over all phase/colour combinations
# --------------------------------------------------------------------------

def flight_clean_check():
    phases = [LOOK, BW, EW, BM, EM]
    bad = 0
    total = 0

    def flagged(phase, col, ncol):
        """a pending colour flip: decided at the Look, published at EndWrite"""
        return phase in (BW, EW) and col != ncol

    for p1 in phases:
        for c1 in (W, K):
            for n1 in (W, K):
                for p2 in phases:
                    for c2 in (W, K):
                        for n2 in (W, K):
                            # a robot past its EndWrite has already published
                            if p1 in (BM, EM, LOOK) and c1 != n1:
                                continue
                            if p2 in (BM, EM, LOOK) and c2 != n2:
                                continue
                            total += 1
                            # robot 1 is about to Look and robot 2 is in flight
                            if p1 == LOOK and p2 == EM:
                                if flagged(p1, c1, n1) or flagged(p2, c2, n2):
                                    bad += 1
    return total, bad


# --------------------------------------------------------------------------
# 8.  continuous-time coincidence audit
# --------------------------------------------------------------------------

def flight_audit(run):
    """For every flight, does the flier's path contain the other robot's
    position?  (If it does, continuity forces a coincidence at some instant.)"""
    out = []
    for (n, who, src, dst, opos, oflying) in run.flights:
        assert not oflying, 'two flights overlap: audit is incomplete'
        lo, hi = (src, dst) if src <= dst else (dst, src)
        if lo <= opos <= hi:
            where = ('start' if opos == src else
                     'end' if opos == dst else 'INTERIOR')
            out.append((n, who, src, dst, opos, where))
    return out


# --------------------------------------------------------------------------
# 10.  exhaustion of the repository's flight model from a clean idle start
# --------------------------------------------------------------------------

def fm_explore(FM, D, cols, cap):
    starts = [(FM.Robot(F(0), cols[0]), FM.Robot(F(1), cols[1]))]
    seen, order, edges = {}, [], []
    for rs in starts:
        k = FM.norm_scaled(rs)
        if k not in seen:
            seen[k] = len(order)
            order.append((k, rs))
    qi = 0
    while qi < len(order):
        if len(order) > cap:
            return None, None
        k, rs = order[qi]
        qi += 1
        out = []
        for i in (0, 1):
            for nxt in FM.successors(D, rs, i, None):      # None == rigid motion
                if FM.gathered(nxt):
                    continue                               # absorbing success
                nk = FM.norm_scaled(nxt)
                if nk not in seen:
                    seen[nk] = len(order)
                    order.append((nk, nxt))
                out.append((seen[nk], i))
        edges.append(out)
    return order, edges


def fm_fair_cycles(order, edges):
    """Tarjan: SCCs carrying edges of BOTH robots, i.e. fair gather-free cycles"""
    n = len(order)
    index = [None] * n
    low = [0] * n
    on = [False] * n
    comp = [None] * n
    stack, res, idx, nc = [], [], [0], [0]
    for s in range(n):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = idx[0]
                idx[0] += 1
                stack.append(v)
                on[v] = True
            rec = False
            for j in range(pi, len(edges[v])):
                w = edges[v][j][0]
                if index[w] is None:
                    work[-1] = (v, j + 1)
                    work.append((w, 0))
                    rec = True
                    break
                elif on[w]:
                    low[v] = min(low[v], index[w])
            if rec:
                continue
            if low[v] == index[v]:
                mem = []
                while True:
                    w = stack.pop()
                    on[w] = False
                    comp[w] = nc[0]
                    mem.append(w)
                    if w == v:
                        break
                labs = {lab for m in mem for (w, lab) in edges[m]
                        if comp[w] == nc[0]}
                if {0, 1} <= labs:
                    res.append(mem)
                nc[0] += 1
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
    return res


# --------------------------------------------------------------------------
#    main
# --------------------------------------------------------------------------

def hr(t):
    print('\n' + '=' * 74 + '\n' + t + '\n' + '=' * 74)


def main():
    ok = True

    # ---------------------------------------------------------------- 2
    hr('2.  NEGATIVE CONTROLS  (the checker must reject these)')
    controls = []

    def control(name, fn):
        try:
            fn()
        except (Illegal, AssertionError, Rendezvous) as e:
            controls.append((name, 'rejected: %s' % e))
            return
        controls.append((name, '*** NOT REJECTED ***'))

    def c_colour_lie():
        r = Run(Robot(F(0), K, 'r1'), Robot(F(1), K, 'r2'), F(1))
        r.ev(r.a, LOOK, colour=W)            # r2 is idle: its light reads B

    def c_invented_flight():
        r = Run(Robot(F(0), K, 'r1'), Robot(F(1), K, 'r2'), F(1))
        r.ev(r.a, LOOK, frac=F(1, 2))        # r2 is not in flight

    def c_out_of_order():
        r = Run(Robot(F(0), K, 'r1'), Robot(F(1), K, 'r2'), F(1))
        r.ev(r.a, EW)                        # r1 has not Looked yet

    def c_short_move():
        r = Run(Robot(F(0), K, 'r1'), Robot(F(4), K, 'r2'), F(1))
        r.ev(r.a, LOOK); r.ev(r.a, BW); r.ev(r.a, EW)
        r.ev(r.a, BM, land=F(1, 2))          # 1/2 < min(delta,4) = 1

    def c_off_path():
        r = Run(Robot(F(0), K, 'r1'), Robot(F(4), K, 'r2'), F(1))
        r.ev(r.a, LOOK); r.ev(r.a, BW); r.ev(r.a, EW)
        r.ev(r.a, BM, land=F(5))             # past the destination

    def c_rigid_partial():
        r = Run(Robot(F(0), K, 'r1'), Robot(F(4), K, 'r2'), None)
        r.ev(r.a, LOOK); r.ev(r.a, BW); r.ev(r.a, EW)
        r.ev(r.a, BM, land=F(2))             # rigid motion forbids stopping short

    def c_gather_detector():
        # both robots W and idle, both Look before either writes: identical
        # midpoints, so they gather -- the detector MUST fire
        r = Run(Robot(F(0), W, 'r1'), Robot(F(1), W, 'r2'), F(1))
        r.ev(r.a, LOOK); r.ev(r.b, LOOK)
        for e in (BW, EW, BM, EM):
            r.ev(r.a, e)
        for e in (BW, EW, BM, EM):
            r.ev(r.b, e)

    for nm, fn in [('colour lie with no ambiguity available', c_colour_lie),
                   ('in-flight reading of a standing robot', c_invented_flight),
                   ('event out of cycle order', c_out_of_order),
                   ('move shorter than min(delta,|t-p|)', c_short_move),
                   ('landing past the destination', c_off_path),
                   ('partial move under rigid motion', c_rigid_partial),
                   ('positive control: the two midpoints coincide', c_gather_detector)]:
        control(nm, fn)
    for nm, res in controls:
        print('  %-44s %s' % (nm, res))
        if 'NOT REJECTED' in res:
            ok = False

    # ---------------------------------------------------------------- 3
    hr('3.  THEOREM 1 -- the 20-event block, concrete')
    r, ends = theorem1_concrete(F(1), F(1, 2), 3, log=VERBOSE)
    gaps = [y - x for (x, y) in ends]
    print('  three blocks from S(0,1) with s = 1/2, delta = 1')
    print('  positions after each block :', [(str(x), str(y)) for (x, y) in ends])
    print('  gaps  r2 - r1              :', [str(g) for g in gaps])
    print('  audit :', r.audit())
    assert r.amb_reads == 0 and r.short_moves == 0 and r.coloc_reads == 0
    assert r.interior_reads == 3 and r.a.cycles == 6 == r.b.cycles

    print('\n  delta-independence and rigid motion (12 blocks each):')
    for d in (None, F(1, 10**6), F(1, 3), F(1), F(10), F(10**6)):
        rr, ee = theorem1_concrete(d, F(1, 2), 12)
        print('    delta = %-10s events %3d  short moves %d  ambiguous %d  final gap %s'
              % ('rigid' if d is None else d, rr.n, rr.short_moves,
                 rr.amb_reads, ee[-1][1] - ee[-1][0]))
        assert rr.short_moves == 0 and rr.amb_reads == 0

    print('\n  other starting positions, other s, and s varying per block:')
    for (x, y, s) in [(F(0), F(1), F(1, 3)), (F(7), F(-5), F(2, 3)),
                      (F(-1, 3), F(1, 7), F(999, 1000)), (F(5), F(4), F(1, 1000))]:
        rr, ee = theorem1_concrete(F(1), s, 8, x=x, y=y)
        gg = [b - a for (a, b) in ee]
        ratio = gg[-1] / gg[-2]
        print('    S(%s,%s) s=%-9s  gap ratio %-8s  expected %-8s  final gap %s'
              % (x, y, s, ratio, -(1 - s) / 2, gg[-1]))
        assert ratio == -(1 - s) / 2
    seq = [F(1, 7), F(2, 3), F(1, 2), F(9, 10), F(1, 100), F(3, 4), F(1, 3), F(5, 6)]
    rr = Run(Robot(F(0), K, 'r1'), Robot(F(1), K, 'r2'), F(1))
    for s in seq * 5:
        block(rr, s)
    print('    40 blocks with s varying: events %d, cycles %s, gap %s'
          % (rr.n, (rr.a.cycles, rr.b.cycles), rr.b.pos - rr.a.pos))
    assert rr.amb_reads == 0 and rr.short_moves == 0 and rr.coloc_reads == 0

    print('\n  which rules the block consults, and the cleanliness profile:')
    print('    rules used (co-located?, my colour, seen colour):',
          sorted((c, CN[m], CN[s]) for (c, m, s) in r.rules_used))
    print('    Looks reading the looker\'s OWN colour: %d of %d'
          % (r.own_colour_reads, 4 * 3))
    print('    clean instants: %d in agreement, %d MIXED  (so Lemma A, which is '
          'about clean mixed\n     configurations, is never applicable and is not '
          'contradicted)' % (r.clean_agree, r.clean_mixed))
    assert r.clean_mixed == 0 and r.own_colour_reads == 12

    print('\n  affine equivariance (positions scaled and translated, schedule '
          'unchanged):')
    for (c, lam) in [(F(3), F(2)), (F(-7, 5), F(1, 9)), (F(0), F(-4))]:
        base, _ = theorem1_concrete(None, F(2, 5), 3)
        img, _ = theorem1_concrete(None, F(2, 5), 3, x=c, y=c + lam)

        def mapped(snap, c=c, lam=lam):
            return tuple((c + lam * p, col, ph, nc, c + lam * d, c + lam * l)
                         for (p, col, ph, nc, d, l) in snap)
        same = all(mapped(t1[3]) == t2[3] and t1[2] == t2[2]
                   for t1, t2 in zip(base.trace, img.trace))
        print('    z -> %s + %s z : whole trace is the exact image: %s'
              % (c, lam, same))
        assert same and len(base.trace) == len(img.trace)

    # ---------------------------------------------------------------- 3b
    hr('3b. THE BLOCK CONSULTS ONLY THE TWO DIAGONAL APART-RULES')
    acts = [(c, m) for m in (STAY, HALF, OTHER) for c in (W, K)]
    diag = {W: (K, HALF), K: (W, OTHER)}            # the two rules it does use
    fails = 0
    runs = 0
    for off1 in acts:
        for off2 in acts:
            D = {W: {W: diag[W], K: off1}, K: {W: off2, K: diag[K]}}
            for co in range(1296):                  # all fillings of co-located
                q, C = co, {}
                for me in (W, K):
                    C[me] = {}
                    for sn in (W, K):
                        C[me][sn] = acts[q % 6]
                        q //= 6
                rr = Run(Robot(F(0), K, 'r1'), Robot(F(1), K, 'r2'), None,
                         algo=full_algo(D, C))
                runs += 1
                try:
                    block(rr, F(1, 2))
                except (Rendezvous, Illegal, AssertionError):
                    fails += 1
    print('  %d rule-sets sharing the diagonal (W,W)->ToHalf/flip, '
          '(B,B)->ToOther/flip' % runs)
    print('  block failed (gathered, illegal or off-shape) in %d of them' % fails)
    if fails:
        ok = False

    # ---------------------------------------------------------------- 3c
    hr('3c. THE 34 SURVIVORS OF L1-L4')
    try:
        import os
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import io
        import contextlib
        import two_colour_lemmas as TCL
        with contextlib.redirect_stdout(io.StringIO()):
            res = TCL.main2()
        MV = {TCL.S: STAY, TCL.H: HALF, TCL.O: OTHER}
        nodiag, beaten, broke = 0, 0, []
        for Dl in res:
            D = {me: {ot: (Dl[me][ot][0], MV[Dl[me][ot][1]]) for ot in (0, 1)}
                 for me in (0, 1)}
            # which colour plays the role of "B" (agreement -> ToOther + flip)?
            c0 = [c for c in (0, 1)
                  if D[c][c] == (1 - c, OTHER) and D[1 - c][1 - c] == (c, HALF)]
            if not c0:
                nodiag += 1
                continue
            c0 = c0[0]
            rr = Run(Robot(F(0), c0, 'r1'), Robot(F(1), c0, 'r2'), None,
                     algo=algo_from_table(D))
            try:
                for _ in range(3):
                    block(rr, F(1, 2), c0=c0)
                beaten += 1
            except (Rendezvous, Illegal, AssertionError) as e:
                broke.append((Dl, e))
        print('  residue after L1-L4: %d apart-rule sets' % len(res))
        print('  of which carry the diagonal (up to colour naming): %d'
              % (len(res) - nodiag))
        print('  defeated by three blocks of B(1/2) in their own naming: %d'
              % beaten)
        for Dl, e in broke[:5]:
            print('    NOT defeated: %s  (%s)' % (Dl, e))
        if nodiag or broke:
            ok = False
        # and the candidate itself is one of them
        cand = [[(K, TCL.H), (W, TCL.O)], [(K, TCL.S), (W, TCL.O)]]
        print('  the rule-set under test is itself in the residue: %s'
              % (cand in res))
    except Exception as e:                                  # pragma: no cover
        print('  skipped (%s: %s)' % (type(e).__name__, e))
        ok = False

    # ---------------------------------------------------------------- 4
    hr('4.  THEOREM 1 -- the same block, SYMBOLIC in s over all of (0,1)')
    sr = Run(Robot(Lin(0), K, 'r1'), Robot(Lin(1), K, 'r2'), None, log=VERBOSE)
    block(sr, S_SYM)
    print('  entered S(0,1); one block with the observation at u = 1 - s :')
    print('    r1 -> %s      r2 -> %s' % (sr.a.pos, sr.b.pos))
    print('    gap  r2 - r1  = %s   (sign %+d on the whole of (0,1))'
          % (sr.b.pos - sr.a.pos, (sr.b.pos - sr.a.pos).sign()))
    print('    both colours B, both idle:',
          sr.a.col == K and sr.b.col == K
          and sr.a.phase == LOOK and sr.b.phase == LOOK)
    print('  audit :', sr.audit())
    assert sr.amb_reads == 0 and sr.short_moves == 0 and sr.coloc_reads == 0
    assert sr.interior_reads == 1
    # the block is the affine map  z -> alpha z + beta
    beta = sr.a.pos                       # image of 0
    alpha = sr.b.pos - sr.a.pos           # image of 1 minus image of 0
    print('  affine closure: alpha = %s  (sign %+d, so non-zero and orientation'
          '-reversing), beta = %s' % (alpha, alpha.sign(), beta))
    assert alpha.sign() == -1
    assert (alpha + Lin(F(1, 2))).sign() == 1        # alpha > -1/2, so |alpha| < 1/2
    print('  -1/2 < alpha < 0 certified for every s in (0,1)  =>  contraction')

    # ---------------------------------------------------------------- 5
    hr('5.  THE TWO DEGENERACIES (both endpoints lose for the adversary)')
    for s, tag in ((F(1), 'far end: the two midpoints coincide'),
                   (F(0), 'near end: the Look is co-located')):
        rr = Run(Robot(F(0), K, 'r1'), Robot(F(1), K, 'r2'), F(1))
        try:
            block(rr, s)
            print('  s = %s  (%s): block completed, positions %s %s, colours %s%s, '
                  'co-located looks %d'
                  % (s, tag, rr.a.pos, rr.b.pos, CN[rr.a.col], CN[rr.b.col],
                     rr.coloc_reads))
        except Rendezvous as e:
            print('  s = %s  (%s): %s' % (s, tag, e))
        except AssertionError as e:
            print('  s = %s  (%s): the block derails -- %s.' % (s, tag, e))
            print('        state reached: %s at %s, %s at %s;  co-located Looks %d.'
                  '  That is a CLEAN MIXED\n        configuration, which gathers '
                  'by Lemma A.' % (CN[rr.a.col], rr.a.pos, CN[rr.b.col], rr.b.pos,
                                   rr.coloc_reads))
            # ... and it really does gather, from exactly that state
            cont = Run(Robot(rr.a.pos, rr.a.col, 'r1'),
                       Robot(rr.b.pos, rr.b.col, 'r2'), F(1))
            try:
                for _ in range(4):
                    for e2 in (LOOK, BW, EW, BM, EM):
                        cont.ev(cont.a, e2)
                    for e2 in (LOOK, BW, EW, BM, EM):
                        cont.ev(cont.b, e2)
                print('        *** continuation did NOT gather ***')
                ok = False
            except Rendezvous as e2:
                print('        continuation from there: %s' % e2)
    # Lemma A's own control, from a clean mixed configuration
    rr = Run(Robot(F(1), W, 'r1'), Robot(F(0), K, 'r2'), F(1))
    try:
        for e in (LOOK, BW, EW, BM, EM):
            rr.ev(rr.a, e)
        print('  Lemma A control: clean mixed (W at 1, B at 0) -> no rendezvous?!')
        ok = False
    except Rendezvous as e:
        print('  Lemma A control: from clean mixed (W at 1, B at 0), %s' % e)

    # ---------------------------------------------------------------- 6
    hr('6.  THEOREM 2 -- the blind schedule (no in-flight observation)')
    r2 = theorem2(units=200, log=VERBOSE)
    print('  delta = 1, start W at 0 and W at 4, one partial move 0 -> 1')
    print('  audit :', r2.audit())
    print('  final positions: %s and %s   gap %s'
          % (r2.a.pos, r2.b.pos, r2.b.pos - r2.a.pos))
    assert r2.flight_reads == 0 and r2.short_moves == 1
    assert r2.coloc_reads == 0
    assert r2.both_idle == 1          # only the initial configuration
    print('  (a_k, b_k) for the first six units:',
          [(str(x), str(y)) for (x, y) in r2.ab[:6]])
    N = (len(r2.ab) - 1) // 2
    cf = all(r2.ab[2 * n] == (F(-1, 2) ** n, F(-1, 2) ** n * (n + 3))
             for n in range(N)) and \
        all(r2.ab[2 * n + 1] == (F(-1, 2) ** n * (-(n + 3)),
                                 F(-1, 2) ** n * (-(n + 2)))
            for n in range(N))
    print('  closed form  (a,b) at unit 2n = (-1/2)^n (1, n+3)  and at unit 2n+1 '
          '= (-1/2)^n (-(n+3), -(n+2)):\n    holds for all %d periods: %s'
          % (N, cf))
    print('  every a_k and b_k non-zero (so no Look is ever co-located): %s'
          % all(x != 0 and y != 0 for (x, y) in r2.ab))
    assert cf and all(x != 0 and y != 0 for (x, y) in r2.ab)
    print('  robustness sweep:')
    for (d, span, land) in [(F(1), F(4), F(1)), (F(1), F(4), F(5, 4)),
                            (F(1), F(3), F(1)), (F(1, 3), F(10), F(1, 3)),
                            (F(7, 5), F(101, 10), F(7, 5)), (F(1), F(10), F(3)),
                            (F(1), F(201, 100), F(1)),      # span barely > 2 delta
                            (F(1), F(4), F(19, 10)),        # landing barely < span/2
                            (F(3, 7), F(100), F(3, 7))]:    # span >> delta
        try:
            rr = theorem2(delta=d, span=span, first_land=land, units=80)
            print('    delta=%-6s span=%-6s first landing=%-5s -> %d events, '
                  'no rendezvous, gap %s'
                  % (d, span, land, rr.n, float(rr.b.pos - rr.a.pos)))
        except (Rendezvous, Illegal) as e:
            print('    delta=%-6s span=%-6s first landing=%-5s -> %s' % (d, span, land, e))
            ok = False
    print('  control: with a COMPLETE first move the schedule dies at once')
    try:
        rr = theorem2(first_land=F(2), units=3)
        print('    *** it did not: %d events ***' % rr.n)
        ok = False
    except (Rendezvous, Illegal) as e:
        print('    %s' % e)

    # ---------------------------------------------------------------- 7
    hr('7.  THE FLIGHT-CLEAN LEMMA')
    total, bad = flight_clean_check()
    print('  %d consistent phase/colour combinations of the two robots' % total)
    print('  states where a Look catches the other in flight while EITHER robot '
          'has a pending colour flip: %d' % bad)
    if bad:
        ok = False

    # ---------------------------------------------------------------- 8
    hr('8.  CONTINUOUS-TIME COINCIDENCE AUDIT')
    r1, _ = theorem1_concrete(F(1), F(1, 2), 3)
    print('  THEOREM 1, three blocks:')
    print('    instants (event boundaries) with equal recorded positions:')
    for (n, p, pa, pb) in r1.coincidences:
        print('      event %2d at %s   pending r1 %s, pending r2 %s'
              % (n, p, pa, pb))
        assert (pa is not None and pa != p) or (pb is not None and pb != p)
    print('    flights whose path contains the other robot:')
    for row in flight_audit(r1):
        print('      event %2d  %s %s -> %s, other standing at %s (%s of the path)'
              % row)
    print('  THEOREM 1, the SYMBOLIC block (all s in (0,1) at once):')
    for (n, p, pa, pb) in sr.coincidences:
        print('      event %2d at %s   pending r1 %s, pending r2 %s'
              % (n, p, pa, pb))
        assert (pa is not None and pa != p) or (pb is not None and pb != p)
    for row in flight_audit(sr):
        print('      event %2d  %s %s -> %s, other standing at %s (%s of the path)'
              % row)
    assert all(row[5] != 'INTERIOR' for row in flight_audit(sr)), \
        'a flight would pass strictly through the other robot'
    print('      (no flight passes strictly through the other robot, for any s;')
    print('       the only coincidences are events 8-10, where r2 owes x != y)')
    print('  THEOREM 2, 200 units:')
    print('    instants with equal recorded positions: %d' % len(r2.coincidences))
    fa = flight_audit(r2)
    print('    flights whose path contains the other robot: %d of %d'
          % (len(fa), len(r2.flights)))
    inter = [row for row in fa if row[5] == 'INTERIOR']
    print('    ... of which the other robot is strictly INTERIOR to the path: %d'
          % len(inter))
    print('    (a flier is mid-move throughout, so it owes a destination it has '
          'not reached:\n     every such passage is excluded by the statement\'s '
          '"passing through" clause)')

    # ---------------------------------------------------------------- 9
    hr('9.  CROSS-CHECK THROUGH THE REPOSITORY\'S OWN flight_model.py')
    try:
        import os
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import flight_model as FM
        PH = {LOOK: FM.LOOK, BW: FM.BW, EW: FM.EW, BM: FM.BM, EM: FM.EM}
        # D[co-located][my colour][seen colour] = (new colour, move)
        D = {False: {W: {W: (K, FM.H), K: (W, FM.O)},
                     K: {W: (K, FM.S), K: (W, FM.O)}},
             True: {W: {W: (W, FM.S), K: (W, FM.S)},
                    K: {W: (K, FM.S), K: (K, FM.S)}}}

        def fm_state(rs):
            return tuple((r.pos, r.col, r.phase, r.ncol, r.dest, r.land) for r in rs)

        def mine(snap):
            return tuple((p, c, PH[ph], nc, d, l) for (p, c, ph, nc, d, l) in snap)

        for tag, runobj, start, delta in [
                ('THEOREM 1', r1, (FM.Robot(F(0), K), FM.Robot(F(1), K)), None),
                ('THEOREM 2', r2, (FM.Robot(F(0), W), FM.Robot(F(4), W)), F(1))]:
            rs, bad, gath, dets = start, 0, 0, 0
            for (n, desc, who, snap) in runobj.trace:
                succ = FM.successors(D, rs, who, delta)
                if len(succ) == 1:
                    dets += 1
                want = mine(snap)
                hit = next((s for s in succ if fm_state(s) == want), None)
                if hit is None:
                    bad += 1
                    print('    event %d (%s) NOT offered by flight_model' % (n, desc))
                    break
                rs = hit
                if FM.gathered(rs):
                    gath += 1
            print('  %s: %d events replayed through flight_model.successors, '
                  '%d not offered, %d states flight_model calls gathered'
                  % (tag, runobj.n, bad, gath))
            print('           (the model offered exactly ONE successor at %d of '
                  'the %d events -- i.e. no adversary freedom was used there)'
                  % (dets, runobj.n))
            if bad or gath:
                ok = False
    except Exception as e:                                  # pragma: no cover
        print('  cross-check skipped (%s: %s)' % (type(e).__name__, e))
        ok = False

    # ---------------------------------------------------------------- 10
    hr('10. THE POSITIVE COUNTERPART: WHICH CLEAN IDLE STARTS DO GATHER')
    try:
        import flight_model as FM
        D = {False: {W: {W: (K, FM.H), K: (W, FM.O)},
                     K: {W: (K, FM.S), K: (W, FM.O)}},
             True: {W: {W: (W, FM.S), K: (W, FM.S)},
                    K: {W: (K, FM.S), K: (K, FM.S)}}}
        print('  Exhaustion of the FULL flight model (regular lights AND in-flight')
        print('  observation, the flight sampled at %d points) with RIGID motion,'
              % len(FM.FLIGHT_SAMPLES))
        print('  i.e. delta >= span, since the hull never grows.  Gathered states')
        print('  are absorbing; a fair cycle must activate both robots.')
        for name, cols, cap in [('mixed (W,B)', (W, K), 200000),
                                ('(W,W)      ', (W, W), 200000),
                                ('(B,B)      ', (K, K), 150000)]:
            order, edges = fm_explore(FM, D, cols, cap)
            if order is None:
                print('    %s : state space exceeds %d normalised states -- and a '
                      'fair cycle\n                  does exist there (Theorem 1)'
                      % (name, cap))
            else:
                cyc = fm_fair_cycles(order, edges)
                print('    %s : %5d normalised states, %d fair gather-free cycles'
                      '  => %s' % (name, len(order), len(cyc),
                                   'GATHERS' if not cyc else 'LIVELOCK'))
                if cyc:
                    ok = False
    except Exception as e:                                  # pragma: no cover
        print('  skipped (%s: %s)' % (type(e).__name__, e))
        ok = False

    hr('VERDICT')
    print('  ' + ('ALL CHECKS PASSED' if ok else '*** SOMETHING FAILED ***'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
