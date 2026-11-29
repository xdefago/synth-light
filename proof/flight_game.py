#!/usr/bin/env python3
"""Fixed frames, three moves: from every flight that is not doomed, another one.

A flight <k; s -> t> is a configuration in which one robot is idle and the other in flight,
both with the colour k, the idle robot seeing the other go from the coordinate s to the
coordinate t != 0 (Definition "Flight runs" of the note). It is DOOMED if there is a trap
at t with toggling colour k and the entry (k, c) flips in place at every coordinate c != 0
between s and t. This script decides a game between a designer, who fills in the table of a
three-move algorithm, and the adversary, who schedules the robots:

  * the adversary starts from a flight <W; s -> 1> that is not doomed, and Looks. A Look
    reads the looking robot's own colour, never when the robots stand together, and may see
    a robot in flight at any point of its path;
  * the designer chooses the entry (colour, coordinate) the first time a Look needs it,
    among keep-and-halve, keep-and-reach, flip-and-stay, flip-and-halve, flip-and-reach
    (KH, KO, FS, FH, FO), never flip-and-stay for both colours at one coordinate;
  * the adversary wins when it reaches both robots idle, apart, at an entry that keeps and
    halves or reaches (or that flips in place while the other colour does), or a flight
    with t != 0 that cannot be doomed, the robot that was in flight having landed, and the
    other one having completed a cycle unless it is the one now in flight. The designer
    must therefore declare doomed every such flight that the adversary can reach: a
    declaration fixes four entries and constrains two ranges of coordinates, and the
    adversary wins as soon as the declarations contradict each other or the entries.

The search is exhaustive on the designer's side and uses a finite list of read points on
the adversary's side, so a game won by the adversary is won against every table.

Coordinates are symbolic: affine forms in at most two real parameters, the start s of the
flight and a coordinate c at which the hypothesis gives an entry. A comparison whose
outcome depends on the parameters cuts the current region of parameters in three, and the
game is played again on each part. A family of games won on every part is therefore won
for every real value of the parameters.

The families cover every flight <W; s -> 1> that is not doomed, s != 1 (the landings on an
entry that keeps or reaches are won at once):

  lands on FH                      (W, 1) flips and halves
  bad pair, W not FO at 1/2        (W, 1) = FS, (B, 1) = FH, (W, 1/2) does not flip and reach
  bad pair, B not FO at 1/2        the same, (W, 1/2) = FO, (B, 1/2) does not flip and reach
  bad pair, a keep below           (W, 1/2) = (B, 1/2) = FO, a colour keeps at c in (0, 1/2)
  trap, W not FS on the path       a trap at 1; (W, c) is not FS at some c of the path;
                                   every entry at a positive coordinate flips

The last hypothesis is needed: without it the designer holds from <W; s -> 1>, 2 <= s < 3,
when (W, 2) keeps and halves (option --corner). It holds near 0 on a side that has a trap.

Run:  python3 proof/flight_game.py               # the symbolic games, 3 minutes on 8 cores
      python3 proof/flight_game.py --sample 400  # the same games at random rational points
      python3 proof/flight_game.py --corner      # the flight that is lost and not doomed
      python3 proof/flight_game.py --replay      # the Looks, replayed in the complete model
      python3 proof/flight_game.py --bands       # the statement, on band tables
      python3 proof/flight_game.py --pieces 400  # the statement, on tables that are not periodic
      python3 proof/flight_game.py --show 2 "lands on FH"   # one game tree

Results. The adversary wins every game, in at most 6 Looks: 5 256 regions of parameters in
all. --sample 400: 2 596 games, all won. --replay: 1 328 681 Looks from 334 flights, each one
a path of own_colour_search.successors with no gathered configuration. --bands: 15 928
flights that are not doomed (definition of lost_flights.py) in 275 band tables, all won in
at most 6 Looks. --pieces 400: 21 822 such flights in 400 tables that are constant on points
and intervals, all won in at most 6 Looks (21 735 with --seed 2).

The statement is a Lean theorem, `RegularLights.flight_game`: `flight_cert.py` turns the
wins of this search into proof trees that the Lean kernel checks. This script is the search
that found them, and is not needed for the proof.
"""
import argparse
import multiprocessing as mp
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

W, B = 0, 1
KH, KO, FS, FH, FO = range(5)
NAME = ['KH', 'KO', 'FS', 'FH', 'FO']
ALL = (KH, KO, FS, FH, FO)
FLIPS = (0, 0, 1, 1, 1)
LAM = (F(1, 2), F(1), F(0), F(1, 2), F(1))
GOOD = (KH, KO, FO)        # both robots idle at such an entry: a flight starts, not doomed
ORDER = (FH, FS, FO, KH, KO)   # the order in which the designer's choices are tried
NOTRAP = (False, False)    # for y > 0 and for y < 0: that side is assumed to have no trap
KEEPREADS = False          # read a robot in flight also where an entry is known to keep


def configure(extra):
    """More fractions than 0, 1/2 and 1: for each one, a kind of entry that keeps and a
    kind that flips. Used by flight_fractions.py; the three moves are the default."""
    global NAME, ALL, FLIPS, LAM, GOOD, ORDER
    NAME = ['KH', 'KO', 'FS', 'FH', 'FO']
    fl, la = [0, 0, 1, 1, 1], [F(1, 2), F(1), F(0), F(1, 2), F(1)]
    keeps, flips = [KH, KO], []
    for x in extra:
        x = F(x)
        keeps.append(len(NAME)); NAME.append(f'K{x}'); fl.append(0); la.append(x)
        flips.append(len(NAME)); NAME.append(f'F{x}'); fl.append(1); la.append(x)
    ALL = tuple(range(len(NAME)))
    FLIPS, LAM = tuple(fl), tuple(la)
    GOOD = tuple(keeps) + (FO,)
    ORDER = (FH, FS, FO) + tuple(flips) + tuple(keeps)
I, P, M = 0, 1, 2          # idle; has Looked, has not left; in flight
COL = 'WB'


# ------------------------------------------------------------ the model, Looks only
# A robot is (pos, colour, next colour, destination, phase). A robot in phase P can be
# read at its place with either colour (it is in its write window); in phase M it has its
# next colour and can be read at any point of its path. A robot completes its cycle when
# it Looks again. Option --replay checks this model against the complete one.
def complete(r):
    return r if r[4] == I else (r[3], r[2], r[2], r[3], I)


def skey(y):
    """a sorting key that compares no coordinates"""
    return y.key() if hasattr(y, 'key') else (y, 0, 0)


def path_places(a, b, z, level, special=(), sgn=1):
    """places of the path from a to b at which the observer at z looks at the robot"""
    pts = {a, b, (a + b) / 2}
    lo, hi = min(a, b), max(a, b)
    ya, yb = a - z, b - z
    cand = []
    if level >= 1:
        pts |= {(3 * a + b) / 4, (a + 3 * b) / 4}
        cand += [yb / 2, 2 * yb, ya / 2, 2 * ya, yb / 4, ya / 4]
    if level >= 2:
        cand += [-yb, -ya, -yb / 2, -ya / 2, 3 * yb / 2, 3 * yb / 4, 4 * yb, yb / 8]
    cand += [sgn * v for v in special]
    for v in cand:
        if lo <= z + v <= hi:
            pts.add(z + v)
    pts.discard(z)
    return pts


def looks(st, i, level, special=(), places=path_places):
    """robot i completes its cycle, if any, and Looks: (me, done, [(y, place, other)])"""
    me, ot = st[i], st[1 - i]
    done = [st[2], st[3]]
    if me[4] != I:
        me = complete(me)
        done[i] = True
    pos, col = me[0], me[1]
    opos, ocol, oncol, odest, oph = ot
    sgn = 1 if i == 0 else -1
    reads = set()
    if oph == I:
        reads.add((ocol, opos, ot))
    elif oph == P:
        reads.add((ocol, opos, ot))
        reads.add((oncol, opos, ot))
        if odest != opos:
            otm = (opos, oncol, oncol, odest, M)
            for p in places(opos, odest, pos, level, special, sgn):
                if p != opos:
                    reads.add((oncol, p, otm))
    else:
        for p in places(opos, odest, pos, level, special, sgn):
            reads.add((oncol, p, ot))
    out = []
    for c, p, o2 in reads:
        if c != col or p == pos:
            continue
        out.append((sgn * (p - pos), p, o2))            # the coordinate is pos1 - pos0
    out.sort(key=lambda r: (skey(r[0]), skey(r[1]), r[2][1], r[2][2], skey(r[2][3]), r[2][4]))
    return me, done, out


def after(me, y, p, kind):
    return (me[0], me[1], me[1] ^ FLIPS[kind], me[0] + LAM[kind] * (p - me[0]), P)


def norm(r0, r1, d0, d1):
    z = r0[0]
    if z != 0:
        r0 = (r0[0] - z, r0[1], r0[2], r0[3] - z, r0[4])
        r1 = (r1[0] - z, r1[1], r1[2], r1[3] - z, r1[4])
    return (r0, r1, d0, d1)


def configurations(st):
    """the configurations in which the adversary may stop: ('idle', k, y), and
    ('flight', k, s, t) with the progress required"""
    r0, r1, d0, d1 = st
    c0, c1 = complete(r0), complete(r1)
    e0, e1 = d0 or r0[4] != I, d1 or r1[4] != I
    if c0[1] == c1[1]:
        y = c1[0] - c0[0]
        if y != 0:
            yield ('idle', c0[1], y)
    for b in (0, 1):                                    # robot b in flight, the other idle
        rb = (r0, r1)[b]
        if rb[4] == I or rb[3] == rb[0]:
            continue
        ra = (c0, c1)[1 - b]
        if ra[1] != rb[2]:
            continue
        if b == 0:
            if not e1:
                continue
            s, t = ra[0] - rb[0], ra[0] - rb[3]
        else:
            if not (d1 and e0):
                continue
            s, t = rb[0] - ra[0], rb[3] - ra[0]
        if t != 0:
            yield ('flight', ra[1], s, t)


# ------------------------------------------------------------ ranges of coordinates
def inside(y, iv):
    lo, hi, lc, hc = iv                                 # None: no bound
    return ((lo is None or lo < y or (lc and lo == y))
            and (hi is None or y < hi or (hc and hi == y)))


def overlap(a, b):
    lo, hi = max(a[0], b[0]), min(a[1], b[1])
    if lo < hi:
        return True
    if lo > hi:
        return False
    return inside(lo, a) and inside(lo, b)


def between(a, b, ca=True, cb=True):
    """the coordinates between a and b, 0 excluded; ca, cb: the ends a, b are included"""
    if a > b:
        a, b, ca, cb = b, a, cb, ca
    if a > 0 or b < 0:
        return [(a, b, ca, cb)]
    out = []
    if a < 0:
        out.append((a, F(0), ca, False))
    if b > 0:
        out.append((F(0), b, False, cb))
    return out


# ------------------------------------------------------------ the game
class Timeout(Exception):
    pass


class Game:
    """`init`: (colour, y) -> a kind (given) or a tuple of kinds (the designer chooses among
    them); `cons`: constraints ('FLIP' | 'FS', colour, range), FLIP: the colour flips, FS: it
    flips in place; `special`: more read points; `table`: a complete table (no designer)"""

    def __init__(self, s, D, level=1, init=None, cons=(), special=(), log=False):
        self.D, self.level = D, level
        self.special = tuple(special)
        self.vorder = ORDER
        self.known = ()           # coordinates at which an entry is known to keep
        self.init_dom = {}
        self.assign = {}          # (colour, y) -> (kind, reason: a set of choices, as bits)
        self.trail = []
        self.cons = []            # (type, colour, range, reason)
        self.declared = set()
        self.dtrail = []
        self.nchoices = 0
        self.order = []           # (state, depth, reason, parent, text)
        self.index = {}
        self.qi = 0
        self.nodes = self.leaves = 0
        self.log = log
        self.deadline = None
        self.last = None
        for var, dom in (init or {}).items():
            if isinstance(dom, int):
                self.assign[var] = (dom, 0)
            else:
                self.init_dom[var] = tuple(dom)
        for typ, col, iv in cons:
            self.cons.append((typ, col, iv, 0))
        start = norm((F(0), W, W, F(0), I), (s, W, W, F(1), M), False, False)
        self.order.append((start, 0, 0, -1, 'start'))
        self.index[start] = 0

    # the table -------------------------------------------------------------
    def domain(self, var):
        """the kinds left for an entry, and the choices that removed the others"""
        col, y = var
        allowed = set(self.init_dom.get(var, ALL))
        reason = 0
        oth = self.assign.get((1 - col, y))
        if oth is not None and oth[0] == FS and FS in allowed:
            allowed.discard(FS)
            reason |= oth[1]
        for typ, c, iv, r in self.cons:
            if not inside(y, iv):
                continue
            if typ == 'FLIP':
                if c == col and any(not FLIPS[k] for k in allowed):
                    allowed = {k for k in allowed if FLIPS[k]}
                    reason |= r
            elif c == col:
                if allowed - {FS}:
                    allowed &= {FS}
                    reason |= r
            elif FS in allowed:
                allowed.discard(FS)
                reason |= r
        return allowed, reason

    def force(self, var, val, reason):
        cur = self.assign.get(var)
        if cur is not None:
            return None if cur[0] == val else reason | cur[1]
        allowed, r = self.domain(var)
        if val not in allowed:
            return reason | r
        self.assign[var] = (val, reason)
        self.trail.append(var)
        return None

    def add_con(self, typ, col, iv, reason):
        for (c, y), (val, r) in self.assign.items():
            if not inside(y, iv):
                continue
            if typ == 'FLIP':
                if c == col and not FLIPS[val]:
                    return reason | r
            elif c == col:
                if val != FS:
                    return reason | r
            elif val == FS:
                return reason | r
        if typ == 'FS':
            for t2, c2, iv2, r2 in self.cons:
                if t2 == 'FS' and c2 != col and overlap(iv, iv2):
                    return reason | r2
        self.cons.append((typ, col, iv, reason))
        return None

    def declare(self, k, s, t, reason):
        """the flight <k; s -> t> is doomed; the choices that forbid it, if it cannot be"""
        key = (k, s, t)
        if key in self.declared:
            return None
        if NOTRAP[0 if t > 0 else 1]:
            return reason                # no trap on that side: the flight is not doomed
        for var, val in (((k, t), FS), ((1 - k, t), FH), ((k, t / 2), FO), ((1 - k, t / 2), FO)):
            c = self.force(var, val, reason)
            if c is not None:
                return c
        for col in (W, B):
            for iv in between(F(0), t / 2, False, True):
                c = self.add_con('FLIP', col, iv, reason)
                if c is not None:
                    return c
        for iv in between(s, t):
            c = self.add_con('FS', k, iv, reason)
            if c is not None:
                return c
        self.declared.add(key)
        self.dtrail.append(key)
        return None

    # the goals -------------------------------------------------------------
    def goals(self, st, dep):
        for cf in configurations(st):
            if cf[0] == 'idle':
                _, k, y = cf
                a = self.assign.get((k, y))
                if a is None:
                    return ('need', (k, y))
                if a[0] in GOOD:
                    return ('won', dep | a[1], f'idle [{COL[k]}, {y}] {NAME[a[0]]}')
                if a[0] == FS:
                    b = self.assign.get((1 - k, y))
                    if b is None:
                        return ('need', (1 - k, y))
                    if b[0] in GOOD:
                        return ('won', dep | a[1] | b[1],
                                f'idle [{COL[k]}, {y}] FS, {COL[1 - k]} {NAME[b[0]]}')
            else:
                _, k, s, t = cf
                c = self.declare(k, s, t, dep)
                if c is not None:
                    return ('won', c, f'flight <{COL[k]}; {s} -> {t}> not doomed')
        return None

    # the adversary ---------------------------------------------------------
    def propagate(self):
        """breadth first, until an entry is needed, the adversary wins, or nothing is left"""
        while self.qi < len(self.order):
            st, depth, dep, _, _ = self.order[self.qi]
            r = self.goals(st, dep)
            if r is not None:
                if r[0] == 'won':
                    self.last = (self.qi, r[2])
                return r
            if depth < self.D:
                moves = []
                for i in (0, 1):
                    me, done, reads = looks(st, i, self.level, self.special + self.known)
                    for y, p, o2 in reads:
                        a = self.assign.get((me[1], y))
                        if a is None:
                            return ('need', (me[1], y))
                        me2 = after(me, y, p, a[0])
                        st2 = norm(me2, o2, *done) if i == 0 else norm(o2, me2, *done)
                        moves.append((st2, dep | a[1],
                                      f'{"XZ"[i]} reads {COL[me[1]]} at {y}: {NAME[a[0]]}'))
                for st2, dep2, txt in moves:
                    if st2 not in self.index:
                        self.index[st2] = len(self.order)
                        self.order.append((st2, depth + 1, dep2, self.qi, txt))
            self.qi += 1
        if self.more_reads():
            return self.propagate()
        return ('done',)

    def more_reads(self):
        """with KEEPREADS: the coordinates at which an entry is known to keep become read
        points, and the exploration starts again if there is a new one"""
        if not KEEPREADS:
            return False
        now = tuple(sorted({y for (_, y), (v, _) in self.assign.items() if not FLIPS[v]}, key=skey))
        if now == self.known:
            return False
        self.known = now
        self.qi = 0
        return True

    def save(self):
        return (len(self.order), self.qi, len(self.trail), len(self.cons), len(self.dtrail),
                self.known)

    def restore(self, sv):
        no, qi, nt, nc, ndt, self.known = sv
        while len(self.order) > no:
            del self.index[self.order.pop()[0]]
        self.qi = qi
        while len(self.trail) > nt:
            del self.assign[self.trail.pop()]
        del self.cons[nc:]
        while len(self.dtrail) > ndt:
            self.declared.discard(self.dtrail.pop())

    def line(self, qi):
        out = []
        while qi > 0:
            out.append(self.order[qi][4])
            qi = self.order[qi][3]
        return '; '.join(reversed(out))

    def search(self):
        """None: the designer holds for D Looks (its table is left in place). Otherwise the
        adversary wins, and the result is the set of the designer's choices it used"""
        while True:
            r = self.propagate()
            if r[0] == 'done':
                return None
            if r[0] == 'won':
                self.leaves += 1
                if self.log:
                    print('  ' * self.nchoices + f'=> {self.line(self.last[0])} | {self.last[1]}')
                return r[1]
            var = r[1]
            allowed, excl = self.domain(var)
            if not allowed:
                return excl
            if len(allowed) == 1:
                self.assign[var] = (next(iter(allowed)), excl)
                self.trail.append(var)
                continue
            level = self.nchoices
            bit = 1 << level
            sv = self.save()
            used = excl
            for val in self.vorder:
                if val not in allowed:
                    continue
                self.nodes += 1
                if self.deadline is not None and self.nodes % 64 == 0 and time.time() > self.deadline:
                    raise Timeout()
                self.nchoices = level + 1
                self.assign[var] = (val, bit)
                self.trail.append(var)
                if self.log:
                    print('  ' * level + f'({COL[var[0]]}, {var[1]}) = {NAME[val]}')
                c = self.search()
                if c is None:
                    return None
                self.restore(sv)
                self.nchoices = level
                if not c & bit:
                    return c                 # won without this choice: no need to vary it
                used |= c & ~bit
            return used

    def table(self):
        rows = sorted(self.assign.items(), key=lambda kv: (skey(kv[0][1]), kv[0][0]))
        out = [f'  ({COL[c]}, {y}) = {NAME[v]}' + ('' if r else '   (given)') for (c, y), (v, r) in rows]
        for typ, col, iv, r in self.cons:
            lo, hi, lc, hc = iv
            out.append(f'  {COL[col]} {"flips" if typ == "FLIP" else "flips in place"} on '
                       f'{"[" if lc else "("}{lo if lo is not None else "-inf"}, '
                       f'{hi if hi is not None else "inf"}{"]" if hc else ")"}')
        return '\n'.join(out)


def play(s, init, cons, special, maxD=8, levels=(0, 1, 2), budget=None, log=False):
    """('adversary', Looks, level, game), or ('designer' | 'timeout', maxD, level, game)"""
    g = None
    for D in range(maxD + 1):
        for level in (levels if D else levels[:1]):
            g = Game(s, D, level, init, cons, special, log=log)
            if budget is not None:
                g.deadline = time.time() + budget
            try:
                c = g.search()
            except Timeout:
                return ('timeout', D, level, g)
            if c is not None:
                return ('adversary', D, level, g)
    return ('designer', maxD, levels[-1], g)


# ------------------------------------------------------------ symbolic coordinates
class Split(Exception):
    def __init__(self, d):
        self.d = d


class Region:
    """strict inequalities d > 0 on the free variables (u1, u2), and the parameters as
    affine forms in them"""

    def __init__(self, cons, params):
        self.cons = list(cons)
        self.params = dict(params)
        self.cache = {}

    def __str__(self):
        ps = ', '.join(f'{k} = {v}' for k, v in self.params.items())
        cs = ', '.join(f'{Lin(c)} > 0' for c in self.cons)
        return f'{ps} | {cs}'


REG = None


def feasible(cons):
    """is the system of strict inequalities c0 + c1 u1 + c2 u2 > 0 feasible?"""
    one, lower, upper = [], [], []
    for c0, c1, c2 in cons:
        if c2 == 0:
            one.append((c0, c1))
        elif c2 > 0:
            lower.append((-c0 / c2, -c1 / c2))          # u2 > this form in u1
        else:
            upper.append((-c0 / c2, -c1 / c2))          # u2 < this form in u1
    for l0, l1 in lower:
        for h0, h1 in upper:
            one.append((h0 - l0, h1 - l1))
    lo = hi = None
    for c0, c1 in one:
        if c1 == 0:
            if c0 <= 0:
                return False
        elif c1 > 0:
            v = -c0 / c1
            lo = v if lo is None or v > lo else lo
        else:
            v = -c0 / c1
            hi = v if hi is None or v < hi else hi
    return lo is None or hi is None or lo < hi


def sign(v):
    """the sign of the form v on the current region; Split if it is not constant"""
    c0, c1, c2 = v
    if c1 == 0 and c2 == 0:
        return (c0 > 0) - (c0 < 0)
    sc = abs(c1 if c1 != 0 else c2)
    key = (c0 / sc, c1 / sc, c2 / sc)
    r = REG.cache.get(key)
    if r is None:
        pos = feasible(REG.cons + [key])
        neg = feasible(REG.cons + [(-key[0], -key[1], -key[2])])
        r = 2 if (pos and neg) else 1 if pos else -1 if neg else 0
        REG.cache[key] = r
    if r == 2:
        raise Split(key)
    return r


def mk(c0, c1, c2):
    return c0 if c1 == 0 and c2 == 0 else Lin((c0, c1, c2))


def vec(x):
    return x.v if isinstance(x, Lin) else (F(x), F(0), F(0))


class Lin:
    """an affine form c0 + c1 u1 + c2 u2 that is not constant"""
    __slots__ = ('v',)

    def __init__(self, v):
        self.v = v

    def key(self):
        return self.v

    def __hash__(self):
        return hash(self.v)

    def __add__(self, o):
        a, b = self.v, vec(o)
        return mk(a[0] + b[0], a[1] + b[1], a[2] + b[2])
    __radd__ = __add__

    def __sub__(self, o):
        a, b = self.v, vec(o)
        return mk(a[0] - b[0], a[1] - b[1], a[2] - b[2])

    def __rsub__(self, o):
        a, b = vec(o), self.v
        return mk(a[0] - b[0], a[1] - b[1], a[2] - b[2])

    def __neg__(self):
        a = self.v
        return Lin((-a[0], -a[1], -a[2]))

    def __mul__(self, o):
        if isinstance(o, Lin):
            raise TypeError('product of two forms')
        a = self.v
        return mk(a[0] * o, a[1] * o, a[2] * o)
    __rmul__ = __mul__

    def __truediv__(self, o):
        a = self.v
        return mk(a[0] / o, a[1] / o, a[2] / o)

    def _d(self, o):
        a, b = self.v, vec(o)
        return (a[0] - b[0], a[1] - b[1], a[2] - b[2])

    def __eq__(self, o):
        if not isinstance(o, (Lin, F, int)):
            return NotImplemented
        return sign(self._d(o)) == 0

    def __ne__(self, o):
        if not isinstance(o, (Lin, F, int)):
            return NotImplemented
        return sign(self._d(o)) != 0

    def __lt__(self, o):
        return sign(self._d(o)) < 0

    def __le__(self, o):
        return sign(self._d(o)) <= 0

    def __gt__(self, o):
        return sign(self._d(o)) > 0

    def __ge__(self, o):
        return sign(self._d(o)) >= 0

    def __str__(self):
        c0, c1, c2 = self.v
        out = [str(c0)] if c0 != 0 else []
        for c, n in ((c1, 'u1'), (c2, 'u2')):
            if c in (1, -1):
                out.append(('-' if c < 0 else '') + n)
            elif c != 0:
                out.append(f'{c}*{n}')
        return '+'.join(out).replace('+-', '-') or '0'
    __repr__ = __str__


U1 = Lin((F(0), F(1), F(0)))
U2 = Lin((F(0), F(0), F(1)))


def subst(x, j, rep):
    c = x[j]
    if c == 0:
        return x
    y = list(x)
    y[j] = F(0)
    return (y[0] + c * rep[0], y[1] + c * rep[1], y[2] + c * rep[2])


def cut(reg, d):
    """the parts d > 0, d < 0 and d = 0 of a region; in the last one a variable is
    eliminated"""
    out = []
    for e in (d, (-d[0], -d[1], -d[2])):
        if feasible(reg.cons + [e]):
            out.append(Region(reg.cons + [e], reg.params))
    j = 2 if d[2] != 0 else 1
    rep = [-d[0] / d[j], -d[1] / d[j], -d[2] / d[j]]
    rep[j] = F(0)
    cons = []
    for c in reg.cons:
        c = subst(c, j, rep)
        if c[1] == 0 and c[2] == 0:
            if c[0] <= 0:
                return out
        else:
            cons.append(c)
    if feasible(cons):
        out.append(Region(cons, {k: mk(*subst(vec(v), j, rep)) for k, v in reg.params.items()}))
    return out


def prove(build, regions, maxD, budget):
    """play the game on every part of the regions: [(region, outcome)], number of cuts"""
    global REG
    todo, done, ncut = list(regions), [], 0
    while todo:
        reg = todo.pop()
        REG = reg
        try:
            res = play(*build(reg.params), maxD=maxD, budget=budget)
            done.append((reg, res))
        except Split as e:
            ncut += 1
            todo.extend(cut(reg, e.d))
    REG = None
    return done, ncut


# ------------------------------------------------------------ the families of starts
H = F(1, 2)
NOTFO = (KH, KO, FS, FH)
NOTFS = (KH, KO, FH, FO)
KEEPS = (KH, KO)
BAD = {(W, F(1)): FS, (B, F(1)): FH}
TRAP = {**BAD, (W, H): FO, (B, H): FO}
BELOW = (('FLIP', W, (F(0), H, False, True)), ('FLIP', B, (F(0), H, False, True)))
POSITIVE = (('FLIP', W, (F(0), None, False, False)), ('FLIP', B, (F(0), None, False, False)))


def fam_given(init):
    return lambda p: (p['s'], init, (), ())


def fam_keep(k):
    return lambda p: (p['s'], {**TRAP, (k, p['c']): KEEPS}, (), (p['c'],))


def fam_witness(p):
    init = dict(TRAP)
    if (W, p['c']) not in init:
        init[(W, p['c'])] = NOTFS
    return p['s'], init, BELOW + POSITIVE, (p['c'],)


def fam_corner(p):
    """the same without the hypothesis on the positive coordinates"""
    init = dict(TRAP)
    if (W, p['c']) not in init:
        init[(W, p['c'])] = NOTFS
    return p['s'], init, BELOW, (p['c'],)


def one():
    return [Region([vec(1 - U1)], {'s': U1}), Region([vec(U1 - 1)], {'s': U1})]


def two_strip():
    strip = [vec(U2), vec(H - U2)]                      # 0 < c < 1/2
    par = {'s': U1, 'c': U2}
    return [Region([vec(1 - U1)] + strip, par), Region([vec(U1 - 1)] + strip, par)]


def two_path():
    par, diag = {'s': U1, 'c': U2}, {'s': U1, 'c': U1}
    return [Region([vec(U1 - 1), vec(U2 - 1), vec(U1 - U2)], par),            # 1 < c < s
            Region([vec(U1 - 1)], diag),                                      # c = s > 1
            Region([vec(1 - U1), vec(U2 - U1), vec(1 - U2), vec(U2)], par),    # s < c < 1, 0 < c
            Region([vec(U2 - U1), vec(-U2)], par),                            # s < c < 0
            Region([vec(-U1)], diag),                                         # c = s < 0
            Region([vec(U1), vec(1 - U1)], diag)]                             # c = s in (0, 1)


FAMILIES = [
    ('lands on KH, KO or FO', fam_given({(W, F(1)): (KH, KO, FO)}), one),
    ('lands on FS, B keeps or reaches', fam_given({(W, F(1)): FS, (B, F(1)): (KH, KO, FO)}), one),
    ('lands on FH', fam_given({(W, F(1)): FH}), one),
    ('bad pair, W not FO at 1/2', fam_given({**BAD, (W, H): NOTFO}), one),
    ('bad pair, B not FO at 1/2', fam_given({**BAD, (W, H): FO, (B, H): NOTFO}), one),
    ('bad pair, W keeps at c in (0, 1/2)', fam_keep(W), two_strip),
    ('bad pair, B keeps at c in (0, 1/2)', fam_keep(B), two_strip),
    ('trap, W not FS at c on the path', fam_witness, two_path),
]


def family_job(args):
    j, maxD, budget = args
    name, build, regions = FAMILIES[j]
    t0 = time.time()
    done, ncut = prove(build, regions(), maxD, budget)
    cnt = {'adversary': 0, 'designer': 0, 'timeout': 0}
    deep = 0
    lost = []
    for reg, res in done:
        cnt[res[0]] += 1
        if res[0] == 'adversary':
            deep = max(deep, res[1])
        else:
            lost.append(f'{res[0]} after {res[1]} Looks: {reg}')
    return name, len(done), ncut, cnt, deep, lost, time.time() - t0


def symbolic(a):
    t0 = time.time()
    total = bad = 0
    with mp.Pool(a.procs) as pool:
        jobs = [(j, a.maxD, a.budget) for j in range(len(FAMILIES))]
        for name, n, ncut, cnt, deep, lost, dt in pool.imap(family_job, jobs):
            print(f'{name:38} {n:>5} regions, adversary {cnt["adversary"]:>5} (at most {deep} '
                  f'Looks), designer {cnt["designer"]}, timeout {cnt["timeout"]}   [{dt:.0f}s]',
                  flush=True)
            for ln in lost[:10]:
                print('   ', ln)
            total += n
            bad += cnt['designer'] + cnt['timeout']
    print(f'{total} regions in all, {bad} not won by the adversary  [{time.time() - t0:.0f}s]')


# ------------------------------------------------------------ the same at random points
def sample(a):
    """every family at random rational values of its parameters, with no symbolic form"""
    rng = random.Random(a.seed)

    def rat(lo, hi):
        for _ in range(100):
            q = rng.choice((1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32))
            x = F(rng.randint(int(lo * q) - 1, int(hi * q) + 1), q)
            if lo < x < hi:
                return x
        return (lo + hi) / 2
    tot = bad = deep = 0
    t0 = time.time()
    for name, build, regions in FAMILIES:
        for _ in range(a.sample):
            s = rng.choice([F(0), rat(-4, 1), rat(1, 5), rat(-1, 1), rat(1, 3)])
            if 'keeps at' in name:
                w = rat(0, H)
            elif s > 1:
                w = rng.choice([s, rat(1, s)])
            else:
                w = rng.choice([s, rat(s, 1), F(2) * s])
                if w == 0 or not s <= w < 1:
                    continue
            res = play(*build({'s': s, 'c': w}), maxD=a.maxD)
            tot += 1
            if res[0] != 'adversary':
                bad += 1
                print(f'  {name}: s = {s}, c = {w}: {res[0]}')
            else:
                deep = max(deep, res[1])
    print(f'{tot} games at random points, {bad} not won by the adversary, at most {deep} Looks '
          f'[{time.time() - t0:.0f}s]')


# ------------------------------------------------------------ the corner
def corner(a):
    """<W; 2 -> 1> with a trap at 1 and (W, 2) = KH: not doomed, and lost"""
    init = {**TRAP, (W, F(2)): KH}
    g = Game(F(2), 40, 2, init, BELOW, (F(2),))
    c = g.search()
    depth = max(d for _, d, _, _, _ in g.order)
    print('flight <W; 2 -> 1>, a trap at 1 with toggling colour W, (W, 2) keeps and halves:')
    if c is None:
        print(f'the designer holds; {len(g.order)} states, the deepest after {depth} Looks, '
              f'so the adversary has no further Look. Its table:')
        print(g.table())
    else:
        print('the adversary wins')
    for kind in (KO, FH, FO):
        res = play(F(2), {**TRAP, (W, F(2)): kind}, BELOW, (F(2),), maxD=a.maxD)
        print(f'with (W, 2) = {NAME[kind]}: {res[0]} after {res[1]} Looks')
    done, ncut = prove(fam_corner, two_path(), a.maxD, a.budget)
    lost = [(reg, res) for reg, res in done if res[0] != 'adversary']
    print(f'without the hypothesis that the positive coordinates flip: {len(done)} regions, '
          f'{len(lost)} not won by the adversary:')
    for reg, res in lost:
        print(f'   {res[0]} after {res[1]} Looks: {reg}')


# ------------------------------------------------------------ against the complete model
def band_entries(T, m):
    import fixed_unit_search as fus
    from own_colour_search import S, H as HALF, O
    kind = {(True, HALF): KH, (True, O): KO, (False, S): FS, (False, HALF): FH, (False, O): FO}

    def ent(c, y):
        nc, mv = T[c][2 * (fus.log2floor(abs(y)) % m) + (0 if y > 0 else 1)]
        return kind.get((nc == c, mv))
    return ent


def replay(a):
    """each Look of the model above, expanded into events of own_colour_search.successors"""
    import fixed_unit_search as fus
    import own_colour_search as ocs
    from fixed_unit_search import EM, LOOK, BW, EW
    from own_colour_search import S, H as HALF, O

    def full(r):
        pos, col, ncol, dest, ph = r
        if ph == I:
            return ocs.idle(pos, col)
        if ph == P:
            return (pos, col, EW, ncol, dest, pos, 0)
        return (pos, ncol, EM, ncol, dest, dest, 0)

    def places(x, y, z, level, special=(), sgn=1):
        return set(fus.readable_places((x, 0, EM, 0, y, y, 0), z, 0 if sgn == 1 else 1)) - {z}

    grand = [0, 0, 0]
    for m, ntab, nfl, D, seed in ((2, 20, 6, 5, 1), (3, 20, 6, 5, 2), (4, 20, 6, 4, 3)):
        ocs.init(m, (S, HALF, O), True, True)
        rng = random.Random(seed)
        pts = [sg * r * fus.pow2(j) for sg in (1, -1) for r in (F(1), F(3, 2)) for j in range(-m, m)]
        nlook = bad = nflight = 0
        t0 = time.time()
        for T in ocs.random_trap_tables(m, ntab, seed, hard=True):
            ent = band_entries(T, m)

            def step(f, i):
                out = ocs.successors(T, f, i)
                assert len(out) == 1 and not fus.gathered(out[0]), 'event'
                return out[0]
            for _ in range(nfl):
                k, s, t = rng.choice((0, 1)), rng.choice(pts + [F(0)]), rng.choice(pts)
                if s == t:
                    continue
                nflight += 1
                st0 = ((F(0), k, k, F(0), I), (s, k, k, t, M))
                seen, layer = {st0}, [st0]
                for _depth in range(D):
                    nxt = []
                    for st in layer:
                        for i in (0, 1):
                            me, _, reads = looks(st + (False, False), i, 0, places=places)
                            for y, p, o2 in reads:
                                kind = ent(me[1], y)
                                if kind is None:
                                    continue
                                me2 = after(me, y, p, kind)
                                st2 = (me2, o2) if i == 0 else (o2, me2)
                                nlook += 1
                                try:
                                    f = (full(st[0]), full(st[1]))
                                    while f[i][2] != LOOK:
                                        f = step(f, i)
                                    if o2[4] == M and st[1 - i][4] == P:
                                        f = step(step(f, 1 - i), 1 - i)
                                    want = (me2[0], me2[1], BW, me2[2], me2[3], me2[0], 0)
                                    hit = [g for g in ocs.successors(T, f, i)
                                           if g[i] == want and g[1 - i] == f[1 - i]]
                                    assert hit and not fus.gathered(hit[0]), 'Look'
                                    assert step(hit[0], i) == (full(st2[0]), full(st2[1])), 'state'
                                except AssertionError:
                                    bad += 1
                                if st2 not in seen and len(seen) < 4000:
                                    seen.add(st2)
                                    nxt.append(st2)
                    layer = nxt
        print(f'm={m}: {nflight} flights, {D} Looks deep: {nlook} Looks, {bad} that are not '
              f'paths of the complete model  [{time.time() - t0:.0f}s]', flush=True)
        grand[0] += nflight; grand[1] += nlook; grand[2] += bad
    print(f'{grand[0]} flights, {grand[1]} Looks, {grand[2]} that are not paths of the complete model')


def bands(a):
    """band tables: from every flight that is not doomed (definition of lost_flights.py),
    is a goal reached in a few Looks?"""
    import fixed_unit_search as fus
    import own_colour_search as ocs
    import lost_flights
    from own_colour_search import S, H as HALF, O
    grand = [0, 0, 0]
    for m, ntab, nfl, seed in ((2, 75, 60, 1), (3, 100, 60, 2), (4, 100, 60, 3)):
        ocs.init(m, (S, HALF, O), True, True)
        rng = random.Random(seed)
        pts = [sg * r * fus.pow2(j) for sg in (1, -1) for r in (F(1), F(3, 2), F(5, 4))
               for j in range(-m, m)]
        hist, ndoomed = {}, 0
        t0 = time.time()
        tabs = ocs.random_trap_tables(m, ntab, seed, hard=True)
        for T in tabs:
            ent = band_entries(T, m)
            _, doomed = lost_flights.make(T, m)

            for _ in range(nfl):
                k, s, t = rng.choice((0, 1)), rng.choice(pts + [F(0)]), rng.choice(pts)
                if s == t:
                    continue
                if doomed(k, s, t):
                    ndoomed += 1
                    continue
                found = reach(ent, doomed, k, s, t, a.maxD)
                hist[found] = hist.get(found, 0) + 1
        n = sum(hist.values())
        deep = max((k for k in hist if k is not None), default=0)
        print(f'm={m}: {len(tabs)} tables, {n} flights that are not doomed ({ndoomed} doomed '
              f'ones left out): {hist.get(None, 0)} not won, at most {deep} Looks  '
              f'[{time.time() - t0:.0f}s]', flush=True)
        grand[0] += len(tabs); grand[1] += n; grand[2] += hist.get(None, 0)
    print(f'{grand[1]} flights in {grand[0]} tables, {grand[2]} not won')


# ------------------------------------------------------------ tables that are not periodic
class Pieces:
    """a random table that is constant on points and on open intervals, and not periodic. On
    the positive side every entry flips and traps are planted, with the toggling colour
    flipping in place on most of a run of pieces above each. On the negative side either
    every entry flips, or the two colours never both flip and reach at one coordinate, so
    that there is no trap"""

    def __init__(self, rng, K=4):
        import bisect
        self.bisect = bisect.bisect_left
        ratios = {F(1)} | {rng.choice([F(5, 4), F(3, 2), F(7, 4), F(9, 8), F(11, 8)])
                           for _ in range(rng.randint(0, 2))}
        self.bp = sorted(r * F(2) ** (-k) for r in ratios for k in range(-1, K))
        n = 2 * len(self.bp) + 1          # (0, b0), {b0}, (b0, b1), ..., {bn}, (bn, inf)
        negflip = rng.random() < 0.5
        self.kind = {}
        for side in (0, 1):
            for j in range(n):
                while True:
                    if side == 0 or negflip:
                        pair = (rng.choice((FS, FH, FO)), rng.choice((FS, FH, FO)))
                    else:
                        pair = (rng.choice(ALL), rng.choice(ALL))
                    if pair != (FS, FS) and (side == 0 or negflip or pair != (FO, FO)):
                        break
                self.kind[(side, j)] = pair
        traps = []
        for _ in range(rng.randint(2, 4)):
            i = rng.randrange(len(self.bp))
            y = self.bp[i]
            if y / 2 not in self.bp:
                continue
            tog = rng.choice((W, B))
            self.kind[(0, 2 * i + 1)] = (FS, FH) if tog == W else (FH, FS)
            self.kind[(0, self.piece(y / 2))] = (FO, FO)
            traps.append((tog, y))
            for j in range(2 * i + 2, min(n, 2 * i + 2 + rng.randint(1, 12))):
                if rng.random() < 0.12:
                    continue
                o = self.kind[(0, j)][1 - tog]
                if o == FS:
                    o = rng.choice((FH, FO))
                self.kind[(0, j)] = (FS, o) if tog == W else (o, FS)
        self.traps = [(k, y) for k, y in traps if self.trap(k, y)]

    def piece(self, x):
        i = self.bisect(self.bp, x)
        return 2 * i + 1 if i < len(self.bp) and self.bp[i] == x else 2 * i

    def ent(self, c, y):
        return self.kind[(0 if y > 0 else 1, self.piece(abs(y)))][c]

    def trap(self, k, t):
        sd = 0 if t > 0 else 1
        return (self.ent(k, t) == FS and self.ent(1 - k, t) == FH
                and self.ent(k, t / 2) == FO and self.ent(1 - k, t / 2) == FO
                and all(FLIPS[self.kind[(sd, j)][c]]
                        for j in range(self.piece(abs(t) / 2) + 1) for c in (W, B)))

    def doomed(self, k, s, t):
        if not self.trap(k, t):
            return False
        for lo, hi, lc, hc in between(s, t):
            sd = 0 if hi > 0 else 1
            if sd:
                lo, hi, lc, hc = -hi, -lo, hc, lc
            a, b = self.piece(lo), self.piece(hi)
            a += (not lc) and a % 2 == 1
            b -= (not hc) and b % 2 == 1
            if any(self.kind[(sd, j)][k] != FS for j in range(a, b + 1)):
                return False
        return True


def reach(ent, doomed, k, s, t, maxD, special=()):
    """the number of Looks after which the adversary has a goal, in a given table"""
    def goal(st):
        for cf in configurations(st):
            if cf[0] == 'idle':
                e = ent(cf[1], cf[2])
                if e in (KH, KO, FO) or (e == FS and ent(1 - cf[1], cf[2]) in (KH, KO, FO)):
                    return True
            elif not doomed(cf[1], cf[2], cf[3]):
                return True
        return False
    st0 = norm((F(0), k, k, F(0), I), (s, k, k, t, M), False, False)
    seen, layer = {st0}, [st0]
    for depth in range(maxD + 1):
        if any(goal(st) for st in layer):
            return depth
        nxt = []
        for st in layer:
            for i in (0, 1):
                me, done, reads = looks(st, i, 2, special)
                for y, p, o2 in reads:
                    kind = ent(me[1], y)
                    if kind is None:
                        continue
                    me2 = after(me, y, p, kind)
                    st2 = norm(me2, o2, *done) if i == 0 else norm(o2, me2, *done)
                    if st2 not in seen:
                        seen.add(st2)
                        nxt.append(st2)
        layer = nxt
    return None


def pieces(a):
    rng = random.Random(a.seed)
    hist, ndoomed = {}, 0
    t0 = time.time()
    for _ in range(a.pieces):
        T = Pieces(rng)
        mids = [(x + y) / 2 for x, y in zip(T.bp, T.bp[1:])] + [T.bp[0] / 2, T.bp[-1] * 2]
        pts = [sg * x for sg in (1, -1) for x in T.bp + mids]
        for _ in range(60):
            k, s, t = rng.choice((W, B)), rng.choice(pts + [F(0)]), rng.choice(pts)
            if T.traps and rng.random() < 0.6:          # aim at a trap
                k, t = rng.choice(T.traps)
            if s == t:
                continue
            if T.doomed(k, s, t):
                ndoomed += 1
                continue
            r = reach(T.ent, T.doomed, k, s, t, a.maxD, tuple(pts))
            hist[r] = hist.get(r, 0) + 1
    deep = max((d for d in hist if d is not None), default=0)
    print(f'{a.pieces} tables, {sum(hist.values())} flights that are not doomed ({ndoomed} doomed '
          f'ones left out): {hist.get(None, 0)} not won, at most {deep} Looks  '
          f'[{time.time() - t0:.0f}s]')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--maxD', type=int, default=8, help='Looks allowed to the adversary')
    ap.add_argument('--budget', type=float, default=300, help='seconds for one game')
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--sample', type=int, default=0)
    ap.add_argument('--corner', action='store_true')
    ap.add_argument('--replay', action='store_true')
    ap.add_argument('--bands', action='store_true')
    ap.add_argument('--pieces', type=int, default=0)
    ap.add_argument('--show', nargs=2, metavar=('S', 'FAMILY'),
                    help='print the game tree for the start S in a one-parameter family')
    a = ap.parse_args()
    if a.show:
        s = F(a.show[0])
        for name, build, _ in FAMILIES:
            if a.show[1] in name:
                res = play(*build({'s': s}), maxD=a.maxD, log=False)
                Game(s, res[1], res[2], *build({'s': s})[1:], log=True).search()
                print(f'{name}, s = {s}: {res[0]} after {res[1]} Looks')
    elif a.sample:
        sample(a)
    elif a.corner:
        corner(a)
    elif a.replay:
        replay(a)
    elif a.bands:
        bands(a)
    elif a.pieces:
        pieces(a)
    else:
        symbolic(a)


if __name__ == '__main__':
    main()
