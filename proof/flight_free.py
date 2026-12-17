#!/usr/bin/env python3
"""The flight game with every fraction between 0 and 1.

`flight_game.py` and `flight_cert.py` settle the three moves, and `flight_fractions.py`
plays the same game with one more fraction at a time. Here every entry has its own
fraction, any real number between 0 and 1. The point is to describe an entry (colour, y) by
its DISPLACEMENT d = fraction * y instead of its fraction: a robot that uses it moves by d.
Every coordinate of the game is then an affine form in the start s of the flight and in the
displacements of the entries met so far, each one a new real parameter, and

    stays       d = 0          halves      d = y / 2          reaches     d = y

are hyperplanes. So a proof tree is uniform in the fractions: it cases on whether an entry
keeps or flips, never on the value of its fraction, and it cuts the space of parameters by
hyperplanes when a comparison depends on them.

A proof tree has six kinds of nodes.

  ask (colour, y)   case on the entry: it flips with 0 < d/y < 1 (a new parameter), flips
                    in place, flips and reaches, keeps with 0 < d/y < 1 (a new parameter),
                    keeps and reaches
  cut f             case on the sign of the affine form f: f > 0, f < 0, f = 0; in the last
                    case a parameter is eliminated
  fly path b        the adversary reaches a flight with the progress required; for each way
                    in which it can be doomed, the facts that say so are added and a
                    subtree goes on
  idle path         the adversary reaches both robots idle at an entry that keeps, or that
                    flips and reaches
  contra            two facts contradict each other
  gen (a, b)        (option --countable) a new parameter: the coordinate of a point that the
                    adversary chooses strictly between a and b, on the path of a robot in
                    flight

A tree is found at one point of a region of parameters, by the search of `flight_game.py`
with the five cases above as the designer's choices; it is then checked on the whole
region. Each comparison that the tree needs either holds on the region or cuts it; on the
other parts a new tree is found, from the same facts. The sign of a form on a region is
decided exactly: f > 0 on the region if and only if f is a nonnegative constant plus a
nonnegative combination of the forms that define the region (Farkas), which a small
simplex in rational arithmetic decides. At the end `verify` checks the whole tree again,
with no search.

Doomed flights, traps, the idle outcome and the hypothesis on the two sides are those of
`flight_fractions.py`. Nothing here is in Lean.

Three modes.

  --three       the designer has the three moves only. A check of this script against
                `flight_cert.py`: every family is covered.

  (default)     every fraction between 0 and 1. The statement "from a flight that is not
                doomed, another one" is then FALSE. With --no-funnel the designer holds from
                flights that land on an entry that flips and halves: it makes the same
                colour flip with the displacement t/2 at every coordinate of the path, so
                that the idle robot heads for the midpoint wherever it reads the other one
                (a "funnel"); both robots then head for one point, and the table can make
                this lost. Without --no-funnel such flights count as doomed too; the search
                then does not end on the landings on a flip that falls short, where the
                designer combines funnels and traps.

  --countable   hypothesis: for each colour and each d != 0, the entry has the displacement
                d at countably many coordinates only. This holds when the fractions lie in
                a countable set, for instance when they are rational. A funnel is then
                impossible. The adversary may read a robot in flight at a generic point of
                its path (node gen): the part f = 0 of a cut is left out when it would fix
                such a point, or the displacement of an entry at a coordinate that moves
                with it, to a value known before the point was chosen, since all but
                countably many points avoid that value.

Run:  python3 proof/flight_free.py --three         # 15 seconds on 8 cores
      python3 proof/flight_free.py --no-funnel --skip "falls short"       # half a minute
      python3 proof/flight_free.py --no-funnel --only "falls short" --sides NT,NT --budget 60
      python3 proof/flight_free.py --countable --skip "falls short" --test 500      # a minute
      python3 proof/flight_free.py --countable --only "falls short" --levels 0 --split --test 1000
                                                                          # an hour
      python3 proof/flight_free.py --corner [--countable]   # a lost flight: the designer holds

Results. --three: 62 cuts, 1 040 nodes, every family covered. Any fraction, doomed by a
trap only, without the landings on a flip that falls short: 164 families in the four cases
of sides, 514 cuts, 3 770 nodes, all covered (half a minute on 8 cores); on the landings on
a flip that falls short the designer holds (the funnel). --countable: all 172 families are
covered. The same 164 take 1 174 cuts and 7 790 nodes (a minute). The eight landings on a
flip that falls short are immediate on a side without trap; on a side whose entries all
flip, with --levels 0 --split, they take about 52 000 cuts and 170 000 nodes in each of the
two cases for the other side, with up to 14 parameters (the part s < 0 alone: 31 500 cuts,
an hour on one core). So, with the proof of Theorem 59 of the note: no algorithm whose
same-colour fractions lie in [0, 1] at small distances, with displacements that take each
nonzero value countably often, solves rendezvous with fixed frames (Proposition 62 and
Theorem 63 of the note).

In Lean: `proof/flight_free_lean.py` writes the trees of the 164 families, and of the
landings on a flip that falls short on a side without trap, for the checker of
`lean/RegularLights/FlightFreeCheck.lean`; the kernel checks them, and
`lean/RegularLights/FlightFreeMain.lean` deduces `flight_free` and
`no_mirror_free_of_no_trap` (such an algorithm fails unless it has traps at arbitrarily
small distances). With `--short` it writes the trees of the landings on a flip that falls
short on a side whose entries all flip, as bytes; these are too large for the kernel, and
Lean runs the same checker on them as compiled code (`native_decide`). Then
`lean/RegularLights/FlightFreeAll.lean` has Proposition 62 (`flight_free_all`) and
Theorem 63 (`no_mirror_free`).

Checks: the last pass `verify`; --test N follows each tree at N random points with random
entries (no failure; a tree followed with a wrong start or a wrong fact fails); --corner:
from the lost flight of Remark 60 the designer holds in every mode.

When a run is stopped, its workers must be stopped too:
      pkill -f flight_free.py; pkill -f multiprocessing.spawn
"""
import argparse
import itertools
import multiprocessing as mp
import random
import sys
import threading
import time
from fractions import Fraction as F

from scipy.optimize import linprog

W, B = 0, 1
I, P, M = 0, 1, 2
COL = 'WB'
FREE = ('F', 'FS', 'FO', 'K', 'KO')        # the order in which the designer's choices are tried
THREE = ('FH', 'FS', 'FO', 'KH', 'KO')
KINDS = FREE
NOTRAP = (False, False)                    # for y > 0 and y < 0: that side has no trap
FUNNEL = True                              # a flight may also be doomed by a funnel
GENERIC = False                            # each displacement other than 0 is taken at countably
                                           # many coordinates: the adversary reads at generic points
PHIG = (F(5, 13), F(8, 13), F(3, 13))      # where the search puts the generic points of a path
NGEN = 2                                   # how many of them on each path
LEVELS = (0, 1, 2)                         # the lists of read points that the search tries
SPLIT = False                              # the starts s < 1 and s > 1 in more parts
CONTRA = ('contra',)
VID = itertools.count(100)                 # the parameters made by the search
PHI = [F(3, 7), F(4, 11), F(5, 13), F(6, 17), F(7, 19), F(8, 23), F(11, 29), F(12, 31),
       F(14, 37), F(15, 41), F(17, 43), F(18, 47), F(20, 53), F(22, 59), F(23, 61), F(25, 67)]


class Fail(Exception):
    pass


class Split(Exception):
    def __init__(self, f):
        self.f = f


class Resample(Exception):
    pass


# ------------------------------------------------------------ affine forms
# a form is a dict {parameter: coefficient}, the constant under the key 0; its key is the
# sorted tuple of its items
def fadd(a, b, k=1):
    out = dict(a)
    for v, c in b.items():
        x = out.get(v, 0) + k * c
        if x == 0:
            out.pop(v, None)
        else:
            out[v] = x
    return out


def fscale(a, k):
    return {v: c * k for v, c in a.items()} if k != 0 else {}


def fconst(c):
    return {0: F(c)} if c != 0 else {}


def fkey(a):
    return tuple(sorted(a.items()))


def fval(a, pt):
    return sum((c * pt[v] if v else c for v, c in a.items()), F(0))


def fsubst(a, j, rep):
    c = a.get(j)
    if c is None:
        return a
    out = dict(a)
    del out[j]
    return fadd(out, rep, c)


def ksubst(key, j, rep):
    return fkey(fsubst(dict(key), j, rep))


def fstr(a):
    if isinstance(a, tuple):
        a = dict(a)
    out = []
    for v in sorted(a):
        c = a[v]
        name = '' if v == 0 else ('s' if v == 1 else 'c' if v == 2 else f'd{v}')
        if v == 0:
            out.append(str(c))
        elif c == 1:
            out.append(name)
        elif c == -1:
            out.append('-' + name)
        else:
            out.append(f'{c}*{name}')
    return '+'.join(out).replace('+-', '-') or '0'


class Num:
    """a coordinate during the search: its value at the current point, and its form"""
    __slots__ = ('v', 'f')

    def __init__(self, v, f):
        self.v = v
        self.f = f

    def __hash__(self):
        return hash(self.v)

    def __eq__(self, o):
        return self.v == (o.v if isinstance(o, Num) else o)

    def __ne__(self, o):
        return self.v != (o.v if isinstance(o, Num) else o)

    def __lt__(self, o):
        return self.v < (o.v if isinstance(o, Num) else o)

    def __le__(self, o):
        return self.v <= (o.v if isinstance(o, Num) else o)

    def __gt__(self, o):
        return self.v > (o.v if isinstance(o, Num) else o)

    def __ge__(self, o):
        return self.v >= (o.v if isinstance(o, Num) else o)

    def __add__(self, o):
        if isinstance(o, Num):
            return Num(self.v + o.v, fadd(self.f, o.f))
        return Num(self.v + o, fadd(self.f, fconst(o)))
    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, Num):
            return Num(self.v - o.v, fadd(self.f, o.f, -1))
        return Num(self.v - o, fadd(self.f, fconst(o), -1))

    def __neg__(self):
        return Num(-self.v, fscale(self.f, -1))

    def __mul__(self, k):
        return Num(self.v * k, fscale(self.f, k))
    __rmul__ = __mul__

    def __truediv__(self, k):
        return Num(self.v / k, fscale(self.f, F(1) / k))

    def __repr__(self):
        return f'{self.v}'


def num(f, pt):
    return Num(fval(f, pt), f)


# ------------------------------------------------------------ exact signs on a region
def lp_feasible(cols, b, solution=False):
    """is there x >= 0 with sum_j x_j cols[j] = b? Phase 1 of the simplex, Bland's rule.
    With `solution`: such an x, or None"""
    r, n = len(b), len(cols)
    T = [[cols[j][i] for j in range(n)] + [b[i]] for i in range(r)]
    for row in T:
        if row[n] < 0:
            for j in range(n + 1):
                row[j] = -row[j]
    basis = [n + i for i in range(r)]                   # n + i: the artificial variable of row i
    while True:
        art = [i for i in range(r) if basis[i] >= n and T[i][n] != 0]
        if not art:
            if not solution:
                return True
            x = [F(0)] * n
            for i in range(r):
                if basis[i] < n:
                    x[basis[i]] = T[i][n]
            return x
        arts = [i for i in range(r) if basis[i] >= n]
        ent = -1
        for j in range(n):
            if sum(T[i][j] for i in arts) > 0:
                ent = j
                break
        if ent < 0:
            return None if solution else False
        best, br = None, -1
        for i in range(r):
            a = T[i][ent]
            if a > 0:
                q = T[i][n] / a
                if best is None or q < best or (q == best and basis[i] < basis[br]):
                    best, br = q, i
        prow = T[br]
        a = prow[ent]
        if a != 1:
            prow = T[br] = [x / a for x in prow]
        for i in range(r):
            if i != br:
                c = T[i][ent]
                if c != 0:
                    row = T[i]
                    T[i] = [x - c * y if y != 0 else x for x, y in zip(row, prow)]
        basis[br] = ent


NLP = [0, 0]


def farkas(cons, f):
    """is f a nonnegative constant plus a nonnegative combination of the forms `cons`?
    On a nonempty open region {g > 0 for g in cons} this says that f >= 0 on it."""
    keys = {0}
    for g in cons:
        keys.update(g)
    for v in f:
        if v not in keys:
            return False
    keys = sorted(keys)
    NLP[0] += 1
    cols = [[g.get(k, 0) for k in keys] for g in cons]
    cols.append([1 if k == 0 else 0 for k in keys])
    return lp_feasible(cols, [f.get(k, 0) for k in keys])


def farkas_cert(cons, f):
    """(c0, [(i, multiplier)]) with f = c0 + sum of multiplier * cons[i], c0 >= 0 and positive
    multipliers; None if there is none"""
    keys = {0}
    for g in cons:
        keys.update(g)
    for v in f:
        if v not in keys:
            return None
    keys = sorted(keys)
    cols = [[g.get(k, 0) for k in keys] for g in cons]
    cols.append([1 if k == 0 else 0 for k in keys])
    x = lp_feasible(cols, [f.get(k, 0) for k in keys], solution=True)
    if x is None:
        return None
    return x[-1], [(i, l) for i, l in enumerate(x[:-1]) if l != 0]


def normal(f):
    """the key of f divided by the absolute value of its first coefficient"""
    k = fkey(f)
    for v, c in k:
        if v:
            c = abs(c)
            return k if c == 1 else tuple((v2, c2 / c) for v2, c2 in k)
    return k


class Region:
    """{g > 0 for g in cons}, nonempty and open in the parameters that are left, with a
    point of it"""

    def __init__(self, cons, pt, known=None, meta=None):
        self.cons = list(cons)
        self.pt = pt
        self.known = dict(known or {})      # forms known to be positive on the region
        self.mixed = set()
        # rank: the order in which the parameters were introduced; gens: the generic read
        # points; dgen: the displacement of an entry at a coordinate that moves with a
        # generic point -> that point
        # ginfo: the range of each generic point
        self.rank, self.gens, self.dgen, self.ginfo = (
            meta if meta is not None else ({}, frozenset(), {}, {}))

    def meta(self):
        return (self.rank, self.gens, self.dgen, self.ginfo)

    def newer(self, f):
        """the parameter of the form f that was introduced last"""
        return max((v for v in f if v), key=lambda v: self.rank.get(v, 10 ** 9))

    def avoidable(self, f):
        """f = 0 fixes a generic point, or the displacement of an entry that moves with it,
        to a value known before the point is chosen: all but countably many points avoid it"""
        vs = [v for v in f if v]
        rk = self.rank
        for v in vs:
            th = v if v in self.gens else self.dgen.get(v)
            if th is None or (th != v and th in f):
                continue
            if all(rk[w] < rk[th] for w in vs if w != v):
                return True
        return False

    def positive(self, f):
        key = normal(f)
        if key in self.known:
            return True
        if key in self.mixed:
            return False
        r = farkas(self.cons, f)
        if r:
            self.known[key] = True
        else:
            self.mixed.add(key)
        return r

    def plus(self, g):
        return Region(self.cons + [g], self.pt, self.known, self.meta())

    def __str__(self):
        return ', '.join(f'{fstr(g)} > 0' for g in self.cons)


def interior(cons, rng, tries=60):
    """a point of the region, away from the hyperplanes that the forms of the game name"""
    vs = sorted({v for g in cons for v in g if v})
    if not vs:
        if all(g.get(0, 0) > 0 for g in cons):
            return {}
        raise Fail('empty region')
    idx = {v: i for i, v in enumerate(vs)}
    n = len(vs)
    A, bb = [], []
    for g in cons:
        coefs = [abs(c) for v, c in g.items() if v]
        nrm = float(sum(coefs)) if coefs else 1.0
        row = [0.0] * (n + 1)
        for v, c in g.items():
            if v:
                row[idx[v]] = -float(c)
        row[n] = nrm
        A.append(row)
        bb.append(float(g.get(0, 0)))
    box = 6.0
    for _ in range(4):
        res = linprog([0.0] * n + [-1.0], A_ub=A, b_ub=bb,
                      bounds=[(-box, box)] * n + [(0, 1)], method='highs')
        if res.status == 0 and res.x[n] > 1e-9:
            break
        box *= 8
    else:
        raise Fail('no point found in the region ' + ', '.join(fstr(g) for g in cons))
    eps = min(float(res.x[n]), 1.0)
    for _ in range(tries):
        pt = {}
        for v in vs:
            x = float(res.x[idx[v]]) + rng.uniform(-eps, eps) / 2
            den = rng.choice((4999, 5003, 5009, 5011, 5021, 5023)) * max(1, int(1 / eps))
            pt[v] = F(x).limit_denominator(den)
        if all(fval(g, pt) > 0 for g in cons):
            return pt
        eps /= 2
    raise Fail('no rational point found in the region')


# ------------------------------------------------------------ the model, Looks only
def complete(r):
    return r if r[4] == I else (r[3], r[2], r[2], r[3], I)


def path_places(a, b, z, level, special, sgn):
    """places of the path from a to b at which the observer at z looks at the robot"""
    lo, hi = min(a, b), max(a, b)
    ya, yb = a - z, b - z
    cand = []
    if GENERIC:
        # the generic point of the path replaces its middle and quarter points, which come
        # last: an entry read at a fixed point can have any displacement
        pts = {a, b}
        if level >= 1:
            cand += [yb / 2, yb * 2, ya / 2, ya * 2, yb / 4, ya / 4]
        if level >= 2:
            pts |= {(a + b) / 2, (a * 3 + b) / 4, (a + b * 3) / 4}
            cand += [-yb, -ya, -yb / 2, -ya / 2, yb * 3 / 2, yb * 3 / 4, yb * 4, yb / 8]
    else:
        pts = {a, b, (a + b) / 2}
        if level >= 1:
            pts |= {(a * 3 + b) / 4, (a + b * 3) / 4}
            cand += [yb / 2, yb * 2, ya / 2, ya * 2, yb / 4, ya / 4]
        if level >= 2:
            cand += [-yb, -ya, -yb / 2, -ya / 2, yb * 3 / 2, yb * 3 / 4, yb * 4, yb / 8]
    cand += [v * sgn for v in special]
    for v in cand:
        p = z + v
        if lo <= p <= hi:
            pts.add(p)
    pts.discard(z)
    return pts


def looks(st, i, level, special, gen=None):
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
            for p in path_places(opos, odest, pos, level, special, sgn):
                if p != opos:
                    reads.add((oncol, p, otm))
            if gen is not None:
                for slot in range(NGEN):
                    reads.add((oncol, gen(opos, odest, pos, sgn, slot), otm))
    else:
        for p in path_places(opos, odest, pos, level, special, sgn):
            reads.add((oncol, p, ot))
        if gen is not None and odest != opos:
            for slot in range(NGEN):
                reads.add((oncol, gen(opos, odest, pos, sgn, slot), ot))
    out = []
    for c, p, o2 in reads:
        if c != col or p == pos:
            continue
        out.append(((p - pos) * sgn, p, o2))            # the coordinate is pos1 - pos0
    # the generic points first: the search then prefers them
    out.sort(key=lambda r: (len(r[0].f) != 1 or 0 in r[0].f or min(r[0].f) < 100,
                            r[0].v, r[1].v, r[2][1], r[2][2], r[2][3].v, r[2][4]))
    return me, done, out


def norm(r0, r1, d0, d1):
    z = r0[0]
    if z != 0:
        r0 = (r0[0] - z, r0[1], r0[2], r0[3] - z, r0[4])
        r1 = (r1[0] - z, r1[1], r1[2], r1[3] - z, r1[4])
    return (r0, r1, d0, d1)


def configs(st):
    """the configurations in which the adversary may stop: ('idle', k, y), and
    ('flight', k, s, t, robot in flight) with the progress required"""
    r0, r1, d0, d1 = st
    c0, c1 = complete(r0), complete(r1)
    e0, e1 = d0 or r0[4] != I, d1 or r1[4] != I
    if c0[1] == c1[1]:
        y = c1[0] - c0[0]
        if y != 0:
            yield ('idle', c0[1], y)
    for b in (0, 1):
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
            yield ('flight', ra[1], s, t, b)


def inside(y, iv):
    lo, hi, lc, hc = iv                                 # None: no bound
    return ((lo is None or lo < y or (lc and lo == y))
            and (hi is None or y < hi or (hc and hi == y)))


def overlap(a, b):
    lo = a[0] if b[0] is None else b[0] if a[0] is None else max(a[0], b[0])
    hi = a[1] if b[1] is None else b[1] if a[1] is None else min(a[1], b[1])
    if lo is None or hi is None or lo < hi:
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
        out.append((a, ZERO, ca, False))
    if b > 0:
        out.append((ZERO, b, False, cb))
    return out


ZERO = Num(F(0), {})
ONE = Num(F(1), {0: F(1)})


def phi(var, kind):
    return PHI[(var + (7 if kind == 'K' else 0)) % len(PHI)]


def entry_of(kind, y, var, pt):
    """(flips, displacement) of a kind of entry at the coordinate y, a Num"""
    if kind in ('F', 'K'):
        val = phi(var, kind) * y.v
        pt[var] = val
        return (kind == 'F', Num(val, {var: F(1)}))
    if kind in ('FH', 'KH'):
        return (kind == 'FH', y / 2)
    if kind == 'FS':
        return (True, ZERO)
    return (kind == 'FO', y)


# ------------------------------------------------------------ the search, at a point
class Timeout(Exception):
    pass


class Game:
    """the game of flight_game.py at the point `pt` of the parameters: the designer chooses
    among KINDS for each entry, and the search returns a proof tree"""

    def __init__(self, S, facts, pt, D, level, special, ginfo=None):
        self.pt = dict(pt)
        self.D, self.level = D, level
        self.special = tuple(num(f, pt) for f in special)
        self.known = ()
        self.assign = {}          # (colour, y) -> (flips, displacement, reason)
        self.trail = []
        self.cons = []            # (type, colour, range, reason, displacement)
        self.declared = set()
        self.dtrail = []
        self.dinfo = []
        self.nchoices = 0
        self.order = []           # (state, depth, reason, parent, step)
        self.index = {}
        self.qi = 0
        self.nodes = 0
        self.deadline = None
        self.broken = False       # the facts given contradict each other
        self.owner = {}           # parameter -> the choice that made it
        self.genid = {}           # (path, observer) -> the generic point on it
        self.geninfo = {}         # generic point -> (the two ends of its range, its place)
        self.scope = []           # the generic points introduced above
        # a path that already has a generic point keeps it: the range of the point is the
        # path, seen from the observer
        self.genrange = {}
        for th, (ak, bk) in (ginfo or {}).items():
            key = (fval(dict(ak), pt), fval(dict(bk), pt))
            self.genrange.setdefault(key, []).append(th)
            self.scope.append(th)
        for f in facts:
            if f[0] == 'ent':
                var = (f[1], num(dict(f[2]), pt))
                ent = (f[3], num(dict(f[4]), pt), 0)
                cur = self.assign.get(var)
                if cur is not None and (cur[0] != ent[0] or cur[1] != ent[1]):
                    self.broken = True
                self.assign[var] = ent
        for f in facts:
            c = None
            if f[0] == 'ray':
                h = num(dict(f[2]), pt)
                for iv in between(ZERO, h, False, True):
                    c = c or self.add_con('FLIP', f[1], iv, 0)
            elif f[0] == 'seg':
                a, b, d = (num(dict(x), pt) for x in f[2:5])
                if d != 0 and ((a - d) * (1 if d > 0 else -1) < 0 or (b - d) * (1 if d > 0 else -1) < 0):
                    self.broken = True
                for iv in between(a, b):
                    c = c or self.add_con('MOVE', f[1], iv, 0, d)
            elif f[0] == 'pos':
                c = self.add_con('FLIP', f[1], (ZERO, None, False, False), 0)
            elif f[0] == 'neg':
                c = self.add_con('FLIP', f[1], (None, ZERO, False, False), 0)
            if c is not None:
                self.broken = True
        for (col, y), e in self.assign.items():
            o = self.assign.get((1 - col, y))
            if e[0] and e[1] == 0 and o is not None and o[0] and o[1] == 0:
                self.broken = True
        start = norm((ZERO, W, W, ZERO, I), (num(S, pt), W, W, ONE, M), False, False)
        self.order.append((start, 0, 0, -1, None))
        self.index[start] = 0

    def gen(self, a, b, z, sgn, slot):
        """the place of a generic point of the path from a to b, seen from z: its
        coordinate is a new parameter, strictly between those of a and b"""
        key = (a.v, b.v, z.v, sgn, slot)
        th = self.genid.get(key)
        if th is None:
            old = self.genrange.get((sgn * (a.v - z.v), sgn * (b.v - z.v)), ())
            if slot < len(old):
                th = self.genid[key] = old[slot]
        if th is None:
            for ph in PHIG[slot:] + PHIG[:slot]:
                val = sgn * (a.v + ph * (b.v - a.v) - z.v)
                if val != 0:
                    break
            th = self.genid[key] = next(VID)
            self.pt[th] = val
            self.geninfo[th] = (fkey(((a - z) * sgn).f), fkey(((b - z) * sgn).f), ph)
        return z + Num(self.pt[th], {th: F(1)}) * sgn

    # the table -------------------------------------------------------------
    def domain(self, var):
        """the kinds left for an entry, and the choices that removed the others"""
        col, y = var
        allowed = list(KINDS)
        reason = 0
        oth = self.assign.get((1 - col, y))
        if oth is not None and oth[0] and oth[1] == 0 and 'FS' in allowed:
            allowed.remove('FS')
            reason |= oth[2]
        for typ, c, iv, r, d in self.cons:
            if not inside(y, iv):
                continue
            if typ == 'FLIP':
                if c == col and any(k[0] == 'K' for k in allowed):
                    allowed = [k for k in allowed if k[0] == 'F']
                    reason |= r
            elif c == col:
                # the displacement is given: a kind with a new parameter does not have it
                keep = [k for k in allowed if k[0] == 'F' and k != 'F'
                        and (ZERO if k == 'FS' else y if k == 'FO' else y / 2) == d]
                if keep != allowed:
                    allowed = keep
                    reason |= r
            elif d == 0 and 'FS' in allowed:
                allowed.remove('FS')
                reason |= r
        return allowed, reason

    def fits(self, var, flip, d):
        """None if the entry may be (flip, d); otherwise the choices that forbid it"""
        col, y = var
        fs = flip and d == 0
        oth = self.assign.get((1 - col, y))
        if fs and oth is not None and oth[0] and oth[1] == 0:
            return oth[2]
        for typ, c, iv, r, dc in self.cons:
            if not inside(y, iv):
                continue
            if typ == 'FLIP':
                if c == col and not flip:
                    return r
            elif c == col:
                if not flip or d != dc:
                    return r
            elif fs and dc == 0:
                return r
        return None

    def force(self, var, flip, d, reason):
        cur = self.assign.get(var)
        if cur is not None:
            return None if (cur[0] == flip and cur[1] == d) else reason | cur[2]
        r = self.fits(var, flip, d)
        if r is not None:
            return reason | r
        self.assign[var] = (flip, d, reason)
        self.trail.append(var)
        return None

    def add_con(self, typ, col, iv, reason, dc=None):
        """FLIP: col flips on the range; MOVE: it flips there with the displacement dc"""
        for (c, y), (flip, d, r) in self.assign.items():
            if not inside(y, iv):
                continue
            if typ == 'FLIP':
                if c == col and not flip:
                    return reason | r
            elif c == col:
                if not flip or d != dc:
                    return reason | r
            elif flip and d == 0 and dc == 0:
                return reason | r
        if typ == 'MOVE':
            for t2, c2, iv2, r2, d2 in self.cons:
                if t2 == 'MOVE' and overlap(iv, iv2):
                    if (c2 != col and dc == 0 and d2 == 0) or (c2 == col and dc != d2):
                        return reason | r2
        self.cons.append((typ, col, iv, reason, dc))
        return None

    def declare(self, opt, k, s, t, reason):
        """the flight <k; s -> t> is doomed, by a trap (opt 'T') or by a funnel ('U'); the
        choices that forbid it, if it cannot be. Nothing is left in the table then."""
        nt, nc = len(self.trail), len(self.cons)
        c = self.declare1(opt, k, s, t, reason)
        if c is not None:
            while len(self.trail) > nt:
                del self.assign[self.trail.pop()]
            del self.cons[nc:]
        return c

    def declare1(self, opt, k, s, t, reason):
        h = t / 2
        if opt == 'T':
            if NOTRAP[0 if t > 0 else 1]:
                return reason            # no trap on that side
            for var, d in (((k, t), ZERO), ((1 - k, t), h), ((k, h), h), ((1 - k, h), h)):
                c = self.force(var, True, d, reason)
                if c is not None:
                    return c
            for col in (W, B):
                for iv in between(ZERO, h, False, True):
                    c = self.add_con('FLIP', col, iv, reason)
                    if c is not None:
                        return c
            for iv in between(s, t):
                c = self.add_con('MOVE', k, iv, reason, ZERO)
                if c is not None:
                    return c
            return None
        if not FUNNEL or (s - h) * (1 if t > 0 else -1) < 0:
            return reason                # a displacement t/2 at a coordinate closer than t/2
        c = self.force((k, t), True, h, reason)
        if c is not None:
            return c
        for iv in between(s, t):
            c = self.add_con('MOVE', k, iv, reason, h)
            if c is not None:
                return c
        return None

    def undo(self, nt, nc):
        while len(self.trail) > nt:
            del self.assign[self.trail.pop()]
        del self.cons[nc:]

    # the goals -------------------------------------------------------------
    def goals(self, st, dep):
        for cf in configs(st):
            if cf[0] == 'idle':
                _, k, y = cf
                a = self.assign.get((k, y))
                if a is None:
                    return ('need', (k, y))
                if not a[0] or a[1] == y:
                    return ('won', dep | a[2], ('idle', self.qi))
                if a[1] == 0:
                    b = self.assign.get((1 - k, y))
                    if b is None:
                        return ('need', (1 - k, y))
                    if not b[0] or b[1] == y:
                        return ('won', dep | a[2] | b[2], ('idle', self.qi))
            else:
                _, k, s, t, b = cf
                key = (k, s, t)
                if key in self.declared:
                    continue
                # the designer must declare the flight doomed, in one of two ways
                opts, conf = [], dep
                for opt in ('T', 'U'):
                    nt, nc = len(self.trail), len(self.cons)
                    c = self.declare(opt, k, s, t, dep)
                    if c is None:
                        self.undo(nt, nc)
                        opts.append(opt)
                    else:
                        conf |= c
                if not opts:
                    return ('won', conf, ('fly', self.qi, b))
                if len(opts) == 2:
                    return ('need', ('dec', k, s, t, b, self.qi, dep))
                self.declare(opts[0], k, s, t, conf)
                self.declared.add(key)
                self.dtrail.append(key)
                self.dinfo.append((self.qi, b, opts[0]))
        return None

    # the adversary ---------------------------------------------------------
    def propagate(self):
        """breadth first, until an entry is needed, the adversary wins, or nothing is left"""
        while self.qi < len(self.order):
            st, depth, dep, _, _ = self.order[self.qi]
            r = self.goals(st, dep)
            if r is not None:
                return r
            if depth < self.D:
                moves = []
                for i in (0, 1):
                    me, done, reads = looks(st, i, self.level, self.special + self.known,
                                            self.gen if GENERIC else None)
                    for y, p, o2 in reads:
                        a = self.assign.get((me[1], y))
                        if a is None:
                            return ('need', (me[1], y))
                        me2 = (me[0], me[1], me[1] ^ a[0], me[0] + a[1] if i == 0 else me[0] - a[1], P)
                        st2 = norm(me2, o2, *done) if i == 0 else norm(o2, me2, *done)
                        ot = st[1 - i]
                        mode = 'path' if o2[4] == M else 'old' if ot[1] == me[1] else 'new'
                        info = (i, st[i][4] != I, ot[4] == P and o2[4] == M, mode, fkey(y.f))
                        moves.append((st2, dep | a[2], info))
                for st2, dep2, info in moves:
                    if st2 not in self.index:
                        self.index[st2] = len(self.order)
                        self.order.append((st2, depth + 1, dep2, self.qi, info))
            self.qi += 1
        now = tuple(sorted({y for (_, y), e in self.assign.items() if not e[0]}, key=lambda y: y.v))
        if now != self.known:           # the coordinates at which an entry keeps: read points
            self.known = now
            self.qi = 0
            return self.propagate()
        return ('done',)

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
        del self.dinfo[len(self.dtrail):]

    def steps(self, qi):
        chain = []
        while qi > 0:
            chain.append(self.order[qi][4])
            qi = self.order[qi][3]
        out = []
        for i, comp, adv, mode, y in reversed(chain):
            if comp:
                out.append(('comp', i))
            if adv:
                out.append(('adv', 1 - i))
            out.append(('look', i, mode, y))
        return out

    def to_idle(self, qi):
        st = self.order[qi][0]
        return tuple(self.steps(qi) + [('comp', i) for i in (0, 1) if st[i][4] != I])

    def to_fly(self, qi, b):
        st = self.order[qi][0]
        return tuple(self.steps(qi) + ([('adv', b)] if st[b][4] == P else [])
                     + ([('comp', 1 - b)] if st[1 - b][4] != I else []))

    def wrap(self, n0, node):
        """the declarations made since n0, then the node"""
        for inf in reversed(self.dinfo[n0:]):
            if inf is not None:
                qi, b, opt = inf
                node = ('fly', self.to_fly(qi, b), b, {opt: node})
        return node

    def search(self):
        """None: the designer holds. Otherwise (choices used, proof tree)"""
        if self.broken:
            return 0, CONTRA
        n0 = len(self.dinfo)
        r = self.propagate()
        if r[0] == 'done':
            return None
        if r[0] == 'won':
            goal = r[2]
            if goal[0] == 'idle':
                node = ('idle', self.to_idle(goal[1]))
            else:
                node = ('fly', self.to_fly(goal[1], goal[2]), goal[2], {})
            return r[1], self.wrap(n0, node)
        var = r[1]
        level = self.nchoices
        bit = 1 << level
        sv = self.save()
        if var[0] == 'dec':                     # a flight that can be doomed in two ways
            _, k, s, t, b, qi, dep = var
            used, kids = 0, {}
            for opt in ('T', 'U'):
                self.nodes += 1
                self.nchoices = level + 1
                self.declare(opt, k, s, t, dep | bit)
                self.declared.add((k, s, t))
                self.dtrail.append((k, s, t))
                self.dinfo.append(None)
                res = self.search()
                if res is None:
                    return None
                c, sub = res
                self.restore(sv)
                self.nchoices = level
                if not c & bit:
                    return c, self.wrap(n0, sub)
                kids[opt] = sub
                used |= c & ~bit
            return used, self.wrap(n0, ('fly', self.to_fly(qi, b), b, kids))
        allowed, excl = self.domain(var)
        # a proof that reads this entry depends on the choices that made the parameters of
        # its coordinate
        for v in var[1].f:
            excl |= self.owner.get(v, 0)
        used = excl
        kids = {}
        vid = next(VID)
        self.owner[vid] = bit
        th = None                               # a generic point that this entry introduces
        for v in var[1].f:
            if v in self.geninfo and v not in self.scope:
                th = v
                self.scope.append(th)
                self.owner[th] = bit
        try:
            return self.ask(var, allowed, excl, used, kids, vid, th, level, bit, sv, n0)
        finally:
            del self.owner[vid]
            if th is not None:
                self.scope.pop()
                del self.owner[th]

    def ask(self, var, allowed, excl, used, kids, vid, th, level, bit, sv, n0):
        for kind in allowed:
            self.nodes += 1
            if self.deadline is not None and self.nodes % 32 == 0 and time.time() > self.deadline:
                raise Timeout()
            self.nchoices = level + 1
            flip, d = entry_of(kind, var[1], vid, self.pt)
            self.assign[var] = (flip, d, bit | excl)
            self.trail.append(var)
            res = self.search()
            if res is None:
                return None
            c, sub = res
            self.restore(sv)
            self.nchoices = level
            if not c & bit:
                return c, self.wrap(n0, sub)      # won without this entry
            kids[kind] = sub
            used |= c & ~bit
        node = ('ask', var[0], fkey(var[1].f), vid, kids)
        if th is not None:
            node = ('gen', th) + self.geninfo[th] + (node,)
        return used, self.wrap(n0, node)

    def table(self):
        rows = sorted(self.assign.items(), key=lambda kv: (kv[0][1].v, kv[0][0]))
        out = []
        for (c, y), (flip, d, r) in rows:
            lam = d.v / y.v
            out.append(f'  ({COL[c]}, {fstr(y.f)} = {y.v}) {"flips" if flip else "keeps"}, '
                       f'd = {fstr(d.f)} = {d.v}, fraction {lam}' + ('' if r else '   (given)'))
        for typ, col, iv, r, dc in self.cons:
            lo, hi, lc, hc = iv
            what = "flips" if typ == "FLIP" else f"flips with displacement {dc.v}"
            out.append(f'  {COL[col]} {what} on '
                       f'{"[" if lc else "("}{lo if lo is not None else "-inf"}, '
                       f'{hi if hi is not None else "inf"}{"]" if hc else ")"}')
        return '\n'.join(out)


def find_tree(S, facts, pt, special, maxD, levels=None, budget=None, ginfo=None):
    """(proof tree at the point, None), or (None, the last game: the designer holds)"""
    g = None
    levels = levels or LEVELS
    for D in range(maxD + 1):
        for level in (levels if D else levels[:1]):
            g = Game(S, facts, pt, D, level, special, ginfo)
            if budget is not None:
                g.deadline = time.time() + budget
            res = g.search()
            if res is not None:
                return res[1], g
    return None, g


# ------------------------------------------------------------ the checker
# facts:  ('ent', col, y, flips, d)  the entry (col, y) flips or keeps, with displacement d
#         ('ray', col, h)            col flips at every coordinate theta * h, 0 < theta <= 1
#         ('seg', col, s, t, d)      col flips with the displacement d at every c != 0
#                                    between s and t (d = 0: it flips in place)
#         ('pos', col), ('neg', col) col flips at every positive (negative) coordinate
# The forms of the facts and of the trees are keys (sorted tuples).
def ent_fact(col, ykey, y, kind, var, pt):
    """the fact for a kind of entry, and the value of its new parameter at the point"""
    if kind in ('F', 'K'):
        return ('ent', col, ykey, kind == 'F', ((var, F(1)),)), phi(var, kind) * fval(y, pt)
    if kind in ('FH', 'KH'):
        return ('ent', col, ykey, kind == 'FH', fkey(fscale(y, F(1, 2)))), None
    if kind == 'FS':
        return ('ent', col, ykey, True, ()), None
    return ('ent', col, ykey, kind == 'FO', ykey), None


def trap_facts(k, s, t):
    h = fscale(t, F(1, 2))
    tk, hk = fkey(t), fkey(h)
    return [('ent', k, tk, True, ()), ('ent', 1 - k, tk, True, hk), ('ent', k, hk, True, hk),
            ('ent', 1 - k, hk, True, hk), ('ray', k, hk), ('ray', 1 - k, hk),
            ('seg', k, fkey(s), tk, ())]


def funnel_facts(k, s, t):
    tk, hk = fkey(t), fkey(fscale(t, F(1, 2)))
    return [('ent', k, tk, True, hk), ('seg', k, fkey(s), tk, hk)]


def doom_facts(opt, k, s, t):
    return trap_facts(k, s, t) if opt == 'T' else funnel_facts(k, s, t)


def doom_options(st):
    """the ways in which a flight whose landing coordinate has the sign st may be doomed"""
    return [o for o in ('T', 'U') if (o == 'U' and FUNNEL) or (o == 'T' and not NOTRAP[0 if st > 0 else 1])]


def add_facts(facts, new):
    out = list(facts)
    for f in new:
        if f not in out:
            out.append(f)
    return out


class Check:
    """the checks of one node. With a region the comparisons must hold on all of it
    (Split otherwise); without, at the point only"""

    def __init__(self, S, facts, pt, reg=None):
        self.S = S
        self.facts = facts
        self.pt = pt
        self.reg = reg
        self.nlook = 0

    # comparisons ---------------------------------------------------------
    def sgn(self, f, want):
        """the sign of f, which must be in `want`"""
        if not f:
            s = 0
        elif len(f) == 1 and 0 in f:
            s = 1 if f[0] > 0 else -1
        else:
            try:
                v = fval(f, self.pt)
            except KeyError:
                raise Fail('a parameter that is not defined here')
            if v == 0:
                raise Resample()
            s = 1 if v > 0 else -1
            if s not in want:
                raise Fail('sign')
            if self.reg is not None and not self.reg.positive(f if s > 0 else fscale(f, -1)):
                raise Split(f)
            return s
        if s not in want:
            raise Fail('sign')
        return s

    def ne(self, f):
        return self.sgn(f, (1, -1))

    def ge(self, f):
        return self.sgn(f, (1, 0))

    def gt(self, f):
        return self.sgn(f, (1,))

    def first(self, options):
        """the first option, a list of thunks, all of whose comparisons hold"""
        cut = None
        for thunks in options:
            try:
                for th in thunks:
                    th()
                return
            except Split as e:
                cut = cut or e
            except Fail:
                pass
        if cut is not None:
            raise cut
        raise Fail('no option')

    def between(self, a, p, b):
        self.first([[lambda: self.ge(fadd(p, a, -1)), lambda: self.ge(fadd(b, p, -1))],
                    [lambda: self.ge(fadd(a, p, -1)), lambda: self.ge(fadd(p, b, -1))]])

    def in_range(self, y):
        """|y| is at most the width of the start: 1, |S| or |S - 1|"""
        S = self.S
        one = fconst(1)
        self.first([[lambda m=m: self.ge(fadd(m, y, -1)), lambda m=m: self.ge(fadd(m, y))]
                    for m in (one, S, fscale(S, -1), fadd(S, one, -1), fadd(one, S, -1))])

    def inray(self, y, h):
        """y = theta * h with 0 < theta <= 1"""
        self.first([[lambda: self.gt(y), lambda: self.ge(fadd(h, y, -1))],
                    [lambda: self.gt(fscale(y, -1)), lambda: self.ge(fadd(y, h, -1))]])

    # the table -----------------------------------------------------------
    def lookup(self, col, y, used):
        k = fkey(y)
        for j in range(len(self.facts) - 1, -1, -1):
            f = self.facts[j]
            if f[0] == 'ent' and f[1] == col and f[2] == k:
                used.add(j)
                return f[3], dict(f[4])
        if self.reg is None:
            v = fval(y, self.pt)
            for f in self.facts:
                if f[0] == 'ent' and f[1] == col and fval(dict(f[2]), self.pt) == v:
                    raise Resample()
        raise Fail(f'no entry ({COL[col]}, {fstr(y)})')

    # paths ---------------------------------------------------------------
    def run(self, path, used):
        rob = [({}, W, W, {}, I), (self.S, W, W, fconst(1), M)]
        done = [False, False]
        for step in path:
            if step[0] == 'comp':
                i = step[1]
                me, ot = rob[i], rob[1 - i]
                if me[4] == I:
                    raise Fail('comp')
                opts = [[lambda: self.ne(fadd(me[3], ot[0], -1))]]
                if ot[4] != I:
                    opts.append([lambda: self.ne(fadd(ot[3], ot[0], -1))])
                self.first(opts)
                rob[i] = (me[3], me[2], me[2], me[3], I)
                done[i] = True
            elif step[0] == 'adv':
                j = step[1]
                r = rob[j]
                if r[4] != P:
                    raise Fail('adv')
                self.ne(fadd(r[3], r[0], -1))
                rob[j] = (r[0], r[2], r[2], r[3], M)
            else:
                _, i, mode, ykey = step
                self.nlook += 1
                me, ot = rob[i], rob[1 - i]
                if me[4] != I:
                    raise Fail('look')
                q = me[0]
                if mode == 'old':
                    if ot[4] == M:
                        raise Fail('old')
                    g, p = ot[1], ot[0]
                elif mode == 'new':
                    if ot[4] != P:
                        raise Fail('new')
                    g, p = ot[2], ot[0]
                else:
                    if ot[4] != M:
                        raise Fail('path')
                    p = fadd(q, dict(ykey), 1 if i == 0 else -1)
                    g = ot[1]
                    self.between(ot[0], p, ot[3])
                    self.first([[lambda: self.ne(fadd(q, ot[0], -1))],
                                [lambda: self.ne(fadd(ot[3], ot[0], -1))]])
                if g != me[1]:
                    raise Fail('colour')
                self.ne(fadd(p, q, -1))
                yy = fadd(p, q, -1) if i == 0 else fadd(q, p, -1)
                flip, d = self.lookup(me[1], yy, used)
                rob[i] = (q, me[1], me[1] ^ flip, fadd(q, d, 1 if i == 0 else -1), P)
        return rob, done

    def idle(self, path, used):
        rob, done = self.run(path, used)
        if rob[0][4] != I or rob[1][4] != I or rob[0][1] != rob[1][1] or not done[1]:
            raise Fail('idle')
        k = rob[0][1]
        y = fadd(rob[1][0], rob[0][0], -1)
        self.ne(y)
        flip, d = self.lookup(k, y, used)
        if flip and d != y:
            if d:
                raise Fail('idle entry')
            flip, d = self.lookup(1 - k, y, used)
            if flip and d != y:
                raise Fail('idle entry')

    def fly(self, path, b, used):
        """the flight reached: (colour, s, t, sign of t)"""
        rob, done = self.run(path, used)
        ra, rb = rob[1 - b], rob[b]
        if ra[4] != I or rb[4] != M or ra[1] != rb[1] or not done[1] or (b == 1 and not done[0]):
            raise Fail('fly')
        if b == 0:
            s, t = fadd(ra[0], rb[0], -1), fadd(ra[0], rb[3], -1)
        else:
            s, t = fadd(rb[0], ra[0], -1), fadd(rb[3], ra[0], -1)
        st = self.ne(t)
        self.ne(fadd(s, t, -1))
        self.in_range(s)
        self.in_range(t)
        return ra[1], s, t, st

    # contradictions ------------------------------------------------------
    def clash(self, a, b):
        """do the facts a and b contradict each other? (Fail if not)"""
        fa, fb = self.facts[a], self.facts[b]
        ta, tb = fa[0], fb[0]
        if ta != 'ent':
            if ta == 'seg' and tb == 'seg':
                if fa[1] != fb[1]:
                    if fa[4] or fb[4]:
                        raise Fail('no clash')
                elif fa[4] == fb[4]:
                    raise Fail('no clash')
                else:
                    self.ne(fadd(dict(fa[4]), dict(fb[4]), -1))
                ends = [dict(fa[2]), dict(fa[3]), dict(fb[2]), dict(fb[3])]
                self.first([[lambda z=z: self.ne(z),
                             lambda z=z: self.between(ends[0], z, ends[1]),
                             lambda z=z: self.between(ends[2], z, ends[3])] for z in ends])
                return
            raise Fail('no clash')
        col, yk, flip, dk = fa[1:]
        if tb == 'ent':
            if fb[2] != yk:
                raise Fail('no clash')
            if fb[1] == col:
                if fb[3] != flip:
                    return
                if fb[4] != dk:
                    self.ne(fadd(dict(dk), dict(fb[4]), -1))
                    return
            elif flip and fb[3] and not dk and not fb[4]:
                return
            raise Fail('no clash')
        y = dict(yk)
        if tb == 'ray':
            if fb[1] == col and not flip:
                self.inray(y, dict(fb[2]))
                return
        elif tb == 'pos':
            if fb[1] == col and not flip:
                self.gt(y)
                return
        elif tb == 'neg':
            if fb[1] == col and not flip:
                self.gt(fscale(y, -1))
                return
        elif tb == 'seg':
            if fb[1] == col:
                if flip and dk == fb[4]:
                    raise Fail('no clash')
                if flip:
                    self.ne(fadd(dict(dk), dict(fb[4]), -1))
                self.between(dict(fb[2]), y, dict(fb[3]))
                return
            if flip and not dk and not fb[4]:
                self.between(dict(fb[2]), y, dict(fb[3]))
                return
        raise Fail('no clash')

    def short(self, a):
        """the fact a gives a displacement larger than the coordinate"""
        f = self.facts[a]
        if f[0] != 'seg' or not f[4]:
            raise Fail('no clash')
        d = dict(f[4])
        sd = self.ne(d)
        self.first([[lambda z=z: self.gt(fscale(fadd(d, dict(z), -1), sd))] for z in (f[2], f[3])])

    def contra(self):
        """two facts that contradict each other"""
        cut = None
        n = len(self.facts)
        for a in range(n - 1, -1, -1):
            try:
                self.short(a)
                return a, a
            except Split as e:
                cut = cut or e
            except Fail:
                pass
        # most contradictions involve a new fact; on a part of a region that was cut, two
        # old facts may also contradict each other
        for recent in (True, False):
            for a in range(n - 1, -1, -1):
                for b in range(n):
                    if a == b or (a < n - 8 and b < n - 8) == recent:
                        continue
                    try:
                        self.clash(a, b)
                        return a, b
                    except Split as e:
                        cut = cut or e
                    except Fail:
                        pass
        if cut is not None:
            raise cut
        raise Fail('no contradiction')


def mentions(node, var):
    """does a form of the tree contain the parameter?"""
    kind = node[0]
    if kind == 'contra':
        return False
    if kind == 'gen':
        return node[1] == var or mentions(node[5], var)
    if kind == 'ask':
        return any(v == var for v, _ in node[2]) or any(mentions(x, var) for x in node[4].values())
    if any(st[0] == 'look' and any(v == var for v, _ in st[3]) for st in node[1]):
        return True
    return kind == 'fly' and any(mentions(x, var) for x in node[3].values())


def prune(node, ck):
    """at the point: the tree without the nodes that it does not use, and the facts used"""
    kind = node[0]
    n = len(ck.facts)
    if kind == 'contra':
        a, b = ck.contra()
        return node, {a, b}
    if kind == 'gen':
        _, th, yak, ybk, ph, child = node
        try:
            va, vb = fval(dict(yak), ck.pt), fval(dict(ybk), ck.pt)
        except KeyError:
            raise Fail('a parameter that is not defined here')
        ck.pt[th] = va + ph * (vb - va)
        sub, u = prune(child, ck)
        return (node[:5] + (sub,) if mentions(sub, th) else sub), u
    if kind == 'ask':
        _, col, ykey, var, kids = node
        y = dict(ykey)
        ck.ne(y)
        ck.in_range(y)
        out, used = {}, set()
        for k in KINDS:
            fact, val = ent_fact(col, ykey, y, k, var, ck.pt)
            ck.facts.append(fact)
            if val is not None:
                ck.pt[var] = val
            try:
                sub, u = prune(kids.get(k, CONTRA), ck)
            finally:
                del ck.facts[n:]
            if n not in u and not mentions(sub, var):
                return sub, u                     # this subtree does not use the entry
            out[k] = sub
            used |= u
        used.discard(n)
        return ('ask', col, ykey, var, out), used
    used = set()
    if kind == 'idle':
        ck.idle(node[1], used)
        return node, used
    _, path, b, kids = node
    try:
        k, s, t, st = ck.fly(path, b, used)
    except Fail:
        for sub in kids.values():                 # a flight that the proof does not need
            try:
                return prune(sub, ck)
            except Fail:
                pass
        raise
    out = {}
    for opt in doom_options(st):
        for f in doom_facts(opt, k, s, t):
            if f not in ck.facts:
                ck.facts.append(f)
        try:
            sub, u = prune(kids.get(opt, CONTRA), ck)
        finally:
            del ck.facts[n:]
        if not any(j >= n for j in u):
            return sub, u                         # the subtree does not use this flight
        out[opt] = sub
        used |= {j for j in u if j < n}
    return ('fly', path, b, out), used


# ------------------------------------------------------------ covers
class Stats:
    def __init__(self, maxD, seed=1, budget=None, verbose=False):
        self.maxD = maxD
        self.budget = budget
        self.rng = random.Random(seed)
        self.searches = self.cuts = self.nodes = self.leaves = self.looks = 0
        self.depth = self.maxvars = 0
        self.holds = []
        self.reused = 0
        self.skipped = 0
        self.verbose = verbose
        self.t0 = time.time()


def subst_fact(f, j, rep):
    if f[0] == 'ent':
        return ('ent', f[1], ksubst(f[2], j, rep), f[3], ksubst(f[4], j, rep))
    if f[0] == 'ray':
        return ('ray', f[1], ksubst(f[2], j, rep))
    if f[0] == 'seg':
        return ('seg', f[1], ksubst(f[2], j, rep), ksubst(f[3], j, rep), ksubst(f[4], j, rep))
    return f


def cover(S, facts, reg, special, st, depth, hint=None):
    """a certified tree for every point of the region. `hint`: a tree found on the other
    side of a cut; it is kept if it is still valid at the point of this region"""
    st.depth = max(st.depth, depth)
    st.maxvars = max(st.maxvars, len(reg.pt))
    if depth > 80:
        st.holds.append((S, facts, reg, None))
        return ('hold',)
    if hint is not None:
        try:
            pruned, _ = prune(hint, Check(S, list(facts), dict(reg.pt)))
            st.reused += 1
            return build(pruned, S, facts, reg, special, st, depth)
        except (Fail, Resample):
            pass
    st.searches += 1
    for _ in range(8):
        try:
            tree, g = find_tree(S, facts, reg.pt, special, st.maxD, budget=st.budget,
                                ginfo=reg.ginfo)
        except Timeout:
            tree, g = None, None
        if tree is None:
            st.holds.append((S, facts, reg, g))
            if st.verbose:
                print(f'   HOLD at depth {depth}: {reg}', flush=True)
            return ('hold',)
        try:
            pruned, _ = prune(tree, Check(S, list(facts), dict(reg.pt)))
        except Resample:
            reg = Region(reg.cons, interior(reg.cons, st.rng), reg.known, reg.meta())
            continue
        return build(pruned, S, facts, reg, special, st, depth)
    raise Fail('no generic point')


def gen_region(reg, th, ya, yb, sg, ph):
    """the region with a generic point th strictly between the coordinates ya and yb"""
    d = {th: F(1)}
    va, vb = fval(ya, reg.pt), fval(yb, reg.pt)
    return Region(reg.cons + [fscale(fadd(d, ya, -1), sg), fscale(fadd(yb, d, -1), sg)],
                  {**reg.pt, th: va + ph * (vb - va)}, reg.known,
                  ({**reg.rank, th: len(reg.rank)}, reg.gens | {th}, reg.dgen,
                   {**reg.ginfo, th: (fkey(ya), fkey(yb))}))


def ask_region(reg, var, y, sy, val):
    """the region with the displacement `var` of an entry at y, strictly between 0 and y"""
    d = {var: F(1)}
    dgen = reg.dgen
    ths = [v for v in y if v in reg.gens]
    if ths:
        # the entry moves with the newest generic point of its coordinate, if the rest of
        # the coordinate was known before that point
        th = max(ths, key=lambda v: reg.rank[v])
        if all(reg.rank[v] < reg.rank[th] for v in y if v and v != th):
            dgen = {**dgen, var: th}
    return Region(reg.cons + [fscale(d, sy), fscale(fadd(y, d, -1), sy)], {**reg.pt, var: val},
                  reg.known, ({**reg.rank, var: len(reg.rank)}, reg.gens, dgen, reg.ginfo))


def zero_part(reg, f):
    """the part f = 0 of a region: (parameter eliminated, its value, constraints, meta)"""
    j = reg.newer(f)
    rep = fscale({v: c for v, c in f.items() if v != j}, -1 / f[j])
    cons = []
    for g in reg.cons:
        g = fsubst(g, j, rep)
        if any(v for v in g):
            cons.append(g)
        elif g.get(0, 0) <= 0:
            raise Fail('empty part')
    meta = (reg.rank, reg.gens - {j}, {d: th for d, th in reg.dgen.items() if j not in (d, th)},
            {th: (ksubst(a, j, rep), ksubst(b, j, rep)) for th, (a, b) in reg.ginfo.items()
             if th != j})
    return j, rep, cons, meta


def build(node, S, facts, reg, special, st, depth):
    """the tree `node`, found at the point of the region, checked on the whole region"""
    ck = Check(S, facts, reg.pt, reg)
    kind = node[0]
    try:
        if kind == 'contra':
            ck.contra()
        elif kind == 'idle':
            ck.idle(node[1], set())
        elif kind == 'ask':
            y = dict(node[2])
            sy = ck.ne(y)
            ck.in_range(y)
        elif kind == 'gen':
            ya, yb = dict(node[2]), dict(node[3])
            sg = ck.ne(fadd(yb, ya, -1))
            ck.in_range(ya)
            ck.in_range(yb)
        else:
            k, s, t, sgt = ck.fly(node[1], node[2], set())
    except Split as e:
        return cut(e.f, node, S, facts, reg, special, st, depth)
    st.nodes += 1
    st.looks += ck.nlook
    if kind in ('contra', 'idle'):
        st.leaves += 1
        return node
    if kind == 'gen':
        reg2 = gen_region(reg, node[1], ya, yb, sg, node[4])
        return node[:5] + (build(node[5], S, facts, reg2, special, st, depth),)
    if kind == 'ask':
        _, col, ykey, var, kids = node
        out = {}
        for kd in KINDS:
            fact, val = ent_fact(col, ykey, y, kd, var, reg.pt)
            reg2 = reg if val is None else ask_region(reg, var, y, sy, val)
            out[kd] = build(kids.get(kd, CONTRA), S, facts + [fact], reg2, special, st, depth)
        return ('ask', col, ykey, var, out)
    _, path, b, kids = node
    out = {}
    for opt in doom_options(sgt):
        out[opt] = build(kids.get(opt, CONTRA), S, add_facts(facts, doom_facts(opt, k, s, t)),
                         reg, special, st, depth)
    if not out:
        st.leaves += 1
    return ('fly', path, b, out)


def cut(f, node, S, facts, reg, special, st, depth):
    """the three parts of the region on which f has a sign; the tree goes on in the part
    of the point, and a new one is found in the two others"""
    st.cuts += 1
    s = 1 if fval(f, reg.pt) > 0 else -1
    if st.verbose and st.cuts % 50 == 0:
        print(f'   {st.cuts} cuts, {st.searches} searches, depth {depth}, {len(reg.pt)} '
              f'parameters, {NLP[0]} LPs  [{time.time() - st.t0:.0f}s]', flush=True)
    out = {s: build(node, S, facts, reg.plus(fscale(f, s)), special, st, depth)}
    cons = reg.cons + [fscale(f, -s)]
    out[-s] = cover(S, facts, Region(cons, interior(cons, st.rng), reg.known, reg.meta()),
                    special, st, depth + 1, hint=node)
    if reg.avoidable(f):
        st.skipped += 1
        return ('cut', fkey(f), None, out)
    j, rep, cons, meta = zero_part(reg, f)
    facts0 = []
    for x in facts:
        x = subst_fact(x, j, rep)
        if x not in facts0:
            facts0.append(x)
    out[0] = cover(fsubst(S, j, rep), facts0, Region(cons, interior(cons, st.rng), None, meta),
                   [fsubst(c, j, rep) for c in special], st, depth + 1)
    return ('cut', fkey(f), j, out)


def verify(node, S, facts, reg, special):
    """check a certified tree again, with no search: (nodes, leaves, Looks, holds)"""
    kind = node[0]
    if kind == 'hold':
        return 0, 0, 0, 1
    if kind == 'cut':
        _, fk, j, parts = node
        f = dict(fk)
        tot = [1, 0, 0, 0]
        for s in (1, -1):
            cons = reg.cons + [fscale(f, s)]
            pt = interior(cons, random.Random(7))
            r = verify(parts[s], S, facts, Region(cons, pt, reg.known, reg.meta()), special)
            tot = [a + b for a, b in zip(tot, r)]
        if 0 not in parts:
            if not reg.avoidable(f):
                raise Fail('a part is missing')
            return tuple(tot)
        j, rep, cons, meta = zero_part(reg, f)
        facts0 = []
        for x in facts:
            x = subst_fact(x, j, rep)
            if x not in facts0:
                facts0.append(x)
        r = verify(parts[0], fsubst(S, j, rep), facts0,
                   Region(cons, interior(cons, random.Random(7)), None, meta),
                   [fsubst(c, j, rep) for c in special])
        return tuple(a + b for a, b in zip(tot, r))
    ck = Check(S, facts, reg.pt, reg)
    if kind == 'contra':
        ck.contra()
        return 1, 1, 0, 0
    if kind == 'idle':
        ck.idle(node[1], set())
        return 1, 1, ck.nlook, 0
    if kind == 'gen':
        _, th, yak, ybk, ph, child = node
        if not GENERIC:
            raise Fail('a generic point without the hypothesis')
        ya, yb = dict(yak), dict(ybk)
        sg = ck.ne(fadd(yb, ya, -1))
        ck.in_range(ya)
        ck.in_range(yb)
        r = verify(child, S, facts, gen_region(reg, th, ya, yb, sg, ph), special)
        return (1 + r[0],) + tuple(r[1:])
    if kind == 'ask':
        _, col, ykey, var, kids = node
        y = dict(ykey)
        sy = ck.ne(y)
        ck.in_range(y)
        tot = [1, 0, 0, 0]
        for kd in KINDS:
            fact, val = ent_fact(col, ykey, y, kd, var, reg.pt)
            reg2 = reg if val is None else ask_region(reg, var, y, sy, val)
            r = verify(kids[kd], S, facts + [fact], reg2, special)
            tot = [a + b for a, b in zip(tot, r)]
        return tuple(tot)
    _, path, b, kids = node
    k, s, t, sgt = ck.fly(path, b, set())
    tot = [1, 0, ck.nlook, 0]
    opts = doom_options(sgt)
    if not opts:
        tot[1] = 1
    for opt in opts:
        r = verify(kids[opt], S, add_facts(facts, doom_facts(opt, k, s, t)), reg, special)
        tot = [a + b for a, b in zip(tot, r)]
    return tuple(tot)


def walk(node, S, facts, pt, cons, rng):
    """follow a certified tree at one point of the parameters, with one entry drawn at random
    at each case, as a table would give it; every comparison met must hold at that point.
    Returns the number of leaves reached. `cons`: the region the point must stay in"""
    kind = node[0]
    if kind == 'hold':
        raise Fail('hold')
    if kind == 'cut':
        _, fk, j, parts = node
        f = dict(fk)
        if 0 in parts and rng.random() < 0.3:           # try the point of the part f = 0
            rep = fscale({v: c for v, c in f.items() if v != j}, -1 / f[j])
            pt2 = dict(pt)
            pt2[j] = fval(rep, pt)
            if all(fval(g, pt2) > 0 for g in cons):
                del pt2[j]
                facts0 = []
                for x in facts:
                    x = subst_fact(x, j, rep)
                    if x not in facts0:
                        facts0.append(x)
                cons0 = [g for g in (fsubst(g, j, rep) for g in cons) if any(v for v in g)]
                return walk(parts[0], fsubst(S, j, rep), facts0, pt2, cons0, rng)
        v = fval(f, pt)
        if v == 0:
            return 0
        sg = 1 if v > 0 else -1
        return walk(parts[sg], S, facts, pt, cons + [fscale(f, sg)], rng)
    if kind == 'gen':
        _, th, yak, ybk, ph, child = node
        ya, yb = dict(yak), dict(ybk)
        va, vb = fval(ya, pt), fval(yb, pt)
        sg = 1 if vb > va else -1
        d = {th: F(1)}
        pt = {**pt, th: va + F(rng.randint(1, 996), 997) * (vb - va)}
        return walk(child, S, facts, pt, cons + [fscale(fadd(d, ya, -1), sg), fscale(fadd(yb, d, -1), sg)], rng)
    ck = Check(S, facts, pt)
    if kind == 'contra':
        ck.contra()
        return 1
    if kind == 'idle':
        ck.idle(node[1], set())
        return 1
    if kind == 'ask':
        _, col, ykey, var, kids = node
        y = dict(ykey)
        sy = ck.ne(y)
        ck.in_range(y)
        kd = rng.choice(KINDS)
        fact, val = ent_fact(col, ykey, y, kd, var, pt)
        if val is not None:
            d = {var: F(1)}
            pt = {**pt, var: F(rng.randint(1, 996), 997) * fval(y, pt)}
            cons = cons + [fscale(d, sy), fscale(fadd(y, d, -1), sy)]
        return walk(kids[kd], S, facts + [fact], pt, cons, rng)
    _, path, b, kids = node
    k, s, t, sgt = ck.fly(path, b, set())
    opts = doom_options(sgt)
    return max(1, sum(walk(kids[o], S, add_facts(facts, doom_facts(o, k, s, t)), pt, cons, rng)
                      for o in opts))


def random_point(cons, rng):
    """a random point of a region given at the start of a family"""
    vs = sorted({v for g in cons for v in g if v})
    for _ in range(2000):
        pt = {v: F(rng.randint(-4000, 6000), 997) for v in vs}
        if all(fval(g, pt) > 0 for g in cons):
            return pt
    return interior(cons, rng)


def test_tree(tree, S, facts, cons, n, seed=5):
    """n walks of the tree at random points: (walks done, leaves reached, failures)"""
    rng = random.Random(seed)
    done = leaves = bad = 0
    first = ''
    for _ in range(n):
        try:
            leaves += walk(tree, S, facts, random_point(cons, rng), list(cons), rng)
            done += 1
        except Resample:
            pass
        except (Fail, Split, KeyError) as e:
            bad += 1
            first = first or f'{type(e).__name__}: {e}'
    return done, leaves, bad, first


# ------------------------------------------------------------ the families of starts
VS, VC, VD = 1, 2, 3                       # the start, the witness, the first given entry
SF = {VS: F(1)}
CF = {VC: F(1)}
DF = {VD: F(1)}
ONEK = fkey(fconst(1))
HALF = fconst(F(1, 2))
HALFK = fkey(HALF)


def variants(col, y, kinds, lo=None, hi=None):
    """(label, facts, constraints) for the entry (col, y), y > 0 a form, of each kind; the
    displacement of a kind with a parameter lies between lo and hi (0 and y by default)"""
    yk = fkey(y)
    out = []
    for kd in kinds:
        if kd in ('F', 'K'):
            cons = [dict(DF), fadd(y, DF, -1)]
            if lo is not None:
                cons.append(fadd(DF, lo, -1))
            if hi is not None:
                cons.append(fadd(hi, DF, -1))
            out.append((kd, [('ent', col, yk, kd == 'F', fkey(DF))], cons))
        elif kd in ('FH', 'KH'):
            out.append((kd, [('ent', col, yk, kd == 'FH', fkey(fscale(y, F(1, 2))))], []))
        elif kd == 'FS':
            out.append((kd, [('ent', col, yk, True, ())], []))
        else:
            out.append((kd, [('ent', col, yk, kd == 'FO', yk)], []))
    return out


def families(plus, minus, three, funnel=True):
    """(name, S, facts, constraints, special): the flights <W; s -> 1> that are not doomed
    and do not land on an entry from which a flight starts at once"""
    side = []
    if plus == 'AF':
        side += [('pos', W), ('pos', B)]
    if minus == 'AF':
        side += [('neg', W), ('neg', B)]
    one = fconst(1)
    starts = [('s < 1', [fadd(one, SF, -1)]), ('s > 1', [fadd(SF, one, -1)])]
    if SPLIT:                               # the same starts, in more parts
        starts = [('s < 0', [fscale(SF, -1)]), ('s = 0', [], {}),
                  ('0 < s < 1/2', [dict(SF), fadd(HALF, SF, -1)]), ('s = 1/2', [], HALF),
                  ('1/2 < s < 1', [fadd(SF, HALF, -1), fadd(one, SF, -1)]),
                  ('1 < s < 2', [fadd(SF, one, -1), fadd(fconst(2), SF, -1)]),
                  ('s = 2', [], fconst(2)), ('s > 2', [fadd(SF, fconst(2), -1)])]
    gen = ('FH', 'KH') if three else ('F', 'K')
    Fg, Kg = gen
    out = []

    def add(name, facts, cons, special=(), S=SF, st=None):
        for sn, sc, *fixed in (starts if st is None else st):
            out.append((f'{name}; {sn}', fixed[0] if fixed else S, side + facts, sc + cons,
                        list(special)))

    fs1 = ('ent', W, ONEK, True, ())
    bad = [fs1, ('ent', B, ONEK, True, HALFK)]
    foW, foB = ('ent', W, HALFK, True, HALFK), ('ent', B, HALFK, True, HALFK)
    # the landings from which a flight starts at once
    for lab, fs, cs in variants(W, one, (Kg, 'KO', 'FO')):
        add(f'lands on {lab}', fs, cs)
    for lab, fs, cs in variants(B, one, (Kg, 'KO', 'FO')):
        add(f'lands on FS, B is {lab}', [fs1] + fs, cs)
    # a flip that falls short
    if three:
        add('lands on FH', [('ent', W, ONEK, True, HALFK)], [])
    elif not funnel:
        for lab, fs, cs in variants(W, one, ('F',)):
            add('lands on a flip that falls short', fs, cs)
    else:
        for nm, lo, hi in (('less', None, HALF), ('more', HALF, None)):
            for lab, fs, cs in variants(W, one, ('F',), lo=lo, hi=hi):
                add(f'lands on a flip with {nm} than half', fs, cs)
        # on FH the flight may be doomed by a funnel: W flips with the displacement 1/2 at
        # every coordinate of the path. This cannot be if the path has a coordinate below
        # 1/2; otherwise a coordinate c of the path, not 1, is a witness that it is not.
        fh = [('ent', W, ONEK, True, HALFK)]
        add('lands on FH, the path goes below 1/2', fh, [], st=[('s < 1/2', [fadd(HALF, SF, -1)])])
        wit = []
        for kd in ('K', 'KO', 'FS', 'FO'):
            wit.append((kd, kd, None, None))
        wit += [('F below 1/2', 'F', None, HALF), ('F above 1/2', 'F', HALF, None)]
        for wn, kd, lo, hi in wit:
            # at c = s
            for lab, fs, cs in variants(W, SF, (kd,), lo=lo, hi=hi):
                add(f'lands on FH, W is {wn} at c = s', fh + fs, cs, [SF],
                    st=[('1/2 < s < 1', [fadd(SF, HALF, -1), fadd(one, SF, -1)]),
                        ('s > 1', [fadd(SF, one, -1)])])
            if kd != 'FO' and lo is None:
                for lab, fs, cs in variants(W, HALF, (kd,), hi=hi):
                    add(f'lands on FH, W is {wn} at c = s', fh + fs, cs, [HALF], S=HALF,
                        st=[('s = 1/2', [])])
            # strictly inside the path
            for lab, fs, cs in variants(W, CF, (kd,), lo=lo, hi=hi):
                add(f'lands on FH, W is {wn} at c inside the path', fh + fs, cs, [CF],
                    st=[('1/2 < s < c < 1', [fadd(SF, HALF, -1), fadd(CF, SF, -1), fadd(one, CF, -1)]),
                        ('1 < c < s', [fadd(CF, one, -1), fadd(SF, CF, -1)])])
                add(f'lands on FH, W is {wn} at c inside the path', fh + fs, cs, [CF], S=HALF,
                    st=[('s = 1/2 < c < 1', [fadd(CF, HALF, -1), fadd(one, CF, -1)])])
    if not three:
        for lab, fs, cs in variants(B, one, ('F',), hi=HALF):
            add('lands on FS, B flips with less than half', [fs1] + fs, cs)
        for lab, fs, cs in variants(B, one, ('F',), lo=HALF):
            add('lands on FS, B flips with more than half', [fs1] + fs, cs)
    # a bad pair that is not a trap
    for lab, fs, cs in variants(W, HALF, (Fg, 'FS', Kg, 'KO')):
        add(f'bad pair, W is {lab} at 1/2', bad + fs, cs)
    for lab, fs, cs in variants(B, HALF, (Fg, 'FS', Kg, 'KO')):
        add(f'bad pair, W is FO and B is {lab} at 1/2', bad + [foW] + fs, cs)
    trap = bad + [foW, foB]
    strip = [dict(CF), fadd(HALF, CF, -1)]                    # 0 < c < 1/2
    if plus == 'NT':
        for k in (W, B):
            for lab, fs, cs in variants(k, CF, (Kg, 'KO')):
                add(f'bad pair, both FO at 1/2, {COL[k]} is {lab} at c in (0, 1/2)',
                    trap + fs, strip + cs, [CF])
    else:
        # a trap at 1: the flight is not doomed if W does not flip in place somewhere on
        # its path. At 1/2 it reaches, so this holds when 1/2 is on the path.
        add('trap, 1/2 on the path', trap, [], st=[('s < 1/2', [fadd(HALF, SF, -1)])])
        add('trap, 1/2 on the path', trap, [], S=HALF, st=[('s = 1/2', [])])
        # otherwise s > 1/2, and the witness c is at s or strictly inside the path
        for lab, fs, cs in variants(W, SF, (Fg, 'FO')):
            add(f'trap, W is {lab} at c = s', trap + fs, cs, [SF],
                st=[('1/2 < s < 1', [fadd(SF, HALF, -1), fadd(one, SF, -1)]),
                    ('s > 1', [fadd(SF, one, -1)])])
        for lab, fs, cs in variants(W, CF, (Fg, 'FO')):
            add(f'trap, W is {lab} at c inside the path', trap + fs, cs, [CF],
                st=[('1/2 < s < c < 1', [fadd(SF, HALF, -1), fadd(CF, SF, -1), fadd(one, CF, -1)]),
                    ('1 < c < s', [fadd(CF, one, -1), fadd(SF, CF, -1)])])
    return out


def job(args):
    (plus, minus, three, j, maxD, budget, verbose, check, funnel, generic, levels, ngen,
     split, ntest) = args
    sys.setrecursionlimit(200000)
    threading.stack_size(512 * 1024 * 1024)
    out = []

    def work():
        global KINDS, NOTRAP, FUNNEL, GENERIC, LEVELS, NGEN, SPLIT, VID
        LEVELS, NGEN, SPLIT = levels, ngen, split
        VID = itertools.count(100)          # each family is then run in the same way
        KINDS = THREE if three else FREE
        NOTRAP = (plus == 'NT', minus == 'NT')
        FUNNEL = funnel and not three and not generic
        GENERIC = generic
        name, S, facts, cons, special = families(plus, minus, three, FUNNEL)[j]
        st = Stats(maxD, budget=budget, verbose=verbose)
        rank = {v: i for i, v in enumerate(sorted({v for g in cons for v in g if v}))}
        reg = Region(cons, interior(cons, st.rng), None, (rank, frozenset(), {}, {}))
        err = ''
        ver = tst = None
        try:
            tree = cover(S, facts, reg, special, st, 0)
            if check:
                ver = verify(tree, S, facts, reg, special)
            if ntest and not st.holds:
                tst = test_tree(tree, S, facts, cons, ntest)
        except (Fail, Resample, Split) as e:
            err = f'{type(e).__name__}: {e}'[:200]
        holds = []
        for S2, facts2, reg2, g in st.holds[:3]:
            holds.append(f'      region: {reg2}\n      point: '
                         + ', '.join(f'{fstr({v: F(1)})} = {x}' for v, x in sorted(reg2.pt.items()))
                         + '\n      start: ' + fstr(S2)
                         + ('\n' + g.table() if g is not None else '\n      (timeout)'))
        out.append((plus, minus, name, st.searches, st.cuts, st.nodes, st.leaves, st.looks,
                    st.depth, st.maxvars, len(st.holds), holds, ver, time.time() - st.t0, err,
                    tst))
    th = threading.Thread(target=work)
    th.start()
    th.join()
    return out[0]


def corner(a):
    """a check of the search: from the flight of Remark "corner" of the note, which is lost
    and not doomed, the designer must hold, in every mode"""
    global KINDS, NOTRAP, FUNNEL, GENERIC
    KINDS, NOTRAP, FUNNEL, GENERIC = FREE, (False, False), False, a.countable
    two = fkey(fconst(2))
    trap = [('ent', W, ONEK, True, ()), ('ent', B, ONEK, True, HALFK),
            ('ent', W, HALFK, True, HALFK), ('ent', B, HALFK, True, HALFK),
            ('ray', W, HALFK), ('ray', B, HALFK)]
    print('a trap at 1 with toggling colour W, nothing assumed on the other positive entries')
    for name, S, cons, d in (('(W, 2) keeps and halves, s = 2', fconst(2), [], ONEK),
                             ('(W, 2) keeps and halves, 2 < s < 3', SF,
                              [fadd(SF, fconst(2), -1), fadd(fconst(3), SF, -1)], ONEK),
                             ('(W, 2) keeps and reaches, s = 2', fconst(2), [], two)):
        st = Stats(a.maxD, budget=a.budget)
        rank = {v: i for i, v in enumerate(sorted({v for g in cons for v in g if v}))}
        reg = Region(cons, interior(cons, st.rng), None, (rank, frozenset(), {}, {}))
        cover(S, trap + [('ent', W, two, False, d)], reg, [fconst(2)], st, 0)
        print(f'  {name}: ' + ('the designer holds' if st.holds else 'the adversary wins'))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--three', action='store_true', help='the three moves only')
    ap.add_argument('--maxD', type=int, default=10)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--budget', type=float, default=None, help='seconds for one search')
    ap.add_argument('--only', default='', help='the families whose name contains this')
    ap.add_argument('--skip', default='', help='not the families whose name contains this')
    ap.add_argument('--sides', default='', help='e.g. AF,NT')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--no-check', action='store_true')
    ap.add_argument('--levels', default='012', help='the lists of read points tried, e.g. 01')
    ap.add_argument('--ngen', type=int, default=2, help='generic points on each path')
    ap.add_argument('--countable', action='store_true',
                    help='each displacement other than 0 is taken at countably many coordinates')
    ap.add_argument('--no-funnel', action='store_true',
                    help='doomed by a trap only: the designer then holds on some flights')
    ap.add_argument('--split', action='store_true',
                    help='the starts in eight parts instead of two, to use more cores')
    ap.add_argument('--corner', action='store_true', help='a check on a flight that is lost')
    ap.add_argument('--test', type=int, default=0,
                    help='follow each tree at this many random points, with random entries')
    a = ap.parse_args()
    global SPLIT
    SPLIT = a.split
    if a.corner:
        sys.setrecursionlimit(200000)
        corner(a)
        return
    jobs = []
    for plus in ('AF', 'NT'):
        for minus in ('AF', 'NT'):
            if a.sides and a.sides != f'{plus},{minus}':
                continue
            funnel = not (a.no_funnel or a.three or a.countable)
            for j, fam in enumerate(families(plus, minus, a.three, funnel)):
                if a.only in fam[0] and not (a.skip and a.skip in fam[0]):
                    jobs.append((plus, minus, a.three, j, a.maxD, a.budget, a.verbose,
                                 not a.no_check, not a.no_funnel, a.countable,
                                 tuple(int(x) for x in a.levels), a.ngen, a.split, a.test))
    tot = [0] * 5
    bad = 0
    tests = [0, 0, 0]
    t0 = time.time()
    with mp.Pool(a.procs) as pool:
        for (plus, minus, name, searches, cuts, nodes, leaves, lks, depth, nv, nh, holds, ver,
             dt, err, tst) in pool.imap_unordered(job, jobs):
            if tst is not None:
                tests = [x + y for x, y in zip(tests, tst[:3])]
                if tst[2]:
                    err += f' TEST FAILED {tst[2]} times: {tst[3]}'[:200]
            print(f'({plus},{minus}) {name:62} searches {searches:>5} cuts {cuts:>5} nodes '
                  f'{nodes:>6} Looks {lks:>6} params {nv:>2} holds {nh:>3} [{dt:.0f}s]'
                  + (f'  ERROR {err}' if err else '')
                  + ('' if ver is None else f'  checked: {ver[0]} nodes, {ver[3]} holds'),
                  flush=True)
            for h in holds:
                print(h, flush=True)
            for i, x in enumerate((searches, cuts, nodes, lks, nh)):
                tot[i] += x
            bad += bool(err) or nh > 0
    print(f'all: {tot[0]} searches, {tot[1]} cuts, {tot[2]} nodes, {tot[3]} Looks, '
          f'{tot[4]} holds; {bad} families not covered  [{time.time() - t0:.0f}s]')
    if a.test:
        print(f'walks at random points: {tests[0]}, reaching {tests[1]} leaves; '
              f'{tests[2]} failures')


if __name__ == '__main__':
    main()
