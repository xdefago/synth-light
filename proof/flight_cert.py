#!/usr/bin/env python3
"""Proof trees for the flight game, checked here and then by the Lean kernel.

`flight_game.py` decides the game by a search. This script turns each win into a proof
tree, checks the tree with a small checker that does not search, covers each family of
starts by regions of parameters on which one tree is valid, and writes the covers as the
Lean file `lean/RegularLights/FlightGameCert.lean`. The Lean development has the same
checker (`FG.checkCover`, in `FlightGameCheck.lean`) and a proof that it is sound
(`FG.cover_sound`), and the kernel runs it on the covers. So Proposition 58 of the note
(`RegularLights.flight_game`) and its Theorem 59 (`RegularLights.no_fixedFrame_threeMoves`)
are Lean theorems, and nothing of this script is trusted.

A proof tree has four kinds of nodes. Its facts are about the table of the algorithm.

  ask (colour, y)   case on the entry (colour, y): one subtree for each of KH, KO, FS, FH, FO
  fly path b        the adversary reaches, by `path`, a flight in which robot b flies. If
                    that flight is not doomed the adversary has won; otherwise the seven
                    facts that make it doomed are added, and the subtree goes on
  idle path         the adversary reaches both robots idle, at an entry from which a flight
                    starts
  contra            two facts contradict each other

A path is a list of steps: ('comp', i) robot i completes its cycle; ('adv', j) robot j,
which has Looked, takes off; ('look', i, mode, y) robot i, idle, Looks, and reads the other
robot at its place with its old colour (mode 'old') or its new one ('new'), or in flight at
the coordinate y ('path').

The checker computes every coordinate as an affine form in the parameters, and needs
comparisons between forms. On a region of parameters each comparison either holds, or
fails, or depends on the point: then the region is cut in three, as in `flight_game.py`,
but here only for the comparisons that the tree needs. A tree comes from a search made at
one point of the region, with coordinates still symbolic; it is then pruned of the nodes
that it does not use. In the Lean file each comparison carries a certificate: the form is
written as a nonnegative constant plus a combination, with positive multipliers, of the
forms that define the region.

Run:  python3 proof/flight_cert.py            # the covers, with statistics: 3 seconds
      python3 proof/flight_cert.py --lean lean/RegularLights/FlightGameCert.lean

Results: 106 regions and 43 cuts for the eight families (flight_game.py needs 5 256
regions); 2 205 nodes, 1 090 leaves, 2 429 Looks, and 15 385 certificates of comparisons in
the Lean file, which the kernel checks in 40 seconds.
"""
import argparse
import multiprocessing as mp
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import flight_game as fg
from flight_game import (W, B, KH, KO, FS, FH, FO, I, P, M, COL, Lin, vec, mk,
                         Region, Split, feasible, U1, U2, H, complete, looks, after, norm)
# the tables of kinds are read from flight_game at each use: flight_fractions.py extends them


class Fail(Exception):
    pass


# ------------------------------------------------------------ signs, on a region or at a point
POINT = None


def sign_point(v):
    val = v[0] + v[1] * POINT[0] + v[2] * POINT[1]
    return (val > 0) - (val < 0)


SIGN_REGION = fg.sign


def at_point(pt):
    global POINT
    POINT = pt
    fg.sign = sign_point


def on_region(reg):
    fg.REG = reg
    fg.sign = SIGN_REGION


def tri(f):
    """the sign of the form f, or None and the form to cut on"""
    try:
        return fg.sign(vec(f)), None
    except Split as e:
        return None, e.d


def same(a, b):
    """the same affine form"""
    return vec(a) == vec(b)


# ------------------------------------------------------------ the search, with its proof tree
def configs(st):
    """as flight_game.configurations, with the robot in flight"""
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


class TGame(fg.Game):
    """the game of flight_game.py, recording what a proof tree needs"""

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.dinfo = []                 # (state index, robot in flight) of each declaration

    def goals(self, st, dep):
        for cf in configs(st):
            if cf[0] == 'idle':
                _, k, y = cf
                a = self.assign.get((k, y))
                if a is None:
                    return ('need', (k, y))
                if a[0] in fg.GOOD:
                    return ('won', dep | a[1], ('idle', self.qi))
                if a[0] == FS:
                    b = self.assign.get((1 - k, y))
                    if b is None:
                        return ('need', (1 - k, y))
                    if b[0] in fg.GOOD:
                        return ('won', dep | a[1] | b[1], ('idle', self.qi))
            else:
                _, k, s, t, b = cf
                n0 = len(self.dtrail)
                c = self.declare(k, s, t, dep)
                if c is not None:
                    return ('won', c, ('fly', self.qi, b))
                if len(self.dtrail) > n0:
                    self.dinfo.append((self.qi, b))
        return None

    def propagate(self):
        while self.qi < len(self.order):
            st, depth, dep, _, _ = self.order[self.qi]
            r = self.goals(st, dep)
            if r is not None:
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
                        ot = st[1 - i]
                        mode = 'path' if o2[4] == M else 'old' if ot[1] == me[1] else 'new'
                        info = (i, st[i][4] != I, ot[4] == P and o2[4] == M, mode, y)
                        moves.append((st2, dep | a[1], info))
                for st2, dep2, info in moves:
                    if st2 not in self.index:
                        self.index[st2] = len(self.order)
                        self.order.append((st2, depth + 1, dep2, self.qi, info))
            self.qi += 1
        if self.more_reads():
            return self.propagate()
        return ('done',)

    def restore(self, sv):
        super().restore(sv)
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
        return self.steps(qi) + [('comp', i) for i in (0, 1) if st[i][4] != I]

    def to_fly(self, qi, b):
        st = self.order[qi][0]
        return (self.steps(qi) + ([('adv', b)] if st[b][4] == P else [])
                + ([('comp', 1 - b)] if st[1 - b][4] != I else []))

    def wrap(self, n0, node):
        """the declarations made since n0, then the node"""
        for qi, b in reversed(self.dinfo[n0:]):
            node = ('fly', self.to_fly(qi, b), b, node)
        return node

    def search(self):
        """None: the designer holds. Otherwise (choices used, proof tree)"""
        n0 = len(self.dinfo)
        r = self.propagate()
        if r[0] == 'done':
            return None
        if r[0] == 'won':
            goal = r[2]
            if goal[0] == 'idle':
                node = ('idle', self.to_idle(goal[1]))
            else:
                node = ('fly', self.to_fly(goal[1], goal[2]), goal[2], ('contra',))
            return r[1], self.wrap(n0, node)
        var = r[1]
        allowed, excl = self.domain(var)
        level = self.nchoices
        bit = 1 << level
        sv = self.save()
        used = excl
        single = len(allowed) == 1
        kids = {}
        for val in self.vorder:
            if val not in allowed:
                continue
            self.nodes += 1
            if self.deadline is not None and self.nodes % 64 == 0 and time.time() > self.deadline:
                raise fg.Timeout()
            self.nchoices = level + 1
            self.assign[var] = (val, excl if single else bit)
            self.trail.append(var)
            res = self.search()
            if res is None:
                return None
            c, sub = res
            n1 = len(self.dinfo)
            self.restore(sv)
            self.nchoices = level
            if not single and not c & bit:
                return c, self.wrap(n0, sub)
            kids[val] = sub
            used |= c & ~bit
        return used, self.wrap(n0, ('ask', var[0], var[1], kids))


def find_tree(s, init, cons, special, maxD=8, levels=(0, 1, 2)):
    """a proof tree from the search, with the signs of the current point or region"""
    for D in range(maxD + 1):
        for level in (levels if D else levels[:1]):
            g = TGame(s, D, level, init, cons, special)
            res = g.search()
            if res is not None:
                return res[1]
    return None


# ------------------------------------------------------------ the checker
# facts:  ('ent', col, y, kind)   the entry (col, y) is of this kind
#         ('not', col, y, kind)   it is not
#         ('ray', col, h)         col flips at every coordinate theta * h, 0 < theta <= 1
#         ('seg', col, s, t)      col flips in place at every coordinate c != 0 between s and t
#         ('pos', col)            col flips at every positive coordinate
def start_state(S):
    return [(F(0), W, W, F(0), I), (S, W, W, F(1), M)], [False, False]


class Checker:
    def __init__(self, S, facts, cert=False, lenient=False):
        self.lenient = lenient            # skip the flights that cannot be reached
        self.inner = False
        self.S = S
        self.facts = list(facts)          # the facts in force, in order
        self.cert = cert                  # produce the certificates of the comparisons
        self.ncmp = 0
        self.nlook = 0

    # comparisons ---------------------------------------------------------
    def ne(self, f):
        s, d = tri(f)
        if s is None:
            raise Split(d)
        if s == 0:
            raise Fail('zero')
        self.ncmp += 1
        return ('ne', f, s)

    def ge(self, f):
        s, d = tri(f)
        if s is None:
            raise Split(d)
        if s < 0:
            raise Fail('negative')
        self.ncmp += 1
        return ('ge', f, s)

    def gt(self, f):
        s, d = tri(f)
        if s is None:
            raise Split(d)
        if s <= 0:
            raise Fail('not positive')
        self.ncmp += 1
        return ('gt', f)

    def first(self, options):
        """the first option, a list of thunks, all of whose comparisons hold"""
        cut = None
        for name, thunks in options:
            try:
                return name, [th() for th in thunks]
            except Split as e:
                cut = cut or e
            except Fail:
                pass
        if cut is not None:
            raise cut
        raise Fail('no option')

    def between(self, a, p, b):
        return self.first([('up', [lambda: self.ge(p - a), lambda: self.ge(b - p)]),
                           ('down', [lambda: self.ge(a - p), lambda: self.ge(p - b)])])

    def in_range(self, y):
        """|y| is at most the width of the start: |S|, 1 or |S - 1|"""
        S = self.S
        return self.first([(j, [lambda m=m: self.ge(m - y), lambda m=m: self.ge(m + y)])
                           for j, m in enumerate((F(1), S, -S, S - 1, 1 - S))])

    # the table -----------------------------------------------------------
    def lookup(self, col, y, used):
        for j in range(len(self.facts) - 1, -1, -1):
            f = self.facts[j]
            if f[0] == 'ent' and f[1] == col and same(f[2], y):
                used.add(j)
                return f[3]
        raise Fail(f'no entry ({COL[col]}, {y})')

    # paths ---------------------------------------------------------------
    def run(self, path, used):
        rob, done = start_state(self.S)
        out = []
        for step in path:
            if step[0] == 'comp':
                i = step[1]
                me, ot = rob[i], rob[1 - i]
                if me[4] == I:
                    raise Fail('comp')
                opts = [('apart', [lambda: self.ne(me[3] - ot[0])])]
                if ot[4] != I:
                    opts.append(('owes', [lambda: self.ne(ot[3] - ot[0])]))
                out.append(('comp', i, self.first(opts)))
                rob[i] = complete(me)
                done[i] = True
            elif step[0] == 'adv':
                j = step[1]
                r = rob[j]
                if r[4] != P:
                    raise Fail('adv')
                out.append(('adv', j, self.ne(r[3] - r[0])))
                rob[j] = (r[0], r[2], r[2], r[3], M)
            else:
                _, i, mode, y = step
                self.nlook += 1
                me, ot = rob[i], rob[1 - i]
                if me[4] != I:
                    raise Fail('look')
                q = me[0]
                if mode == 'old':
                    if ot[4] == M:
                        raise Fail('old')
                    g, p, cs = ot[1], ot[0], []
                elif mode == 'new':
                    if ot[4] != P:
                        raise Fail('new')
                    g, p, cs = ot[2], ot[0], []
                else:
                    if ot[4] != M:
                        raise Fail('path')
                    p = q + (y if i == 0 else -y)
                    g = ot[1]
                    cs = [self.between(ot[0], p, ot[3]),
                          self.first([('apart', [lambda: self.ne(q - ot[0])]),
                                      ('owes', [lambda: self.ne(ot[3] - ot[0])])])]
                if g != me[1]:
                    raise Fail('colour')
                cs.append(self.ne(p - q))
                yy = (p - q) if i == 0 else (q - p)
                kind = self.lookup(me[1], yy, used)
                out.append(('look', i, mode, yy, kind, cs))
                rob[i] = (q, me[1], me[1] ^ fg.FLIPS[kind], q + fg.LAM[kind] * (p - q), P)
        return rob, done, out

    # contradictions ------------------------------------------------------
    def inray(self, y, h):
        """y = theta * h with 0 < theta <= 1"""
        return self.first([('up', [lambda: self.gt(y), lambda: self.ge(h - y)]),
                           ('down', [lambda: self.gt(-y), lambda: self.ge(y - h)])])

    def clash(self, a, b):
        """a certificate that the facts a and b contradict each other, or None"""
        fa, fb = self.facts[a], self.facts[b]
        ta, tb = fa[0], fb[0]
        try:
            if ta == 'ent' and tb == 'ent' and same(fa[2], fb[2]):
                if fa[1] == fb[1] and fa[3] != fb[3]:
                    return ('two',)
                if fa[1] != fb[1] and fa[3] == FS and fb[3] == FS:
                    return ('both',)
            if ta == 'ent' and tb == 'not' and fa[1] == fb[1] and fa[3] == fb[3] and same(fa[2], fb[2]):
                return ('not',)
            if ta == 'ent' and tb == 'ray' and fa[1] == fb[1] and not fg.FLIPS[fa[3]]:
                return ('ray', self.inray(fa[2], fb[2]))
            if ta == 'ent' and tb == 'pos' and fa[1] == fb[1] and not fg.FLIPS[fa[3]]:
                return ('pos', self.gt(fa[2]))
            if ta == 'ent' and tb == 'neg' and fa[1] == fb[1] and not fg.FLIPS[fa[3]]:
                return ('neg', self.gt(-fa[2]))
            if ta == 'ent' and tb == 'seg':
                if fa[1] == fb[1] and fa[3] != FS:
                    return ('seg', self.between(fb[2], fa[2], fb[3]))
                if fa[1] != fb[1] and fa[3] == FS:
                    return ('segboth', self.between(fb[2], fa[2], fb[3]))
            if ta == 'not' and tb == 'seg' and fa[1] == fb[1] and fa[3] == FS:
                return ('notseg', self.between(fb[2], fa[2], fb[3]))
            if ta == 'seg' and tb == 'seg' and fa[1] != fb[1]:
                for z in (fa[2], fa[3], fb[2], fb[3]):
                    try:
                        return ('segs', z, self.ne(z), self.between(fa[2], z, fa[3]),
                                self.between(fb[2], z, fb[3]))
                    except Fail:
                        pass
        except Fail:
            pass
        return None

    def contra(self):
        cut = None
        n = len(self.facts)
        for a in range(n - 1, -1, -1):
            for b in range(n):
                if a == b or (a < n - 8 and b < n - 8):    # a contradiction involves a new fact
                    continue
                try:
                    c = self.clash(a, b)
                except Split as e:
                    cut = cut or e
                    continue
                if c is not None:
                    return ('contra', a, b, c), {a, b}
        if cut is not None:
            raise cut
        raise Fail('no contradiction')

    # trees ---------------------------------------------------------------
    def check(self, node):
        """(certified node, facts used)"""
        kind = node[0]
        n = len(self.facts)
        if kind == 'contra':
            try:
                return self.contra()
            except Fail:
                if self.inner:
                    raise
                # case on an entry that a fact excludes; each case must then be a contradiction
                self.inner = True
                try:
                    for f in list(self.facts):
                        if f[0] == 'not':
                            try:
                                return self.check(('ask', f[1], f[2], {}))
                            except Fail:
                                pass
                finally:
                    self.inner = False
                raise
        if kind == 'ask':
            _, col, y, kids = node
            certs = (self.ne(y), self.in_range(y))
            out, used = {}, set()
            for k in fg.ALL:
                self.facts.append(('ent', col, y, k))
                try:
                    sub, u = self.check(kids.get(k, ('contra',)))
                finally:
                    del self.facts[n:]
                if self.lenient and n not in u:
                    return sub, u                 # this subtree does not use the entry
                out[k] = sub
                used |= u
            used.discard(n)
            return ('ask', col, y, certs, out), used
        used = set()
        if kind == 'idle':
            rob, done, steps = self.run(node[1], used)
            if rob[0][4] != I or rob[1][4] != I or rob[0][1] != rob[1][1] or not done[1]:
                raise Fail('idle')
            k = rob[0][1]
            y = rob[1][0] - rob[0][0]
            c = self.ne(y)
            e = self.lookup(k, y, used)
            if e not in fg.GOOD:
                if e != FS or self.lookup(1 - k, y, used) not in fg.GOOD:
                    raise Fail('idle entry')
            return ('idle', steps, y, c), used
        _, path, b, child = node
        try:
            rob, done, steps = self.run(path, used)
            ra, rb = rob[1 - b], rob[b]
            if ra[4] != I or rb[4] != M or ra[1] != rb[1] or not done[1] or (b == 1 and not done[0]):
                raise Fail('fly')
            k = ra[1]
            if b == 0:
                s, t = ra[0] - rb[0], ra[0] - rb[3]
            else:
                s, t = rb[0] - ra[0], rb[3] - ra[0]
            certs = (self.ne(t), self.ne(s - t), self.in_range(s), self.in_range(t))
        except Fail:
            if not self.lenient:
                raise
            return self.check(child)              # a flight that the proof does not need
        if any(fg.NOTRAP):
            sg = self.ne(t)[2]
            if fg.NOTRAP[0 if sg > 0 else 1]:     # it lands on a side that has no trap
                return ('land', steps, b, s, t, certs), used
        self.facts += [('ent', k, t, FS), ('ent', 1 - k, t, FH), ('ent', k, t / 2, FO),
                       ('ent', 1 - k, t / 2, FO), ('ray', k, t / 2), ('ray', 1 - k, t / 2),
                       ('seg', k, s, t)]
        try:
            sub, u = self.check(child)
        finally:
            del self.facts[n:]
        if self.lenient and not any(j >= n for j in u):
            return sub, u                         # the subtree does not use this flight
        return ('fly', steps, b, s, t, certs, sub), used | {j for j in u if j < n}


def size(node):
    """(nodes, leaves, Looks) of a certified tree"""
    if node[0] == 'contra':
        return 1, 1, 0
    if node[0] == 'ask':
        tot = [1, 0, 0]
        for sub in node[4].values():
            a, b, c = size(sub)
            tot[0] += a; tot[1] += b; tot[2] += c
        return tuple(tot)
    looks = sum(1 for s in node[1] if s[0] == 'look')
    if node[0] in ('idle', 'land'):
        return 1, 1, looks
    a, b, c = size(node[6])
    return a + 1, b, c + looks


# ------------------------------------------------------------ the families
ONE = F(1)


def facts_of(j, S, C):
    bad = [('ent', W, ONE, FS), ('ent', B, ONE, FH)]
    half = [('ent', W, H, FO), ('ent', B, H, FO)]
    if j == 0:
        return [('not', W, ONE, FS), ('not', W, ONE, FH)]
    if j == 1:
        return [('ent', W, ONE, FS), ('not', B, ONE, FS), ('not', B, ONE, FH)]
    if j == 2:
        return [('ent', W, ONE, FH)]
    if j == 3:
        return bad + [('not', W, H, FO)]
    if j == 4:
        return bad + [('ent', W, H, FO), ('not', B, H, FO)]
    if j in (5, 6):
        k = W if j == 5 else B
        return bad + half + [('not', k, C, FS), ('not', k, C, FH), ('not', k, C, FO)]
    return bad + half + [('pos', W), ('pos', B), ('not', W, C, FS)]


def game_of(j, S, C):
    """the same hypotheses, for the search"""
    name, build, regions = fg.FAMILIES[j]
    return build({'s': S, 'c': C})


# ------------------------------------------------------------ covers
def interior(cons, rng):
    """a point of the region, away from every line that the forms might name"""
    box = [(F(8), F(1), F(0)), (F(8), F(-1), F(0)), (F(8), F(0), F(1)), (F(8), F(0), F(-1))]
    lines = list(cons) + box
    pts = []
    for a in range(len(lines)):
        for b in range(a + 1, len(lines)):
            (a0, a1, a2), (b0, b1, b2) = lines[a], lines[b]
            det = a1 * b2 - a2 * b1
            if det == 0:
                continue
            x = (-a0 * b2 + a2 * b0) / det
            y = (-a1 * b0 + a0 * b1) / det
            if all(c0 + c1 * x + c2 * y >= 0 for c0, c1, c2 in lines):
                pts.append((x, y))
    if not pts:
        raise Fail('empty region')
    cx = sum(p[0] for p in pts) / len(pts)
    cy = sum(p[1] for p in pts) / len(pts)
    for _ in range(200):
        px = cx + F(rng.randint(-10 ** 6, 10 ** 6), 10 ** 9 + 7)
        py = cy + F(rng.randint(-10 ** 6, 10 ** 6), 10 ** 9 + 9)
        if all(c0 + c1 * px + c2 * py > 0 for c0, c1, c2 in cons):
            return px, py
    raise Fail('no interior point')


def subst_form(x, j, rep):
    return mk(*fg.subst(vec(x), j, rep))


def subst_tree(node, j, rep):
    sf = lambda x: subst_form(x, j, rep)
    if node[0] == 'contra':
        return node
    if node[0] == 'ask':
        return ('ask', node[1], sf(node[2]), {k: subst_tree(v, j, rep) for k, v in node[3].items()})
    path = [(s[0], s[1], s[2], sf(s[3])) if s[0] == 'look' else s for s in node[1]]
    if node[0] == 'idle':
        return ('idle', path)
    return ('fly', path, node[2], subst_tree(node[3], j, rep))


class Cover:
    def __init__(self, fam, seed=1):
        self.fam = fam
        self.rng = random.Random(seed)
        self.leaves = self.cuts = self.searches = self.absurd = 0
        self.nodes = self.tleaves = self.looks = self.cmps = 0
        self.biggest = 0
        self.verbose = False
        self.t0 = time.time()

    def tree_at(self, reg):
        pt = interior(reg.cons, self.rng)
        at_point(pt)
        S, C = reg.params['s'], reg.params.get('c', F(0))
        tree = find_tree(*game_of(self.fam, S, C))
        if tree is None:
            raise Fail(f'no tree at {pt}')
        # prune it at the point
        ck = Checker(S, facts_of(self.fam, S, C), lenient=True)
        self.searches += 1
        return self.raw(ck.check(tree)[0])

    def raw(self, node):
        """a certified tree, as a tree to check again"""
        if node[0] == 'contra':
            return ('contra',)
        if node[0] == 'ask':
            return ('ask', node[1], node[2], {k: self.raw(v) for k, v in node[4].items()})
        path = [s[:4] if s[0] == 'look' else s[:2] for s in node[1]]
        if node[0] == 'idle':
            return ('idle', path)
        if node[0] == 'land':
            return ('fly', path, node[2], ('contra',))
        return ('fly', path, node[2], self.raw(node[6]))

    def cover(self, reg, cand=None):
        fresh = False
        while True:
            if cand is None:
                cand = self.tree_at(reg)
                fresh = True
            on_region(reg)
            S, C = reg.params['s'], reg.params.get('c', F(0))
            ck = Checker(S, facts_of(self.fam, S, C))
            try:
                cert, _ = ck.check(cand)
            except Split as e:
                return self.cut(reg, e.d, cand)
            except Fail as e:
                if fresh:
                    raise Fail(f'a fresh tree fails on its region: {e}; {reg}')
                cand = None
                continue
            self.leaves += 1
            if self.verbose and self.leaves % 20 == 0:
                print(f'   family {self.fam}: {self.leaves} regions, {self.cuts} cuts, '
                      f'{self.searches} searches, {time.time() - self.t0:.0f}s', flush=True)
            a, b, c = size(cert)
            self.nodes += a; self.tleaves += b; self.looks += c; self.cmps += ck.ncmp
            self.biggest = max(self.biggest, a)
            return ('leaf', cert, list(reg.cons), len(ck.facts))

    def cut(self, reg, d, cand):
        self.cuts += 1
        parts = []
        for e in (d, (-d[0], -d[1], -d[2])):
            if feasible(reg.cons + [e]):
                parts.append(self.cover(Region(reg.cons + [e], reg.params), cand))
            else:
                self.absurd += 1
                parts.append(('absurd',))
        j = 2 if d[2] != 0 else 1
        rep = [-d[0] / d[j], -d[1] / d[j], -d[2] / d[j]]
        rep[j] = F(0)
        cons, ok = [], True
        for c in reg.cons:
            c = fg.subst(c, j, rep)
            if c[1] == 0 and c[2] == 0:
                ok = ok and c[0] > 0
            else:
                cons.append(c)
        if ok and feasible(cons):
            params = {k: subst_form(v, j, rep) for k, v in reg.params.items()}
            zero = self.cover(Region(cons, params), subst_tree(cand, j, rep))
        else:
            self.absurd += 1
            zero = ('absurd',)
        return ('cut', d, j, parts[0], zero, parts[1])


# ------------------------------------------------------------ certificates for Lean
def farkas(f, cons):
    """c0 >= 0 and positive multipliers with f = c0 + sum of multiplier * constraint"""
    f0, f1, f2 = f
    if f1 == 0 and f2 == 0:
        assert f0 > 0, f
        return f0, []
    n = len(cons)
    for i, g in enumerate(cons):
        if g[1] * f2 - g[2] * f1 == 0:
            lam = f1 / g[1] if g[1] != 0 else f2 / g[2]
            if lam > 0 and f0 - lam * g[0] >= 0:
                return f0 - lam * g[0], [(i, lam)]
    for i in range(n):
        for j in range(i + 1, n):
            gi, gj = cons[i], cons[j]
            det = gi[1] * gj[2] - gi[2] * gj[1]
            if det == 0:
                continue
            li = (f1 * gj[2] - f2 * gj[1]) / det
            lj = (gi[1] * f2 - gi[2] * f1) / det
            if li > 0 and lj > 0 and f0 - li * gi[0] - lj * gj[0] >= 0:
                return f0 - li * gi[0] - lj * gj[0], [(i, li), (j, lj)]
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                m = [cons[i], cons[j], cons[k]]
                det = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                       - m[1][0] * (m[0][1] * m[2][2] - m[0][2] * m[2][1])
                       + m[2][0] * (m[0][1] * m[1][2] - m[0][2] * m[1][1]))
                if det == 0:
                    continue
                lam = []
                for c in range(3):                      # Cramer
                    mm = [f if r == c else m[r] for r in range(3)]
                    d = (mm[0][0] * (mm[1][1] * mm[2][2] - mm[1][2] * mm[2][1])
                         - mm[1][0] * (mm[0][1] * mm[2][2] - mm[0][2] * mm[2][1])
                         + mm[2][0] * (mm[0][1] * mm[1][2] - mm[0][2] * mm[1][1]))
                    lam.append(d / det)
                if all(x > 0 for x in lam):
                    return F(0), [(i, lam[0]), (j, lam[1]), (k, lam[2])]
    raise Fail(f'no multipliers for {f} on {cons}')


class Emit:
    """a certified tree, written as a term of the Lean type `FG.Tree`"""

    def __init__(self, cons):
        self.cons = [tuple(c) for c in cons]
        self.cache = {}
        self.ncert = 0

    @staticmethod
    def q(x):
        x = F(x)
        return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'

    def aff(self, f):
        k, a, b = vec(f)
        return f'⟨{self.q(k)}, {self.q(a)}, {self.q(b)}⟩'

    def pos(self, f):
        v = tuple(vec(f))
        if v not in self.cache:
            c0, terms = farkas(v, self.cons)
            self.cache[v] = f'⟨{self.q(c0)}, [' + ', '.join(f'({i}, {self.q(l)})' for i, l in terms) + ']⟩'
        self.ncert += 1
        return self.cache[v]

    def ne(self, r):
        _, f, sg = r
        return f'(.pos {self.pos(f)})' if sg > 0 else f'(.neg {self.pos(-f)})'

    def ge(self, r):
        _, f, sg = r
        return '.zero' if sg == 0 else f'(.pos {self.pos(f)})'

    def gt(self, r):
        return self.pos(r[1])

    def btw(self, r):
        name, (g1, g2) = r
        return f'(.{name} {self.ge(g1)} {self.ge(g2)})'

    def side(self, r):
        name, (c,) = r
        return f'(.{name} {self.ne(c)})'

    def rng(self, r):
        j, (g1, g2) = r
        return f'⟨{j}, {self.ge(g1)}, {self.ge(g2)}⟩'

    @staticmethod
    def bool(b):
        return 'true' if b else 'false'

    def step(self, st):
        if st[0] == 'comp':
            return f'.comp {self.bool(st[1])} {self.side(st[2])}'
        if st[0] == 'adv':
            return f'.adv {self.bool(st[1])} {self.ne(st[2])}'
        _, i, mode, y, kind, cs = st
        if mode == 'path':
            return (f'.path {self.bool(i)} {self.aff(y)} {self.btw(cs[0])} {self.side(cs[1])} '
                    f'{self.ne(cs[2])}')
        return f'.{mode} {self.bool(i)} {self.ne(cs[0])}'

    def clash(self, c):
        if c[0] in ('two', 'both'):
            return '.' + c[0]
        if c[0] == 'not':
            return '.nt'
        if c[0] == 'ray':
            name, (g1, g2) = c[1]
            return f'(.ray {self.bool(name == "up")} {self.gt(g1)} {self.ge(g2)})'
        if c[0] == 'pos':
            return f'(.pos {self.gt(c[1])})'
        if c[0] in ('seg', 'segboth', 'notseg'):
            return f'(.{c[0]} {self.btw(c[1])})'
        _, z, ne, b1, b2 = c
        return f'(.segs {self.aff(z)} {self.ne(ne)} {self.btw(b1)} {self.btw(b2)})'

    def tree(self, node, n, ind):
        """n: the number of facts in force"""
        pad = '  ' * ind
        if node[0] == 'contra':
            _, a, b, c = node
            return f'{pad}(.contra {n - 1 - a} {n - 1 - b} {self.clash(c)})'
        if node[0] == 'ask':
            _, col, y, (c, r), kids = node
            subs = '\n'.join(self.tree(kids[k], n + 1, ind + 1) for k in fg.ALL)
            return f'{pad}(.ask {self.bool(col)} {self.aff(y)} {self.ne(c)} {self.rng(r)}\n{subs})'
        steps = '[' + ', '.join(self.step(st) for st in node[1]) + ']'
        if node[0] == 'idle':
            return f'{pad}(.idle {steps} {self.ne(node[3])})'
        _, _, b, s_, t_, (c1, c2, r1, r2), sub = node
        return (f'{pad}(.fly {steps} {self.bool(b)} {self.ne(c1)} {self.ne(c2)} {self.rng(r1)} '
                f'{self.rng(r2)}\n{self.tree(sub, n + 7, ind + 1)})')


def emit_cover(cov, ind, stats):
    pad = '  ' * ind
    if cov[0] == 'leaf':
        em = Emit(cov[2])
        out = f'{pad}(.leaf\n{em.tree(cov[1], cov[3], ind + 1)})'
        stats[0] += 1
        stats[1] += em.ncert
        return out
    _, d, j, pos, zero, neg = cov
    f = f'⟨{Emit.q(d[0])}, {Emit.q(d[1])}, {Emit.q(d[2])}⟩'
    return (f'{pad}(.cut {f}\n{emit_cover(pos, ind + 1, stats)}\n{emit_cover(zero, ind + 1, stats)}\n'
            f'{emit_cover(neg, ind + 1, stats)})')


LEAN_HEAD = """import RegularLights.FlightGameCheck

/-!
# The flight game: the proof trees

Generated by `proof/flight_cert.py --lean`. Do not edit.

For each family of hypotheses and each of its regions of parameters, a cover
(`FG.Cover`), and the statement that the checker of `FlightGameCheck.lean`
accepts it. The kernel runs the checker.
-/

namespace RegularLights

namespace FG

namespace Cert

"""


def lean_job(j):
    sys.setrecursionlimit(200000)
    name, build, regions = fg.FAMILIES[j]
    cv = Cover(j)
    cv.verbose = False
    out = []
    stats = [0, 0]
    for r, reg in enumerate(regions()):
        S, C = reg.params['s'], reg.params.get('c', F(0))
        gam = '[' + ', '.join(f'⟨{Emit.q(c[0])}, {Emit.q(c[1])}, {Emit.q(c[2])}⟩' for c in reg.cons) + ']'
        e = Emit([])
        cov = cv.cover(reg)
        out.append(f'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n'
                   f'/-- {name}: region {r}. -/\ndef cov{j}_{r} : Cover :=\n{emit_cover(cov, 1, stats)}\n\n'
                   f'set_option maxRecDepth 100000 in\n'
                   f'theorem cov{j}_{r}_ok :\n    checkCover {j} {e.aff(S)} {e.aff(C)} {gam} cov{j}_{r} = true := by\n'
                   f'  decide +kernel\n')
    return j, '\n'.join(out), stats, cv.nodes


def write_lean(path, procs):
    with mp.Pool(procs) as pool:
        res = sorted(pool.map(lean_job, range(len(fg.FAMILIES))))
    with open(path, 'w') as fh:
        fh.write(LEAN_HEAD)
        fh.write('\n'.join(r[1] for r in res))
        fh.write('\nend Cert\n\nend FG\n\nend RegularLights\n')
    print(f'{path}: {sum(r[2][0] for r in res)} trees, {sum(r[3] for r in res)} nodes, '
          f'{sum(r[2][1] for r in res)} certificates of comparisons')


def family_job(j):
    sys.setrecursionlimit(200000)
    import threading
    threading.stack_size(512 * 1024 * 1024)
    out = []
    th = threading.Thread(target=lambda: out.append(family_work(j)))
    th.start()
    th.join()
    return out[0]


def family_work(j):
    name, build, regions = fg.FAMILIES[j]
    cv = Cover(j)
    t0 = time.time()
    covers = [cv.cover(reg) for reg in regions()]
    return (name, cv.leaves, cv.cuts, cv.absurd, cv.searches, cv.nodes, cv.tleaves, cv.looks,
            cv.cmps, cv.biggest, time.time() - t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--only', type=int, default=None)
    ap.add_argument('--lean', default=None, help='write the Lean file of proof trees')
    a = ap.parse_args()
    if a.lean:
        write_lean(a.lean, a.procs)
        return
    fams = range(len(fg.FAMILIES)) if a.only is None else [a.only]
    tot = [0] * 9
    with mp.Pool(a.procs) as pool:
        for res in pool.imap(family_job, fams):
            name, vals, dt = res[0], res[1:10], res[10]
            print(f'{name:36} regions {vals[0]:>5}  cuts {vals[1]:>5}  empty {vals[2]:>5}  '
                  f'searches {vals[3]:>4}  nodes {vals[4]:>7}  leaves {vals[5]:>7}  '
                  f'Looks {vals[6]:>7}  comparisons {vals[7]:>8}  biggest {vals[8]:>5}  '
                  f'[{dt:.0f}s]', flush=True)
            for k in range(8):
                tot[k] += vals[k]
            tot[8] = max(tot[8], vals[8])
    print(f'{"all":36} regions {tot[0]:>5}  cuts {tot[1]:>5}  empty {tot[2]:>5}  searches '
          f'{tot[3]:>4}  nodes {tot[4]:>7}  leaves {tot[5]:>7}  Looks {tot[6]:>7}  '
          f'comparisons {tot[7]:>8}  biggest {tot[8]:>5}')


if __name__ == '__main__':
    main()
