#!/usr/bin/env python3
"""The proof trees of `flight_free.py --countable`, written for Lean.

`lean/RegularLights/FlightFreeCheck.lean` defines proof trees for the flight game with
every fraction, and a checker that the Lean kernel can run. This script writes trees for
it, in `lean/RegularLights/FlightFreeCert.lean`.

The families of starts of `flight_free.py` are put together into one tree for each case of
the two sides and each part of the starts: the tree begins with the cases on the entries at
1 and at 1/2, and has a family below each case. Two cases rest on a hypothesis that is not
an entry, and are nodes of their own:

  witK   the side of the landing coordinate has no trap, so when there is a bad pair at 1
         and both colours reach at 1/2, some colour keeps at a coordinate c in (0, 1/2);
  witD   there is a trap at 1 and the flight is not doomed, so its colour does not flip in
         place at some coordinate of its path.

Every comparison of a tree comes with a certificate: the multipliers that write the form
as a nonnegative combination of the forms of the region, which the simplex of
`flight_free.py` returns. The variables are numbered in the order in which a branch
introduces them, and the lists of forms and of facts are kept exactly as the Lean checker
keeps them, so that the certificates name the right forms.

The landings on an entry that flips with a fraction strictly between 0 and 1, on a side
whose entries all flip, are not written: their trees are too large (340 000 nodes).

Run:  python3 proof/flight_free_lean.py --lean lean/RegularLights/FlightFreeCert.lean

Result: twelve trees, 9 132 nodes, 65 215 certificates, 2.8 MB (two minutes on 8 cores).
The kernel checks them in four minutes (`lake build`).
"""
import argparse
import itertools
import multiprocessing as mp
import os
import random
import re
import sys
import threading
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import flight_free as ff
from flight_free import W, B, I, P, M, Fail, fadd, fscale, fconst, fkey, fval, fsubst

ONE = fconst(1)
HALF = fconst(F(1, 2))
ONEK = fkey(ONE)
HALFK = fkey(HALF)
CONTRA = ('contra',)
DUMMY = '(.contra 0 0 .both)'
KIDS = ('F', 'FS', 'FO', 'K', 'KO')


def q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'


def bl(b):
    return 'true' if b else 'false'


def var(v):
    return {v: F(1)}


def strictly(up, v, a, b):
    """the two forms that put the variable v strictly between a and b"""
    x = var(v)
    return [fadd(x, a, -1), fadd(b, x, -1)] if up else [fadd(a, x, -1), fadd(x, b, -1)]


def subst_fact(f, j, rep):
    ks = lambda k: fkey(fsubst(dict(k), j, rep))
    if f[0] == 'ent':
        return ('ent', f[1], ks(f[2]), f[3], ks(f[4]))
    if f[0] == 'ray':
        return ('ray', f[1], ks(f[2]))
    if f[0] == 'seg':
        return ('seg', f[1], ks(f[2]), ks(f[3]))
    return f


def fly_facts(col, s, t):
    """as `flyFacts` of the Lean checker, the most recent first"""
    h = fscale(t, F(1, 2))
    sk, tk, hk = fkey(s), fkey(t), fkey(h)
    return [('seg', col, sk, tk), ('ray', 1 - col, hk), ('ray', col, hk),
            ('ent', 1 - col, hk, True, hk), ('ent', col, hk, True, hk),
            ('ent', 1 - col, tk, True, hk), ('ent', col, tk, True, ())]


class Reg:
    """a region: the forms of the Lean checker, in its order, a point, the certificates"""

    def __init__(self, G, rng, cache=None):
        self.G = G
        self.rng = rng
        self.cache = dict(cache or {})
        try:
            self.pt = ff.interior(G, rng) if G else {}
        except Fail:
            self.pt = None

    def ext(self, more):
        # the certificates found stay valid; a form that was not positive may now be
        return Reg(self.G + more, self.rng, {k: c for k, c in self.cache.items() if c is not None})

    def pos(self, f):
        """a certificate that f > 0 on the region, as a Lean term, or None"""
        k = fkey(f)
        if k in self.cache:
            return self.cache[k]
        out = None
        ok = bool(f)
        if ok and self.pt is not None:
            try:
                ok = fval(f, self.pt) > 0
            except KeyError:
                pass
        if ok:
            cert = ff.farkas_cert(self.G, f)
            if cert is not None:
                c0, terms = cert
                out = f'⟨{q(c0)}, [' + ', '.join(f'({i}, {q(l)})' for i, l in terms) + ']⟩'
        self.cache[k] = out
        return out


class Cx:
    """what the Lean checker has at a node: the number of variables, their names, the
    start, the region, the facts (the most recent first), the generic points in scope"""

    def __init__(self, n, ren, S, reg, Phi, gens, gstack):
        self.n, self.ren, self.S, self.reg, self.Phi = n, ren, S, reg, Phi
        self.gens, self.gstack = gens, gstack

    def child(self, **kw):
        d = dict(n=self.n, ren=self.ren, S=self.S, reg=self.reg, Phi=self.Phi, gens=self.gens,
                 gstack=self.gstack)
        d.update(kw)
        return Cx(**d)


class Emit:
    def __init__(self, nt, seed=3):
        self.nt = nt
        self.rng = random.Random(seed)
        self.gid = itertools.count()
        self.req = {}             # generic point -> the values that it must avoid
        self.stack = {}           # generic point -> those introduced above it
        self.spec = {}
        self.nodes = self.certs = 0

    # forms ---------------------------------------------------------------
    def aff(self, f, ren):
        if isinstance(f, tuple):
            f = dict(f)
        terms = sorted(((ren[v] if v else 0), c) for v, c in f.items())
        return '[' + ', '.join(f'({i}, {q(c)})' for i, c in terms) + ']'

    # certificates --------------------------------------------------------
    def gt(self, reg, f):
        c = reg.pos(f)
        if c is None:
            raise Fail('not positive')
        self.certs += 1
        return c

    def ne(self, reg, f):
        """(certificate, the form is positive)"""
        c = reg.pos(f)
        if c is not None:
            self.certs += 1
            return f'(.pos {c})', True
        c = reg.pos(fscale(f, -1))
        if c is not None:
            self.certs += 1
            return f'(.neg {c})', False
        raise Fail('no sign')

    def ge(self, reg, f):
        if not f:
            return '.zero'
        return f'(.pos {self.gt(reg, f)})'

    def btw(self, reg, a, p, b):
        for name, f1, f2 in (('up', fadd(p, a, -1), fadd(b, p, -1)),
                             ('down', fadd(a, p, -1), fadd(p, b, -1))):
            try:
                return f'(.{name} {self.ge(reg, f1)} {self.ge(reg, f2)})'
            except Fail:
                pass
        raise Fail('not between')

    def side(self, reg, f1, f2, owes):
        try:
            return f'(.apart {self.ne(reg, f1)[0]})'
        except Fail:
            if not owes:
                raise
        return f'(.owes {self.ne(reg, f2)[0]})'

    def rng_cert(self, cx, y):
        S = cx.S
        forms = (ONE, S, fscale(S, -1), fadd(S, ONE, -1), fadd(ONE, S, -1))
        for sel, m in enumerate(forms):
            try:
                return f'⟨{sel}, {self.ge(cx.reg, fadd(m, y, -1))}, {self.ge(cx.reg, fadd(m, y))}⟩'
            except Fail:
                pass
        raise Fail('out of range')

    # the table -----------------------------------------------------------
    @staticmethod
    def lookup(Phi, col, yk):
        for f in Phi:
            if f[0] == 'ent' and f[1] == col and f[2] == yk:
                return f[3], dict(f[4])
        raise Fail('no entry')

    # paths ---------------------------------------------------------------
    def run(self, cx, path):
        reg = cx.reg
        rob = [({}, W, W, {}, I), (cx.S, W, W, ONE, M)]
        done = [False, False]
        out = []
        for step in path:
            if step[0] == 'comp':
                i = step[1]
                me, ot = rob[i], rob[1 - i]
                sd = self.side(reg, fadd(me[3], ot[0], -1), fadd(ot[3], ot[0], -1), ot[4] != I)
                out.append(f'.comp {bl(i)} {sd}')
                rob[i] = (me[3], me[2], me[2], me[3], I)
                done[i] = True
            elif step[0] == 'adv':
                j = step[1]
                r = rob[j]
                out.append(f'.adv {bl(j)} {self.ne(reg, fadd(r[3], r[0], -1))[0]}')
                rob[j] = (r[0], r[2], r[2], r[3], M)
            else:
                _, i, mode, ykey = step
                me, ot = rob[i], rob[1 - i]
                qq = me[0]
                if mode in ('old', 'new'):
                    p = ot[0]
                    out.append(f'.{mode} {bl(i)} {self.ne(reg, fadd(p, qq, -1))[0]}')
                else:
                    y = dict(ykey)
                    p = fadd(qq, y, 1 if i == 0 else -1)
                    bt = self.btw(reg, ot[0], p, ot[3])
                    sd = self.side(reg, fadd(qq, ot[0], -1), fadd(ot[3], ot[0], -1), True)
                    c = self.ne(reg, fadd(p, qq, -1))[0]
                    out.append(f'.path {bl(i)} {self.aff(y, cx.ren)} {bt} {sd} {c}')
                yy = fadd(p, qq, -1) if i == 0 else fadd(qq, p, -1)
                flip, d = self.lookup(cx.Phi, me[1], fkey(yy))
                rob[i] = (qq, me[1], me[1] ^ flip, fadd(qq, d, 1 if i == 0 else -1), P)
        return '[' + ', '.join(out) + ']', rob, done

    # contradictions ------------------------------------------------------
    def clash(self, cx, fa, fb):
        reg = cx.reg
        ta, tb = fa[0], fb[0]
        if ta == 'seg' and tb == 'seg' and fa[1] != fb[1]:
            for z in (fa[2], fa[3], fb[2], fb[3]):
                zd = dict(z)
                try:
                    c = self.ne(reg, zd)[0]
                    b1 = self.btw(reg, dict(fa[2]), zd, dict(fa[3]))
                    b2 = self.btw(reg, dict(fb[2]), zd, dict(fb[3]))
                    return f'(.segs {self.aff(zd, cx.ren)} {c} {b1} {b2})'
                except Fail:
                    pass
            raise Fail('no clash')
        if ta != 'ent':
            raise Fail('no clash')
        col, yk, flip, dk = fa[1:]
        y = dict(yk)
        if tb == 'ent':
            if fb[2] != yk:
                raise Fail('no clash')
            if fb[1] == col:
                if fb[3] != flip:
                    return '(.two none)'
                if fb[4] != dk:
                    c = self.ne(reg, fadd(dict(dk), dict(fb[4]), -1))[0]
                    return f'(.two (some {c}))'
            elif flip and fb[3] and not dk and not fb[4]:
                return '.both'
            raise Fail('no clash')
        if tb == 'ray' and fb[1] == col and not flip:
            h = dict(fb[2])
            try:
                return f'(.ray true {self.gt(reg, y)} {self.ge(reg, fadd(h, y, -1))})'
            except Fail:
                return (f'(.ray false {self.gt(reg, fscale(y, -1))} '
                        f'{self.ge(reg, fadd(y, h, -1))})')
        if tb == 'pos' and fb[1] == col and not flip:
            return f'(.pos {self.gt(reg, y)})'
        if tb == 'neg' and fb[1] == col and not flip:
            return f'(.neg {self.gt(reg, fscale(y, -1))})'
        if tb == 'seg':
            if fb[1] == col:
                if flip and not dk:
                    raise Fail('no clash')
                bt = self.btw(reg, dict(fb[2]), y, dict(fb[3]))
                if not flip:
                    return f'(.seg none {bt})'
                return f'(.seg (some {self.ne(reg, dict(dk))[0]}) {bt})'
            if flip and not dk:
                return f'(.segboth {self.btw(reg, dict(fb[2]), y, dict(fb[3]))})'
        raise Fail('no clash')

    def contra(self, cx):
        Phi = cx.Phi
        n = len(Phi)
        for recent in (True, False):
            for a in range(n):
                for b in range(n):
                    if a == b or (a >= 8 and b >= 8) == recent:
                        continue
                    try:
                        return f'(.contra {a} {b} {self.clash(cx, Phi[a], Phi[b])})'
                    except Fail:
                        pass
        raise Fail('no contradiction')

    # generic points ------------------------------------------------------
    def request(self, gid, entry):
        lst = self.req[gid]
        if entry not in lst:
            lst.append(entry)
        return f'⟪{gid}:{lst.index(entry)}⟫'

    def how(self, cx, f):
        """why the form cannot vanish"""
        vs = [v for v in f if v]
        ren = cx.ren
        for v in vs:
            if v in cx.gens and all(ren[w] < ren[v] for w in vs if w != v):
                val = fadd(var(v), fscale(f, 1 / f[v]), -1)
                return f'(.pure {self.request(cx.gens[v], ("pure", fkey(val)))})'
        for v in vs:
            for qi, fact in enumerate(cx.Phi):
                if fact[0] != 'ent' or fact[4] != ((v, F(1)),):
                    continue
                y = dict(fact[2])
                ths = [w for w in y if w in cx.gens]
                if not ths:
                    continue
                th = max(ths, key=lambda w: ren[w])
                if th in f or not all(ren[w] < ren[th] for w in y if w and w != th):
                    continue
                if not all(ren[w] < ren[th] for w in vs if w != v):
                    continue
                val = fadd(var(v), fscale(f, 1 / f[v]), -1)
                idx = self.request(cx.gens[th], ('disp', fact[1], fact[2], fkey(val)))
                return f'(.disp {idx} {qi} {self.ne(cx.reg, var(v))[0]})'
        raise Fail('a cut without its zero part, and no reason for it')

    # trees ---------------------------------------------------------------
    def tree(self, node, cx, ind):
        pad = '  ' * ind
        kind = node[0]
        self.nodes += 1
        reg = cx.reg
        if kind == 'hold':
            raise Fail('a tree that is not complete')
        if kind == 'contra':
            return pad + self.contra(cx)
        if kind == 'idle':
            steps, rob, done = self.run(cx, node[1])
            c = self.ne(reg, fadd(rob[1][0], rob[0][0], -1))[0]
            return f'{pad}(.idle {steps} {c})'
        if kind == 'ask':
            _, col, ykey, v, kids = node
            y = dict(ykey)
            c, up = self.ne(reg, y)
            r = self.rng_cert(cx, y)
            subs = []
            for kd in KIDS:
                if kd in ('F', 'K'):
                    cx2 = cx.child(n=cx.n + 1, ren={**cx.ren, v: cx.n},
                                   reg=reg.ext(strictly(up, v, {}, y)),
                                   Phi=[('ent', col, ykey, kd == 'F', fkey(var(v)))] + cx.Phi)
                else:
                    d = () if kd == 'FS' else ykey
                    cx2 = cx.child(Phi=[('ent', col, ykey, kd != 'KO', d)] + cx.Phi)
                subs.append(self.tree(kids.get(kd, CONTRA), cx2, ind + 1))
            return (f'{pad}(.ask {bl(col)} {self.aff(y, cx.ren)} {c} {r}\n' + '\n'.join(subs) + ')')
        if kind == 'cut':
            _, fk, j, parts = node
            f = dict(fk)
            p = self.tree(parts[1], cx.child(reg=reg.ext([f])), ind + 1)
            ng = self.tree(parts[-1], cx.child(reg=reg.ext([fscale(f, -1)])), ind + 1)
            if 0 not in parts:
                return f'{pad}(.cutA {self.aff(f, cx.ren)} {self.how(cx, f)}\n{p}\n{ng})'
            rep = fscale({v: c for v, c in f.items() if v != j}, -1 / f[j])
            G0 = [g for g in (fsubst(g, j, rep) for g in reg.G) if any(v for v in g)]
            cx0 = cx.child(S=fsubst(cx.S, j, rep), reg=Reg(G0, self.rng),
                           Phi=[subst_fact(x, j, rep) for x in cx.Phi])
            z = self.tree(parts[0], cx0, ind + 1)
            return f'{pad}(.cut {self.aff(f, cx.ren)} {cx.ren[j]}\n{p}\n{ng}\n{z})'
        if kind == 'gen':
            _, th, yak, ybk, ph, child = node
            ya, yb = dict(yak), dict(ybk)
            c, up = self.ne(reg, fadd(yb, ya, -1))
            r1, r2 = self.rng_cert(cx, ya), self.rng_cert(cx, yb)
            gid = next(self.gid)
            self.req[gid] = []
            self.stack[gid] = list(cx.gstack)
            ren2 = {**cx.ren, th: cx.n}
            cx2 = cx.child(n=cx.n + 1, ren=ren2, reg=reg.ext(strictly(up, th, ya, yb)),
                           gens={**cx.gens, th: gid}, gstack=cx.gstack + [gid])
            sub = self.tree(child, cx2, ind + 1)
            specs = []
            for e in self.req[gid]:
                if e[0] == 'pure':
                    specs.append(f'.pure {self.aff(e[1], ren2)}')
                else:
                    specs.append(f'.disp {bl(e[1])} {self.aff(e[2], ren2)} {self.aff(e[3], ren2)}')
            return (f'{pad}(.gen {self.aff(ya, cx.ren)} {self.aff(yb, cx.ren)} {c} {r1} {r2} '
                    f'[{", ".join(specs)}]\n{sub})')
        if kind == 'fly':
            _, path, b, kids = node
            steps, rob, done = self.run(cx, path)
            ra, rb = rob[1 - b], rob[b]
            if b == 0:
                s, t = fadd(ra[0], rb[0], -1), fadd(ra[0], rb[3], -1)
            else:
                s, t = fadd(rb[0], ra[0], -1), fadd(rb[3], ra[0], -1)
            c1, up = self.ne(reg, t)
            c2 = self.ne(reg, fadd(s, t, -1))[0]
            r1, r2 = self.rng_cert(cx, s), self.rng_cert(cx, t)
            if self.nt[0 if up else 1]:
                child = '  ' * (ind + 1) + DUMMY
            else:
                child = self.tree(kids.get('T', CONTRA),
                                  cx.child(Phi=fly_facts(ra[1], s, t) + cx.Phi), ind + 1)
            return f'{pad}(.fly {steps} {bl(b)} {c1} {c2} {r1} {r2}\n{child})'
        if kind == 'witK':
            # the variables 2 (the coordinate) and 3 (a displacement) of the families
            kids = node[1]
            n = cx.n
            reg1 = reg.ext(strictly(True, 2, {}, HALF))
            reg2 = reg1.ext(strictly(True, 3, {}, var(2)))
            ck = fkey(var(2))
            subs = []
            for col in (W, B):
                cxk = cx.child(n=n + 2, ren={**cx.ren, 2: n, 3: n + 1}, reg=reg2,
                               Phi=[('ent', col, ck, False, fkey(var(3)))] + cx.Phi)
                cxo = cx.child(n=n + 1, ren={**cx.ren, 2: n}, reg=reg1,
                               Phi=[('ent', col, ck, False, ck)] + cx.Phi)
                subs.append(self.tree(kids[(col, 'K')], cxk, ind + 1))
                subs.append(self.tree(kids[(col, 'KO')], cxo, ind + 1))
            return f'{pad}(.witK\n' + '\n'.join(subs) + ')'
        if kind == 'witD':
            kids = node[1]
            n = cx.n
            S = cx.S
            Sk = fkey(S)
            cs = self.gt(reg, S)
            c1, up = self.ne(reg, fadd(ONE, S, -1))
            sf = self.tree(kids[('S', 'F')],
                           cx.child(n=n + 1, ren={**cx.ren, 3: n}, reg=reg.ext(strictly(True, 3, {}, S)),
                                    Phi=[('ent', W, Sk, True, fkey(var(3)))] + cx.Phi), ind + 1)
            sfo = self.tree(kids[('S', 'FO')],
                            cx.child(Phi=[('ent', W, Sk, True, Sk)] + cx.Phi), ind + 1)
            reg1 = reg.ext(strictly(up, 2, S, ONE))
            ck = fkey(var(2))
            cf = self.tree(kids[('in', 'F')],
                           cx.child(n=n + 2, ren={**cx.ren, 2: n, 3: n + 1},
                                    reg=reg1.ext(strictly(True, 3, {}, var(2))),
                                    Phi=[('ent', W, ck, True, fkey(var(3)))] + cx.Phi), ind + 1)
            cfo = self.tree(kids[('in', 'FO')],
                            cx.child(n=n + 1, ren={**cx.ren, 2: n}, reg=reg1,
                                     Phi=[('ent', W, ck, True, ck)] + cx.Phi), ind + 1)
            return f'{pad}(.witD {cs} {c1}\n{sf}\n{sfo}\n{cf}\n{cfo})'
        raise Fail(f'unknown node {kind}')

    def resolve(self, text):
        """the places of the avoidances in the list of the Lean checker"""
        def base(gid):
            return sum(len(self.req[g]) for g in self.stack[gid])
        return re.sub(r'⟪(\d+):(\d+)⟫', lambda m: str(base(int(m.group(1))) + int(m.group(2))), text)


# ------------------------------------------------------------ the trees of the families
def family_job(args):
    plus, minus, j = args
    sys.setrecursionlimit(200000)
    threading.stack_size(512 * 1024 * 1024)
    out = []

    def work():
        ff.KINDS = ff.FREE
        ff.NOTRAP = (plus == 'NT', minus == 'NT')
        ff.FUNNEL = False
        ff.GENERIC = True
        ff.LEVELS, ff.NGEN, ff.SPLIT = (0, 1, 2), 2, False
        ff.VID = itertools.count(100)
        name, S, facts, cons, special = ff.families(plus, minus, False, False)[j]
        st = ff.Stats(10)
        rank = {v: i for i, v in enumerate(sorted({v for g in cons for v in g if v}))}
        reg = ff.Region(cons, ff.interior(cons, st.rng), None, (rank, frozenset(), {}, {}))
        tree = ff.cover(S, facts, reg, special, st, 0)
        ok = not st.holds and ff.verify(tree, S, facts, reg, special)[3] == 0
        out.append((plus, minus, name, tree if ok else None))
    th = threading.Thread(target=work)
    th.start()
    th.join()
    return out[0]


def big(plus, name):
    """the families that are not written"""
    return plus == 'AF' and 'falls short' in name


def family_trees(procs, sides=''):
    jobs = []
    for plus in ('AF', 'NT'):
        for minus in ('AF', 'NT'):
            if sides and sides != f'{plus},{minus}':
                continue
            for j, fam in enumerate(ff.families(plus, minus, False, False)):
                if not big(plus, fam[0]):
                    jobs.append((plus, minus, j))
    trees = {}
    with mp.Pool(procs) as pool:
        for plus, minus, name, tree in pool.imap_unordered(family_job, jobs):
            if tree is None:
                raise Fail(f'no tree for ({plus},{minus}) {name}')
            trees[(plus, minus, name)] = tree
    return trees


# ------------------------------------------------------------ one tree for each case
def ask(col, y, kids):
    """a case on the entry (col, y); its displacement is the variable 3 of the families"""
    return ('ask', col, fkey(y), 3, kids)


def assemble(T, plus, part):
    """the trees for the part `part` of the starts ('s < 1' or 's > 1'): a list of
    (name, facts given at the root, tree)"""
    def t(name):
        return T[f'{name}; {part}']
    if plus == 'NT':
        wit = ('witK', {(k, lab): t(f'bad pair, both FO at 1/2, {"WB"[k]} is {lab} at c in (0, 1/2)')
                        for k in (W, B) for lab in ('K', 'KO')})
    elif part == 's < 1':
        wd = ('witD', {('S', lab): T[f'trap, W is {lab} at c = s; 1/2 < s < 1'] for lab in ('F', 'FO')}
              | {('in', lab): T[f'trap, W is {lab} at c inside the path; 1/2 < s < c < 1']
                 for lab in ('F', 'FO')})
        wit = ('cut', fkey({1: F(1), 0: F(-1, 2)}), 1,
               {1: wd, -1: T['trap, 1/2 on the path; s < 1/2'], 0: T['trap, 1/2 on the path; s = 1/2']})
    else:
        wit = ('witD', {('S', lab): T[f'trap, W is {lab} at c = s; s > 1'] for lab in ('F', 'FO')}
               | {('in', lab): T[f'trap, W is {lab} at c inside the path; 1 < c < s']
                  for lab in ('F', 'FO')})
    b_half = ask(B, HALF, {**{lab: t(f'bad pair, W is FO and B is {lab} at 1/2')
                              for lab in ('F', 'FS', 'K', 'KO')}, 'FO': wit})
    w_half = ask(W, HALF, {**{lab: t(f'bad pair, W is {lab} at 1/2') for lab in ('F', 'FS', 'K', 'KO')},
                           'FO': b_half})
    b_one = ask(B, ONE, {**{lab: t(f'lands on FS, B is {lab}') for lab in ('K', 'KO', 'FO')},
                         'FS': CONTRA,
                         'F': ('cut', fkey({3: F(1), 0: F(-1, 2)}), 3,
                               {1: t('lands on FS, B flips with more than half'),
                                -1: t('lands on FS, B flips with less than half'), 0: w_half})})
    if plus == 'NT':
        root = ask(W, ONE, {**{lab: t(f'lands on {lab}') for lab in ('K', 'KO', 'FO')},
                            'F': t('lands on a flip that falls short'), 'FS': b_one})
        return [('all', [], root)]
    return [('fs', [('ent', W, ONEK, True, ())], b_one),
            ('fo', [('ent', W, ONEK, True, ONEK)], t('lands on FO'))]


HEAD = """import RegularLights.FlightFreeCheck

/-!
# The flight game with every fraction: the proof trees

Generated by `proof/flight_free_lean.py --lean`. Do not edit.

For each case of the two sides (each has only entries that flip, `af`, or has
no trap, `nt`) and each part of the starts, a proof tree (`FF.Tree`) and the
statement that the checker of `FlightFreeCheck.lean` accepts it. The kernel
runs the checker.
-/

namespace RegularLights

namespace FF

namespace Cert

"""


def root_job(args):
    plus, minus, part, T = args
    sys.setrecursionlimit(200000)
    threading.stack_size(512 * 1024 * 1024)
    out = []

    def work():
        side = []                                   # the most recent first
        if minus == 'AF':
            side += [('neg', B), ('neg', W)]
        if plus == 'AF':
            side += [('pos', B), ('pos', W)]
        scons = [fadd(ONE, ff.SF, -1)] if part == 's < 1' else [fadd(ff.SF, ONE, -1)]
        res = []
        for name, given, tree in assemble(T, plus, part):
            em = Emit((plus == 'NT', minus == 'NT'))
            cx = Cx(2, {1: 1}, dict(ff.SF), Reg(list(scons), em.rng), given + side, {}, [])
            term = em.resolve(em.tree(tree, cx, 1))
            ident = f'{plus.lower()}_{minus.lower()}_{"lt" if part == "s < 1" else "gt"}_{name}'
            ren = {1: 1}
            gam = '[' + ', '.join(em.aff(g, ren) for g in scons) + ']'
            phi = []
            for f in given + side:
                if f[0] == 'ent':
                    phi.append(f'.ent {bl(f[1])} {em.aff(f[2], ren)} {bl(f[3])} {em.aff(f[4], ren)}')
                else:
                    phi.append(f'.{f[0]} {bl(f[1])}')
            nt = f'({bl(plus == "NT")}, {bl(minus == "NT")})'
            ctx = f'{nt} 2 [(1, 1)] {gam} [{", ".join(phi)}] []'
            text = (f'set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 1000000 in\n'
                    f'/-- Sides ({plus}, {minus}), {part}, {name}. -/\ndef {ident} : Tree :=\n{term}\n\n'
                    f'set_option maxRecDepth 1000000 in\n'
                    f'theorem {ident}_ok :\n    checkTree {ctx} {ident} = true := by\n  decide +kernel\n')
            res.append((ident, text, em.nodes, em.certs))
        out.append(res)
    th = threading.Thread(target=work)
    th.start()
    th.join()
    return out[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lean', default='', help='the Lean file to write')
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--sides', default='', help='e.g. NT,NT')
    a = ap.parse_args()
    t0 = time.time()
    trees = family_trees(a.procs, a.sides)
    print(f'{len(trees)} family trees  [{time.time() - t0:.0f}s]', flush=True)
    jobs = []
    for plus in ('AF', 'NT'):
        for minus in ('AF', 'NT'):
            if a.sides and a.sides != f'{plus},{minus}':
                continue
            T = {name: tr for (p, m, name), tr in trees.items() if (p, m) == (plus, minus)}
            for part in ('s < 1', 's > 1'):
                jobs.append((plus, minus, part, T))
    texts = []
    tot = [0, 0]
    with mp.Pool(a.procs) as pool:
        for res in pool.imap(root_job, jobs):
            for ident, text, nodes, certs in res:
                print(f'{ident:24} nodes {nodes:>6}  certificates {certs:>7}', flush=True)
                texts.append(text)
                tot[0] += nodes
                tot[1] += certs
    print(f'all: {tot[0]} nodes, {tot[1]} certificates  [{time.time() - t0:.0f}s]')
    if a.lean:
        with open(a.lean, 'w') as f:
            f.write(HEAD + '\n'.join(texts) + '\nend Cert\n\nend FF\n\nend RegularLights\n')
        print(f'written: {a.lean}')


if __name__ == '__main__':
    main()
