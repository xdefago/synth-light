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
whose entries all flip, are not written there: their trees are too large for the kernel.
With `--short` they are written as bytes, for the machine of
`lean/RegularLights/FlightFreeDecode.lean`, in `FlightFreeShortAF.lean` and
`FlightFreeShortNT.lean` (the entries of the other side all flip, or that side has no
trap). Each file has one tree for the starts below the landing coordinate and one for the
starts above it, put together from the eight parts of `flight_free.py --split` by cuts on
the start. Lean runs the checker on the decoded trees with `native_decide`.

Run:  python3 proof/flight_free_lean.py --lean lean/RegularLights/FlightFreeCert.lean
      python3 proof/flight_free_lean.py --short lean/RegularLights/FlightFreeShort
          [--cache DIR]     keeps the sixteen trees of the search in DIR, or reads them there
          [--other AF]      one of the two files only

Results. --lean: twelve trees, 9 132 nodes, 65 215 certificates, 2.8 MB (two minutes on 8
cores); the kernel checks them in four minutes (`lake build`). --short: four trees,
444 000 nodes, 5.3 million certificates, 4.3 MB of bytes, 8.7 MB of Lean (the search takes 45
minutes on 8 cores, the writing 25 more); Lean checks each file in a minute.
"""
import argparse
import itertools
import multiprocessing as mp
import os
import pickle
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


# ------------------------------------------------------------ trees written as bytes
# A tree with 100 000 nodes is too long for Lean to read as a term. `Compact` writes it as
# a program for the machine of `lean/RegularLights/FlightFreeDecode.lean`: one instruction
# for each value (a number, then the numbers that follow it; its other arguments are on the
# stack), `store` after a value that is used again and `load` where it is.
TOK = re.compile(r'[()\[\]⟨⟩,]|[^\s()\[\]⟨⟩,]+')
CLOSE = {'(': ')', '[': ']', '⟨': '⟩'}
STORE, LOAD = 42, 43


def parse(text):
    """a Lean term as nested lists: [bracket, item, ...]; an item is the list of the terms
    between two commas, and a term is a string or a nested list"""
    stack = [['top', []]]
    for t in TOK.findall(text):
        if t in CLOSE:
            new = [t, []]
            stack[-1][-1].append(new)
            stack.append(new)
        elif t in (')', ']', '⟩'):
            node = stack.pop()
            if CLOSE[node[0]] != t:
                raise Fail('brackets')
        elif t == ',':
            stack[-1].append([])
        else:
            stack[-1][-1].append(t)
    if len(stack) != 1:
        raise Fail('brackets')
    return stack[0][1][0]


def varint(n):
    """base 128, the least significant digit first; every digit but the last has 128 added"""
    out = []
    while n >= 128:
        out.append(128 + n % 128)
        n //= 128
    out.append(n)
    return out


def ratcode(text):
    x = F(text)
    a = 2 * x.numerator if x.numerator >= 0 else -2 * x.numerator - 1
    return varint(a) + varint(x.denominator)


def flag(text):
    return [1 if text == 'true' else 0]


class Enc:
    """the values of a tree, each one once: (instruction, numbers, arguments)"""

    def __init__(self):
        self.ids = {}
        self.objs = []

    def mk(self, op, imm=(), kids=()):
        key = (op, tuple(imm), tuple(kids))
        i = self.ids.get(key)
        if i is None:
            i = self.ids[key] = len(self.objs)
            self.objs.append(key)
        return i

    @staticmethod
    def app(x):
        """(head, arguments) of a term"""
        if isinstance(x, str):
            return x, []
        if x[0] != '(' or len(x) != 2:
            raise Fail('not an application')
        return x[1][0], x[1][1:]

    def terms(self, x):
        items = [it for it in x[1:] if it]
        out = varint(len(items))
        for (tup,) in items:
            out += varint(int(tup[1][0])) + ratcode(tup[2][0])
        return out

    def aff(self, x):
        return self.mk(2, self.terms(x))

    def pc(self, x):
        return self.mk(1, ratcode(x[1][0]) + self.terms(x[2][0]))

    def ne(self, x):
        h, a = self.app(x)
        return self.mk({'.pos': 3, '.neg': 4}[h], (), [self.pc(a[0])])

    def ge(self, x):
        h, a = self.app(x)
        return self.mk(5) if h == '.zero' else self.mk(6, (), [self.pc(a[0])])

    def btw(self, x):
        h, a = self.app(x)
        return self.mk({'.up': 7, '.down': 8}[h], (), [self.ge(a[0]), self.ge(a[1])])

    def side(self, x):
        h, a = self.app(x)
        return self.mk({'.apart': 9, '.owes': 10}[h], (), [self.ne(a[0])])

    def rng(self, x):
        return self.mk(11, varint(int(x[1][0])), [self.ge(x[2][0]), self.ge(x[3][0])])

    def step(self, it):
        h, a = it[0], it[1:]
        if h == '.comp':
            return self.mk(12, flag(a[0]), [self.side(a[1])])
        if h in ('.adv', '.old', '.new'):
            return self.mk({'.adv': 13, '.old': 14, '.new': 15}[h], flag(a[0]), [self.ne(a[1])])
        return self.mk(16, flag(a[0]),
                       [self.aff(a[1]), self.btw(a[2]), self.side(a[3]), self.ne(a[4])])

    def steps(self, x):
        kids = [self.step(it) for it in x[1:] if it]
        return self.mk(17, varint(len(kids)), kids)

    def clash(self, x):
        h, a = self.app(x)
        if h == '.two':
            if a[0] == 'none':
                return self.mk(18)
            return self.mk(19, (), [self.ne(self.app(a[0])[1][0])])
        if h == '.both':
            return self.mk(20)
        if h == '.ray':
            return self.mk(21, flag(a[0]), [self.pc(a[1]), self.ge(a[2])])
        if h in ('.pos', '.neg'):
            return self.mk({'.pos': 22, '.neg': 23}[h], (), [self.pc(a[0])])
        if h == '.seg':
            if a[0] == 'none':
                return self.mk(24, (), [self.btw(a[1])])
            return self.mk(25, (), [self.ne(self.app(a[0])[1][0]), self.btw(a[1])])
        if h == '.segboth':
            return self.mk(26, (), [self.btw(a[0])])
        return self.mk(27, (), [self.aff(a[0]), self.ne(a[1]), self.btw(a[2]), self.btw(a[3])])

    @staticmethod
    def place(text):
        """the place of an avoided value: known when the whole tree is written"""
        m = re.fullmatch(r'⟪(\d+):(\d+)⟫', text)
        return ('place', int(m.group(1)), int(m.group(2)))

    def how(self, x):
        h, a = self.app(x)
        if h == '.pure':
            return self.mk(28, [self.place(a[0])])
        return self.mk(29, [self.place(a[0])] + varint(int(a[1])), [self.ne(a[2])])

    def spec(self, it):
        h, a = it[0], it[1:]
        if h == '.pure':
            return self.mk(30, (), [self.aff(a[0])])
        return self.mk(31, flag(a[0]), [self.aff(a[1]), self.aff(a[2])])

    def specs(self, x):
        kids = [self.spec(it) for it in x[1:] if it]
        return self.mk(32, varint(len(kids)), kids)

    def tree(self, x, done):
        """`done`: the subtrees already written, named §0, §1, ... in the term"""
        h, a = self.app(x)

        def T(t):
            return done[int(t[1:])] if isinstance(t, str) and t[0] == '§' else self.tree(t, done)
        if h == '.contra':
            return self.mk(39, varint(int(a[0])) + varint(int(a[1])), [self.clash(a[2])])
        if h == '.cut':
            return self.mk(34, varint(int(a[1])), [self.aff(a[0]), T(a[2]), T(a[3]), T(a[4])])
        if h == '.cutA':
            return self.mk(35, (), [self.aff(a[0]), self.how(a[1]), T(a[2]), T(a[3])])
        if h == '.fly':
            return self.mk(37, flag(a[1]), [self.steps(a[0]), self.ne(a[2]), self.ne(a[3]),
                                            self.rng(a[4]), self.rng(a[5]), T(a[6])])
        if h == '.idle':
            return self.mk(38, (), [self.steps(a[0]), self.ne(a[1])])
        if h == '.ask':
            return self.mk(33, flag(a[0]), [self.aff(a[1]), self.ne(a[2]), self.rng(a[3])]
                           + [T(t) for t in a[4:9]])
        if h == '.gen':
            return self.mk(36, (), [self.aff(a[0]), self.aff(a[1]), self.ne(a[2]), self.rng(a[3]),
                                    self.rng(a[4]), self.specs(a[5]), T(a[6])])
        if h == '.witK':
            return self.mk(40, (), [T(t) for t in a[:4]])
        if h == '.witD':
            return self.mk(41, (), [self.pc(a[0]), self.ne(a[1])] + [T(t) for t in a[2:6]])
        raise Fail(f'unknown node {h}')

    def program(self, root, place):
        """(the bytes, the number of entries of the table, the number of instructions)"""
        objs = self.objs
        imms = []
        for op, imm, kids in objs:
            flat = []
            for x in imm:
                flat += varint(place(x[1], x[2])) if isinstance(x, tuple) else [x]
            imms.append(flat)
        size = [0] * len(objs)              # bytes when written in full
        for i, (op, imm, kids) in enumerate(objs):     # the arguments come before
            size[i] = 1 + len(imms[i]) + sum(size[k] for k in kids)
        uses = [0] * len(objs)
        uses[root] = 1
        todo = [root]
        while todo:
            i = todo.pop()
            for k in objs[i][2]:
                uses[k] += 1
                if uses[k] == 1:
                    todo.append(k)
        slot = {}
        out = []
        count = 0
        todo = [(root, False)]
        while todo:
            i, built = todo.pop()
            if built:
                out.append(objs[i][0])
                out += imms[i]
                count += 1
                if uses[i] > 1 and size[i] > 3:
                    slot[i] = len(slot)
                    out.append(STORE)
                    count += 1
            elif i in slot:
                out.append(LOAD)
                out += varint(slot[i])
                count += 1
            else:
                todo.append((i, True))
                todo.extend((k, False) for k in reversed(objs[i][2]))
        return out, len(slot), count


class Compact(Emit):
    """the trees of `Emit`, as programs: each node is read back from the Lean term that
    `Emit` writes for it, in which the subtrees already written are replaced by names"""

    def __init__(self, nt, seed=3):
        super().__init__(nt, seed)
        self.enc = Enc()
        self.frames = [[]]

    def tree(self, node, cx, ind):
        self.frames.append([])
        text = super().tree(node, cx, 0)
        kids = self.frames.pop()
        if kids:
            head = text[:len(text) - sum(n for n, _ in kids) - len(kids)]
            head += ' '.join(f'§{k}' for k in range(len(kids))) + ')'
        else:
            head = text
        i = self.enc.tree(parse(head), [k for _, k in kids])
        self.frames[-1].append((len(text), i))
        return text

    def program(self):
        (_, root), = self.frames[0]
        place = lambda gid, k: sum(len(self.req[g]) for g in self.stack[gid]) + k
        return self.enc.program(root, place)


def lean_bytes(name, code, per=1024, row=256):
    """the bytes as Lean definitions: numbers of `per` bytes, `row` of them in a list"""
    code = list(code) + [0] * (-len(code) % per)
    nums = ['0x' + bytes(code[i:i + per]).hex() for i in range(0, len(code), per)]
    parts = []
    for j in range(0, len(nums), row):
        parts.append(f'set_option maxRecDepth 100000 in\ndef {name}_{j // row} : List ℕ := [\n'
                     + ',\n'.join(nums[j:j + row]) + ']\n')
    cat = ' ++ '.join(f'{name}_{j}' for j in range(len(parts)))
    return '\n'.join(parts), cat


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


# ------------------------------------------------------------ the large families
# The landings on an entry that flips with a fraction strictly between 0 and 1, on a side
# whose entries all flip: `flight_free.py` covers them with the starts in eight parts.
SHORT = 'lands on a flip that falls short'
PARTS = ('s < 0', 's = 0', '0 < s < 1/2', 's = 1/2', '1/2 < s < 1', '1 < s < 2', 's = 2', 's > 2')


def short_setup(minus):
    ff.KINDS = ff.FREE
    ff.NOTRAP = (False, minus == 'NT')
    ff.FUNNEL = False
    ff.GENERIC = True
    ff.LEVELS, ff.NGEN, ff.SPLIT = (0,), 2, True


def short_job(args):
    minus, k, cache = args
    fn = os.path.join(cache, f'short_{minus}_{k}.pkl') if cache else ''
    if fn and os.path.exists(fn):
        with open(fn, 'rb') as f:
            return minus, k, pickle.load(f)
    sys.setrecursionlimit(1000000)
    threading.stack_size(1024 * 1024 * 1024)
    out = []

    def work():
        short_setup(minus)
        ff.VID = itertools.count(100)
        fam, = [x for x in ff.families('AF', minus, False, False) if x[0] == f'{SHORT}; {PARTS[k]}']
        name, S, facts, cons, special = fam
        st = ff.Stats(10)
        rank = {v: i for i, v in enumerate(sorted({v for g in cons for v in g if v}))}
        reg = ff.Region(cons, ff.interior(cons, st.rng), None, (rank, frozenset(), {}, {}))
        tree = ff.cover(S, facts, reg, special, st, 0)
        ok = not st.holds and ff.verify(tree, S, facts, reg, special)[3] == 0
        out.append(tree if ok else None)
        if fn and ok:
            with open(fn, 'wb') as f:
                pickle.dump(tree, f, protocol=4)
    th = threading.Thread(target=work)
    th.start()
    th.join()
    return minus, k, out[0]


def short_trees(procs, cache, sides):
    jobs = [(minus, k, cache) for minus in sides for k in range(len(PARTS))]
    jobs.sort(key=lambda j: j[1] not in (0, 2))        # the long ones first
    trees = {}
    with mp.Pool(procs) as pool:
        for minus, k, tree in pool.imap_unordered(short_job, jobs):
            if tree is None:
                raise Fail(f'no tree for (AF,{minus}) {SHORT}; {PARTS[k]}')
            trees[(minus, PARTS[k])] = tree
    return trees


def assemble_short(T, part):
    """one tree for the starts s < 1, one for s > 1: the parts under cuts on s"""
    def cut(c, plus, minus, zero):
        return ('cut', fkey(fadd(ff.SF, fconst(c), -1)), 1, {1: T[plus], -1: T[minus], 0: T[zero]})
    if part == 's < 1':
        T = dict(T, inner=cut(F(1, 2), '1/2 < s < 1', '0 < s < 1/2', 's = 1/2'))
        return cut(0, 'inner', 's < 0', 's = 0')
    return cut(2, 's > 2', '1 < s < 2', 's = 2')


SHORT_HEAD = """import RegularLights.FlightFreeDecode

/-!
# The flight game with every fraction: the landings on a flip that falls short

Generated by `proof/flight_free_lean.py --short`. Do not edit.

The flights that land on an entry that flips with a fraction strictly between
`0` and `1`, on a side whose entries all flip; the entries of the other side
%s. For the starts below the landing coordinate and
for those above it, a proof tree written as bytes (`FlightFreeDecode.lean`)
and the statement that the checker of `FlightFreeCheck.lean` accepts the tree
that `decode` builds from them.

These trees are too large for the kernel, which needs about 15 ms and 4 MB
for each node. The two statements are proved by `native_decide`: the checker
is compiled and run. They depend on the axioms `Lean.ofReduceBool` and
`Lean.trustCompiler`, and so does what is deduced from them
(`FlightFreeAll.lean`).
-/

namespace RegularLights

namespace FF

namespace Short

"""


def short_root_job(args):
    minus, part, T = args
    sys.setrecursionlimit(1000000)
    threading.stack_size(1024 * 1024 * 1024)
    out = []

    def work():
        side = ([('neg', B), ('neg', W)] if minus == 'AF' else []) + [('pos', B), ('pos', W)]
        scons = [fadd(ONE, ff.SF, -1)] if part == 's < 1' else [fadd(ff.SF, ONE, -1)]
        em = Compact((False, minus == 'NT'))
        ren = {1: 1, 3: 2}                 # the start, the displacement of the landing entry
        G = scons + strictly(True, 3, {}, ONE)
        Phi = [('ent', W, ONEK, True, fkey(var(3)))] + side
        em.tree(assemble_short(T, part), Cx(3, ren, dict(ff.SF), Reg(list(G), em.rng), Phi, {}, []), 0)
        code, slots, count = em.program()
        depth = max(1, (max(slots, 1) - 1).bit_length())
        ident = f'af_{minus.lower()}_{"lt" if part == "s < 1" else "gt"}'
        defs, cat = lean_bytes(ident, code)
        gam = '[' + ', '.join(em.aff(g, ren) for g in G) + ']'
        phi = ', '.join(f'.ent {bl(f[1])} {em.aff(f[2], ren)} {bl(f[3])} {em.aff(f[4], ren)}'
                        if f[0] == 'ent' else f'.{f[0]} {bl(f[1])}' for f in Phi)
        text = (defs + f'\n/-- Sides (AF, {minus}), {part}: the program. -/\n'
                f'def {ident} : List ℕ :=\n  {cat}\n\n'
                f'theorem {ident}_ok :\n    checkTree (false, {bl(minus == "NT")}) 3 [(1, 1)] {gam}\n'
                f'      [{phi}] []\n      (decode {depth} {ident}) = true := by\n  native_decide\n')
        out.append((minus, ident, text, em.nodes, em.certs, len(code), count, slots))
    th = threading.Thread(target=work)
    th.start()
    th.join()
    return out[0]


def write_short(prefix, procs, cache, sides):
    t0 = time.time()
    trees = short_trees(procs, cache, sides)
    print(f'{len(trees)} trees of the large families  [{time.time() - t0:.0f}s]', flush=True)
    jobs = [(minus, part, {p: t for (m, p), t in trees.items() if m == minus})
            for minus in sides for part in ('s < 1', 's > 1')]
    texts = {minus: [] for minus in sides}
    tot = [0, 0, 0]
    with mp.Pool(min(procs, len(jobs))) as pool:
        for minus, ident, text, nodes, certs, nbytes, count, slots in pool.imap(short_root_job, jobs):
            print(f'{ident:10} nodes {nodes:>7}  certificates {certs:>8}  bytes {nbytes:>8}  '
                  f'instructions {count:>7}  table {slots:>6}  [{time.time() - t0:.0f}s]', flush=True)
            texts[minus].append(text)
            tot = [x + y for x, y in zip(tot, (nodes, certs, nbytes))]
    print(f'all: {tot[0]} nodes, {tot[1]} certificates, {tot[2]} bytes  [{time.time() - t0:.0f}s]')
    for minus in sides:
        what = 'all flip too' if minus == 'AF' else 'have no trap'
        fn = f'{prefix}{minus}.lean'
        with open(fn, 'w') as f:
            f.write(SHORT_HEAD % what + '\n'.join(texts[minus])
                    + '\nend Short\n\nend FF\n\nend RegularLights\n')
        print(f'written: {fn}')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lean', default='', help='the Lean file to write')
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--sides', default='', help='e.g. NT,NT')
    ap.add_argument('--short', default='',
                    help='write the large families: the Lean files <this>AF.lean and <this>NT.lean')
    ap.add_argument('--cache', default='',
                    help='a directory where the trees of the large families are kept')
    ap.add_argument('--other', default='AF,NT', help='with --short: the cases for the other side')
    a = ap.parse_args()
    if a.short:
        write_short(a.short, a.procs, a.cache, a.other.split(','))
        return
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
