#!/usr/bin/env python3
"""Fixed units, the dyadic lattice: the adversary of LatticeAll.lean, replayed event by event.

`RegularLights.no_rendezvous_of_lattice_moves` (lean/RegularLights/LatticeAll.lean)
proves that an algorithm fails with a common known unit if, at every distance
d / 2^n, both same-colour entries flip and stay (S), halve (H) or reach (O),
unless from some scale on one colour halves and the other reaches, in turn.
This script runs the adversary of that proof on random sequences of moves, in the
direct implementation of the model of fractions_check.py (every Look is checked:
own colour readable, position readable, robots apart; a gathered configuration
stops the run). It is written from the text of the proof, not from the Lean file.

The sequences are ultimately periodic, so that the case of the proof is decided
exactly: a random prefix, then a random period. After each passage the script
checks that the configuration has the form that the proof claims, and after each
turn of a loop that both robots completed a move.

Cases (names of the Lean lemmas)
  sync     a scale at which no colour halves
  one      every walk ends; from each scale where g reaches, the walk of !g ends with g
  two      every walk ends; for each g, the walk of !g from infinitely many such scales ends with !g
  hit      an endless walk that stays infinitely often
  offstay  an endless walk that halves at every scale; the other colour stays infinitely often
  both     the same; the other colour halves and reaches infinitely often
  halve    both colours halve from some scale on
  (alternation: the exception, skipped)

Run:  python3 proof/lattice_all.py                   # 4000 sequences, 12 turns of the loop each
      python3 proof/lattice_all.py 20000 20
      python3 proof/lattice_all.py --all 5           # every period up to 5, no prefix
"""
import collections
import itertools
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, look, step, LOOK, EW, EM

S, H, O = 0, 1, 2
LAM = {S: F(0), H: F(1, 2), O: F(1)}


def x(n):
    return F(1, 2 ** n)


class Seq:
    """moves of the colours 0 and 1 at the scales 0, 1, 2, ...: a prefix, then a period"""

    def __init__(self, pre, per):
        self.pre, self.per = pre, per

    def __call__(self, c, n):
        k = len(self.pre)
        return (self.pre[n] if n < k else self.per[(n - k) % len(self.per)])[c]

    def res(self, n):
        k = len(self.pre)
        return n if n < k else k + (n - k) % len(self.per)

    def table(self, c, y):
        assert y.numerator == 1 and y.denominator & (y.denominator - 1) == 0, 'off the lattice'
        return False, LAM[self(c, y.denominator.bit_length() - 1)]

    def next(self, n, p):
        """the first scale >= n, beyond the prefix, at which p holds (p periodic there)"""
        n = max(n, len(self.pre))
        for s in range(n, n + 2 * len(self.per) + 2):
            if p(s):
                return s
        return None

    def walk(self, b, t):
        """(c, e): where the walk of colour b from scale t reaches; None if it is endless"""
        seen = set()
        while True:
            m = self(b, t)
            if m == O:
                return b, t
            if (b, self.res(t)) in seen:
                return None
            seen.add((b, self.res(t)))
            b, t = 1 - b, t + (m == H)


class Run:
    """The configuration, and its claimed form: ('N', c, t) or ('Z', i, k, c, t, w): robot i idle
    with colour c at distance x(t) from the other, frozen from k to 1-k, which owes the signed
    length w towards robot i."""

    def __init__(self, M, c, t):
        self.M = M
        self.st = (idle(F(0), c), idle(x(t), c))
        self.form = ('N', c, t)
        self.ev = 0
        self.done = set()
        self.check()

    def look(self, i, p):
        self.st = look(self.M.table, self.st, i, p)
        self.ev += 1

    def to(self, i, phase):
        while self.st[i][2] != phase:
            if self.st[i][2] == EM:
                self.done.add(i)
            self.st = step(self.st, i)
            self.ev += 1

    def check(self):
        f = self.form
        if f[0] == 'N':
            a, b = self.st
            assert a[2] == b[2] == LOOK and a[1] == b[1] == f[1] and abs(a[0] - b[0]) == x(f[2]), f
            return
        _, i, k, c, t, w = f
        a, b = self.st[i], self.st[1 - i]
        u = 1 if a[0] > b[0] else -1
        assert a[2] == LOOK and a[1] == c and (a[0] - b[0]) * u == x(t), f
        assert b[2] == EW and b[1] == k and b[3] == 1 - k and (b[4] - b[0]) * u == w, f

    def plen(self, c, n):
        return x(n) * LAM[self.M(c, n)]

    # --- the passages
    def freeze(self, i):
        _, c, t = self.form
        self.look(1 - i, self.st[i][0])
        self.to(1 - i, EW)
        self.form = ('Z', i, c, c, t, self.plen(c, t))
        self.check()

    def walk_to(self, c, t):
        while self.form[3:5] != (c, t):
            _, i, k, b, n, w = self.form
            m = self.M(b, n)
            assert m != O and n <= t, (self.form, c, t)
            self.look(i, self.st[1 - i][0])
            self.to(i, LOOK)
            self.form = ('Z', i, k, 1 - b, n + (m == H), w)
            self.check()

    def release(self):
        _, i, k, c, t, w = self.form
        assert c == 1 - k
        self.to(1 - i, LOOK)
        d = abs(x(t) - w)
        self.form = ('N', c, d.denominator.bit_length() - 1)
        self.check()

    def swap(self):
        _, i, k, c, t, w = self.form
        self.look(i, self.st[1 - i][0])
        self.to(i, EW)
        self.to(1 - i, LOOK)
        d = x(t) - w
        n = abs(d).denominator.bit_length() - 1
        self.form = ('Z', 1 - i, c, 1 - k, n, self.plen(c, t) * (1 if d > 0 else -1))
        self.check()

    def land(self, f):
        _, i, k, c, t, w = self.form
        q = self.st[1 - i][0]
        u = 1 if self.st[i][0] > q else -1
        assert c == k and self.M(c, t) == O and 0 < x(f) <= w
        self.look(i, q)
        self.to(i, LOOK)
        self.to(1 - i, EM)
        self.look(i, q + u * x(f))
        self.to(i, EW)
        self.to(1 - i, LOOK)
        g = w.denominator.bit_length() - 1
        self.form = ('Z', 1 - i, 1 - k, 1 - k, g, self.plen(1 - k, f))
        self.check()

    def cross(self, f):
        _, i, k, c, t, w = self.form
        q, p = self.st[1 - i][0], self.st[i][0]
        u = 1 if p > q else -1
        assert c == k and self.M(c, t) == H and w == x(t) and f > t
        self.look(i, q)
        self.to(i, EW)
        self.to(1 - i, LOOK)
        self.to(i, EM)
        self.look(1 - i, p - u * x(f))
        self.to(1 - i, EW)
        self.to(i, LOOK)
        self.form = ('Z', i, 1 - k, 1 - k, t + 1, self.plen(1 - k, f))
        self.check()


def case(M):
    """the case of the proof, with its colour"""
    P, m = len(M.pre), len(M.per)
    R = range(P, P + m)
    for n in range(P + m):
        if H not in (M(0, n), M(1, n)):
            return 'sync', n
    if all(M.walk(b, t) for b in (0, 1) for t in R):
        for g in (0, 1):
            Og = [t for t in R if M(g, t) == O]
            if Og and all(M.walk(1 - g, t)[0] == g for t in Og):
                return 'one', g
        return 'two', None
    b, t = next((b, t) for b in (0, 1) for t in R if M.walk(b, t) is None)
    c = {}                                         # colours of the endless walk on arrival
    for n in range(t, t + 8 * m + 8):
        c[n] = b
        b = 1 - b if M(b, n) == H else b
    late = range(t + 2 * m, t + 4 * m)             # one period of (c_n, n)
    for k in (0, 1):
        if any(c[n] == k and M(k, n) == S for n in late):
            return 'hit', (k, c, t)
    for k in (0, 1):
        if any(c[n] == 1 - k and M(k, n) == S for n in late):
            return 'offstay', (k, c, t)
    kinds = {M(1 - c[n], n) for n in late}
    if kinds == {H}:
        return 'halve', None
    if kinds == {O}:
        return 'alternation', None
    k = next(c[n] for n in late if M(1 - c[n], n) == H and M(c[n], n + 1) == O)
    return 'both', (k, c, t)


def play(M, turns):
    kind, arg = case(M)
    if kind == 'alternation':
        return kind, 0
    if kind in ('hit', 'offstay', 'both'):
        k, c0, t0 = arg
        per = 2 * len(M.per)

        def col(n):
            return c0[n] if n in c0 else c0[t0 + 2 * len(M.per) + (n - t0) % per]
    if kind == 'sync':
        n = arg
        r = Run(M, 0, n)
        c = 0
        for _ in range(turns):
            r.done.clear()
            for i in (0, 1):
                r.look(i, r.st[1 - i][0])
            for i in (0, 1):
                r.to(i, EM)
            for i in (0, 1):
                r.to(i, LOOK)
            c = 1 - c
            r.form = ('N', c, n)
            r.check()
            assert r.done == {0, 1}
        return kind, r.ev
    if kind == 'one':
        g = arg
        s = M.next(0, lambda n: M(g, n) == O)
        r = Run(M, g, s)
        r.freeze(0)
    elif kind == 'two':
        def nice(g, n):
            return M.next(n, lambda s: M(g, s) == O and M.walk(1 - g, s)[0] == 1 - g)
        g = 0
        s = nice(0, 0)
        r = Run(M, 0, s)
        r.freeze(0)
    elif kind == 'hit':
        def pick(n):
            return M.next(max(n, t0) + 1, lambda s: col(s) == k and M(k, s) == S) - 1
        h = pick(t0)
        r = Run(M, 1 - k, h)
    elif kind == 'offstay':
        # beyond t0 + 2 periods the walk halves at every scale
        def pick(n):
            return M.next(max(n, t0 + per) + 2, lambda s: col(s) == 1 - k and M(k, s) == S) - 2
        p = pick(0)
        r = Run(M, 1 - k, p)
    elif kind == 'both':
        def pick(n):
            return M.next(max(n, t0 + per),
                          lambda s: col(s) == k and M(1 - k, s) == H and M(k, s + 1) == O)
        s = pick(0)
        r = Run(M, k, s + 1)
        r.freeze(0)
    else:
        t = len(M.pre)
        r = Run(M, 0, t)
        r.freeze(0)
        r.walk_to(0, t + 2)
        r.swap()
    for _ in range(turns):
        r.done.clear()
        if kind == 'one':
            # frozen g -> !g, owing x(s); the walk of g ends with g
            r.walk_to(*M.walk(g, r.form[4]))
            e = M.walk(1 - g, s)[1]
            r.land(e)
            r.walk_to(g, e)
            r.swap()
            assert r.form[2:] == (g, g, e + 1, x(e))
            s = e
        elif kind == 'two':
            r.walk_to(*M.walk(g, r.form[4]))
            s = nice(1 - g, s)
            r.land(s)
            g = 1 - g
            assert r.form[2:4] == (g, g) and r.form[5] == x(s)
        elif kind == 'hit':
            h2 = pick(h + 2)
            r.freeze(0)
            r.walk_to(1 - k, h + 1)
            r.cross(h2 + 1)
            r.walk_to(1 - k, h2)
            r.release()
            h = h2
            assert r.form == ('N', 1 - k, h)
        elif kind == 'offstay':
            p2 = pick(p + 2)
            r.freeze(0)
            r.walk_to(1 - k, p + 2)
            r.swap()
            r.walk_to(k, p + 3)
            r.release()
            assert r.form == ('N', k, p + 2)
            r.freeze(1)
            r.walk_to(1 - k, p2)
            r.release()
            p = p2
            assert r.form == ('N', 1 - k, p)
        elif kind == 'both':
            s2 = pick(s + 1)
            r.land(s2)
            r.walk_to(k, s2)
            r.swap()
            s = s2
            assert r.form[2:] == (k, k, s + 1, x(s + 1))
        else:
            _, i, a, b, t, w = r.form
            assert b == 1 - a and w == -x(t + 1)
            r.walk_to(a, t + 1)
            r.swap()
            assert r.form == ('Z', 1 - i, a, 1 - a, t, x(t + 2))
            r.walk_to(a, t + 3)
            r.swap()
            assert r.form == ('Z', i, a, 1 - a, t + 3, -x(t + 4))
        assert r.done == {0, 1}, 'a robot did not complete a move'
    return kind, r.ev


LETTERS = [(a, b) for a in (S, H, O) for b in (S, H, O)]
WITH_H = [l for l in LETTERS if H in l]
NAMES = 'SHO'


def show(M):
    w = [''.join(NAMES[l[c]] for l in M.pre) + '(' + ''.join(NAMES[l[c]] for l in M.per) + ')'
         for c in (0, 1)]
    return '/'.join(w)


def draw(rng):
    k = rng.random()
    if k < 0.05:
        al = LETTERS
    elif k < 0.5:
        al = WITH_H
    elif k < 0.8:                                 # few letters: long walks
        al = rng.sample(WITH_H, rng.choice([1, 2, 3]))
    else:                                         # an alternation with a few defects
        m = 2 * rng.randint(1, 6)
        per = [(H, O) if n % 2 else (O, H) for n in range(m)]
        for _ in range(rng.randint(0, 2)):
            per[rng.randrange(m)] = rng.choice(WITH_H)
        return Seq([], per)
    return Seq([rng.choice(WITH_H) for _ in range(rng.randint(0, 5))],
               [rng.choice(al) for _ in range(rng.randint(1, 12))])


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--all':
        todo = (Seq([], list(p)) for m in range(1, int(sys.argv[2]) + 1)
                for p in itertools.product(WITH_H, repeat=m))
        turns = 8
    else:
        n = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
        turns = int(sys.argv[2]) if len(sys.argv) > 2 else 12
        rng = random.Random(1)
        todo = (draw(rng) for _ in range(n))
    cnt, evs = collections.Counter(), collections.Counter()
    for M in todo:
        try:
            kind, ev = play(M, turns)
        except (AssertionError, fc.Stuck, TypeError) as err:
            print('FAILED', show(M), case(M)[0], repr(err))
            sys.exit(1)
        cnt[kind] += 1
        evs[kind] += ev
    for kind in ('sync', 'one', 'two', 'hit', 'offstay', 'both', 'halve', 'alternation'):
        print(f'{kind:12s} {cnt[kind]:7d} sequences {evs[kind]:10d} events')
    print(f'{"total":12s} {sum(cnt.values()):7d} sequences {sum(evs.values()):10d} events, '
          'all enabled, never gathered')


if __name__ == '__main__':
    main()
