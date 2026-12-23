#!/usr/bin/env python3
"""Fixed units, the dyadic lattice: the adversary of Lattice.lean.

`RegularLights.no_rendezvous_of_lattice` (lean/RegularLights/Lattice.lean,
Theorem 31 of the note) proves that, with a common known unit, an algorithm
fails if, at every distance d / 2^n, a robot of colour !k that reads its own
colour flips and heads for the midpoint, and a robot of colour k flips and stays
or heads for the other robot. Nothing is assumed at other distances. For
quantized moves this is where the step 2^floor(log2 x) reaches the other robot
and its half halves exactly.

The adversary keeps both robots idle with colour k at a distance d / 2^n and
runs one of four rounds, chosen by the entries of k at x, x/2 and x/4:
  A: k reaches at x                          -> distance x/4
  B: k stays at x and at x/2                 -> x/4
  C: k stays at x, reaches at x/2, stays at x/4  -> x/16
  D: k stays at x, reaches at x/2 and at x/4     -> x/8

This script
  * runs those rounds, event by event, in the event model of fractions_check.py
    (Look, BeginWrite, EndWrite, BeginMove, EndMove; regular lights; in-flight
    reads) on random tables, exact rationals, checking that every Look reads the
    looking robot's own colour at a readable place and at a distance d / 2^n,
    that no configuration is gathered, that each round lets both robots complete
    a move, and that it ends in the invariant;
  * with --search, finds a round by breadth-first search for every assignment
    of k's entries (stay or reach) on the scales x, x/2, ..., x/32, which is how
    the four rounds were found, and reports the distinct rounds used.

With --halve it checks the extension (LatticeHalve.lean, Theorem 31(2)): colour
k may also halve, never at two consecutive distances. The rounds are those of
the decision tree that proof/lattice_gen.py builds and writes to Lean; they are
replayed here on random tables, in the same event model, with the same checks.

Run:  python3 proof/lattice_check.py               # 2,000 random tables, 30 rounds each
      python3 proof/lattice_check.py --halve       # the same, k may also halve
      python3 proof/lattice_check.py --search      # the round search, seconds
"""
import argparse
import collections
import itertools
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, look, step, LOOK, BW, EW, BM, EM


def scale(x, d):
    """n with x = d / 2^n, or None"""
    r = d / x
    if r.denominator != 1:
        return None
    n = r.numerator
    if n & (n - 1):
        return None
    return n.bit_length() - 1


class LatTable:
    """colour k stays or reaches (flipping) by scale, colour !k flips and halves;
    a Look at a distance off the lattice is an error"""
    def __init__(self, k, d, rng):
        self.k, self.d, self.rng, self.ent = k, d, rng, {}

    def __call__(self, c, x):
        n = scale(x, self.d)
        assert n is not None, f'Look at {x}, off the lattice'
        if c != self.k:
            return False, F(1, 2)
        if n not in self.ent:
            self.ent[n] = self.rng.choice((F(0), F(1)))
        return False, self.ent[n]


def pt(a, b, t):
    return a + (b - a) * t


def rounds(k, a, b):
    """the four rounds as event lists: ('L', robot, seen point) or ('s', robot);
    the transcription of roundA ... roundD in Lattice.lean"""
    m, q, e, f = pt(a, b, F(1, 2)), pt(a, b, F(3, 4)), pt(a, b, F(7, 8)), pt(a, b, F(13, 16))
    s = lambda i, n=1: [('s', i)] * n
    head = [('L', 0, b)] + s(0) + [('L', 1, a)] + s(0, 3) + s(1)
    A = ([('L', 0, b)] + s(0) + [('L', 1, a)] + s(0, 3) + s(1, 3) + [('L', 0, m)] + s(0) + s(1)
         + [('L', 1, b)] + s(0, 3) + s(1, 4))
    B = (head + [('L', 0, b)] + s(0) + s(1, 3) + [('L', 1, a)] + s(0, 3) + s(1)
         + [('L', 0, b)] + s(0, 4) + [('L', 0, b)] + s(0, 4) + s(1, 3))
    C = (head + [('L', 0, b)] + s(0, 4) + [('L', 0, b)] + s(0) + s(1, 3) + [('L', 1, m)] + s(1, 4)
         + [('L', 1, m)] + s(0, 2) + s(1, 4) + [('L', 1, e)] + s(0) + [('L', 0, q)] + s(0, 4)
         + s(1, 4))
    D = (head + [('L', 0, b)] + s(0, 4) + [('L', 0, b)] + s(0) + s(1, 3) + [('L', 1, m)] + s(1, 4)
         + [('L', 1, m)] + s(0, 3) + s(1) + [('L', 0, q)] + s(0) + s(1, 3) + [('L', 1, b)]
         + s(0, 3) + s(1, 4))
    return {'A': (A, (q, m)), 'B': (B, (q, m)), 'C': (C, (e, f)), 'D': (D, (e, q))}


def run_round(T, st, ev):
    done = set()
    for e in ev:
        if e[0] == 'L':
            _, i, p = e
            st = look(T, st, i, p)              # asserts own colour, readable place
        else:
            i = e[1]
            if st[i][2] == EM:
                done.add(i)
            st = step(st, i)                    # raises Stuck if gathered
    return st, done


def check(ntab, nrounds, seed):
    rng = random.Random(seed)
    used = collections.Counter()
    for _ in range(ntab):
        k = rng.choice((0, 1))
        d = F(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
        T = LatTable(k, d, rng)
        st = (idle(F(0), k), idle(d, k))
        for _ in range(nrounds):
            a, b = st[0][0], st[1][0]
            x = abs(b - a)
            n = scale(x, d)
            assert n is not None
            s0, s1, s2 = (T(k, x)[1], T(k, x / 2)[1], T(k, x / 4)[1])
            name = 'A' if s0 == 1 else ('B' if s1 == 0 else ('C' if s2 == 0 else 'D'))
            ev, (p0, p1) = rounds(k, a, b)[name]
            st, done = run_round(T, st, ev)
            used[name] += 1
            assert done == {0, 1}, 'a robot did not complete a move'
            r0, r1 = st
            assert r0[2] == LOOK and r1[2] == LOOK and r0[1] == k and r1[1] == k
            assert (r0[0], r1[0]) == (p0, p1)
            assert scale(abs(r1[0] - r0[0]), d) is not None
    return used


class HalveTable(LatTable):
    """colour k stays, halves or reaches by scale, never halving at two consecutive
    scales; colour !k flips and halves"""
    def __call__(self, c, x):
        n = scale(x, self.d)
        assert n is not None, f'Look at {x}, off the lattice'
        if c != self.k:
            return False, F(1, 2)
        if n not in self.ent:
            opts = [F(0), F(1)]
            if self.ent.get(n - 1) != F(1, 2) and self.ent.get(n + 1) != F(1, 2):
                opts.append(F(1, 2))
            self.ent[n] = self.rng.choice(opts)
        return False, self.ent[n]


def check_halve(ntab, nrounds, seed):
    import lattice_gen as lg
    leaves = []
    tree = lg.build((), leaves)
    code = {F(0): S, F(1, 2): H, F(1): O}
    rng = random.Random(seed)
    used = collections.Counter()
    for _ in range(ntab):
        k = rng.choice((0, 1))
        d = F(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
        T = HalveTable(k, d, rng)
        st = (idle(F(0), k), idle(d, k))
        for _ in range(nrounds):
            a, b = st[0][0], st[1][0]
            x = abs(b - a)
            node, i = tree, 0
            while node[0] == 'node':
                node = node[1][code[T(k, x / 2 ** i)[1]]]
                i += 1
            prefix, path, end = leaves[node[1]]
            done = set()
            for _, lab in path:
                if lab[0] == 'L':
                    st = look(T, st, lab[1], a + (b - a) * lab[2])
                else:
                    if st[lab[1]][2] == EM:
                        done.add(lab[1])
                    st = step(st, lab[1])
            used[node[1]] += 1
            assert done == {0, 1}, 'a robot did not complete a move'
            r0, r1 = st
            assert r0[2] == LOOK and r1[2] == LOOK and r0[1] == k and r1[1] == k
            assert (r0[0], r1[0]) == (a + (b - a) * end[0][0], a + (b - a) * end[1][0])
            assert scale(abs(r1[0] - r0[0]), d) is not None
    return used, len(leaves)


# ---------------------------------------------------------------- round search
S, H, O = 0, 1, 2
LAM = {S: F(0), H: F(1, 2), O: F(1)}


def log2exact(x):
    p, q = x.numerator, x.denominator
    if p & (p - 1) or q & (q - 1):
        return None
    return p.bit_length() - q.bit_length()


def gathered(st):
    a, b = st
    return a[0] == b[0] and fc.settled(a, a[0]) and fc.settled(b, a[0])


def succ(T, st, i, JS):
    me, ot = st[i], st[1 - i]
    pos, col, ph, ncol, dest, land = me
    out = []
    if ph == LOOK:
        if col == ot[1] or (ot[2] == EW and col == ot[3]):
            if ot[2] == EM and ot[0] != ot[5]:
                lo, hi = min(ot[0], ot[5]), max(ot[0], ot[5])
                places = {y for j in JS for y in (pos + F(2) ** j, pos - F(2) ** j) if lo <= y <= hi}
            else:
                places = {ot[0]}
            for p in places:
                j = log2exact(abs(p - pos)) if p != pos else None
                if j is None or (col, j) not in T:
                    continue
                nc, mv = T[(col, j)]
                out.append(((pos, col, BW, nc, pos + (p - pos) * LAM[mv], pos), ('L', i, p)))
    elif ph == BW:
        out.append(((pos, col, EW, ncol, dest, land), ('s', i)))
    elif ph == EW:
        out.append(((pos, ncol, BM, ncol, dest, land), ('s', i)))
    elif ph == BM:
        out.append(((pos, col, EM, ncol, dest, dest), ('s', i)))
    else:
        out.append(((land, col, LOOK, col, land, land), ('s', i)))
    res = []
    for r, lab in out:
        ns = (r, ot) if i == 0 else (ot, r)
        if not gathered(ns):
            res.append((ns, lab))
    return res


def find_round(T, k, JS):
    start = ((idle(F(0), k), idle(F(1), k)), 0)
    prev = {start: None}
    dq = collections.deque([start])
    while dq:
        node = dq.popleft()
        st, fl = node
        for i in (0, 1):
            for ns, lab in succ(T, st, i, JS):
                nf = fl | ((1 << i) if st[i][2] == EM else 0)
                nx = (ns, nf)
                if nx in prev:
                    continue
                prev[nx] = (node, lab)
                a, b = ns
                if (nf == 3 and a[2] == LOOK and b[2] == LOOK and a[1] == b[1] == k
                        and log2exact(abs(a[0] - b[0])) is not None):
                    path = []
                    cur = nx
                    while prev[cur] is not None:
                        pn, lb = prev[cur]
                        path.append(lb)
                        cur = pn
                    return tuple(path[::-1])
                dq.append(nx)
    return None


def search():
    k, JS = 0, list(range(-5, 1))
    found, missing = collections.Counter(), 0
    for pat in itertools.product((S, O), repeat=len(JS)):
        T = {}
        for j, mv in zip(JS, pat):
            T[(k, j)] = (1 - k, mv)
            T[(1 - k, j)] = (k, H)
        r = find_round(T, k, JS)
        if r is None:
            missing += 1
        else:
            found[r] += 1
    return 2 ** len(JS), missing, found


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--tables', type=int, default=2000)
    ap.add_argument('--rounds', type=int, default=30)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--search', action='store_true')
    ap.add_argument('--halve', action='store_true')
    a = ap.parse_args()
    if a.halve:
        used, n = check_halve(a.tables, a.rounds, a.seed)
        print(f"{a.tables} random tables (k may halve) x {a.rounds} rounds: all checks passed; "
              f"{len(used)} of the {n} rounds used, {sum(used.values())} rounds run")
    elif a.search:
        n, missing, found = search()
        print(f"{n} windows (k stays or reaches at x, x/2, ..., x/32): {missing} without a round; "
              f"{len(found)} distinct rounds")
        for r, c in found.most_common():
            print(f"  {c:4d} windows, {len(r)} events")
    else:
        used = check(a.tables, a.rounds, a.seed)
        print(f"{a.tables} random tables x {a.rounds} rounds: all checks passed; rounds used {dict(used)}")
