#!/usr/bin/env python3
"""Fixed frames, rules that read the side but not the distance, ARBITRARY fractions.

Cross-check of `no_mirror_of_side_only` (lean/RegularLights/OrientedSideAny.lean). With
mirror frames, a rule that reads the side and not the distance is a table: for each colour
and each side, an entry (keep or flip the colour, fraction lam of the way to the other
robot), with lam any real number. The entries fall into eight kinds:

    Ks  keep, lam < 1        Kx  keep, lam >= 1
    Fn  flip, lam < 0        F0  flip, lam = 0        Fp  flip, 0 < lam < 1/2
    FH  flip, lam = 1/2      Fq  flip, 1/2 < lam < 1  Fx  flip, lam >= 1

Nine rules give macro-steps between the nodes (colour, side), each with an explicit
macro-step (`MStep`) or flight run (`FRun`). For every table of kinds, either the rules give
a non-empty closed set of nodes (`no_mirror_of_closed`), or on one side a colour flips in
place and the other flips with 0 < lam < 1 (`no_mirror_of_stay_halve_side`).

The script checks this for the 8^4 tables of kinds and replays every rule, with exact
arithmetic, on random tables of each kind: the hypotheses of the constructors hold and the
step ends on the predicted node.

Run:  python3 proof/side_only_check.py [tables per table of kinds, default 20]
"""
import itertools
import random
import sys
from fractions import Fraction as F

NODES = [(k, s) for k in (0, 1) for s in (1, -1)]
KINDS = ['Ks', 'Kx', 'Fn', 'F0', 'Fp', 'FH', 'Fq', 'Fx']
H = F(1, 2)


def sgn(z):
    assert z != 0
    return 1 if z > 0 else -1


def kind(e):
    kp, l = e
    if kp:
        return 'Ks' if l < 1 else 'Kx'
    return ('Fn' if l < 0 else 'F0' if l == 0 else 'Fp' if l < H else 'FH' if l == H else
            'Fq' if l < 1 else 'Fx')


class Table:
    """the constructors of `MStep` and `FRun` that the rules use, with their hypotheses"""

    def __init__(self, T):
        self.T = T

    def nc(self, c, z):
        return c if self.T[(c, sgn(z))][0] else 1 - c

    def lam(self, c, z):
        return self.T[(c, sgn(z))][1]

    def sync(self, k, y):
        assert self.lam(k, y) != H
        return self.nc(k, y), (1 - 2 * self.lam(k, y)) * y

    def solo(self, k, y):
        assert self.nc(k, y) == k and self.lam(k, y) != 1
        return k, (1 - self.lam(k, y)) * y

    def window(self, k, y):
        o = 1 - k
        assert self.nc(k, y) == o and self.lam(k, y) == H
        l1 = self.lam(o, y / 2)
        assert self.nc(o, y / 2) == k and l1 != 1
        z = (1 - l1) * (y / 2)
        assert self.nc(k, z) == o
        v = l1 + (1 - l1) * self.lam(k, z)
        assert v != 0
        return o, -(v * (y / 2))

    def fly_sync(self, k, y, picks):
        """`flySync`, one `flipA` for each element of picks (the coordinate of the Look, as
        a function of the flight), then `land`"""
        lam = self.lam(k, y)
        assert lam != 0
        c0, s, t = self.nc(k, y), (1 - lam) * y, (1 - 2 * lam) * y
        for pick in picks:
            c = pick(s, t)
            assert c != 0 and min(s, t) <= c <= max(s, t)
            assert self.nc(c0, c) == 1 - c0 and t != 0 and self.nc(c0, t) == 1 - c0
            mu, l3 = self.lam(c0, c), self.lam(c0, t)
            assert l3 != 0
            c0, s, t = 1 - c0, t - mu * c, (1 - l3) * t - mu * c
        assert t != 0
        return c0, t


def rules(K):
    """K[(colour, side)] = kind. Returns node -> list of (target node, name, witness);
    witness(tab, k, y) replays a macro-step from both idle with colour k at coordinate y."""
    E = {n: [] for n in NODES}
    for (k, s) in NODES:
        me, p, r, q = K[(k, s)], K[(1 - k, s)], K[(k, -s)], K[(1 - k, -s)]
        P, R, Q = (1 - k, s), (k, -s), (1 - k, -s)
        add = lambda tgt, name, w: E[(k, s)].append((tgt, name, w))
        if me == 'Ks':
            add((k, s), 'solo', lambda t, k, y: t.solo(k, y))
        if me == 'Kx':
            add(R, 'sync', lambda t, k, y: t.sync(k, y))
            if r == 'FH':                       # both Looks at the flight halve
                add(Q, 'fly, Look at half the landing', lambda t, k, y: t.fly_sync(k, y, [lambda s_, t_: t_ / 2]))
        if me in ('Fn', 'F0', 'Fp'):
            add(P, 'sync', lambda t, k, y: t.sync(k, y))
        if me in ('Fq', 'Fx'):
            add(Q, 'sync', lambda t, k, y: t.sync(k, y))
            if q == 'FH':
                add(R, 'fly, Look at half the landing', lambda t, k, y: t.fly_sync(k, y, [lambda s_, t_: t_ / 2]))
        if me == 'Fn' and p == 'FH':
            add((k, s), 'fly, Look at the take-off', lambda t, k, y: t.fly_sync(k, y, [lambda s_, t_: s_]))
        if me == 'FH' and p in ('Fp', 'FH'):
            add(Q, 'window', lambda t, k, y: t.window(k, y))
        if me == 'Fp' and p == 'FH' and r == 'FH':
            def w(t, k, y):
                lam = t.lam(k, y)
                return t.fly_sync(k, y, [lambda s_, t_: (1 - 2 * lam) * (1 + lam) * y,
                                         lambda s_, t_: t_ / 2])
            add(Q, 'fly, two Looks', w)
    return E


def closed_set(E):
    """the largest set of nodes each of which has an edge into the set"""
    G = set(NODES)
    while True:
        bad = {n for n in G if not any(m in G for m, _, _ in E[n])}
        if not bad:
            return G
        G -= bad


def relay(K):
    return any(K[(o, s)] == 'F0' and K[(1 - o, s)] in ('Fp', 'FH', 'Fq')
               for o in (0, 1) for s in (1, -1))


def sample(kd, rng):
    r = lambda lo, hi: lo + (hi - lo) * F(rng.randint(1, 996), 997)
    return {'Ks': lambda: (True, rng.choice([r(F(-3), F(1)), F(0), H])),
            'Kx': lambda: (True, rng.choice([r(F(1), F(4)), F(1)])),
            'Fn': lambda: (False, rng.choice([r(F(-4), F(0)), F(-1)])),
            'F0': lambda: (False, F(0)), 'Fp': lambda: (False, r(F(0), H)),
            'FH': lambda: (False, H), 'Fq': lambda: (False, r(H, F(1))),
            'Fx': lambda: (False, rng.choice([r(F(1), F(4)), F(1)]))}[kd]()


def main():
    ninst = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    rng = random.Random(1)
    ntab = nrelay = nsteps = 0
    used = {}
    for kinds in itertools.product(KINDS, repeat=4):
        K = dict(zip(NODES, kinds))
        E = rules(K)
        G = closed_set(E)
        ntab += 1
        if not G:
            assert relay(K), f"not covered: {kinds}"
            nrelay += 1
            continue
        for _ in range(ninst):
            T = {n: sample(K[n], rng) for n in NODES}
            assert all(kind(T[n]) == K[n] for n in NODES)
            tab = Table(T)
            for (k, s) in G:
                for tgt, name, w in E[(k, s)]:
                    y = F(s) * F(rng.randint(1, 50), rng.randint(1, 50))
                    k2, y2 = w(tab, k, y)                # replays the step, with its checks
                    assert (k2, sgn(y2)) == tgt, (kinds, T, (k, s), tgt, (k2, y2))
                    used[name] = used.get(name, 0) + 1
                    nsteps += 1
    print(f"{ntab} tables of kinds: {ntab - nrelay} with a closed set of nodes, {nrelay} with "
          f"the relay on one side")
    print(f"{nsteps} macro-steps replayed on random tables, all as predicted:")
    for name, v in sorted(used.items(), key=lambda kv: -kv[1]):
        print(f"  {v:>8}  {name}")


if __name__ == '__main__':
    main()
