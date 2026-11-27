#!/usr/bin/env python3
"""Fixed units, countably many fractions: the adversary of Fractions.lean, run on random tables.

`RegularLights.no_rendezvous_of_countable_fractions_near` and
`RegularLights.no_rendezvous_of_countable_fractions_lt_two`
(lean/RegularLights/Fractions.lean) prove that, with a common known unit, an
algorithm fails if a robot that reads its own colour heads for a fraction of
the way towards the other robot taken from a countable set, in [0, 1] at small
distances or in [0, 2) at every distance. This
script runs the adversary of that proof, event by event, in a direct
implementation of the model (Look, BeginWrite, EndWrite, BeginMove, EndMove;
regular lights; in-flight reads; unit Looks, which read the distance only), on
random tables (keep or flip, fraction in S) indexed by colour and distance.

Every Look reads the looking robot's own colour. The run stops with an error if
a Look is not allowed, if the robots gather, if a position leaves the segment
[0, d] where the robots start (checked when the fractions lie in [0, 1]), or if
the configuration leaves the invariant
(`Held`: one robot frozen in a flipping write window; `Flying`: one robot in
flight). Reads in flight choose a random point of the segment that avoids the
finitely many bad points (`exists_generic`).

Outcomes per table: ok (all steps done); refuted (the run met a table that an
earlier theorem refutes: an endless keep-run, a distance at which both colours
stay or reach, or flip-and-halve at every sampled start); stuck (should not
happen).

Tables
  hash    every distance drawn independently (hash of the distance)
  log     entry periodic in log(distance), 1 to 4 bands
  stripe  entry periodic in distance, 1 to 4 bands

Run:  python3 proof/fractions_check.py                # 200 tables of each sort, 200 steps
      python3 proof/fractions_check.py 500 300
"""
import hashlib
import math
import random
import sys
from fractions import Fraction as F

LOOK, BW, EW, BM, EM = range(5)
EMLOG = []


class Stuck(Exception):
    pass


class Refuted(Exception):
    pass


def idle(p, c):
    return (p, c, LOOK, c, p, p)


def settled(r, p):
    if r[2] == LOOK:
        return True
    return (r[5] if r[2] == EM else r[4]) == p


def put(st, i, r):
    ns = (r, st[1]) if i == 0 else (st[0], r)
    a, b = ns
    if a[0] == b[0] and settled(a, a[0]) and settled(b, a[0]):
        raise Stuck('gathered')
    return ns


def look(T, st, i, p):
    me, ot = st[i], st[1 - i]
    assert me[2] == LOOK, 'not idle'
    assert me[1] == ot[1] or (ot[2] == EW and me[1] == ot[3]), 'own colour not readable'
    assert p == ot[0] or (ot[2] == EM and min(ot[0], ot[5]) <= p <= max(ot[0], ot[5])), \
        'position not readable'
    assert p != me[0], 'co-located Look'
    keep, lam = T(me[1], abs(p - me[0]))
    nc = me[1] if keep else 1 - me[1]
    return put(st, i, (me[0], me[1], BW, nc, me[0] + (p - me[0]) * lam, me[5]))


def step(st, i):
    pos, col, ph, ncol, dest, land = st[i]
    if ph == BW:
        r = (pos, col, EW, ncol, dest, land)
    elif ph == EW:
        r = (pos, ncol, BM, ncol, dest, land)
    elif ph == BM:
        r = (pos, col, EM, ncol, dest, dest)
    else:
        assert ph == EM
        r = (land, col, LOOK, ncol, dest, land)
        EMLOG.append(i)
    return put(st, i, r)


def upto(st, i, phase):
    while st[i][2] != phase:
        st = step(st, i)
    return st


def finish(st, i):
    return upto(st, i, LOOK)


def solo(T, st, o):
    """o completes a cycle alone, reading the other robot where it stands"""
    return finish(look(T, st, o, st[1 - o][0]), o)


# ------------------------------------------------------------------ tables
class Table:
    def __init__(self, seed, S, sort):
        self.seed, self.S, self.sort, self.cache = seed, S, sort, {}
        r = random.Random(seed)
        self.pkeep = r.choice([0.0, 0.0, 0.15, 0.3, 0.5])
        self.w = [r.random() + 0.05 for _ in S]
        self.m = r.randint(1, 4)
        self.base = r.choice([2.0, 3.0, 1.5, 10.0])
        self.off = r.random()
        self.K = r.choice([1, 2, 3, 5, 7])
        self.bands = {}

    def draw(self, rng):
        while True:
            keep = rng.random() < self.pkeep
            s = rng.choices(self.S, weights=self.w)[0]
            if keep and s in (0, 1):
                continue
            return (keep, s)

    def key(self, y):
        if self.sort == 'hash':
            return ('h', y.numerator, y.denominator)
        if self.sort == 'log':
            return ('l', math.floor(math.log(float(y)) / math.log(self.base) + self.off) % self.m)
        return ('s', math.floor(float(y) * self.K + self.off) % self.m)

    def __call__(self, c, y):
        assert y > 0
        k = self.key(y)
        if k not in self.cache:
            h = hashlib.sha256(f"{self.seed}|{k}".encode()).digest()
            rng = random.Random(h)
            self.cache[k] = (self.draw(rng), self.draw(rng))
        return self.cache[k][c]


# ------------------------------------------------------------------ invariant
def relay(st):
    for i in (0, 1):
        f, o = st[i], st[1 - i]
        if f[2] == EW and f[3] != f[1] and o[2] == LOOK and o[0] != f[0] and o[0] != f[4]:
            return i
    return None


def flight(st):
    for z in (0, 1):
        x = 1 - z
        if st[z][2] == EM and st[x][2] == LOOK and st[z][1] == st[x][1] \
                and st[z][0] != st[z][5] and st[x][0] != st[z][5]:
            return z
    return None


def keep_run(T, u, w, c):
    """positions of the solo keep-run of a robot of colour c from w towards u,
    the final position, and its (flipping) entry there"""
    n = 0
    while True:
        keep, s = T(c, abs(u - w))
        if not keep:
            return w, s
        w = w + (u - w) * s
        n += 1
        if n > 300:
            raise Refuted('endless keep run')


def generic(a, b, rng, bad, dest):
    """a point p of the open segment (a, b) with dest(p) avoiding bad"""
    lo, hi = min(a, b), max(a, b)
    for _ in range(200):
        p = lo + (hi - lo) * F(rng.randint(1, 10 ** 6 - 1), 10 ** 6)
        if p in bad['p']:
            continue
        d = dest(p)
        if d is None or d not in bad['d']:
            return p
    raise Stuck('no generic point')


# ------------------------------------------------------------------ the adversary
def rel_step(T, st, i, rng):
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    w, kap = st[o][0], st[o][1]
    if kap == f:
        return rminus(T, st, i, rng)
    if v != u:
        return rplus_moving(T, st, i, rng)
    return s_step(T, st, i, rng)


def rminus(T, st, i, rng):
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    n = 0
    while T(f, abs(u - st[o][0]))[0]:                      # the keep-run, alone
        st = solo(T, st, o)
        n += 1
        if n > 300:
            raise Refuted('endless keep run')
    w = st[o][0]
    _, s = T(f, abs(u - w))
    D = w + (u - w) * s
    if v != u:
        if v == w or v == D:
            raise Stuck(f'R-: v in (w, D)')
        st = finish(step(look(T, st, o, u), o), i)          # handover
        return st, 'R- handover' + (' (to S)' if s == 0 else '')
    # S-: the frozen robot stays
    if s not in (0, 1):
        return finish(step(look(T, st, o, u), o), i), 'S- handover'
    if s == 0:
        return finish(step(look(T, st, o, u), o), i), 'S- handover (to S)'
    # s == 1: od_step
    st = finish(step(look(T, st, o, u), o), i)              # o frozen at w towards u; i on u
    keep2, s2 = T(1 - f, abs(u - w))
    if s2 in (0, 1):
        raise Refuted('stay or reach for both colours')
    return solo(T, st, i), 'S- reach, step off'


def od_step(T, st, o, rng, name):
    """o frozen at w (f -> !f) heading for u; i idle on u (o's destination)"""
    i = 1 - o
    w, f, _, _, u, _ = st[o]
    y = abs(u - w)
    assert st[i][0] == u
    for _ in range(2):
        c = st[i][1]
        keep, s = T(c, y)
        if keep or s not in (0, 1):
            return solo(T, st, i), name + ', leave'
        if s == 1:
            if c == f:
                return crossing(T, st, o, rng, name + ', cross')
            if T(f, y) in ((False, 0), (False, 1)):
                raise Refuted('stay or reach for both colours')
            raise Stuck('od: standing robot has the next colour and reaches')
        st = solo(T, st, i)                                 # flip in place
        name += ', flip in place'
    raise Refuted('both colours flip in place')


def crossing(T, st, i, rng, name):
    """i frozen at u (kappa -> !kappa) heading for v; o idle on v, colour kappa,
    heading for u (flip-1)"""
    o = 1 - i
    u, kap, _, _, v, _ = st[i]
    assert st[o][0] == v and st[o][1] == kap
    assert T(kap, abs(u - v)) == (False, 1)
    st = step(look(T, st, o, u), o)                         # o: Look, bw
    st = finish(st, i)                                      # i lands on v
    st = upto(st, o, EM)                                    # o: ew, bm (flight v -> u)
    nk = 1 - kap
    lN, sN = keep_run(T, v, u, nk)                          # o's run after landing on u
    DN = lN + (v - lN) * sN

    def dest(p):
        keep, s = T(nk, abs(p - v))
        if s == 0 and not keep:
            return None
        return v + (p - v) * s

    p = generic(v, u, rng, {'p': set(), 'd': {u, lN, DN}}, dest)
    keep, s = T(nk, abs(p - v))
    if keep:
        st = upto(look(T, st, i, p), i, EM)
        return finish(st, o), name + ', keep'
    st = finish(step(look(T, st, i, p), i), o)
    return st, name + ', flip'


def rplus_moving(T, st, i, rng):
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    w, nf = st[o][0], 1 - f
    lN, sN = keep_run(T, w, v, nf)                          # i's run after landing on v
    DN = lN + (w - lN) * sN
    st = upto(st, i, EM)                                    # i: ew, bm (flight u -> v)

    def dest(p):
        keep, s = T(nf, abs(p - w))
        if s == 0 and not keep:
            return None
        return w + (p - w) * s

    p = generic(u, v, rng, {'p': {w}, 'd': {v, lN, DN}}, dest)
    keep, s = T(nf, abs(p - w))
    if keep:
        st = upto(look(T, st, o, p), o, EM)
        return finish(st, i), 'R+ read in flight, keep'
    st = finish(step(look(T, st, o, p), o), i)
    return st, 'R+ read in flight, flip' + (' in place' if s == 0 else '')


def s_step(T, st, i, rng):
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    w, nf = st[o][0], 1 - f
    keep, s = T(nf, abs(u - w))
    if keep:
        st = upto(look(T, st, o, u), o, EM)
        return finish(st, i), 'S keep, flight'
    if s != 1 and s != F(1, 2) and s != 0:
        return finish(step(look(T, st, o, u), o), i), 'S flip, handover'
    if s == F(1, 2):
        return solo(T, st, o), 'S halve, solo'
    if s == 1:
        st = finish(step(look(T, st, o, u), o), i)          # o frozen at w towards u; i on u
        return crossing(T, st, o, rng, 'S reach, cross')
    return finish(step(look(T, st, o, u), o), i), 'S stay, handover'


def fl_step(T, st, z, rng):
    x = 1 - z
    a, k, _, _, _, l = st[z]
    xp = st[x][0]
    lN, sN = keep_run(T, xp, l, k)                          # z's run after landing on l
    DN = lN + (xp - lN) * sN

    def dest(p):
        keep, s = T(k, abs(p - xp))
        if s == 0 and not keep:
            return None
        return xp + (p - xp) * s

    p = generic(a, l, rng, {'p': {xp}, 'd': {l, lN, DN}}, dest)
    keep, s = T(k, abs(p - xp))
    if keep:
        st = upto(look(T, st, x, p), x, EM)
        return finish(st, z), 'FL read, keep'
    st = finish(step(look(T, st, x, p), x), z)
    return st, 'FL read, flip'


def start(T, rng):
    for _ in range(200):
        k = rng.randint(0, 1)
        d = F(rng.randint(1, 4000), rng.randint(1, 97))
        keep, s = T(k, d)
        if s == F(1, 2) and not keep:
            if T(1 - k, d / 2) == (False, 1):
                k, d = 1 - k, d / 2
                keep, s = False, F(1)
            else:
                st = (idle(F(0), k), idle(d, k))
                st = step(look(T, st, 0, d), 0)
                st = step(look(T, st, 1, F(0)), 1)
                st = finish(st, 0)                          # 0 on the midpoint, colour !k
                return od_step(T, st, 1, rng, 'start halve') + (d,)
        st = (idle(F(0), k), idle(d, k))
        if keep:
            return upto(look(T, st, 0, d), 0, EM), 'start keep', d
        st = step(look(T, st, 0, d), 0)
        if s == 1:
            return crossing(T, st, 0, rng, 'start cross') + (d,)
        return st, 'start flip', d
    raise Refuted('flip-and-halve everywhere sampled')


def run(seed, steps, S, sort):
    T = Table(seed, S, sort)
    rng = random.Random(seed * 7 + 1)
    used, last, wait = {}, [0, 0], 0
    try:
        st, _, d0 = start(T, rng)
        lo, hi = F(0), d0
        for n in range(steps):
            del EMLOG[:]
            i = relay(st)
            if i is not None:
                st, name = rel_step(T, st, i, rng)
            else:
                z = flight(st)
                if z is None:
                    raise Stuck(f'left the invariant: {st}')
                st, name = fl_step(T, st, z, rng)
            if max(S) <= 1:
                for r in st:
                    for y in (r[0], r[4], r[5]):
                        if not (lo <= y <= hi):
                            raise Stuck(f'left the box after {name}')
            if relay(st) is None and flight(st) is None:
                raise Stuck(f'left the invariant after {name}: {st}')
            used[name] = used.get(name, 0) + 1
            for r in set(EMLOG):
                last[r] = n
            wait = max(wait, n - min(last))
    except Refuted as e:
        return 'refuted', str(e), used, wait
    except (Stuck, AssertionError) as e:
        return 'stuck', f'{type(e).__name__}: {e}', used, wait
    return 'ok', '', used, wait


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    Ss = {
        'three': [F(0), F(1, 2), F(1)],
        'quarters': [F(0), F(1, 4), F(1, 2), F(3, 4), F(1)],
        'mixed': [F(0), F(1, 3), F(1, 2), F(2, 3), F(1)],
        'many': [F(0), F(1, 5), F(1, 4), F(1, 3), F(2, 5), F(1, 2), F(3, 5), F(2, 3), F(3, 4), F(1)],
        'half-heavy': [F(0), F(1, 2), F(1), F(1, 2), F(1, 3)],
        'past': [F(0), F(1, 2), F(1), F(3, 2)],
        'past-many': [F(0), F(1, 3), F(1, 2), F(1), F(5, 4), F(3, 2), F(7, 4), F(19, 10)],
    }
    for sname, S in Ss.items():
        for sort in ('hash', 'log', 'stripe'):
            res, used, wait, why = {'ok': 0, 'refuted': 0, 'stuck': 0}, {}, 0, {}
            for seed in range(n):
                r, msg, u, w = run(seed, steps, S, sort)
                res[r] += 1
                wait = max(wait, w)
                if r != 'ok':
                    why[msg[:70]] = why.get(msg[:70], 0) + 1
                for key, v in u.items():
                    used[key] = used.get(key, 0) + v
            print(f"{sname:10s} {sort:6s}: ok {res['ok']:4d}  refuted {res['refuted']:4d}  "
                  f"stuck {res['stuck']:4d}  max wait {wait}")
            for k, v in sorted(why.items(), key=lambda kv: -kv[1])[:4]:
                print(f"      {v:4d}  {k}")
        print('   steps used:', '; '.join(f"{k}: {v}" for k, v in
                                          sorted(used.items(), key=lambda kv: -kv[1])))


if __name__ == '__main__':
    main()
