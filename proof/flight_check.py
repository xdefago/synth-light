#!/usr/bin/env python3
"""Fixed frames: the adversary that keeps one robot in flight, run on random tables.

`RegularLights.no_mirror_of_no_trap` (lean/RegularLights/OrientedFlight.lean) proves
that a three-move algorithm without a *trap* fails with mirror-image frames. This
script runs the adversary of that proof on random three-move tables that read the
colour, the side and the distance, with no periodicity in the distance: the entry
at each signed coordinate is drawn independently, from a hash of the coordinate.

Every step of the adversary is executed event by event in a direct implementation
of the model (Look, BeginWrite, EndWrite, BeginMove, EndMove; regular lights;
in-flight reads). Each Look reads the looking robot's own colour, and the run
stops with an error if a Look is not allowed, if the robots gather, or if the
configuration leaves the invariant (a flight, or a robot frozen with a pending
stay at a bad pair). The run of a table ends early only at a trap.

The Lean proof quantifies over every fraction theta in (0, 1]; here the escapes
look for an entry that keeps the colour among the fractions of THETAS only. So
"trap" below means: a bad pair at y, both colours reaching at y/2, and no entry
found that keeps the colour at theta * y/2 for theta in THETAS.

Tables
  any    every entry drawn among the five kinds (no entry keeps and stays)
  ray    the same, but on each side one colour, drawn per table, always flips
  flip   every entry flips

Run:  python3 proof/flight_check.py                 # 300 tables of each sort
      python3 proof/flight_check.py 1000 400 any    # tables, steps, sort
"""
import hashlib
import random
import sys
from fractions import Fraction as F

LOOK, BW, EW, BM, EM = range(5)          # the event a robot performs next
SG = (1, -1)                             # mirror-image orientations
HALF = F(1, 2)
KH, K1, F0, FH, F1 = (True, HALF), (True, F(1)), (False, F(0)), (False, HALF), (False, F(1))
KINDS = [KH, K1, F0, FH, F1]
THETAS = [F(1), F(1, 2), F(1, 3), F(2, 3), F(1, 4), F(3, 4), F(1, 5), F(1, 7)]
EMLOG = []


# ------------------------------------------------------------------ the model
# a robot is (position, colour, phase, next colour, destination, landing point)
def idle(p, c):
    return (p, c, LOOK, c, p, p)


def settled(r, p):
    if r[2] == LOOK:
        return True
    return (r[5] if r[2] == EM else r[4]) == p


def put(st, i, r):
    ns = (r, st[1]) if i == 0 else (st[0], r)
    a, b = ns
    assert not (a[0] == b[0] and settled(a, a[0]) and settled(b, a[0])), 'gathered'
    return ns


def coord(i, pos, p):
    """the signed coordinate at which robot i, standing at pos, sees the point p"""
    return (p - pos) * SG[i]


def look(T, st, i, p):
    """robot i Looks, sees the other robot at p and reads its own colour"""
    me, ot = st[i], st[1 - i]
    assert me[2] == LOOK, 'not idle'
    assert me[1] == ot[1] or (ot[2] == EW and me[1] == ot[3]), 'own colour not readable'
    assert p == ot[0] or (ot[2] == EM and min(ot[0], ot[5]) <= p <= max(ot[0], ot[5])), \
        'position not readable'
    assert p != me[0], 'co-located Look'
    keep, lam = T(me[1], coord(i, me[0], p))
    nc = me[1] if keep else 1 - me[1]
    return put(st, i, (me[0], me[1], BW, nc, me[0] + (p - me[0]) * lam, me[5]))


def step(st, i):
    pos, col, ph, ncol, dest, land = st[i]
    if ph == BW:
        r = (pos, col, EW, ncol, dest, land)
    elif ph == EW:
        r = (pos, ncol, BM, ncol, dest, land)
    elif ph == BM:
        r = (pos, col, EM, ncol, dest, dest)          # rigid move
    else:
        assert ph == EM, 'an idle robot has no event but Look'
        r = (land, col, LOOK, ncol, dest, land)
        EMLOG.append(i)
    return put(st, i, r)


def upto(st, i, phase):
    while st[i][2] != phase:
        st = step(st, i)
    return st


def finish(st, i):
    return upto(st, i, LOOK)


# ------------------------------------------------------------------ random tables
class Table:
    def __init__(self, seed, sort):
        self.seed, self.sort, self.cache = seed, sort, {}
        r = random.Random(seed)
        self.rayflip = {1: r.randint(0, 1), -1: r.randint(0, 1)}
        self.w = [r.random() + 0.2 for _ in KINDS]

    def __call__(self, c, y):
        if y not in self.cache:
            h = hashlib.sha256(f"{self.seed}|{y.numerator}/{y.denominator}".encode()).digest()
            rng = random.Random(h)
            while True:
                pair = [rng.choices(KINDS, weights=self.w)[0] for _ in (0, 1)]
                if self.sort == 'ray' and pair[self.rayflip[1 if y > 0 else -1]][0]:
                    continue
                if self.sort == 'flip' and (pair[0][0] or pair[1][0]):
                    continue
                if pair[0] == F0 and pair[1] == F0:        # both colours stay: refuted otherwise
                    continue
                break
            self.cache[y] = tuple(pair)
        return self.cache[y][c]


# ------------------------------------------------------------------ the invariant
def flight(st):
    """the robot in flight, if the configuration is a flight"""
    for z in (0, 1):
        x = 1 - z
        if st[z][2] == EM and st[x][2] == LOOK and st[z][1] == st[x][1] \
                and st[z][0] != st[z][5] and st[x][0] != st[z][5]:
            return z
    return None


def stay(T, st):
    """the frozen robot, if the configuration is a stay at a bad pair"""
    for i in (0, 1):
        f, a = st[i], st[1 - i]
        if f[2] == EW and f[3] != f[1] and f[4] == f[0] and a[2] == LOOK and a[1] == f[3] \
                and a[0] != f[0]:
            y = coord(1 - i, a[0], f[0])
            if T(f[1], y) == F0 and T(1 - f[1], y) == FH:
                return i
    return None


class Trap(Exception):
    pass


# ------------------------------------------------------------------ the adversary
def idle_step(T, s, j):
    """both idle with one colour, at an entry that does not flip and halve"""
    o = 1 - j
    x, l, k = s[j][0], s[o][0], s[j][1]
    Y = coord(j, x, l)
    e = T(k, Y)
    assert e != FH
    if e == KH:                                              # idleKeep
        return upto(look(T, s, j, l), j, EM), 'keep'
    if e == K1:                                              # idleHop
        s = upto(look(T, s, j, l), j, EM)
        s = finish(look(T, s, o, x), j)
        return upto(s, o, EM), 'hop'
    if e == F1:                                              # idleSwap
        s = step(look(T, s, j, l), j)
        s = finish(look(T, s, o, x), j)
        return upto(s, o, EM), 'swap'
    if T(1 - k, Y) == FH:                                    # idleFreeze: a bad pair
        s = step(look(T, s, j, l), j)
        s = step(look(T, s, o, x), o)
        return finish(s, j), 'freeze'
    s = step(look(T, s, j, l), j)                            # idleToggle
    s = finish(finish(look(T, s, o, x), j), o)
    s, name = idle_step(T, s, j)
    return s, 'toggle, ' + name


def flight_step(T, st, rng):
    z = flight(st)
    x = 1 - z
    a, l, xp, k = st[z][0], st[z][5], st[x][0], st[x][1]
    if T(k, coord(x, xp, l)) != FH:
        return idle_step(T, finish(st, z), x)
    m = (xp + l) / 2
    while True:                                              # exists_point
        p = a + (l - a) * F(rng.randint(0, 15), 16)
        if p not in (l, xp, 2 * l - xp, m):
            break
    if T(k, coord(x, xp, p))[0]:                             # elseKeep
        return upto(finish(look(T, st, x, p), z), x, EM), 'elsewhere, keeps'
    s = finish(step(look(T, st, x, p), x), z)                # elseFlip
    s = finish(look(T, s, z, xp), x)
    return upto(s, z, EM), 'elsewhere, flips'


def stay_step(T, st):
    i = stay(T, st)
    a = 1 - i                         # i frozen at u, leaving colour t; a idle at w
    u, w, t = st[i][0], st[a][0], st[i][1]
    h = 1 - t
    m = (u + w) / 2
    y2 = coord(a, w, u) / 2
    for th in THETAS:                                        # stayEscape
        if T(t, th * y2)[0]:
            s = finish(st, i)
            s = step(look(T, s, a, u), a)
            s = step(look(T, s, i, w), i)
            s = upto(finish(s, a), i, EM)
            s = finish(look(T, s, a, m + (u - m) * th), i)
            return upto(s, a, EM), 'escape'
    et, eh = T(t, y2), T(h, y2)
    s = finish(look(T, st, a, u), a)                         # a on the midpoint, colour t
    if et == FH:                                             # stayHalf
        return finish(upto(look(T, s, a, u), a, EM), i), 'halve at y/2'
    if et == F0:                                             # stayNext
        s = finish(step(look(T, s, a, u), a), i)
        if eh == FH:
            return s, 'roles exchanged'
        s, name = idle_step(T, finish(s, a), a)              # release
        return s, 'released, ' + name
    s = finish(step(look(T, s, a, u), a), i)                 # stayNext, reaching
    for th in THETAS:                                        # reachEscape
        if T(h, th * y2)[0]:
            s = upto(s, a, EM)
            s = finish(look(T, s, i, u + (m - u) * th), a)
            return upto(s, i, EM), 'reach, escape'
    if eh == F0:                                             # reachToggle
        s = finish(look(T, s, i, m), i)
        s = finish(step(look(T, s, i, m), i), a)
        return upto(s, i, EM), 'reach, toggle'
    if eh == FH:
        s = finish(look(T, s, i, m), i)                      # i on the quarter point, colour t
        if T(t, y2 / 2) == F0:                               # reachHalfToggle
            s = finish(look(T, s, i, m), i)
            return upto(s, a, EM), 'reach, quarter, toggle'
        s = step(look(T, s, i, m), i)                        # reachHalfMove
        s = upto(upto(s, a, EM), i, EM)
        return finish(s, a), 'reach, quarter, move'
    raise Trap()


def run(seed, steps, sort):
    T = Table(seed, sort)
    rng = random.Random(seed)
    k = rng.randint(0, 1)
    while True:
        d = F(rng.randint(1, 4000), rng.randint(1, 97)) * rng.choice([1, -1])
        if T(k, d) != FH:
            break
    used, wait, last = {}, 0, [0, 0]
    st, _ = idle_step(T, (idle(F(0), k), idle(d, k)), 0)
    try:
        for n in range(steps):
            del EMLOG[:]
            if flight(st) is not None:
                st, name = flight_step(T, st, rng)
            else:
                assert stay(T, st) is not None, 'left the invariant'
                st, name = stay_step(T, st)
            assert flight(st) is not None or stay(T, st) is not None, 'left the invariant'
            used[name] = used.get(name, 0) + 1
            for r in set(EMLOG):
                last[r] = n
            wait = max(wait, n - min(last))
    except Trap:
        return 'trap', used, wait
    return 'ok', used, wait


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    sorts = [sys.argv[3]] if len(sys.argv) > 3 else ['any', 'ray', 'flip']
    for sort in sorts:
        res, used, wait = {'ok': 0, 'trap': 0}, {}, 0
        for seed in range(n):
            r, u, w = run(seed, steps, sort)
            res[r] += 1
            wait = max(wait, w)
            for key, v in u.items():
                used[key] = used.get(key, 0) + v
        print(f"{sort}: {n} tables, {steps} steps each: {res['ok']} never stuck, "
              f"{res['trap']} stopped at a trap, none gathered; "
              f"a robot waits at most {wait} steps for its next cycle")
        print('   steps used:', '; '.join(f"{k}: {v}" for k, v in
                                          sorted(used.items(), key=lambda kv: -kv[1])))


if __name__ == '__main__':
    main()
