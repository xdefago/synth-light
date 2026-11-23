#!/usr/bin/env python3
"""Fixed units: an independent run of the relay adversary of Relay.lean.

`RegularLights.no_rendezvous_of_flip_threeMoves_zone` refutes every algorithm in
which, below some distance, a robot that reads its own colour flips it and
stays, heads for the midpoint, or heads for the other robot. Its adversary is a
relay: one robot is always frozen inside a colour-flipping write window. This
script replays that adversary, written independently of the Lean text, against
a direct implementation of the model, on pseudo-random tables. The type of
(colour, distance) in {'0', 'h', '1'} (Stay / ToHalf / ToOther, always flipping)
is a hash of the exact rational distance, subject to the one constraint the
proof needs: at each distance some colour is 'h' (otherwise synchronous steps
keep that distance for ever). Checked at every event: the event is enabled, the
Look reads the looking robot's own colour at a readable place, the robots are
not co-located at a Look, no configuration is gathered. Checked at every step:
the relay invariant holds again, and the frozen robot has completed a cycle.

Run:  python3 proof/relay_check.py            # a few seconds
      python3 proof/relay_check.py 3000 60     # more seeds, longer runs
"""
import hashlib
import random
import sys
from fractions import Fraction as F

LOOK, BW, EW, BM, EM = range(5)
LAM = {'0': F(0), 'h': F(1, 2), '1': F(1)}
JOINT = [('h', 'h'), ('h', '0'), ('h', '1'), ('0', 'h'), ('1', 'h')]


class Table:
    def __init__(self, seed, bias):
        self.seed, self.bias, self.cache = seed, bias, {}

    def T(self, col, x):
        assert x > 0
        if x not in self.cache:
            h = hashlib.sha256(f"{self.seed}|{x.numerator}/{x.denominator}".encode()).digest()
            r, acc = h[0] / 256.0, 0.0
            self.cache[x] = JOINT[-1]
            for o, w in zip(JOINT, self.bias):
                acc += w
                if r < acc:
                    self.cache[x] = o
                    break
        return self.cache[x][col]


class Gathered(Exception):
    pass


class Sim:
    """The model of Section 2: robot = [pos, col, phase, ncol, dest, land]."""

    def __init__(self, tab, r0, r1):
        self.tab, self.r, self.ems = tab, [list(r0), list(r1)], [0, 0]

    @staticmethod
    def settled(r, p):
        if r[2] == LOOK:
            return True
        return (r[5] if r[2] == EM else r[4]) == p

    def check(self):
        a, b = self.r
        if a[0] == b[0] and self.settled(a, a[0]) and self.settled(b, a[0]):
            raise Gathered()

    def look(self, i, p):
        me, ot = self.r[i], self.r[1 - i]
        assert me[2] == LOOK
        assert me[1] == ot[1] or (ot[2] == EW and me[1] == ot[3]), "own colour not readable"
        assert p == ot[0] or (ot[2] == EM and min(ot[0], ot[5]) <= p <= max(ot[0], ot[5]))
        assert p != me[0], "co-located Look"
        t = self.tab.T(me[1], abs(p - me[0]))
        me[3], me[4], me[2] = 1 - me[1], me[0] + (p - me[0]) * LAM[t], BW
        self.check()

    def step(self, i):
        me = self.r[i]
        assert me[2] != LOOK
        if me[2] == BW:
            me[2] = EW
        elif me[2] == EW:
            me[1], me[2] = me[3], BM
        elif me[2] == BM:
            me[5], me[2] = me[4], EM
        else:
            me[0], me[2] = me[5], LOOK
            self.ems[i] += 1
        self.check()

    def cycle(self, i, p):
        self.look(i, p)
        for _ in range(4):
            self.step(i)

    def finish(self, i):
        while self.r[i][2] != LOOK:
            self.step(i)


def mid(a, b):
    return (a + b) / 2


def in_relay(sim, i):
    """`Relay` of Relay.lean, without the box: robot i frozen, the other idle away from u and v,
    and not the fatal state"""
    fz, r = sim.r[i], sim.r[1 - i]
    if fz[2] != EW or fz[3] == fz[1] or r[2] != LOOK:
        return False
    u, v, w = fz[0], fz[4], r[0]
    if u == w or v == w:
        return False
    x = abs(u - w)
    return not (r[1] == fz[1] and v == mid(u, w) and sim.tab.T(r[1], x) == 'h'
                and sim.tab.T(1 - r[1], x / 2) == '1')


def od_step(sim, i):
    """`od_step`: the idle robot stands on the destination of the frozen robot i"""
    j = 1 - i
    u, v = sim.r[i][0], sim.r[i][4]
    assert sim.r[j][0] == v and u != v
    c = sim.r[j][1]
    t = sim.tab.T(c, abs(u - v))
    if t == 'h':
        sim.cycle(j, u)
    elif t == '0':
        sim.cycle(j, u)
        sim.cycle(j, u)
    else:
        assert c == sim.r[i][1], "fatal: it heads for u and would end with the other colour"
        sim.look(j, u); sim.step(j)              # heads for u, enters its window
        sim.finish(i)                            # the frozen robot lands on v
        sim.step(j); sim.step(j)                 # takes off for u
        sim.look(i, v + (u - v) / 3); sim.step(i)  # seen in flight, a third of the way
        sim.step(j)                              # lands on u
    assert in_relay(sim, i)


def relay_step(sim, i):
    """`relay_step`: the frozen robot i lands, the other robot is frozen"""
    assert in_relay(sim, i)
    j = 1 - i
    fz, r = sim.r[i], sim.r[j]
    u, v, w, c = fz[0], fz[4], r[0], r[1]
    aligned = c != fz[1]
    D = w + (u - w) * LAM[sim.tab.T(c, abs(u - w))]
    done = sim.ems[i]
    if D == v:
        sim.look(j, u); sim.step(j); sim.finish(i)
        od_step(sim, j)
    elif (aligned and D == mid(w, v) and sim.tab.T(c, abs(w - v)) == 'h'
          and sim.tab.T(1 - c, abs(w - v) / 2) == '1'):
        assert u == v                            # the frozen robot is not moving
        sim.cycle(j, u)
        sim.look(j, u); sim.step(j); sim.finish(i)
        od_step(sim, j)
    else:
        sim.look(j, u); sim.step(j); sim.finish(i)
    assert sim.ems[i] > done and in_relay(sim, j)


def enter(sim):
    """`relay_entry`, from both robots idle with one colour; None at a start the proof avoids"""
    a, b, k = sim.r[0][0], sim.r[1][0], sim.r[0][1]
    d = abs(b - a)
    t = sim.tab.T(k, d)
    if t == 'h' and sim.tab.T(1 - k, d / 2) == '1':
        return None
    sim.look(0, b); sim.step(0)
    if t == '1':
        od_step(sim, 0)
    assert in_relay(sim, 0)
    return 0


def run(seed, steps, bias, mode):
    rng = random.Random(seed)
    tab = Table(seed, bias)
    if mode == 'idle':
        d, k = F(rng.randint(1, 9), rng.choice([1, 2, 4])), rng.randint(0, 1)
        sim = Sim(tab, (F(0), k, LOOK, k, F(0), F(0)), (d, k, LOOK, k, d, d))
        i = enter(sim)
        if i is None:
            return 'avoided start'
    else:
        if mode == 'special':
            sc = F(rng.randint(1, 5), rng.choice([1, 2, 3, 4]))
            u, w = F(0), sc
            v = sc * rng.choice([F(0), F(1, 4), F(1, 2), F(3, 4), F(-1), F(-1, 2), F(2), F(3, 2)])
        else:
            u, v, w = (F(rng.randint(-8, 8), rng.choice([1, 2, 4, 8])) for _ in range(3))
        f, c = rng.randint(0, 1), rng.randint(0, 1)
        sim = Sim(tab, (u, f, EW, 1 - f, v, u), (w, c, LOOK, c, w, w))
        if u == w or not in_relay(sim, 0):
            return 'not a relay state'
        i = 0
    for _ in range(steps):
        relay_step(sim, i)
        i = 1 - i
    return 'ok'


def main():
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    biases = [(.2, .2, .2, .2, .2), (.6, .1, .1, .1, .1), (.1, .05, .4, .05, .4),
              (.34, 0, .33, 0, .33), (.1, .4, .05, .4, .05), (0, 0, .5, 0, .5),
              (0, 0, 1, 0, 0), (0, .5, 0, .5, 0), (1, 0, 0, 0, 0)]
    count = {}
    for seed in range(seeds):
        for bi, bias in enumerate(biases):
            for mode in ('idle', 'special', 'random'):
                res = run(seed * 100 + bi, steps, bias, mode)   # any failure raises
                count[(mode, res)] = count.get((mode, res), 0) + 1
    for k in sorted(count):
        print(f"{count[k]:>7}  {k[0]:<8} {k[1]}")
    print(f"every run: {steps} relay steps, no gathered configuration, invariant kept")


if __name__ == '__main__':
    main()
