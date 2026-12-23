#!/usr/bin/env python3
"""Fixed units, moves between the two robots: the adversary of Convex.lean, replayed event by event.

`RegularLights.no_rendezvous_of_convex_near` (lean/RegularLights/Convex.lean) proves
that an algorithm fails with a common known unit if, at every distance up to some
X, a robot that reads its own colour heads for a point between itself and the other
robot, both included: the fraction of the way and the next colour depend on the
distance in any way. This script runs the adversary of that proof in the direct
implementation of the model of fractions_check.py (every Look is checked: own
colour readable, position readable, robots apart; a gathered configuration stops
the run). It is written from the text of the proof, not from the Lean file.

The tables are drawn lazily, by a hostile designer: each time the adversary is
about to Look, the designer is told the lengths of move that would make two
destinations coincide, and with probability h it uses one of them. The other moves
are 0, 1, 1/2, k/8, and steps of fixed length 2^-j and 2^-j / 2. The designer
respects the two facts that the proof takes from earlier results: an entry that
keeps its colour neither stays nor reaches, and at no distance do both colours stay
or reach. Colour 1 flips at every distance; colour 0 does too (tables `flip`), or
keeps at arbitrarily small distances (tables `mixed`).

After each turn the script checks that the state is good, in the sense of the proof,
that the frozen robot completed a move, and that the other did too if the roles did
not change.

Run:  python3 proof/convex_check.py               # 300 tables of each sort, 60 turns each
      python3 proof/convex_check.py 2000 100
"""
import collections
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, look, step, LOOK, EW, EM

X = F(1)
TRIES = 400


class Lost(Exception):
    """the table drawn loses by an earlier result (a robot alone keeps its colour for ever)"""


class Designer:
    def __init__(self, rng, mixed, h):
        self.t, self.r, self.mixed, self.h, self.want = {}, rng, mixed, h, []
        self.w = [rng.random() + .02 for _ in range(6)]
        self.pk = rng.choice([.2, .5, .8])

    def __call__(self, c, x):
        assert 0 < x <= X, 'distance outside (0, X]'
        if (c, x) not in self.t:
            self.t[c, x] = self.draw(c, x)
        return self.t[c, x]

    def draw(self, c, x):
        r, o = self.r, self.t.get((1 - c, x))
        while True:
            keep = self.mixed and c == 0 and r.random() < self.pk
            q = F(1)
            while q > x:
                q /= 2
            if self.want and r.random() < self.h:
                lam = r.choice(self.want) / x
            else:
                lam = r.choices([F(0), F(1), F(1, 2), F(r.randint(1, 7), 8), q / x, q / 2 / x],
                                weights=self.w)[0]
            if 0 <= lam <= 1 and not (lam in (0, 1) and (keep or (o and o[1] in (0, 1)))):
                return keep, lam

    def zone(self, c):
        """does colour c flip up to X?"""
        return c == 1 or not self.mixed


class Adversary:
    def __init__(self, T):
        self.T, self.events, self.done, self.kinds = T, 0, [0, 0], collections.Counter()

    # ---- events
    def look(self, i, p):
        self.st = look(self.T, self.st, i, p)
        self.events += 1

    def to(self, i, phase):
        while self.st[i][2] != phase:
            self.done[i] += self.st[i][2] == EM
            self.st = step(self.st, i)
            self.events += 1

    # ---- entries
    def g(self, c, x):
        return x * self.T(c, x)[1]

    def flips(self, c, x):
        return not self.T(c, x)[0]

    def walk_end(self, c, x):
        for _ in range(TRIES):
            if self.flips(c, x):
                return x
            x -= self.g(c, x)
        raise Lost('keeps its colour for ever')

    def small(self, c, bound, keeps=False):
        """a distance up to the bound at which c flips (or keeps)"""
        z = bound
        for _ in range(TRIES):
            if self.T(c, z)[0] == keeps:
                return z
            z /= self.T.r.choice([2, 3, 5])
        raise Lost('no such small distance')

    # ---- the form: robot 1 - i frozen from k to 1 - k, owing w; robot i idle with colour c at y
    def form(self):
        fr, m = self.st[1 - self.i], self.st[self.i]
        assert fr[2] == EW and fr[3] == 1 - fr[1] and m[2] == LOOK and m[0] != fr[0], 'not the form'
        u = 1 if m[0] > fr[0] else -1
        return fr[1], m[1], (m[0] - fr[0]) * u, (fr[4] - fr[0]) * u

    def hint(self):
        k, c, y, w = self.form()
        self.T.want = [v for v in (y - w, w, y - 2 * w, abs(y - w) / 2, y / 2) if v > 0]

    def step(self):
        self.look(self.i, self.st[1 - self.i][0])
        self.to(self.i, LOOK)

    def run(self):
        for _ in range(TRIES):
            k, c, y, w = self.form()
            if self.flips(c, y):
                return
            self.step()
        raise Lost('keeps its colour for ever')

    def swap(self):
        i, o = self.i, 1 - self.i
        self.look(i, self.st[o][0])
        self.to(i, EW)
        self.to(o, LOOK)
        self.i = o

    def choose(self, c, bound, y):
        """the distance of a read in flight: the state that follows, at the end of the walk of c from y,
        must be good"""
        r = self.walk_end(c, y)
        rest = r - self.g(c, r)
        self.T.want = [v for v in (rest, r) if v > 0]
        m = min([bound, r / 2] + ([rest / 2] if rest > 0 else []))
        return self.small(c, m)

    def read_flight(self, i, z):
        """robot i reads the other one, which takes off from where i stands, at distance z, and freezes;
        the other one lands"""
        o = 1 - i
        p, q = self.st[i][0], self.st[o][4]
        self.to(o, EM)
        self.look(i, p + z * (1 if q > p else -1))
        self.to(i, EW)
        self.to(o, LOOK)
        self.i = o

    def land(self):
        k, c, y, w = self.form()
        i = self.i
        self.step()
        self.read_flight(i, self.choose(1 - k, w, w))
        self.run()

    def escape(self):
        k, c, y, w = self.form()
        i, o = self.i, 1 - self.i
        z = self.small(c, w, keeps=True)
        p = self.g(c, z)
        self.to(o, EM)
        v, f = self.st[i][0], self.st[o][0]
        self.look(i, v + z * (1 if f > v else -1))
        self.to(i, EW)
        self.to(o, LOOK)
        self.read_flight(o, self.choose(c, p, p))
        self.run()

    # ---- the states
    def blocked(self, k, c, d):
        return c == 1 - k and self.T.zone(c) and self.T(c, d)[1] == 1

    def fatal(self, k, c, y, w):
        return c == k and 0 < w < y and w == y - self.g(k, y) and self.T.zone(1 - k) \
            and self.T(1 - k, w)[1] == 1 and self.T(1 - k, y - w)[1] == 1

    def check_good(self):
        k, c, y, w = self.form()
        assert 0 < y <= X and w <= X and y - w <= X, 'not bounded'
        assert y != w and self.flips(c, y) and not self.fatal(k, c, y, w), 'not good'

    # ---- the strategy
    def past(self):
        """y < w: the frozen robot goes past the idle one"""
        self.kinds['past'] += 1
        self.run()
        self.swap()
        self.run()

    def on(self):
        """the idle robot stands where the frozen one is heading, and is not blocked"""
        self.kinds['on'] += 1
        self.run()
        k, c, y, w = self.form()
        if y != w:
            return self.past()
        assert not self.blocked(k, c, w), 'blocked'
        lam = self.T(c, w)[1]
        if lam == 0:
            self.step()
            lam = self.T(1 - c, w)[1]
            assert 0 < lam < 1
        if 0 < lam < 1:
            self.step()
            self.past()
        elif c == k:
            self.kinds['land'] += 1
            self.land()
        else:
            self.kinds['escape'] += 1
            self.escape()

    def turn(self):
        self.hint()
        k, c, y, w = self.form()
        if y < w:
            return self.past()
        g = self.g(c, y)
        r = self.walk_end(1 - k, y - w)           # where the robot that lands would walk to
        if r != g:
            if not self.fatal(c, 1 - k, r, g):
                self.kinds['swap'] += 1
                self.swap()
                return self.run()
            self.kinds['avoid'] += 1
            self.step()
            return self.turn()
        if not self.blocked(c, 1 - k, r):
            self.swap()
        else:
            assert w == y - g > 0
            self.step()
        self.on()

    def start(self):
        for j in range(60):
            x = X / 2 ** j
            if self.T(1, x)[1] == 1:
                break
        else:
            x = X
        if not self.T.mixed:
            for j in range(60):
                if self.T(0, X / 2 ** j)[1] == 1:
                    x = X / 2 ** j
                    self.st, self.i = (idle(F(0), 0), idle(x, 0)), 0
                    break
            else:
                self.st, self.i = (idle(F(0), 1), idle(x, 1)), 0
        else:
            self.st, self.i = (idle(F(0), 1), idle(x, 1)), 0
        self.look(1, F(0))
        self.to(1, EW)
        k, c, y, w = self.form()
        if y == w:
            self.on()


def play(seed, turns, mixed, h):
    a = Adversary(Designer(random.Random(seed), mixed, h))
    a.start()
    a.check_good()
    for _ in range(turns):
        i, before = a.i, list(a.done)
        a.turn()
        a.check_good()
        moved = [a.done[r] > before[r] for r in (0, 1)]
        assert moved[1 - i] and (a.i != i or moved[i]), 'a robot that should have moved has not'
    return a


def main():
    tables = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    turns = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    failed = 0
    for mixed in (False, True):
        for h in (0, .3, .7, .95):
            out, kinds, events, least = collections.Counter(), collections.Counter(), 0, None
            first = None
            for seed in range(tables):
                try:
                    a = play(seed, turns, mixed, h)
                except Lost as e:
                    out['table refuted earlier: %s' % e] += 1
                    continue
                except (AssertionError, fc.Stuck) as e:
                    out['FAILED'] += 1
                    failed += 1
                    first = first or (seed, repr(e))
                    continue
                out['ok'] += 1
                kinds += a.kinds
                events += a.events
                least = min(a.done) if least is None else min(least, *a.done)
            print('mixed' if mixed else 'flip ', 'h=%-4s' % h, dict(out), 'events', events,
                  'least moves of a robot', least, dict(kinds), first or '', flush=True)
    print('failures:', failed)
    sys.exit(failed > 0)


if __name__ == '__main__':
    main()
