#!/usr/bin/env python3
"""A unit for each robot: the round lemma, replayed against random tables.

Experiment of 2026-12-23; the lemma is proved in lean/RegularLights/Rounds.lean.

Round lemma.  Let a two-colour table be such that no entry keeps its colour and stays or
reaches, every keep-run ends, at no reading do both colours stay or reach (Corollary
thm:fixed(2), (3)), and no solo run comes back to its start.  Let the robots have any
units.  From both robots idle with one colour c, at different points, the adversary lets
a robot complete a cycle and comes back to such a state:

  * a robot whose entry keeps the colour completes a cycle alone;
  * if both entries flip and head for different points, both robots Look and move;
  * if both head for one point m (one of them may stand on it), both Look, one stays in
    its write window, and the other one, j, goes to m and runs on alone, reading its own
    colour in the window.  As soon as j has the new colour away from m, the frozen robot
    completes its move.  If j, with the old colour, heads exactly for the frozen robot,
    it Looks, the frozen robot completes its move, then j does.  This needs that j, at m,
    does not head exactly for the place of the other robot;
  * if each robot would, but the new colour keeps itself at some reading below the one
    that j has of that place, the other robot waits in its window, j goes to m, the other
    one takes off, j reads it in flight at that reading, keeps its colour and steps off
    m, and the other one lands.

The only exception is a locked meeting: both flip and head for a point m where neither
stands, and each of them, at m with the new colour, flips and reaches the place that the
other one left, and flips at every shorter reading.  With a common unit this reads:
(c, y) flips and halves, and (not c) flips at every reading up to y/2 and reaches at y/2.

The replay draws the table lazily, entry by entry, from a hostile designer: before each
Look it is told the fractions that would bring two points together, and it uses one of
them with probability h.  Model of fractions_check.py (Look, BeginWrite, EndWrite,
BeginMove, EndMove; regular lights; rigid moves; every Look reads the colour of the robot
that Looks; a gathered configuration stops the run with an error).  Robot i reads
distances in its own unit.  A table is dropped when it shows a keep-run or a solo run that
comes back to its start, since no solution with a common unit has one.  At a meeting where
both robots would head for the place of the other one, the designer may declare that the
new colour flips at every shorter reading (with probability 0, 1/2 or 1, drawn per table):
the run then stops at a locked meeting.  Otherwise the adversary looks for a reading at
which the new colour keeps itself, among the entries drawn so far, then among new ones.

Result (4,000 tables, 300 moves each, units equal or not): no run gathers; 1,756 runs go
on to the end, 118 stop at a locked meeting (75 with different units, 43 with equal
units), 2,126 tables are dropped; 2,213 moves are reads in flight.

    python3 hub_check.py [tables] [moves]        (default 4000 300, about two minutes)
"""
import random, sys, collections
from fractions import Fraction as F
import fractions_check as fc
from fractions_check import idle, look, step, upto, finish, LOOK, BW, EW, BM, EM

class Refuted(Exception): pass
class Locked(Exception): pass
class Cut(Exception): pass

class Designer:
    def __init__(self, rng, h, pkeep, zrng):
        self.rng, self.h, self.pkeep, self.e, self.hints = rng, h, pkeep, {}, []
        self.zrng, self.pzone = zrng, zrng.choice([F(0), F(1, 2), F(1)])
        self.zone = [F(0), F(0)]          # colour k flips at every reading below zone[k]
    def declare(self, k, R):
        """asked at a meeting: does colour k flip at every reading below R?"""
        if R <= self.zone[k]: return True
        if any(kk == k and y < R and e[0] for (kk, y), e in self.e.items()): return False
        if self.zrng.random() < self.pzone: self.zone[k] = R
        return R <= self.zone[k]
    def __call__(self, c, y):
        if (c, y) not in self.e: self.e[(c, y)] = self.draw(c, y)
        return self.e[(c, y)]
    def draw(self, c, y):
        rng = self.rng
        other = self.e.get((1 - c, y))
        for _ in range(1000):
            if self.hints and rng.random() < self.h: lam = rng.choice(self.hints)
            elif rng.random() < 0.4: lam = rng.choice([F(1, 4), F(1, 2), 1, 2]) * rng.choice([1, 1, -1]) / y   # a step
            else: lam = rng.choice([F(0), F(1), F(1, 2), F(1, 3), F(2, 3), F(1, 4), F(3, 4), F(-1, 2), F(3, 2), F(2)])
            lam = F(lam)
            keep = rng.random() < self.pkeep and y >= self.zone[c]
            if keep and lam in (0, 1): continue                       # Corollary 24(2)
            if other is not None and other[1] in (0, 1) and lam in (0, 1): continue   # Corollary 24(3)
            return (keep, lam)
        raise AssertionError('designer stuck')

def frac_to(q, p, t):
    """fraction of the way from q towards p that lands on t"""
    return (t - q) / (p - q)

def flight_reading(D, k, R, far):
    """a reading below R at which colour k keeps itself, or None; far = the fractions that
    would send the reader, from that reading, to the two places that the robots left"""
    old = sorted(y for (kk, y), e in D.e.items() if kk == k and y < R and e[0])
    if old: return D.zrng.choice(old)
    if D.declare(k, R): return None
    for _ in range(200):
        y = R * F(D.zrng.randint(1, 96), 97)
        D.hints = [f / y for f in far]
        if D(k, y)[0]: return y
    raise Cut('no keep among 200 readings')

def flight_move(T, st, j, m, p, t):
    """the flight passage: f waits in its window, j goes to m, f takes off, j reads it at
    distance t from m, keeps its colour and steps off m, and f lands"""
    f = 1 - j
    st = upto(st, f, EW)
    st = finish(st, j)
    assert st[j][0] == m
    st = upto(st, f, EM)                               # f in flight from p[f] to m
    q = m + (p[f] - m) * t / abs(p[f] - m)             # its point at distance t from m
    st = look(T[j], st, j, q)
    assert st[j][3] == st[j][1] and st[j][4] != m      # j keeps its colour and leaves m
    st = finish(st, f)                                 # f lands on m, where j owes a move
    return finish(st, j)

def hub_move(D, u, st, turn):
    """one move of the adversary from both idle, same colour; returns the new state"""
    T = [lambda c, d, k=k: D(c, d / u[k]) for k in (0, 1)]
    assert st[0][2] == LOOK and st[1][2] == LOOK and st[0][1] == st[1][1] and st[0][0] != st[1][0]
    c = st[0][1]; p = [st[0][0], st[1][0]]; d = abs(p[0] - p[1])
    ent = []
    for i in (0, 1):
        D.hints = [F(0), F(1)] + ([1 - ent[0][1]] if i == 1 else [])
        ent.append(T[i](c, d))
    keepers = [i for i in (0, 1) if ent[i][0]]
    if keepers:                                        # a solo step of a robot that keeps
        i = keepers[turn % len(keepers)]
        return finish(look(T[i], st, i, p[1 - i]), i), 'keep'
    dest = [p[i] + (p[1 - i] - p[i]) * ent[i][1] for i in (0, 1)]
    st = look(T[0], st, 0, p[1]); st = look(T[1], st, 1, p[0])
    if dest[0] != dest[1]:                             # both flip, different destinations
        return finish(finish(st, 0), 1), 'flip'
    m = dest[0]
    if m == p[0] or m == p[1]:                         # one reaches, the other flips in place
        j = 0 if m == p[0] else 1
        kind = 'reach+in place'
    else:                                              # both head for m: who runs?
        ok = []
        for j in (0, 1):
            D.hints = [F(1), F(0)]
            if T[j](1 - c, abs(m - p[1 - j]))[1] != 1: ok.append(j)
        if not ok:                                     # both would cross: a read in flight
            for j in ((0, 1) if turn % 2 == 0 else (1, 0)):
                R = abs(m - p[1 - j]) / u[j]           # the reading that j has of the other place
                y = flight_reading(D, 1 - c, R, [R, -abs(m - p[j]) / u[j]])
                if y is not None:
                    return flight_move(T, st, j, m, p, y * u[j]), 'meeting, flight'
            raise Locked()
        j = ok[turn % len(ok)]; kind = 'meeting'
    f = 1 - j
    st = upto(st, f, EW)                               # f frozen in its window, owes a move to m
    st = finish(st, j)                                 # j stands on m with the new colour
    assert st[j][0] == m and st[j][1] == 1 - c
    seen = set()
    for _ in range(400):
        col, q = st[j][1], st[j][0]
        if col == 1 - c and q != m:                    # release
            st = finish(st, f)
            return st, kind + ', release'
        if (col, q) in seen: raise Refuted('periodic solo run')
        seen.add((col, q))
        D.hints = [F(1), F(0)] + ([frac_to(q, p[f], m)] if q != m else [])
        keep, lam = T[j](col, abs(q - p[f]))
        if lam == 1:                                   # the run ends: j heads exactly for f
            assert col == c and not keep
            st = look(T[j], st, j, p[f])
            st = finish(st, f)
            st = finish(st, j)
            return st, kind + ', exchange'
        st = finish(look(T[j], st, j, p[f]), j)
    raise Refuted('keep-run of more than 400 steps')

def run(seed, moves):
    rng = random.Random(seed)
    D = Designer(rng, rng.choice([0.2, 0.5, 0.8]), rng.choice([0.1, 0.3, 0.5]),
                 random.Random(7919 * seed + 1))
    rho = rng.choice([F(1), F(1), F(2), F(3, 2), F(5, 4), F(7, 5), F(1, 3), F(1009, 1000), F(rng.randint(1, 400), rng.randint(1, 400))])
    u = (F(1), rho)
    d0 = F(rng.randint(1, 4000), 997)
    c0 = rng.randint(0, 1)
    st = (idle(F(0), c0), idle(d0, c0))
    kinds = collections.Counter(); fc.EMLOG.clear(); last = [0, 0]; gap = 0
    solo = None; seen = set()          # the robot that alone has completed cycles lately, and its readings
    for n in range(moves):
        before = len(fc.EMLOG)
        key = (st[0][1], abs(st[0][0] - st[1][0]))
        try: st, kind = hub_move(D, u, st, n)
        except Locked: return 'locked', kinds, rho
        except Cut as x: return 'cut: ' + x.args[0], kinds, rho
        except Refuted as x: return 'refuted: ' + x.args[0], kinds, rho
        kinds[kind] += 1
        assert st[0][2] == LOOK and st[1][2] == LOOK and st[0][1] == st[1][1] and st[0][0] != st[1][0]
        done = set(fc.EMLOG[before:])
        assert done, 'no cycle completed'
        if len(done) == 1:             # a solo keep step
            (i,) = done
            if solo != i: solo, seen = i, set()
            if key in seen: return 'refuted: periodic keep-run', kinds, rho
            seen.add(key)
            if len(seen) > 150: return 'cut: keep-run of more than 150 steps', kinds, rho
        else: solo, seen = None, set()
        for i in (0, 1):
            if i in done: last[i] = n
        gap = max(gap, n - min(last))
    if gap > 151: return 'unfair? gap %d' % gap, kinds, rho
    return 'ok', kinds, rho

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    out = collections.Counter(); kinds = collections.Counter(); lockrho = collections.Counter()
    for seed in range(N):
        r, k, rho = run(seed, M)
        out[r] += 1; kinds.update(k)
        if r == 'locked': lockrho['equal units' if rho == 1 else 'different units'] += 1
    print('tables:', N, 'moves per table:', M)
    for k, v in sorted(out.items(), key=lambda t: -t[1]): print('  %-40s %d' % (k, v))
    print('moves by kind:', dict(kinds))
    print('locked meetings by units:', dict(lockrho))
