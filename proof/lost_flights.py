#!/usr/bin/env python3
"""Fixed frames, three moves, tables with a trap: which flights are lost?

A flight <k; s -> t> is a configuration in which one robot is in flight and the other is
idle, both with colour k, the idle robot seeing the flight go from the coordinate s to the
coordinate t (Definition "Flight runs" of the note). It is

  LIVE    if some fair execution from it never gathers, every Look reading the looking
          robot's own colour;
  LOST    if there is none;
  DOOMED  if there is a trap at t whose toggling colour is k, and the entry (k, c) flips in
          place at every coordinate c of the path, from s to t.

The idle robot of a doomed flight can only flip in place, whatever it reads, and the flying
robot lands on the trap. This script tests the converse on band tables: is every flight
that is not doomed live? If that holds for every three-move algorithm, none of them solves
rendezvous with fixed frames: at a trap y both colours reach at y / 2, the flight that both
robots start there goes from 0 to -y / 2, and a flight that starts at 0 is never doomed.

Each flight is decided exactly. It is live when a flight run (`FRun`, with also the keep in
which the flying robot lands before the other moves) leads to both robots idle in a state
from which a cycle of macro-steps (`MStep`) is reached. Otherwise the explorer of
`own_colour_search.py` runs from the flight, in the complete model: it finds a fair cycle
(live), or closes without one (lost).

Run:  python3 proof/lost_flights.py --m 2 --tables 75 --flights 120             # 2 minutes on 8 cores
      python3 proof/lost_flights.py --m 3 --tables 160 --flights 100 --seed 2   # 7 minutes
      python3 proof/lost_flights.py --m 4 --tables 240 --flights 80 --seed 3    # 14 minutes

Results: 9 000, 16 000 and 19 200 flights, of which 81, 68 and 60 are doomed. Every doomed
flight is lost, every other flight is live, and none is left undecided.

For tables that are not band tables the converse is false as it stands, and true where each
side has only entries that flip or has no trap: see `flight_game.py`, which decides it.
"""
import argparse
import collections
import multiprocessing as mp
import random
import time
from fractions import Fraction as F

import fixed_unit_search as fus
import own_colour_search as ocs
from fixed_unit_search import EM
from own_colour_search import W, B, S, H, O, LAM


# ------------------------------------------------------------ the quick test: macro-steps
def make(same, m, depth=2, cap=600):
    """liveness by macro-steps and flight runs, and the definition of a doomed flight"""
    def cellof(z):
        return 2 * (fus.log2floor(abs(z)) % m) + (0 if z > 0 else 1)

    def ent(c, z):
        nc, mv = same[c][cellof(z)]
        return nc == c, LAM[mv]

    def norm(k, y):
        return k, y * fus.pow2(-m * (fus.log2floor(abs(y)) // m))

    def run_targets(k, s, t, d, acc):
        """the states [k', y'] in which a flight run from <k; s -> t> can land"""
        if t != 0:
            acc.add((k, t))
        if d == 0:
            return
        for c in ocs.flight_reads(s, t, m):
            kp, mu = ent(k, c)
            if kp:
                if mu != 0:
                    run_targets(k, s - mu * c, t - mu * c, d - 1, acc)      # keep
                    if t != 0:                                              # keep, the flying
                        run_targets(k, t, t - mu * c, d - 1, acc)           # robot lands first
            elif t != 0:
                kp3, l3 = ent(k, t)
                if not kp3:
                    if l3 != 0:
                        run_targets(1 - k, t - mu * c, (1 - l3) * t - mu * c, d - 1, acc)
                    if mu != 0:
                        run_targets(1 - k, (1 - l3) * t, (1 - l3) * t - mu * c, d - 1, acc)

    def steps(k, y):
        out = list(ocs.macro_steps(same, m, k, y))
        kp, lam = ent(k, y)
        if lam != 0:
            acc = set()
            run_targets(k if kp else 1 - k, (1 - lam) * y, (1 - 2 * lam) * y, depth, acc)
            if kp:
                run_targets(k, y, (1 - lam) * y, depth, acc)
            out += list(acc)
        return out

    live = set()

    def idle_live(k, y):
        """a cycle of macro-steps is reached from [k, y] (False: not found)"""
        st0 = norm(k, y)
        if st0 in live:
            return True
        index, order, adj = {st0: 0}, [st0], [[]]
        qi = 0
        while qi < len(order) and len(order) <= cap:
            kk, yy = order[qi]
            for nk, ny in steps(kk, yy):
                st = norm(nk, ny)
                if st in live:
                    live.add(st0)
                    return True
                j = index.get(st)
                if j is None:
                    j = len(order); index[st] = j; order.append(st); adj.append([])
                adj[qi].append(j)
            qi += 1
        n, colour = qi, [0] * qi
        for r in range(n):
            if colour[r]:
                continue
            stack = [(r, 0)]
            colour[r] = 1
            while stack:
                v, i = stack[-1]
                if i < len(adj[v]):
                    stack[-1] = (v, i + 1)
                    w = adj[v][i]
                    if w >= n:
                        continue
                    if colour[w] == 1:
                        live.add(st0)
                        return True
                    if colour[w] == 0:
                        colour[w] = 1
                        stack.append((w, 0))
                else:
                    colour[v] = 2
                    stack.pop()
        return False

    def flight_live(k, s, t):
        acc = set()
        run_targets(k, s, t, 3, acc)
        return any(idle_live(kk, yy) for kk, yy in acc)

    def trap_at(k, t):
        """a trap at t with toggling colour k"""
        o, sd = 1 - k, (0 if t > 0 else 1)
        return (same[k][cellof(t)] == (o, S) and same[o][cellof(t)] == (k, H)
                and same[k][cellof(t / 2)] == (o, O) and same[o][cellof(t / 2)] == (k, O)
                and all(same[c][2 * b + sd][0] != c for c in (W, B) for b in range(m)))

    def path_cells(s, t):
        """the cells (band, side) of the coordinates between s and t, 0 excluded"""
        cells = set()

        def side(lo, hi, sd):                # the distances from lo to hi; lo = 0: down to 0
            if lo == 0 or fus.log2floor(hi) - fus.log2floor(lo) >= m - 1:
                cells.update(2 * b + sd for b in range(m))
            else:
                cells.update(2 * (j % m) + sd
                             for j in range(fus.log2floor(lo), fus.log2floor(hi) + 1))
        lo, hi = min(s, t), max(s, t)
        if lo > 0:
            side(lo, hi, 0)
        elif hi < 0:
            side(-hi, -lo, 1)
        else:
            if hi > 0:
                side(F(0), hi, 0)
            if lo < 0:
                side(F(0), -lo, 1)
        return cells

    def doomed(k, s, t):
        return (t != 0 and trap_at(k, t)
                and all(same[k][ce] == (1 - k, S) for ce in path_cells(s, t)))

    return flight_live, doomed


# ------------------------------------------------------------ the exact test: the explorer
def explore_from(f, start, cap):
    """(a fair cycle that never gathers is reached, the search is closed)"""
    index, order, adj = {}, [], []
    k = ocs.normalise(start)
    index[k] = 0; order.append(k); adj.append(None)
    qi = 0
    while qi < len(order) and len(order) <= cap:
        st = order[qi]
        out = []
        for i in (0, 1):
            for nx in ocs.successors(f, st, i):
                if fus.gathered(nx):
                    continue
                k = ocs.normalise(nx)
                j = index.get(k)
                if j is None:
                    j = len(order); index[k] = j; order.append(k); adj.append(None)
                out.append((j, i))
        adj[qi] = out
        qi += 1
    return fus.fair_scc(adj, qi), qi == len(order)


def exact_live(f, k, s, t, caps):
    """robot 0 idle at 0, robot 1 in flight from s to t (the coordinate is pos1 - pos0)"""
    start = (ocs.idle(F(0), k), (s, k, EM, k, t, t, 0))
    for cap in caps:
        ref, closed = explore_from(f, start, cap)
        if ref:
            return True
        if closed:
            return False
    return None


# ------------------------------------------------------------ the test
def geometry(s, t):
    if s == 0:
        return 'launch'
    if s * t < 0:
        return 'crossing'
    return 'depart' if abs(t) > abs(s) else 'approach'


def job(args):
    T, m, seed, per, caps = args
    ocs.init(m, (S, H, O), True, True)
    rng = random.Random(seed)
    pts = [sg * r * fus.pow2(j) for sg in (1, -1) for r in (F(1), F(3, 2)) for j in range(-m, m)]
    flight_live, doomed = make(T, m)
    flights = [(k, s, t) for k in (W, B) for s in pts + [F(0)] for t in pts if s != t]
    rng.shuffle(flights)
    cnt, odd = collections.Counter(), []
    for k, s, t in flights[:per]:
        d = doomed(k, s, t)
        lv, how = flight_live(k, s, t), 'macro-steps'
        if not lv:
            lv, how = exact_live(T, k, s, t, caps), 'explorer'
        res = 'live' if lv else 'undecided' if lv is None else 'lost'
        cnt[(geometry(s, t), 'doomed' if d else 'not doomed', res, how)] += 1
        if (d and lv) or ((not d) and lv is not True):
            odd.append(f"{ocs.show(T, m)} | <{'WB'[k]}; {s} -> {t}> "
                       f"{'doomed' if d else 'not doomed'}, {res}")
    return cnt, odd


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=2)
    ap.add_argument('--tables', type=int, default=75)
    ap.add_argument('--flights', type=int, default=120)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--caps', default='2000,20000,300000')
    a = ap.parse_args()
    caps = tuple(int(x) for x in a.caps.split(','))
    ocs.init(a.m, (S, H, O), True, True)
    tabs = ocs.random_trap_tables(a.m, a.tables, a.seed, hard=True)
    t0 = time.time()
    cnt, odd = collections.Counter(), []
    with mp.Pool(a.procs) as pool:
        jobs = [(T, a.m, a.seed + i, a.flights, caps) for i, T in enumerate(tabs)]
        for c, o in pool.imap_unordered(job, jobs):
            cnt.update(c)
            odd += o
    print(f"m={a.m}: {len(tabs)} tables with a trap, no endless simple run and no entry that "
          f"keeps and halves; {sum(cnt.values())} flights ({time.time() - t0:.0f}s)")
    tot = collections.Counter()
    for (geo, d, res, how), v in cnt.items():
        tot[(d, res)] += v
    for key in sorted(tot):
        print(f"  {key[0]:11} {key[1]:10} {tot[key]:>7}")
    print("  by geometry and method:")
    for key in sorted(cnt):
        print(f"    {key[0]:9} {key[1]:11} {key[2]:10} {key[3]:11} {cnt[key]:>6}")
    print(f"  {len(odd)} flights that are doomed and live, or not doomed and not live")
    for o in odd[:30]:
        print("   ", o)


if __name__ == '__main__':
    main()
