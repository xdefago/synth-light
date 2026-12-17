#!/usr/bin/env python3
"""Fixed frames with DIFFERENT units: a census of dead ends.

Every theorem of lean/RegularLights/Oriented*.lean gives the two robots mirror-image frames with
a COMMON unit. The model of fixed frames also lets the adversary give them different units, and no
proof uses that. This script measures what it changes, on the side-aware three-move band tables
of `own_colour_search.py --sides`.

Robot 0 has unit 1 and robot 1 has unit r, the "ratio"; the orientations are mirror images. For
each table and each ratio the own-colour explorer runs once, from all the starts "both robots
idle, one colour, at a signed span", and every start is classified:

  L  live       a fair gather-free cycle is reachable from it
  D  dead       everything reachable from it is explored, and holds no such cycle
  ?  undecided  the cap was reached first

A dead start is only a proxy: the adversary may start elsewhere. With ratio 1 the dead starts of a
table with a trap are the dead ends of that trap (`Trap` in OrientedFlight.lean). With another
ratio they are of two kinds: both robots halve and flip, or one robot stays and flips while the
other reaches and flips (the "lock" of `lock_check.py`).

Scaling one unit by 2^m keeps the bands, and exchanging the robots turns the ratio r into 1/r. So
with m bands the dyadic ratios that differ are 2^j for 0 <= j <= m/2: two or three bands have one
non-trivial ratio (2), four bands have two (2 and 4). With three bands, ratio 4 repeats ratio 2.

Tables (--tables)
  traps   every table with a trap, up to symmetry, that the theorems on whole ranges of
          coordinates leave (default); `--sample N` draws N of them
  open    N random tables that those theorems leave (needs --sample)
  all     N random tables (needs --sample)

Output: one JSON line per table, {"i", "table", "res": {ratio: [verdicts, states]}}. The verdicts
are one letter per start, in the order: colour (W, B); span (2^b then 3 * 2^(b-1), for each band
b); side (+, -). `lock_check.py` and `lock_flights.py` read these files.

Run:  python3 proof/unit_ratio_census.py 2 results/unit-ratio-census-m2-traps.jsonl      # 11 minutes on 8 cores
      python3 proof/unit_ratio_census.py 3 results/unit-ratio-census-m3-traps-sample200.jsonl \\
          --sample 200 --seed 7 --ratios 1,2,4 --caps 3000,20000,60000                    # 11 minutes
      python3 proof/unit_ratio_census.py 2 results/unit-ratio-census-m2-open-sample2000.jsonl \\
          --tables open --sample 2000 --seed 7 --caps 3000,20000                          # 11 minutes
"""
import argparse
import json
import multiprocessing as mp
import os
import random
import sys
import time
from collections import deque
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fixed_unit_search as fus
import own_colour_search as ocs
from fixed_unit_search import W, B

ap = argparse.ArgumentParser()
ap.add_argument('m', type=int)
ap.add_argument('out')
ap.add_argument('--tables', default='traps', choices=('traps', 'open', 'all'))
ap.add_argument('--sample', type=int, default=0)
ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--ratios', default='1,2')
ap.add_argument('--caps', default='3000,20000,100000')
ap.add_argument('--procs', type=int, default=8)
ARGS = ap.parse_args()

M = ARGS.m
CAPS = [int(x) for x in ARGS.caps.split(',')]
RATIOS = [F(x) for x in ARGS.ratios.split(',')]
SPANS = [F(2) ** b * k for b in range(M) for k in (F(1), F(3, 2))]
STARTS = [(c, s, o) for c in (W, B) for s in SPANS for o in (0, 1)]


def setup(ratio):
    """mirror orientations, units 1 and `ratio`"""
    ocs.SIDES, ocs.MONO, ocs.ORI = True, False, (1, -1)
    fus.init(M, (F(1), ratio), (fus.S, fus.H, fus.O), False, True)


def components(adj, n):
    """strongly connected components of the n explored states (Tarjan, iterative)"""
    index, low, onst, stack, comp = [-1] * n, [0] * n, [False] * n, [], [-1] * n
    c = idx = 0
    for root in range(n):
        if index[root] != -1:
            continue
        work = [(root, 0)]
        index[root] = low[root] = idx
        idx += 1
        stack.append(root)
        onst[root] = True
        while work:
            v, pi = work[-1]
            edges = adj[v]
            if pi < len(edges):
                work[-1] = (v, pi + 1)
                w = edges[pi][0]
                if w >= n:
                    continue
                if index[w] == -1:
                    index[w] = low[w] = idx
                    idx += 1
                    stack.append(w)
                    onst[w] = True
                    work.append((w, 0))
                elif onst[w]:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    u = work[-1][0]
                    low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    while True:
                        w = stack.pop()
                        onst[w] = False
                        comp[w] = c
                        if w == v:
                            break
                    c += 1
    return comp


def census(f, cap):
    """one exploration from all the starts; a verdict per start, and the number of states"""
    index, order, adj, sid = {}, [], [], []
    for c, s, o in STARTS:
        st = (ocs.idle(F(0), c), ocs.idle(s, c)) if o == 0 else (ocs.idle(s, c), ocs.idle(F(0), c))
        k = ocs.normalise(st)
        if k not in index:
            index[k] = len(order)
            order.append(k)
            adj.append(None)
        sid.append(index[k])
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
                    j = len(order)
                    index[k] = j
                    order.append(k)
                    adj.append(None)
                out.append((j, i))
        adj[qi] = out
        qi += 1
    n = qi
    comp = components(adj, n)
    robots = {}
    for v in range(n):
        for w, i in adj[v]:
            if w < n and comp[w] == comp[v]:
                robots.setdefault(comp[v], set()).add(i)
    fair = {c for c, s in robots.items() if len(s) == 2}
    rev = [[] for _ in range(n)]
    for v in range(n):
        for w, _ in adj[v]:
            if w < n:
                rev[w].append(v)
    live = [False] * n
    dq = deque(v for v in range(n) if comp[v] in fair)
    for v in dq:
        live[v] = True
    while dq:
        v = dq.popleft()
        for u in rev[v]:
            if not live[u]:
                live[u] = True
                dq.append(u)
    res = []
    for s in sid:
        if s < n and live[s]:
            res.append('L')
            continue
        seen, dq, unexplored = {s}, deque([s]), s >= n
        while dq and not unexplored:
            v = dq.popleft()
            for w, _ in adj[v]:
                if w >= n:
                    unexplored = True
                    break
                if w not in seen:
                    seen.add(w)
                    dq.append(w)
        res.append('?' if unexplored else 'D')
    return ''.join(res), len(order)


def job(args):
    ti, f = args
    out = {}
    for r in RATIOS:
        setup(r)
        for cap in CAPS:
            res, n = census(f, cap)
            if '?' not in res:
                break
        out[str(r)] = (res, n)
    return ti, ocs.show(f, M), out


def tables():
    setup(F(1))
    rng = random.Random(ARGS.seed)
    if ARGS.tables == 'traps':
        tabs = [t for t in ocs.trap_tables(M) if ocs.classify_zone(t, M) == 'open']
        if ARGS.sample:
            rng.shuffle(tabs)
            tabs = tabs[:ARGS.sample]
        return tabs
    if not ARGS.sample:
        sys.exit(f'--tables {ARGS.tables} needs --sample')
    acts = [(c, mv) for c in (W, B) for mv in (fus.S, fus.H, fus.O)]
    draw = lambda: tuple(tuple(rng.choice(acts) for _ in range(2 * M)) for _ in (W, B))
    if ARGS.tables == 'all':
        return [draw() for _ in range(ARGS.sample)]
    tabs = []
    while len(tabs) < ARGS.sample:
        t = draw()
        if ocs.classify_zone(t, M) == 'open':
            tabs.append(t)
    return tabs


def main():
    tabs = tables()
    print(f"m={M} tables={ARGS.tables}: {len(tabs)} tables, {len(STARTS)} starts each, ratios "
          f"{[str(r) for r in RATIOS]}, caps {CAPS}", flush=True)
    t0 = time.time()
    agg = {str(r): dict(L=0, D=0, U=0, with_dead=0, no_live=0, undecided=0) for r in RATIOS}
    everywhere = 0
    with open(ARGS.out, 'w') as fh, mp.Pool(ARGS.procs) as pool:
        for k, (ti, text, out) in enumerate(pool.imap_unordered(job, list(enumerate(tabs)),
                                                                 chunksize=1)):
            fh.write(json.dumps({'i': ti, 'table': text, 'res': out}) + '\n')
            fh.flush()
            for r, (res, _) in out.items():
                a = agg[r]
                a['L'] += res.count('L')
                a['D'] += res.count('D')
                a['U'] += res.count('?')
                a['with_dead'] += 'D' in res
                a['no_live'] += 'L' not in res
                a['undecided'] += '?' in res
            everywhere += all('D' in res for res, _ in out.values())
            if (k + 1) % 20 == 0:
                print(f"  {k + 1}/{len(tabs)}  {time.time() - t0:.0f}s  "
                      + '  '.join(f"[{r}] L{a['L']} D{a['D']} ?{a['U']}" for r, a in agg.items()),
                      flush=True)
    print(f"done in {time.time() - t0:.0f}s")
    for r, a in agg.items():
        print(f"units 1:{r:<4s} live {a['L']:7d}  dead {a['D']:7d}  undecided {a['U']:6d}   "
              f"tables with a dead start {a['with_dead']:6d}   with no live start "
              f"{a['no_live']:5d}   with an undecided start {a['undecided']:5d}")
    print(f"tables with a dead start at every ratio: {everywhere}")


if __name__ == '__main__':
    main()
