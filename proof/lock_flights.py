#!/usr/bin/env python3
"""Different units: when is a flight forced into a lock?

A lock (`lock_check.py`) is a dead both-idle configuration, and the adversary need not start
there. It is entered when a flight lands. A FLIGHT is a configuration in which one robot is in
flight and the other is idle, with one colour k. By hand, a flight that lands on a lock is lost
only if the idle robot is the stayer of that lock and every entry of colour k that it can read
along the path stays and flips: otherwise it reads the flying robot at a point where colour k
moves or keeps, and a new flight or a new both-idle configuration follows. This is the mechanism
by which a flight is forced into a trap when the units are equal: a stretch of coordinates on
which one colour flips in place.

This script tests that claim. It takes the tables of a census (`unit_ratio_census.py`) that have
a dead start at the given ratio, explores each of them to collect the flights that land on a
stay/reach pair, and then explores a sample of these flights ONE AT A TIME, each as the only
start. A flight is dead when its own exploration closes with no fair gather-free cycle.

Each line of the output is a class of flights: whether the landing is a lock, which robot is
idle, the shape of the flight seen from the idle robot (it departs, approaches, or passes over
the idle robot), and the entries of colour k that the idle robot can read on the path (S, H, O
for the move; f, k for flip, keep).

Run:  python3 proof/lock_flights.py results/unit-ratio-census-m3-traps-sample200.jsonl   # 5 minutes on 8 cores
"""
import argparse
import collections
import json
import multiprocessing as mp
import os
import random
import sys
import zlib
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fixed_unit_search as fus
import own_colour_search as ocs
from fixed_unit_search import W, B, LOOK, EM

ap = argparse.ArgumentParser()
ap.add_argument('census')
ap.add_argument('--ratio', default='2')
ap.add_argument('--cap', type=int, default=6000, help='states explored to collect the flights')
ap.add_argument('--per', type=int, default=60, help='flights tested per table')
ap.add_argument('--caps', default='3000,20000', help='caps for the exploration of one flight')
ap.add_argument('--procs', type=int, default=8)
ARGS = ap.parse_args()

ROWS = [json.loads(line) for line in open(ARGS.census)]
M = 1 + max(int(tok.split(':')[0][2:-1]) for tok in ROWS[0]['table'].split())
RATIO = F(ARGS.ratio)
CAPS = [int(x) for x in ARGS.caps.split(',')]
MV = {'S': fus.S, 'H': fus.H, 'O': fus.O}
SPANS = [F(2) ** b * k for b in range(M) for k in (F(1), F(3, 2))]


def setup():
    ocs.SIDES, ocs.MONO, ocs.ORI = True, False, (1, -1)
    fus.init(M, (F(1), RATIO), (fus.S, fus.H, fus.O), False, True)


def parse(text):
    """the table `f[colour][cell]` from the text of `own_colour_search.show`"""
    f = [[None] * (2 * M), [None] * (2 * M)]
    for tok in text.split():
        k, v = tok.split(':')
        f['WB'.index(k[0])][2 * int(k[2:-1]) + '+-'.index(k[-1])] = ('WB'.index(v[1]), MV[v[0]])
    return (tuple(f[0]), tuple(f[1]))


def code(entry, k):
    return 'SHO'[entry[1]] + ('k' if entry[0] == k else 'f')


def path_cells(i, x, s, l):
    """the cells (band, side) that observer i, at x, can read on the path from s to l"""
    u, o = fus.UNITS[i], ocs.ORI[i]
    a, b = min(s, l), max(s, l)
    if a < x < b:                                  # the flight passes over the observer
        return {(bb, sd) for bb in range(M) for sd in (0, 1)}
    sd = 0 if (1 if a >= x else -1) * o > 0 else 1
    dlo, dhi = sorted((abs(a - x), abs(b - x)))
    if dlo == 0:
        return {(bb, sd) for bb in range(M)}
    lo, hi = fus.log2floor(dlo / u), fus.log2floor(dhi / u)
    if hi - lo >= M:
        return {(bb, sd) for bb in range(M)}
    return {(j % M, sd) for j in range(lo, hi + 1)}


def flights(f):
    """the flights, among the first ARGS.cap states, that land on a stay/reach pair"""
    index, order = {}, []
    for c in (W, B):
        for s in SPANS:
            for st in ((ocs.idle(F(0), c), ocs.idle(s, c)), (ocs.idle(s, c), ocs.idle(F(0), c))):
                k = ocs.normalise(st)
                if k not in index:
                    index[k] = len(order)
                    order.append(k)
    qi = 0
    while qi < len(order) and len(order) <= ARGS.cap:
        st = order[qi]
        for i in (0, 1):
            for nx in ocs.successors(f, st, i):
                if fus.gathered(nx):
                    continue
                k = ocs.normalise(nx)
                if k not in index:
                    index[k] = len(order)
                    order.append(k)
        qi += 1
    out = []
    for st in order[:qi]:
        for ix in (0, 1):
            X, Z = st[ix], st[1 - ix]              # X idle, Z in flight
            if not (X[2] == LOOK and Z[2] == EM and Z[5] != Z[0] and X[1] == Z[1]
                    and X[0] != Z[5]):
                continue
            k, x, s, l = X[1], X[0], Z[0], Z[5]
            cx, cz = ocs.cell(ix, x, l), ocs.cell(1 - ix, l, x)
            ex, ez = code(f[k][cx], k), code(f[k][cz], k)
            if sorted((ex, ez)) != ['Of', 'Sf']:
                continue
            c_stay = cx if ex == 'Sf' else cz      # the stayer's cell
            sd = c_stay % 2
            lock = (f[1 - k][c_stay] == (k, fus.O)
                    and all(f[1 - k][2 * bb + sd][0] == k for bb in range(M)))
            read = ''.join(sorted({code(f[k][2 * bb + sd2], k)
                                   for bb, sd2 in path_cells(ix, x, s, l)}))
            shape = ('passes over' if min(s, l) < x < max(s, l)
                     else 'approaches' if abs(s - x) > abs(l - x) else 'departs')
            out.append((st, 'lock' if lock else 'no lock',
                        'stayer' if ex == 'Sf' else 'reacher', shape, read))
    return out


def job(text):
    setup()
    f = parse(text)
    cands = flights(f)
    random.Random(zlib.crc32(text.encode())).shuffle(cands)
    stats = collections.Counter()
    for st, lock, role, shape, read in cands[:ARGS.per]:
        ocs.starts = lambda st=st: [st]
        verdict = '?'
        for cap in CAPS:
            refuted, _, closed = ocs.explore(f, cap)
            if refuted or closed:
                verdict = 'L' if refuted else 'D'
                break
        stats[(lock, role, shape, read, verdict)] += 1
    return stats, len(cands)


def main():
    tabs = [x['table'] for x in ROWS if 'D' in x['res'][ARGS.ratio][0]]
    print(f"{len(tabs)} tables with a dead start at ratio {ARGS.ratio} (m={M})", flush=True)
    tot, found = collections.Counter(), 0
    with mp.Pool(ARGS.procs) as pool:
        for stats, n in pool.imap_unordered(job, tabs):
            tot.update(stats)
            found += n
    print(f"flights landing on a stay/reach pair: {found} found, {sum(tot.values())} tested")
    print(f"{'landing':8s} {'idle robot':10s} {'flight':11s} {'entries read on the path':26s}"
          f"  live  dead  undecided")
    for k in sorted({k[:4] for k in tot}):
        print(f"{k[0]:8s} {k[1]:10s} {k[2]:11s} {k[3]:26s} "
              f"{tot[k + ('L',)]:5d} {tot[k + ('D',)]:5d} {tot[k + ('?',)]:5d}")
    dead = {k[:4] for k in tot if k[4] == 'D'}
    expected = all(k[0] == 'lock' and k[1] == 'stayer' and k[3] == 'Sf' for k in dead)
    print('every dead flight lands on a lock, with the stayer idle and reading only Sf'
          if expected else 'SOME DEAD FLIGHT IS OUTSIDE THE PREDICTED CLASS')
    live_in_class = sum(n for k, n in tot.items()
                        if k[:2] == ('lock', 'stayer') and k[3] == 'Sf' and k[4] == 'L')
    print(f"flights of the predicted class that are live: {live_in_class}")


if __name__ == '__main__':
    main()
