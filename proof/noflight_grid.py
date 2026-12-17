"""Case 4 without reading in flight: which algorithms need the partial move?

Section "Which powers the adversary uses" of paper/two-colour-impossibility.tex.
Under standard Looks an algorithm of case 4 is a rule table with
(W,W) -> (B, 1) and (B,B) -> (W, 1/2), here with h = B, and two free mixed
entries (B,W) -> (c1, l1), (W,B) -> (c2, l2) with real fractions.  The model is
that of noflight_check.py (regular lights, no reading in flight, configurations
up to similarity), with no Look ever taken at co-location, so the co-location
rule never matters.

For each colour pair (c1, c2) and fractions l1, l2 in a grid of 11 values, the
script searches for a livelock with rigid moves only, and failing that with one
partial move (noflight_partial.py).  A livelock found in a truncated
exploration is genuine: truncation only removes edges.

Expected: of the 484 tables, 483 have a livelock with rigid moves, and one,
(B,W) -> (B, 1), (W,B) -> (W, 0), which is apart-rule-set 1112, needs the
partial move.  About five minutes on four cores.

  python3 noflight_grid.py
"""
from fractions import Fraction as F
import itertools
from multiprocessing import Pool
import noflight_check as N

LOOK, BW, EW, BM, EM = N.LOOK, N.BW, N.EW, N.BM, N.EM
TS = [F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4)]
GRID = [F(-1), F(-1, 2), F(0), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(1),
        F(3, 2), F(2)]
LIMIT = 30_000


def table(c1, l1, c2, l2):
    # T[colour][read] = (next colour, fraction); W = 0, B = 1
    return [[(1, F(1)), (c2, l2)], [(c1, l1), (0, F(1, 2))]]


def succ(c, T, budget):
    out = [(i, nxt, budget)
           for i, nxt in N.successors(c, T, N.KEEP, [F(0)], colocated_looks=False)]
    if budget > 0:
        for i in (0, 1):
            pos, col, ph, ncol, dest, land = c[i]
            if ph == BM and dest != pos:
                for t in TS:
                    new = (pos, col, EM, ncol, dest, pos + t * (dest - pos))
                    nxt = (new, c[1]) if i == 0 else (c[0], new)
                    out.append((i, nxt, budget - 1))
    return out


def has_livelock(T, k):
    index, order, edges = {}, [], []
    for s in N.starts():
        key = (N.norm(s), k)
        if key not in index:
            index[key] = len(order)
            order.append(key)
    q = 0
    while q < len(order):
        c, b = order[q]
        q += 1
        es = []
        for i, nxt, nb in succ(c, T, b):
            if N.gathered(nxt):
                continue
            key = (N.norm(nxt), nb)
            if key not in index:
                if len(order) >= LIMIT:
                    continue
                index[key] = len(order)
                order.append(key)
            es.append((index[key], i))
        edges.append(es)
    return bool(N.fair_sccs(edges))


def classify(args):
    c1, l1, c2, l2 = args
    T = table(c1, l1, c2, l2)
    if has_livelock(T, 0):
        return args, 'rigid'
    if has_livelock(T, 1):
        return args, 'one partial move'
    return args, 'none found'


if __name__ == '__main__':
    jobs = [(c1, l1, c2, l2) for c1, c2 in itertools.product((0, 1), repeat=2)
            for l1 in GRID for l2 in GRID]
    counts = {}
    with Pool(4) as pool:
        for (c1, l1, c2, l2), v in pool.imap_unordered(classify, jobs):
            counts[v] = counts.get(v, 0) + 1
            if v != 'rigid':
                print(f"(B,W) -> ({N.WB[c1]}, {l1})  (W,B) -> ({N.WB[c2]}, {l2}):  {v}",
                      flush=True)
    print(f"{len(jobs)} tables: " + ", ".join(f"{n} {v}" for v, n in sorted(counts.items())))
