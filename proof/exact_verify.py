#!/usr/bin/env python3
"""Exact distances (paper, Section 9, paragraph "Exact distances"): an independent check
of a table found by exact_cegis.cpp, written from the paper's definitions (def:colours,
def:places, def:step, def:gathered; fairness = infinitely many EM events of each
robot), sharing no code with the search.

Table file: lines "own read D next m" (colours 0 = W, 1 = B) with D the DOUBLED
distance: D = 2k is the distance k, D = 2k+1 the open interval (k, k+1). A robot that
reads the other at distance x > 0 heads m units towards the point it read; at x = 0 it
stays and takes the colour of the entry D = 0 (keeps it if the file has none). The unit
is fixed and every entry is symmetric, so the orientation chosen by the adversary does
not matter. Moves are rigid (land = dest), which Definition def:step allows for every
delta.

Positions are exact Fractions. A Look during a flight may read any point of the segment
[pos, land] (def:places). The table is constant on each open unit interval of distances
and idle robots stand at integers, so the integers and the midpoints between them in the
segment, with its two ends, represent every choice.

ESC lists the pairs own+read for which a Look at a non-integer distance is an escape,
reported as a failure: "00,11" (both same-colour pairs), "11@2" (only at distances > 2).

usage: python3 exact_verify.py TABLE N STARTS [ESC]
       (N: largest distance in the table; STARTS: comma-separated initial distances)
"""
import sys
from fractions import Fraction as F
from math import floor

LOOK, BW, EW, BM, EM = range(5)


def load(path):
    t = {}
    for line in open(path):
        p = line.split()
        if len(p) == 5:
            c, g, D, nc, m = map(int, p)
            t[(c, g, D)] = (nc, m)
    return t


def doubled(x):
    """distance class: 2k for x == k, 2k+1 for k < x < k+1"""
    k = floor(x)
    return 2 * k if x == k else 2 * k + 1


def col_set(o):
    return {o[1], o[3]} if o[2] == EW else {o[1]}


def pos_reps(o, z):
    """representative points of Pos(o) for an observer at z"""
    if o[2] != EM:
        return [o[0]]
    lo, hi = min(o[0], o[5]), max(o[0], o[5])
    pts = set()
    # integers and midpoints between them, inside the segment, cover every class
    k = floor(lo)
    while k <= hi:
        for y in (F(k), F(2 * k + 1, 2)):
            if lo <= y <= hi:
                pts.add(y)
        k += 1
    pts.add(lo)
    pts.add(hi)
    return sorted(pts)


def settled(r, p):
    if r[2] == LOOK:
        return r[0] == p
    if r[2] == EM:
        return r[5] == p
    return r[4] == p


def gathered(c):
    p = c[0][0]
    return c[1][0] == p and settled(c[0], p) and settled(c[1], p)


class OutOfTable(Exception):
    pass


class Escape(Exception):
    pass


ESCAPES = set()


def events(t, c, i, N):
    """list of successor configurations of robot i, each with a flag 'is EM'"""
    me, o = c[i], c[1 - i]
    pos, col, ph, ncol, dest, land = me
    outs = []
    if ph == LOOK:
        for g in col_set(o):
            for p in pos_reps(o, pos):
                x = abs(p - pos)
                if x == 0:
                    nc = t.get((col, g, 0), (col, 0))[0]
                    d = pos
                else:
                    if x > N:
                        raise OutOfTable((c, i, x))
                    if x != floor(x) and any(x > lo for (a, b, lo) in ESCAPES if (a, b) == (col, g)):
                        raise Escape((c, i, x))
                    nc, m = t[(col, g, doubled(x))]
                    d = pos + m * (1 if p > pos else -1)
                outs.append(((pos, col, BW, nc, d, land), False))
    elif ph == BW:
        outs.append(((pos, col, EW, ncol, dest, land), False))
    elif ph == EW:
        outs.append(((pos, ncol, BM, ncol, dest, land), False))
    elif ph == BM:
        outs.append(((pos, col, EM, ncol, dest, dest), False))   # rigid
    else:
        outs.append(((land, col, LOOK, col, land, land), True))
    res = []
    for r, em in outs:
        nc = (r, o) if i == 0 else (o, r)
        res.append((nc, em))
    return res


def shift(c):
    """translate so that robot 0 stands at 0 (robot labels kept)"""
    a = c[0][0]
    return tuple((r[0] - a, r[1], r[2], r[3], r[4] - a, r[5] - a) for r in c)


def main():
    t = load(sys.argv[1])
    N = int(sys.argv[2])
    starts = [F(s) for s in sys.argv[3].split(',') if s]
    if len(sys.argv) > 4:
        for pr in sys.argv[4].split(','):
            lo = int(pr.split('@')[1]) if '@' in pr else 0     # "11@2": only at distances > 2
            ESCAPES.add((int(pr[0]), int(pr[1]), lo))
    init = []
    for d in starts:
        for c0 in (0, 1):
            for c1 in (0, 1):
                init.append(((F(0), c0, LOOK, c0, F(0), F(0)), (d, c1, LOOK, c1, d, d)))
    index, order, edges = {}, [], []
    for s in init:
        s = shift(s)
        if s not in index:
            index[s] = len(order)
            order.append(s)
    q = 0
    try:
        while q < len(order):
            c = order[q]
            out = []
            for i in (0, 1):
                for nxt, em in events(t, c, i, N):
                    if gathered(nxt):
                        continue
                    k = shift(nxt)
                    if k not in index:
                        index[k] = len(order)
                        order.append(k)
                    out.append((index[k], i, em))
            edges.append(out)
            q += 1
    except OutOfTable as e:
        print("LEAVES THE TABLE: a Look at distance", e.args[0][2])
        return
    except Escape as e:
        print("REACHES AN ESCAPE: a Look at distance", e.args[0][2])
        return
    n = len(order)
    # Kosaraju
    seen = [False] * n
    fin = []
    for s in range(n):
        if seen[s]:
            continue
        stack = [(s, 0)]
        seen[s] = True
        while stack:
            v, k = stack.pop()
            if k < len(edges[v]):
                stack.append((v, k + 1))
                w = edges[v][k][0]
                if not seen[w]:
                    seen[w] = True
                    stack.append((w, 0))
            else:
                fin.append(v)
    radj = [[] for _ in range(n)]
    for v in range(n):
        for w, _, _ in edges[v]:
            radj[w].append(v)
    comp = [-1] * n
    nc = 0
    for s in reversed(fin):
        if comp[s] != -1:
            continue
        stack = [s]
        comp[s] = nc
        while stack:
            v = stack.pop()
            for w in radj[v]:
                if comp[w] == -1:
                    comp[w] = nc
                    stack.append(w)
        nc += 1
    em0 = [False] * nc
    em1 = [False] * nc
    for v in range(n):
        for w, i, em in edges[v]:
            if em and comp[w] == comp[v]:
                if i == 0:
                    em0[comp[v]] = True
                else:
                    em1[comp[v]] = True
    bad = [k for k in range(nc) if em0[k] and em1[k]]
    if bad:
        print(f"REFUTED: a fair gather-free cycle ({n} configurations, {len(bad)} fair components)")
    else:
        print(f"SOLVES from these starts: {n} configurations up to translation, "
              f"no component with EM events of both robots")


if __name__ == '__main__':
    main()
