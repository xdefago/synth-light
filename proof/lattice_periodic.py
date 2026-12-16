#!/usr/bin/env python3
"""Fixed units, quantized tables with any number of bands: evidence that the
dyadic-lattice adversary of Theorem 31 refutes every periodic pattern that such a
table can show at the powers of 2, up to period 9.

The general theorems that `quantized_search.lean_covers` applies before the
lattice ones hold for any number m of bands. A table that none of them refutes
(1) flips in every entry, (2) has, in every band, a colour that moves by H or q,
and (3) has a colour that flips with S in one band and with O in another (else
`no_rendezvous_of_quantized_reach` applies). At the powers of 2, Q reaches and q
halves, so the IMAGE of the table there is a periodic sequence over the five
letters HS, HO, HH, SH, OH (move of W, move of B at one scale), of period
dividing m, in which some colour's row has both an S and an O. `--link M` checks
(1)-(3) on every table with at most M bands.

For each such pattern this script builds the graph of the lattice adversary:
nodes (c, n mod p) = both robots idle with colour c at a distance d / 2^n; an edge
for each round found by breadth-first search (as in lattice_cycles.py: Looks only
at distances x / 2^j inside a window of W scales, reads of the robot's own colour,
reads in flight at those distances, rigid moves, no gathering, both robots
completing a move) from both idle at distance x to both idle with one colour at
x / 2^j. The adversary needs an infinite path in this graph; a node has one
when it lies in the greatest set of nodes in which every node has an edge into
the set. A pattern is refuted when some node has one
(the adversary chooses the starting colour and distance).

Window round ends are computed once for all 5^W windows (W = 5); the patterns with
no path at that depth are tried again with deeper windows (8, then 11 scales), only
on the windows they need. Every round found is a valid execution, so a BFS cut off
by the state limit can only miss rounds, never invent one.

Result (`--pmax 10`, about 11 minutes on 8 cores up to period 9, an hour and a
half with period 10): every primitive pattern of period at most 10 with an
S-and-O row is refuted (610 139 patterns): 5 scales suffice up to period 4, 8
scales up to period 8, and 11 scales for ten patterns of period 9 made of
alternating SH / HO letters and 21 of period 10. So every quantized table with
at most 10 bands fails
(computation; Lean for at most 4 bands, LatticeCycles4.lean). The depth needed
grows with the period, and no fixed window covers every period: the patterns
P_k of lattice_relay.py, of period 2k + 1, need exactly 2k + 2 scales (k = 2..5). Relays,
rounds of unbounded length, refute them up to period 19 (lattice_relay.py).

Run:  python3 proof/lattice_periodic.py               # periods up to 7, a few minutes
      python3 proof/lattice_periodic.py --pmax 9      # about 11 minutes
      python3 proof/lattice_periodic.py --pmax 10     # an hour and a half
      python3 proof/lattice_periodic.py --link 3      # also (1)-(3) on all tables, m <= 3
"""
import argparse
import collections
import itertools
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions_check import idle, LOOK, EM
from lattice_check import succ, log2exact, S, H, O

SIG = [(H, S), (H, O), (H, H), (S, H), (O, H)]     # (move of colour 0, of colour 1)
CH = {S: 'S', H: 'H', O: 'O'}
DEPTHS = (5, 8, 11)
LIMITS = {5: 30000, 8: 100000, 11: 400000}


def show(p):
    return ''.join(CH[a] for a, _ in p) + '/' + ''.join(CH[b] for _, b in p)


def swap(letter):
    return (letter[1], letter[0])


def ends(args):
    """all (j, c): rounds reading only the window w (scales 0..W-1, oriented so that
    both robots start with colour 0) from both idle at distance 1 to both idle with
    colour c at distance 2^-j"""
    w, lim = args
    W = len(w)
    T = {}
    for j, (m0, m1) in enumerate(w):
        T[(0, -j)] = (1, m0)
        T[(1, -j)] = (0, m1)
    JS = list(range(-(W - 1), 1))
    start = ((idle(F(0), 0), idle(F(1), 0)), 0)
    seen = {start}
    dq = collections.deque([start])
    out = set()
    while dq and len(seen) < lim:
        st, fl = dq.popleft()
        for i in (0, 1):
            for ns, _ in succ(T, st, i, JS):
                nf = fl | ((1 << i) if st[i][2] == EM else 0)
                nx = (ns, nf)
                if nx in seen:
                    continue
                seen.add(nx)
                a, b = ns
                if nf == 3 and a[2] == LOOK and b[2] == LOOK and a[1] == b[1]:
                    j = log2exact(abs(a[0] - b[0]))
                    if j is not None and -W < j <= 0:
                        out.add((-j, a[1]))
                dq.append(nx)
    return w, frozenset(out)


def windows(p, W):
    m = len(p)
    return [(c, n, tuple(p[(n + i) % m] if c == 0 else swap(p[(n + i) % m]) for i in range(W)))
            for c in (0, 1) for n in range(m)]


def alive(p, E, W):
    """the nodes with an infinite path in the graph of the pattern p"""
    m = len(p)
    adj = {(c, n): {(c ^ cc, (n + j) % m) for j, cc in E[w]} for c, n, w in windows(p, W)}
    al = set(adj)
    while True:
        dead = {v for v in al if not (adj[v] & al)}
        if not dead:
            return al
        al -= dead


def canon(p):
    best = None
    for q in (p, tuple(swap(x) for x in p)):
        for sh in range(len(q)):
            r = q[sh:] + q[:sh]
            if best is None or r < best:
                best = r
    return best


def primitive(p):
    m = len(p)
    return all(p != p[d:] + p[:d] for d in range(1, m) if m % d == 0)


def stays_and_reaches(p):
    return any(any(x[k] == S for x in p) and any(x[k] == O for x in p) for k in (0, 1))


def patterns(m):
    seen = set()
    for p in itertools.product(SIG, repeat=m):
        if not stays_and_reaches(p):
            continue
        c = canon(p)
        if c not in seen and primitive(c):
            seen.add(c)
    return sorted(seen)


def link(M):
    """(1)-(3) of the docstring on every table with at most M bands"""
    import quantized_search as qs
    from fixed_unit_search import W as CW, B as CB
    img = {qs.Q: O, qs.QH: H, S: S, H: H, O: O}
    for m in range(1, M + 1):
        acts = [(c, mv) for c in (CW, CB) for mv in (S, H, O, qs.Q, qs.QH)]
        n = 0
        for flat in itertools.product(acts, repeat=2 * m):
            same = (flat[:m], flat[m:])
            if qs.lean_covers(same, m, lattice=False) is not None:
                continue
            n += 1
            assert all(same[k][b][0] != k for k in (CW, CB) for b in range(m)), same
            p = tuple((img[same[CW][b][1]], img[same[CB][b][1]]) for b in range(m))
            assert all(x in SIG for x in p), same
            assert any(any(same[k][b][1] == S for b in range(m)) and
                       any(same[k][b][1] == O for b in range(m)) for k in (CW, CB)), same
        print(f"  m={m}: {n} tables left by the general theorems, all with (1)-(3)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pmax', type=int, default=7)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--link', type=int, default=0)
    a = ap.parse_args()
    if a.link:
        link(a.link)
    t0 = time.time()
    W0 = DEPTHS[0]
    with mp.Pool(a.procs) as pool:
        E = dict(pool.map(ends, [(w, LIMITS[W0]) for w in itertools.product(SIG, repeat=W0)],
                          chunksize=16))
        print(f"window round ends, {W0} scales: {len(E)} windows ({time.time() - t0:.0f}s)",
              flush=True)
        total_bad = 0
        for m in range(1, a.pmax + 1):
            pats = patterns(m)
            bad = [p for p in pats if not alive(p, E, W0)]
            line = f"period {m}: {len(pats)} patterns, {len(pats) - len(bad)} refuted with {W0} scales"
            for W in DEPTHS[1:]:
                if not bad:
                    break
                todo = sorted({w for p in bad for _, _, w in windows(p, W)})
                ED = dict(pool.map(ends, [(w, LIMITS[W]) for w in todo], chunksize=1))
                n0 = len(bad)
                bad = [p for p in bad if not alive(p, ED, W)]
                line += f", {n0 - len(bad)} more with {W}"
            line += f"; not refuted: {len(bad)} ({time.time() - t0:.0f}s)"
            print(line, flush=True)
            for p in bad:
                print('   ', show(p))
            total_bad += len(bad)
    print('every pattern refuted' if total_bad == 0 else f'{total_bad} patterns not refuted')


if __name__ == '__main__':
    main()
