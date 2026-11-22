#!/usr/bin/env python3
"""Fixed units: the OWN-COLOUR adversary against octave algorithms.

`RegularLights.no_rendezvous_classL` (lean/RegularLights/Relay.lean) proves that
no two-colour algorithm whose same-colour moves are Stay / ToHalf / ToOther
solves rendezvous with a common known unit, however the rule depends on the
measured distance. Every adversary of that proof lets a robot read only its own
colour off the other robot (truthfully, or inside a colour-flipping write
window). This script cross-checks the theorem on the octave algorithms of
`fixed_unit_search.py`, with an explorer restricted in the same way: a Look is
allowed only if it reads the looking robot's own colour, and never when the
robots are co-located. The mixed-colour entries are then never consulted, so a
candidate is just the same-colour half of a table:

    (own colour, band) -> (next colour, move),   band = floor(log2 x) mod m.

Modes
  default        refute every same-colour table (up to colour swap and band shift)
  --no-flight    the same without in-flight reads: some tables survive
  --classify     which Lean theorem covers each table (no exploration)
  --monotone     in-flight reads of one flight must be consistent in time: once a
                 robot has been seen in flight, later Looks during that flight
                 see it only at its landing point. (The model, and the Lean
                 proof of the keep-and-halve chain, let every Look see a robot
                 in flight at any point of its path.)
  --sides        fixed ORIENTATION as well: the table also reads on which side
                 the other robot stands; the robots get mirror-image orientations.
                 This variant is NOT covered by the Lean development.

Run:  python3 proof/own_colour_search.py --m 2
      python3 proof/own_colour_search.py --m 3
      python3 proof/own_colour_search.py --m 4 --sample 20000
      python3 proof/own_colour_search.py --m 2 --moves SHOAT      # outside class L
      python3 proof/own_colour_search.py --m 3 --no-flight
      python3 proof/own_colour_search.py --m 3 --monotone
      python3 proof/own_colour_search.py --m 3 --classify
      python3 proof/own_colour_search.py --m 1 --sides
      python3 proof/own_colour_search.py --m 2 --sides --sample 30000
"""
import argparse
import itertools
import multiprocessing as mp
import os
import random
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fixed_unit_search as fus
from fixed_unit_search import W, B, S, H, O, LOOK, BW, EW, BM, EM, LAM

SIDES = False            # True: the table also reads the side (fixed mirror orientations)
MONO = False             # True: time-consistent in-flight reads
ORI = (1, -1)


def idle(p, c):
    """a robot is (pos, col, phase, ncol, dest, land, seen-in-flight)"""
    return (p, c, LOOK, c, p, p, 0)


def cell(i, pos, p):
    b = fus.band(abs(p - pos), i)
    if not SIDES:
        return b
    return 2 * b + (0 if (p - pos) * ORI[i] > 0 else 1)


def successors(f, st, i):
    """own-colour reads only; `f[colour][cell]`"""
    me, ot = st[i], st[1 - i]
    pos, col, ph, ncol, dest, land, _ = me
    res = []
    if ph == LOOK:
        if col in fus.readable_cols(ot):
            if MONO and ot[2] == EM and ot[6]:
                places = (ot[5],)
            else:
                places = fus.readable_places(ot, pos, i)
            for p in places:
                if p == pos:
                    continue
                c, mv = f[col][cell(i, pos, p)]
                seen = ot
                if MONO and ot[2] == EM and ot[5] != ot[0] and p != ot[0]:
                    seen = ot[:6] + (1,)
                res.append(((pos, col, BW, c, pos + (p - pos) * LAM[mv], pos, 0), seen))
    elif ph == BW:
        res.append(((pos, col, EW, ncol, dest, pos, 0), ot))
    elif ph == EW:
        res.append(((pos, ncol, BM, ncol, dest, pos, 0), ot))
    elif ph == BM:
        res.append(((pos, col, EM, ncol, dest, dest, 0), ot))
    else:
        res.append((idle(land, col), ot))
    return [((a, b) if i == 0 else (b, a)) for a, b in res]


def normalise(st):
    """up to translation, scaling by 2^m and, without sides, reflection"""
    vals = [v for r in st for v in (r[0], r[4], r[5])]
    lo, hi = min(vals), max(vals)
    span = hi - lo
    if span == 0:
        return st
    sc = fus.pow2(-fus.M * (fus.log2floor(span) // fus.M))
    a = tuple(((r[0] - lo) * sc, r[1], r[2], r[3], (r[4] - lo) * sc, (r[5] - lo) * sc, r[6])
              for r in st)
    if SIDES:
        return a          # a reflection changes the side each robot reads
    tot = span * sc
    b = tuple((tot - r[0], r[1], r[2], r[3], tot - r[4], tot - r[5], r[6]) for r in a)
    return min(a, b)


def starts():
    out = []
    for c in (W, B):
        for span in (F(1), F(3, 2), F(2), F(3)):
            out.append((idle(F(0), c), idle(span, c)))
            if SIDES:
                out.append((idle(span, c), idle(F(0), c)))
    return out


def explore(f, cap):
    index, order, adj = {}, [], []
    for s in starts():
        k = normalise(s)
        if k not in index:
            index[k] = len(order)
            order.append(k)
            adj.append(None)
    qi = 0
    while qi < len(order) and len(order) <= cap:
        st = order[qi]
        out = []
        for i in (0, 1):
            for nx in successors(f, st, i):
                if fus.gathered(nx):
                    continue
                k = normalise(nx)
                j = index.get(k)
                if j is None:
                    j = len(order)
                    index[k] = j
                    order.append(k)
                    adj.append(None)
                out.append((j, i))
        adj[qi] = out
        qi += 1
    return fus.fair_scc(adj, qi), len(order), qi == len(order)


def job(args):
    f, caps = args
    n, closed = 0, False
    for cap in caps:
        ref, n, closed = explore(f, cap)
        if ref or closed:
            return f, ref, n, closed
    return f, False, n, closed


def classes(m, acts):
    """same-colour tables up to colour swap and band shift (no sides)"""
    reps = set()
    for combo in itertools.product(acts, repeat=2 * m):
        same = (combo[:m], combo[m:])
        variants = []
        for sw in (0, 1):
            for rot in range(m):
                s2 = [[None] * m for _ in (0, 1)]
                for k in (W, B):
                    for b in range(m):
                        c, mv = same[k][b]
                        s2[k ^ sw][(b + rot) % m] = (c ^ sw, mv)
                variants.append(tuple(tuple(r) for r in s2))
        reps.add(min(variants))
    return sorted(reps)


def show(f, m):
    out = []
    for k in (W, B):
        for j, (c, mv) in enumerate(f[k]):
            tag = f"{j // 2}{'+-'[j % 2]}" if SIDES else f"{j}"
            out.append(f"{'WB'[k]}{'WB'[k]}{tag}:{fus.MOVE[mv]}{'WB'[c]}")
    return ' '.join(out)


# ----------------------------------------------------------- classification
def classify(same, m):
    """the Lean theorem that refutes a class-L same-colour table (moves S, H, O)"""
    keep = lambda k, b: same[k][b][0] == k
    mv = lambda k, b: same[k][b][1]
    adj = {}
    for k in (W, B):
        for b in range(m):
            out = []
            if keep(k, b):
                if mv(k, b) == S: out.append((k, b))               # nothing changes
                if mv(k, b) == H: out.append((k, (b - 1) % m))     # solo: halve
                if mv(k, b) == O: out.append((k, b))               # synchronous swap
            elif mv(k, b) in (S, O):
                out.append((1 - k, b))                             # synchronous: flip
            adj[(k, b)] = out
    colour = {}

    def cyc(v):
        colour[v] = 1
        for w in adj[v]:
            if colour.get(w) == 1 or (w not in colour and cyc(w)):
                return True
        colour[v] = 2
        return False

    if any(v not in colour and cyc(v) for v in adj):
        return 'endless simple run'
    if any(keep(k, b) and mv(k, b) == H for k in (W, B) for b in range(m)):
        return 'keep-and-halve chain'
    return 'relay in the flip zone'


def init(m, moves, flight, sides, mono=False):
    global SIDES, MONO
    SIDES, MONO = sides, mono
    fus.init(m, (F(1), F(1)), moves, False, flight)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=2)
    ap.add_argument('--moves', default='SHO')
    ap.add_argument('--caps', default='300,3000,20000,200000')
    ap.add_argument('--sample', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--no-flight', action='store_true')
    ap.add_argument('--classify', action='store_true')
    ap.add_argument('--sides', action='store_true')
    ap.add_argument('--monotone', action='store_true')
    a = ap.parse_args()
    moves = tuple(fus.MOVE.index(ch) for ch in a.moves)
    acts = [(c, mv) for c in (W, B) for mv in moves]
    init(a.m, moves, not a.no_flight, a.sides, a.monotone)
    if a.classify:
        cnt = {}
        for combo in itertools.product(acts, repeat=2 * a.m):
            c = classify((combo[:a.m], combo[a.m:]), a.m)
            cnt[c] = cnt.get(c, 0) + 1
        print(f"m={a.m}: {sum(cnt.values())} same-colour tables")
        for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]):
            print(f"  {v:>9}  {k}")
        return
    ncell = a.m * (2 if a.sides else 1)
    rng = random.Random(a.seed)
    if a.sample:
        tabs = [tuple(tuple(rng.choice(acts) for _ in range(ncell)) for _ in (W, B))
                for _ in range(a.sample)]
        what = f"{a.sample} random same-colour tables"
    elif a.sides:
        tabs = [(c[:ncell], c[ncell:]) for c in itertools.product(acts, repeat=2 * ncell)]
        what = f"all {len(tabs)} same-colour tables"
    else:
        tabs = classes(a.m, acts)
        what = f"all {len(acts) ** (2 * a.m)} same-colour tables ({len(tabs)} classes)"
    caps = [int(x) for x in a.caps.split(',')]
    print(f"m={a.m} moves={a.moves} flight={not a.no_flight} sides={a.sides} "
          f"monotone={a.monotone}: {what}", flush=True)
    t0 = time.time()
    left = []
    with mp.Pool(a.procs, initializer=init,
                 initargs=(a.m, moves, not a.no_flight, a.sides, a.monotone)) as pool:
        for f, ref, n, closed in pool.imap_unordered(job, [(t, caps) for t in tabs], chunksize=4):
            if not ref:
                left.append((f, n, closed))
                print(f"NOT REFUTED states={n} closed={closed}  {show(f, a.m)}", flush=True)
    print(f"done: {len(tabs)} candidates, {len(left)} not refuted by the own-colour adversary "
          f"({sum(1 for x in left if x[2])} with a closed exploration), {time.time() - t0:.0f}s")


if __name__ == '__main__':
    main()
