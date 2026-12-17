#!/usr/bin/env python3
"""Two colours, regular lights, FIXED UNITS: search for a distance-aware algorithm.

The Lean development proves that no two-colour algorithm solves rendezvous when
the adversary picks every robot's frame afresh at every Look
(`RegularLights.no_two_colour_algorithm`). This script was written to try to
break the same claim with fixed units before attempting to prove it. Since
then `RegularLights.no_rendezvous_threeMoves` (lean/RegularLights/Relay.lean) has
proved it for every algorithm whose same-colour moves are Stay / ToHalf /
ToOther, whatever the dependence on the distance: that covers every octave
algorithm below with the default moves. The script remains as an independent
cross-check, for the ablations (`--atomic`, `--no-flight`), and for moves
outside that class (`--moves SHOAT`). See also `own_colour_search.py`.

Algorithm class ("octave algorithms").
    A robot measures the distance x to the other in its own unit u and sees
    the octave band  beta(x) = floor(log2(x / u)) mod m.  The algorithm is a
    table  (own colour, read colour, band) -> (new colour, move),  with moves
    Stay / ToHalf / ToOther (fractions 0, 1/2, 1 of the way; `--moves SHOAT` adds
    Away, -1, and Three-quarters, 3/4).  When co-located
    a robot stays and keeps its colour.

    Rationale: a robot that flips and then halves moves through
    (old colour, band k) -> (new colour, k) -> (new colour, k-1); a write window
    only blurs the first step and an in-flight read only the second, as if the
    robot had a cycle of extra colours.

Adversary (an under-approximation, so a refutation is sound):
    ASYNC, regular lights (a Look during a flipping write reads either colour),
    in-flight reads at the endpoints, the midpoint, the observer's own position
    if it lies on the path, and points placed on and between the observer's
    band boundaries; rigid moves only (so a refutation holds for every delta).
    States are identified up to translation, reflection and scaling by 2^m,
    which preserve every band.  Units: both 1 by default (`--units 1,3/2` puts
    the robots' band boundaries out of step).

A candidate is refuted when the explored graph holds a reachable strongly
connected component with events of both robots and no gathered state.

Run:  python3 proof/fixed_unit_search.py                       # m = 2, exhaustive
      python3 proof/fixed_unit_search.py --m 3 --sample 20000 --seed 1
      python3 proof/fixed_unit_search.py --moves SHOAT --sample 20000 --seed 2
      python3 proof/fixed_unit_search.py --atomic                # no regular-light reads
      python3 proof/fixed_unit_search.py --no-flight             # no in-flight reads
"""
import argparse
import itertools
import multiprocessing as mp
import sys
import time
from fractions import Fraction as F

W, B = 0, 1
S, H, O, A, T = 0, 1, 2, 3, 4
LAM = {S: F(0), H: F(1, 2), O: F(1), A: F(-1), T: F(3, 4)}
MOVE = 'SHOAT'          # Stay, ToHalf, ToOther, Away (double the gap), Three-quarters
LOOK, BW, EW, BM, EM = range(5)

M = 2
UNITS = (F(1), F(1))
ATOMIC = False          # True: no regular-light ambiguity
FLIGHT = True           # False: no in-flight reads


# ------------------------------------------------------------------ geometry
def log2floor(x):
    """floor(log2 x) for a positive Fraction"""
    p, q = x.numerator, x.denominator
    k = p.bit_length() - q.bit_length()
    while (p << -k if k < 0 else p) < (q if k < 0 else q << k):
        k -= 1
    while (p << -(k + 1) if k + 1 < 0 else p) >= (q if k + 1 < 0 else q << (k + 1)):
        k += 1
    return k


def band(x, i):
    return log2floor(x / UNITS[i]) % M


def pow2(j):
    return F(2) ** j


# --------------------------------------------------------------- the robots
# a robot is (pos, col, phase, ncol, dest, land); irrelevant fields canonical
def idle(p, c):
    return (p, c, LOOK, c, p, p)


def readable_cols(r):
    if not ATOMIC and r[2] == EW and r[3] != r[1]:
        return (r[1], r[3])
    return (r[1],)


def readable_places(r, z, i):
    """where observer i at z may see robot r"""
    pos, land = r[0], r[5]
    if not FLIGHT or r[2] != EM or land == pos:
        return (pos,)
    lo, hi = min(pos, land), max(pos, land)
    pts = {pos, land, (pos + land) / 2}
    if lo <= z <= hi:
        pts.add(z)
        dlo, dhi = F(0), max(z - lo, hi - z)
    else:
        dlo, dhi = min(abs(pos - z), abs(land - z)), max(abs(pos - z), abs(land - z))
    u = UNITS[i]
    j = log2floor(dhi / u)
    cnt = 0
    while cnt <= M:
        bj = u * pow2(j)
        if bj <= dlo:
            break
        if bj < dhi:
            below = max(dlo, bj / 2)
            for d in (bj, (bj + below) / 2):
                for y in (z + d, z - d):
                    if lo <= y <= hi:
                        pts.add(y)
            cnt += 1
        j -= 1
    return tuple(pts)


def settled(r, p):
    if r[2] == LOOK:
        return True
    if r[2] == EM:
        return r[5] == p
    return r[4] == p


def gathered(st):
    p = st[0][0]
    return st[1][0] == p and settled(st[0], p) and settled(st[1], p)


def successors(f, st, i):
    me, ot = st[i], st[1 - i]
    pos, col, ph, ncol, dest, land = me
    outs = []
    if ph == LOOK:
        for g in readable_cols(ot):
            for p in readable_places(ot, pos, i):
                if p == pos:
                    c, d = col, pos
                else:
                    c, mv = f[col][g][band(abs(p - pos), i)]
                    d = pos + (p - pos) * LAM[mv]
                outs.append((pos, col, BW, c, d, pos))
    elif ph == BW:
        outs.append((pos, col, EW, ncol, dest, pos))
    elif ph == EW:
        outs.append((pos, ncol, BM, ncol, dest, pos))
    elif ph == BM:
        outs.append((pos, col, EM, ncol, dest, dest))
    else:
        outs.append(idle(land, col))
    res = []
    for r in outs:
        res.append((r, ot) if i == 0 else (ot, r))
    return res


def normalise(st):
    vals = [v for r in st for v in (r[0], r[4], r[5])]
    lo, hi = min(vals), max(vals)
    span = hi - lo
    if span == 0:
        return st
    e = log2floor(span)
    sc = pow2(-M * (e // M))
    a = tuple((((r[0] - lo) * sc), r[1], r[2], r[3], (r[4] - lo) * sc, (r[5] - lo) * sc)
              for r in st)
    tot = span * sc
    b = tuple(((tot - r[0]), r[1], r[2], r[3], tot - r[4], tot - r[5]) for r in a)
    return min(a, b)


# ------------------------------------------------------------------ search
def starts():
    out = []
    for c0 in (W, B):
        for c1 in (W, B):
            for span in (F(1), F(3, 2), F(2), F(3)):
                out.append((idle(F(0), c0), idle(span, c1)))
    return out


def explore(f, cap):
    """multi-source BFS; returns (refuted, states, closed)"""
    index = {}
    order = []
    adj = []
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
                if gathered(nx):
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
    closed = qi == len(order)
    return fair_scc(adj, qi), len(order), closed


def fair_scc(adj, n):
    """an SCC (among the n expanded states) with edges of both robots"""
    index = [-1] * n
    low = [0] * n
    onst = [False] * n
    stack = []
    comp = [-1] * n
    c = 0
    idx = 0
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
    robots = {}
    for v in range(n):
        for w, i in adj[v]:
            if w < n and comp[w] == comp[v]:
                robots.setdefault(comp[v], set()).add(i)
    return any(len(s) == 2 for s in robots.values())


# --------------------------------------------------------------- candidates
MOVES = (S, H, O)
ACTS = [(c, mv) for c in (W, B) for mv in MOVES]


def lean_ok(same):
    """survives the adaptive adversary of RegularLights/FixedUnit.lean
    (abstract form, valid for the moves S, H, O only)"""
    if any(mv not in (S, H, O) for k in (W, B) for (c, mv) in same[k]):
        return True
    for k0 in (W, B):
        for b0 in range(M):
            k, b, seen = k0, b0, set()
            while True:
                if (k, b) in seen:
                    return False
                seen.add((k, b))
                c, mv = same[k][b]
                if mv == H and c != k:
                    break
                if mv == H:
                    b = (b - 1) % M
                else:
                    k = c
    return True


def same_classes():
    reps = set()
    for combo in itertools.product(ACTS, repeat=2 * M):
        same = [list(combo[0:M]), list(combo[M:])]
        if not lean_ok(same):
            continue
        if all(same[k][0] == same[k][b] for k in (W, B) for b in range(M)):
            continue          # band-independent: the variable-frame theorem applies
        variants = []
        for sw in (0, 1):
            for rot in range(M):
                s2 = [[None] * M for _ in (0, 1)]
                for k in (W, B):
                    for b in range(M):
                        c, mv = same[k][b]
                        s2[k ^ sw][(b + rot) % M] = (c ^ sw, mv)
                variants.append(tuple(tuple(r) for r in s2))
        reps.add(min(variants))
    return sorted(reps)


def build(same, mixed):
    f = [[[None] * M for _ in (0, 1)] for _ in (0, 1)]
    for k in (W, B):
        for b in range(M):
            f[k][k][b] = same[k][b]
            f[k][1 - k][b] = mixed[k][b]
    return f


def show(f):
    out = []
    for k in (W, B):
        for g in (W, B):
            for b in range(M):
                c, mv = f[k][g][b]
                out.append(f"{'WB'[k]}{'WB'[g]}{b}:{MOVE[mv]}{'WB'[c]}")
    return ' '.join(out)


def mixed_of(j):
    """the j-th assignment of the mixed-colour entries"""
    out = []
    for _ in range(2 * M):
        out.append(ACTS[j % len(ACTS)])
        j //= len(ACTS)
    return [out[0:M], out[M:]]


def job(args):
    same, mixed_idx, caps = args
    f = build(same, mixed_of(mixed_idx))
    last = None
    for cap in caps:
        ref, n, closed = explore(f, cap)
        last = (n, closed)
        if ref:
            return (same, mixed_idx, True, n, closed)
        if closed:
            break
    return (same, mixed_idx, False, last[0], last[1])


def init(m, units, moves=(S, H, O), atomic=False, flight=True):
    global M, UNITS, MOVES, ACTS, ATOMIC, FLIGHT
    M, UNITS, MOVES, ATOMIC, FLIGHT = m, units, tuple(moves), atomic, flight
    ACTS = [(c, mv) for c in (W, B) for mv in MOVES]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=2)
    ap.add_argument('--caps', default='300,3000,20000,100000')
    ap.add_argument('--units', default='1,1')
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--limit', type=int, default=0, help='only the first N candidates')
    ap.add_argument('--out', default='')
    ap.add_argument('--moves', default='SHO')
    ap.add_argument('--sample', type=int, default=0, help='random sample of N candidates')
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--atomic', action='store_true')
    ap.add_argument('--no-flight', action='store_true')
    a = ap.parse_args()
    units = tuple(F(x) for x in a.units.split(','))
    moves = tuple(MOVE.index(ch) for ch in a.moves)
    initargs = (a.m, units, moves, a.atomic, not a.no_flight)
    init(*initargs)
    caps = [int(x) for x in a.caps.split(',')]
    nmixed = len(ACTS) ** (2 * M)
    if a.sample:
        import random
        rng = random.Random(a.seed)
        tasks = []
        while len(tasks) < a.sample:
            same = [[rng.choice(ACTS) for _ in range(M)] for _ in (W, B)]
            if not lean_ok(same):
                continue
            if all(same[k][0] == same[k][b] for k in (W, B) for b in range(M)):
                continue
            tasks.append((tuple(tuple(r) for r in same), rng.randrange(nmixed), caps))
        reps = None
    else:
        reps = same_classes()
        tasks = [(s, j, caps) for s in reps for j in range(nmixed)]
    if a.limit:
        tasks = tasks[:a.limit]
    print(f"m={M} units={units} moves={a.moves} atomic={a.atomic} flight={not a.no_flight} "
          f"candidates={len(tasks)}", flush=True)
    t0 = time.time()
    survivors = []
    done = 0
    with mp.Pool(a.procs, initializer=init, initargs=initargs) as pool:
        for same, j, ref, n, closed in pool.imap_unordered(job, tasks, chunksize=8):
            done += 1
            if not ref:
                f = build(same, mixed_of(j))
                survivors.append((show(f), n, closed))
                print(f"SURVIVOR states={n} closed={closed}  {show(f)}", flush=True)
            if done % 2000 == 0:
                print(f"  {done}/{len(tasks)}  survivors={len(survivors)}  "
                      f"{time.time() - t0:.0f}s", flush=True)
    print(f"done: {len(tasks)} candidates, {len(survivors)} survivors, "
          f"{time.time() - t0:.0f}s")
    if a.out:
        with open(a.out, 'w') as fh:
            for s, n, closed in survivors:
                fh.write(f"{s}\t{n}\t{closed}\n")


if __name__ == '__main__':
    main()
