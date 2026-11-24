#!/usr/bin/env python3
"""Fixed units: the OWN-COLOUR adversary against octave algorithms.

`RegularLights.no_rendezvous_threeMoves` (lean/RegularLights/Relay.lean) proves that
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
  --hard         with --sides --sample: draw only tables that the three results on
                 whole ranges of coordinates leave out
  --monotone     in-flight reads of one flight must be consistent in time: once a
                 robot has been seen in flight, later Looks during that flight
                 see it only at its landing point. (The model, and the Lean
                 proof of the keep-and-halve chain, let every Look see a robot
                 in flight at any point of its path.)
  --sides        fixed ORIENTATION as well: the table also reads on which side
                 the other robot stands; the robots get mirror-image orientations
                 (lean/RegularLights/Oriented*.lean). With the side alone (--m 1)
                 the Lean development covers every table
                 (`no_mirror_of_side_only_threeMoves`). With distance bands it covers
                 every table without a trap (`no_mirror_of_no_trap`), and some of
                 the others; `--sides --classify` says which.

Run:  python3 proof/own_colour_search.py --m 2
      python3 proof/own_colour_search.py --m 3
      python3 proof/own_colour_search.py --m 4 --sample 20000
      python3 proof/own_colour_search.py --m 2 --moves SHOAT      # other moves    
      python3 proof/own_colour_search.py --m 3 --no-flight
      python3 proof/own_colour_search.py --m 3 --monotone
      python3 proof/own_colour_search.py --m 3 --classify
      python3 proof/own_colour_search.py --m 1 --sides
      python3 proof/own_colour_search.py --m 1 --sides --classify
      python3 proof/own_colour_search.py --m 2 --sides --classify  # 5 minutes on 8 cores
      python3 proof/own_colour_search.py --m 2 --sides             # 35 minutes on 8 cores
      python3 proof/own_colour_search.py --m 3 --sides --sample 20000 --hard --seed 11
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


def side_orbits(m, acts):
    """side-aware same-colour tables up to colour swap, band shift and side swap:
    yields (representative, number of tables in its class)"""
    ncell = 2 * m
    for combo in itertools.product(acts, repeat=2 * ncell):
        same = (combo[:ncell], combo[ncell:])
        images = set()
        for sw in (0, 1):
            for rot in range(m):
                for ss in (0, 1):
                    s2 = [[None] * ncell for _ in (0, 1)]
                    for k in (W, B):
                        for b in range(m):
                            for sd in (0, 1):
                                c, mv = same[k][2 * b + sd]
                                s2[k ^ sw][2 * ((b + rot) % m) + (sd ^ ss)] = (c ^ sw, mv)
                    images.add((tuple(s2[0]), tuple(s2[1])))
        if min(images) == same:
            yield same, len(images)


def side_classes(m, acts):
    """representatives only"""
    for same, _ in side_orbits(m, acts):
        yield same


def show(f, m):
    out = []
    for k in (W, B):
        for j, (c, mv) in enumerate(f[k]):
            tag = f"{j // 2}{'+-'[j % 2]}" if SIDES else f"{j}"
            out.append(f"{'WB'[k]}{'WB'[k]}{tag}:{fus.MOVE[mv]}{'WB'[c]}")
    return ' '.join(out)


# ----------------------------------------------------------- classification
def classify(same, m):
    """the Lean theorem that refutes a three-move same-colour table (moves S, H, O)"""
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


def classify_zone(same, m):
    """one of the three results that assume a whole range of coordinates (endless simple
    run, no reach, flip and move), or 'open'"""
    nodes = [(k, b, sd) for k in (W, B) for b in range(m) for sd in (0, 1)]
    ent = lambda k, b, sd: same[k][2 * b + sd]
    keep = lambda v: ent(*v)[0] == v[0]
    mv = lambda v: ent(*v)[1]
    adj = {}
    for v in nodes:
        k, b, sd = v
        out = []
        if keep(v):
            if mv(v) == S: out.append(v)                       # nothing changes
            if mv(v) == H: out.append((k, (b - 1) % m, sd))    # solo: halve
            if mv(v) == O: out.append((k, b, 1 - sd))          # synchronous swap: the side changes
        else:
            if mv(v) == S: out.append((1 - k, b, sd))
            if mv(v) == O: out.append((1 - k, b, 1 - sd))
        adj[v] = out
    colour = {}

    def cyc(v):
        colour[v] = 1
        for w in adj[v]:
            if colour.get(w) == 1 or (w not in colour and cyc(w)):
                return True
        colour[v] = 2
        return False

    if any(v not in colour and cyc(v) for v in nodes):
        return 'endless simple run'
    no_keep_reach = not any(keep(v) and mv(v) == O for v in nodes)
    rays_ok = all(not (all(not keep((k, b, sd)) for b in range(m))
                       and any(mv((k, b, sd)) == O for b in range(m)))
                  for k in (W, B) for sd in (0, 1))
    if no_keep_reach and rays_ok:
        return 'no reach on a flip ray (convex)'
    if all((not keep(v)) and mv(v) in (H, O) for v in nodes):
        return 'flip and move (relay)'
    return 'open'


def bad_pairs(same, m):
    """the bad pairs of a side-aware band table: (t, band, side) such that colour t flips in
    place there while the other colour flips and heads for the midpoint"""
    ent = lambda k, b, sd: same[k][2 * b + sd]
    return [(t, b, sd) for t in (W, B) for b in range(m) for sd in (0, 1)
            if ent(t, b, sd) == (1 - t, S) and ent(1 - t, b, sd) == (t, H)]


def has_trap(same, m):
    """a trap (`Trap` in lean/RegularLights/OrientedFlight.lean): a bad pair at y, both colours
    reaching the other robot at y/2, and both colours flipping at every coordinate between 0
    and y/2. For a band table: a bad pair in band b on a side where every entry flips, with
    both colours reaching in band b - 1."""
    ent = lambda k, b, sd: same[k][2 * b + sd]
    for t, b, sd in bad_pairs(same, m):
        if all(ent(k, bb, sd)[0] != k for k in (W, B) for bb in range(m)) and \
           all(ent(k, (b - 1) % m, sd)[1] == O for k in (W, B)):
            return True
    return False


def classify_sides(same, m):
    """the Lean theorem (Oriented*.lean) that refutes a side-aware three-move table, or 'open'"""
    c = classify_zone(same, m)
    if c != 'open':
        return c
    if not bad_pairs(same, m):
        return 'no bad pair (one robot always in flight)'
    if not has_trap(same, m):
        return 'no trap (flight, and stay relay at the bad pairs)'
    ent = lambda k, b, sd: same[k][2 * b + sd]
    if any(all(ent(o, b, sd) == (1 - o, S) and ent(1 - o, b, sd) == (o, H) for b in range(m))
           for o in (W, B) for sd in (0, 1)):
        return 'relay on one side'
    if macro_closed(same, m):
        return 'closed set of macro-steps'
    return 'open'


# The macro-steps of lean/RegularLights/OrientedSteps.lean (`MStep`), on both-idle states
# (colour, signed coordinate). The adversary's free parameter theta is taken in THETAS.
THETAS = [F(1), F(1, 2), F(1, 4), F(3, 4), F(1, 3), F(2, 3), F(1, 8), F(3, 8), F(5, 8), F(7, 8)]


def macro_steps(same, m, k, y):
    def ent(c, z):
        nc, mv = same[c][2 * (fus.log2floor(abs(z)) % m) + (0 if z > 0 else 1)]
        return nc == c, LAM[mv]
    out = []
    kp, lam = ent(k, y)
    if lam != F(1, 2):                                   # sync
        out.append((k if kp else 1 - k, (1 - 2 * lam) * y))
    if kp and lam != 1:                                  # solo
        out.append((k, (1 - lam) * y))
    o = 1 - k
    if (not kp) and lam == F(1, 2):
        for th in THETAS:                                # escape
            kp2, l2 = ent(o, th * (y / 2))
            if kp2 and l2 != 0:
                out.append((o, -(l2 * (th * (y / 2)))))
        kp1, l1 = ent(o, y / 2)                          # window
        if (not kp1) and l1 != 1:
            kp2, l2 = ent(k, (1 - l1) * (y / 2))
            if (not kp2) and l1 + (1 - l1) * l2 != 0:
                out.append((o, -((l1 + (1 - l1) * l2) * (y / 2))))
    if lam == 1:
        c = o if not kp else k                           # stagger (flip) or hop (keep)
        kp3, l3 = ent(c, -y)
        if not kp3:
            for th in THETAS:
                kp2, l2 = ent(c, -(th * y))
                if (not kp2) and l2 * th + l3 != 1:
                    out.append((1 - c, (l2 * th + l3 - 1) * y))
    return out


def macro_closed(same, m, cap=3000):
    """a cycle of macro-steps: its states, with their multiples by powers of 2^m, form a
    closed set in the sense of `no_mirror_of_closed`"""
    def norm(k, y):
        return k, y * fus.pow2(-m * (fus.log2floor(abs(y)) // m))
    index, order, adj = {}, [], []
    for k in (W, B):
        for y0 in (F(1), F(3, 2), F(5, 4), F(7, 4)):
            for sg in (1, -1):
                for b in range(m):
                    st = norm(k, sg * y0 * fus.pow2(b))
                    if st not in index:
                        index[st] = len(order); order.append(st); adj.append([])
    qi = 0
    while qi < len(order) and len(order) <= cap:
        k, y = order[qi]
        for nk, ny in macro_steps(same, m, k, y):
            st = norm(nk, ny)
            j = index.get(st)
            if j is None:
                j = len(order); index[st] = j; order.append(st); adj.append([])
            adj[qi].append(j)
        qi += 1
    n = qi
    colour = [0] * n
    for r in range(n):
        if colour[r]:
            continue
        stack = [(r, 0)]
        colour[r] = 1
        while stack:
            v, pi = stack[-1]
            if pi < len(adj[v]):
                stack[-1] = (v, pi + 1)
                w = adj[v][pi]
                if w >= n:
                    continue
                if colour[w] == 1:
                    return True
                if colour[w] == 0:
                    colour[w] = 1
                    stack.append((w, 0))
            else:
                colour[v] = 2
                stack.pop()
    return False


def classify_job(args):
    same, size, m = args
    return classify_sides(same, m), size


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
    ap.add_argument('--hard', action='store_true')
    a = ap.parse_args()
    moves = tuple(fus.MOVE.index(ch) for ch in a.moves)
    acts = [(c, mv) for c in (W, B) for mv in moves]
    init(a.m, moves, not a.no_flight, a.sides, a.monotone)
    if a.classify:
        cnt = {}
        ncls = {}
        n1 = a.m * (2 if a.sides else 1)
        if a.sides:
            jobs = [(same, size, a.m) for same, size in side_orbits(a.m, acts)]
            with mp.Pool(a.procs, initializer=init,
                         initargs=(a.m, moves, not a.no_flight, a.sides, a.monotone)) as pool:
                for c, size in pool.imap_unordered(classify_job, jobs, chunksize=64):
                    cnt[c] = cnt.get(c, 0) + size
                    ncls[c] = ncls.get(c, 0) + 1
        else:
            for combo in itertools.product(acts, repeat=2 * n1):
                same = (combo[:n1], combo[n1:])
                c = classify(same, a.m)
                cnt[c] = cnt.get(c, 0) + 1
        print(f"m={a.m} sides={a.sides}: {sum(cnt.values())} same-colour tables")
        for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]):
            extra = f"  ({ncls[k]} classes)" if k in ncls else ""
            print(f"  {v:>9}  {k}{extra}")
        return
    ncell = a.m * (2 if a.sides else 1)
    rng = random.Random(a.seed)
    if a.sample and a.hard and a.sides:
        tabs, tried = [], 0
        while len(tabs) < a.sample:
            tried += 1
            t = tuple(tuple(rng.choice(acts) for _ in range(ncell)) for _ in (W, B))
            if classify_zone(t, a.m) == 'open':
                tabs.append(t)
        what = (f"{a.sample} random same-colour tables left out by the simple runs, the "
                f"no-reach theorem and the flip-and-move relay (out of {tried} drawn)")
    elif a.sample:
        tabs = [tuple(tuple(rng.choice(acts) for _ in range(ncell)) for _ in (W, B))
                for _ in range(a.sample)]
        what = f"{a.sample} random same-colour tables"
    elif a.sides:
        tabs = list(side_classes(a.m, acts))
        what = f"all {len(acts) ** (2 * ncell)} same-colour tables ({len(tabs)} classes)"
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
