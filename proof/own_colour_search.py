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
  --classify     which Lean theorem covers each table (no exploration). With --sides
                 --traps: the same for the tables that contain a trap, up to symmetry
                 (`--checkpoint FILE` makes that run resumable); `--sample N` draws N
                 of them at random instead. The tables that no theorem covers are
                 printed
  --hard         with --sides --sample: draw only tables that the three results on
                 whole ranges of coordinates leave out; with --traps --classify --sample:
                 only trap tables with no endless simple run and no entry that keeps
                 and halves
  --traps        with --sides: explore every table that contains a trap, up to symmetry
                 (the only three-move tables that `no_mirror_of_no_trap` leaves).
                 `--checkpoint FILE` makes the run resumable.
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
                 the others, among them every table with an entry that keeps and
                 halves (`no_mirror_of_keep_halve_scaling`); `--sides --classify`
                 says which.

Run:  python3 proof/own_colour_search.py --m 2
      python3 proof/own_colour_search.py --m 3
      python3 proof/own_colour_search.py --m 4 --sample 20000
      python3 proof/own_colour_search.py --m 2 --moves SHOAT      # other moves    
      python3 proof/own_colour_search.py --m 3 --no-flight
      python3 proof/own_colour_search.py --m 3 --monotone
      python3 proof/own_colour_search.py --m 3 --classify
      python3 proof/own_colour_search.py --m 1 --sides
      python3 proof/own_colour_search.py --m 1 --sides --classify
      python3 proof/own_colour_search.py --m 2 --sides --classify  # 20 seconds
      python3 proof/own_colour_search.py --m 2 --sides             # 35 minutes on 8 cores
      python3 proof/own_colour_search.py --m 3 --sides --sample 20000 --hard --seed 11
      python3 proof/own_colour_search.py --m 2 --sides --traps    # seconds
      python3 proof/own_colour_search.py --m 3 --sides --traps --classify   # 7 seconds on 8 cores
      python3 proof/own_colour_search.py --m 4 --sides --traps --classify   # 13 minutes on 8 cores
      python3 proof/own_colour_search.py --m 4 --sides --traps --classify --sample 1000000 --seed 2
                                                                  # 1 minute on 8 cores
      python3 proof/own_colour_search.py --m 4 --sides --traps --classify --sample 20000 --hard --seed 3
                                                                  # 30 seconds on 8 cores
      python3 proof/own_colour_search.py --m 3 --sides --traps --checkpoint FILE   # hours
"""
import argparse
import itertools
import json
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


def trap_tables(m):
    """every side-aware three-move table with a trap, up to exchanging the colours, exchanging the
    sides and shifting the bands: the trap is on the negative side, its toggling colour is W, its
    bad pair is in band 0, and both colours reach in band m - 1. The other bands of that side hold
    any entries that flip. The positive side is arbitrary. Tables with an entry that keeps and
    stays, or with a band and side in which both colours stay, are left out: they are refuted at
    once (`no_mirror_of_keep_stay`, `no_mirror_of_both_stay`)."""
    pos_band, neg_band = trap_bands()
    for neg in itertools.product(neg_band, repeat=m - 2):
        for pos in itertools.product(pos_band, repeat=m):
            yield trap_table(m, pos, neg)


def trap_bands():
    """the pairs of entries (of W, of B) allowed in a band of the positive side, and in a
    band of the negative side other than the first and the last"""
    acts = [(c, mv) for c in (W, B) for mv in (S, H, O)]
    pos_band = [(eW, eB) for eW in acts for eB in acts
                if eW != (W, S) and eB != (B, S) and not (eW[1] == S and eB[1] == S)]
    neg_band = [((B, a), (W, b)) for a in (S, H, O) for b in (S, H, O) if not (a == S and b == S)]
    return pos_band, neg_band


def trap_table(m, pos, neg):
    same = [[None] * (2 * m), [None] * (2 * m)]
    for b in range(m):
        same[W][2 * b], same[B][2 * b] = pos[b]
    same[W][1], same[B][1] = (B, S), (W, H)
    same[W][2 * (m - 1) + 1], same[B][2 * (m - 1) + 1] = (B, O), (W, O)
    for b in range(1, m - 1):
        same[W][2 * b + 1], same[B][2 * b + 1] = neg[b - 1]
    return (tuple(same[W]), tuple(same[B]))


def random_trap_tables(m, n, seed, hard=False):
    """n tables drawn uniformly, with replacement, among those of `trap_tables(m)`; with
    `hard`, among those that have no endless simple run and no entry that keeps and halves,
    which are the tables that need a closed set"""
    rng = random.Random(seed)
    pos_band, neg_band = trap_bands()
    out = []
    while len(out) < n:
        t = trap_table(m, [rng.choice(pos_band) for _ in range(m)],
                       [rng.choice(neg_band) for _ in range(m - 2)])
        if hard and (keeps_and_halves(t, m) or classify_zone(t, m) != 'open'):
            continue
        out.append(t)
    return out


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
    if keeps_and_halves(same, m):
        return 'keep-and-halve chain on one side'
    if macro_closed(same, m):
        return 'closed set of macro-steps'
    for depth, most in ((1, 'one keep or flip'), (2, 'at most two keeps or flips'),
                        (3, 'at most three keeps or flips')):
        if macro_closed(same, m, 1500,
                        lambda *a: macro_steps(*a) + flight_steps(*a, depth)):
            return f'closed set, flight runs with {most}'
    return 'open'


def keeps_and_halves(same, m):
    """some entry keeps and halves. In a band table it does so on a whole band, and the table
    repeats under the scaling by 1 / 2^m, so `no_mirror_of_keep_halve_scaling`
    (lean/RegularLights/OrientedSteps.lean) refutes the table: a closed set of chase steps."""
    return any(same[k][c] == (k, H) for k in (W, B) for c in range(2 * m))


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
    if kp:
        for th in THETAS:                                # chase
            if th >= 1 - lam:
                kp2, l2 = ent(k, th * y)
                if kp2 and 1 - lam - l2 * th != 0:
                    out.append((k, (1 - lam - l2 * th) * y))
    if lam != 0:                                         # follow: the flight is seen from the
        nu = k if kp else 1 - k                          # coordinate (1 - lam) y to (1 - 2 lam) y
        for f in [F(0)] + THETAS:
            th = 1 - lam - f * lam
            if th != 0:
                kp2, l2 = ent(nu, th * y)
                if kp2 and 1 - 2 * lam - l2 * th != 0:
                    out.append((nu, (1 - 2 * lam - l2 * th) * y))
    return out


def flight_reads(s, t, m):
    """the coordinates at which the search lets the idle robot see a flight that goes from
    the coordinate s to the coordinate t: the two ends, the middle and, in each octave of
    two periods of bands, the lower end and the middle"""
    lo, hi = min(s, t), max(s, t)
    out = {s, t, (s + t) / 2}
    j0 = fus.log2floor(max(abs(lo), abs(hi)))
    for sg in (1, -1):
        for j in range(j0, j0 - 2 * m - 2, -1):
            for r in (F(1), F(3, 2)):
                c = sg * r * fus.pow2(j)
                if lo <= c <= hi:
                    out.add(c)
    out.discard(0)
    return out


def flight_steps(same, m, k, y, depth):
    """the macro-steps `flySolo` and `flySync` of `MStep`: a robot takes off, and a flight run
    (`FRun` in lean/RegularLights/OrientedRuns.lean) with at most `depth` reads ends the
    flight. In a flight of colour k the idle robot sees the other go from the coordinate s to
    the coordinate t."""
    def ent(c, z):
        nc, mv = same[c][2 * (fus.log2floor(abs(z)) % m) + (0 if z > 0 else 1)]
        return nc == c, LAM[mv]
    acc = set()

    def run(k, s, t, d):
        if t != 0:
            acc.add((k, t))                              # land
        if d == 0:
            return
        for c in flight_reads(s, t, m):
            kp, mu = ent(k, c)
            if kp:                                       # keep
                run(k, s - mu * c, t - mu * c, d - 1)
            elif t != 0:
                kp3, l3 = ent(k, t)
                if not kp3:
                    if l3 != 0:                          # flipA
                        run(1 - k, t - mu * c, (1 - l3) * t - mu * c, d - 1)
                    if mu != 0:                          # flipB
                        run(1 - k, (1 - l3) * t, (1 - l3) * t - mu * c, d - 1)

    kp, lam = ent(k, y)
    if lam != 0:
        run(k if kp else 1 - k, (1 - lam) * y, (1 - 2 * lam) * y, depth)     # flySync
        if kp:
            run(k, y, (1 - lam) * y, depth)                                  # flySolo
    return list(acc)


def macro_closed(same, m, cap=3000, steps=None):
    """a cycle of macro-steps: its states, with their multiples by powers of 2^m, form a
    closed set in the sense of `no_mirror_of_closed`. The search expands states breadth
    first, up to `cap` of them, and looks for a cycle among the expanded ones each time
    their number doubles: a cycle found early is still there at the end, so the answer is
    the one of a single look at the end."""
    steps = steps or macro_steps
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

    def cyclic(n):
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

    qi, look = 0, 8
    while qi < len(order) and len(order) <= cap:
        k, y = order[qi]
        for nk, ny in steps(same, m, k, y):
            st = norm(nk, ny)
            j = index.get(st)
            if j is None:
                j = len(order); index[st] = j; order.append(st); adj.append([])
            adj[qi].append(j)
        qi += 1
        if qi == look:
            if cyclic(qi):
                return True
            look *= 2
    return cyclic(qi)


def classify_job(args):
    same, size, m = args
    c = classify_sides(same, m)
    return c, size, (show(same, m) if c == 'open' else None)


def trap_units(m):
    """the tables of `trap_tables(m)` cut into units of work: the bands of the negative
    side and the first two bands of the positive side are fixed in a unit"""
    pos_band, neg_band = trap_bands()
    return [(m, neg, head) for neg in itertools.product(neg_band, repeat=m - 2)
            for head in itertools.product(pos_band, repeat=2)]


def classify_unit(args):
    """classifies every table of a unit: the counts, and the tables that no theorem covers"""
    m, neg, head = args
    pos_band, _ = trap_bands()
    cnt, left = {}, []
    for tail in itertools.product(pos_band, repeat=m - 2):
        same = trap_table(m, head + tail, neg)
        c = classify_sides(same, m)
        cnt[c] = cnt.get(c, 0) + 1
        if c == 'open':
            left.append(show(same, m))
    return cnt, left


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
    ap.add_argument('--traps', action='store_true')
    ap.add_argument('--checkpoint', default='')
    ap.add_argument('--chunk', type=int, default=480)
    a = ap.parse_args()
    moves = tuple(fus.MOVE.index(ch) for ch in a.moves)
    acts = [(c, mv) for c in (W, B) for mv in moves]
    init(a.m, moves, not a.no_flight, a.sides, a.monotone)
    if a.classify:
        cnt = {}
        ncls = {}
        left = []
        n1 = a.m * (2 if a.sides else 1)
        if a.traps and not (a.sides and a.m >= 2 and a.moves == 'SHO'):
            sys.exit('--traps needs --sides, at least two bands and the three moves')
        if a.sides:
            if a.traps and a.sample:
                jobs = [(same, 1, a.m)
                        for same in random_trap_tables(a.m, a.sample, a.seed, a.hard)]
            elif a.traps:
                jobs = None
            else:
                jobs = [(same, size, a.m) for same, size in side_orbits(a.m, acts)]
            with mp.Pool(a.procs, initializer=init,
                         initargs=(a.m, moves, not a.no_flight, a.sides, a.monotone)) as pool:
                if jobs is None:
                    units = trap_units(a.m)
                    done, spent, t0 = 0, 0.0, time.time()
                    key = {'what': f'trap tables m={a.m}', 'units': len(units), 'chunk': a.chunk}
                    if a.checkpoint and os.path.exists(a.checkpoint):
                        ck = json.load(open(a.checkpoint))
                        if ck['key'] != key:
                            sys.exit(f"{a.checkpoint} belongs to another run")
                        done, spent, cnt, left = ck['done'], ck['seconds'], ck['cnt'], ck['left']
                        print(f"resuming after {done} of {len(units)} units", flush=True)
                    step = a.chunk if a.checkpoint else max(1, len(units))
                    while done < len(units):
                        part = units[done:done + step]
                        for c1, l1 in pool.imap_unordered(classify_unit, part, chunksize=1):
                            for c, v in c1.items():
                                cnt[c] = cnt.get(c, 0) + v
                            left.extend(l1)
                        done += len(part)
                        if a.checkpoint:
                            total = spent + time.time() - t0
                            tmp = a.checkpoint + '.tmp'
                            with open(tmp, 'w') as fh:
                                json.dump({'key': key, 'done': done, 'seconds': total,
                                           'cnt': cnt, 'left': left}, fh)
                            os.replace(tmp, a.checkpoint)
                            print(f"  {done}/{len(units)} units, {sum(cnt.values())} tables, "
                                  f"{len(left)} open, {total:.0f}s so far", flush=True)
                    jobs = []
                for c, size, text in pool.imap_unordered(classify_job, jobs, chunksize=64):
                    cnt[c] = cnt.get(c, 0) + size
                    ncls[c] = ncls.get(c, 0) + 1
                    if text and a.traps:
                        left.append(text)
        else:
            for combo in itertools.product(acts, repeat=2 * n1):
                same = (combo[:n1], combo[n1:])
                c = classify(same, a.m)
                cnt[c] = cnt.get(c, 0) + 1
        what = ("same-colour tables with a trap, drawn at random among those with no endless "
                "simple run and no entry that keeps and halves" if a.traps and a.sample and a.hard
                else "same-colour tables with a trap, drawn at random" if a.traps and a.sample
                else "same-colour tables with a trap, up to symmetry" if a.traps
                else "same-colour tables")
        print(f"m={a.m} sides={a.sides}: {sum(cnt.values())} {what}")
        for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]):
            extra = f"  ({ncls[k]} classes)" if k in ncls and not a.traps else ""
            print(f"  {v:>9}  {k}{extra}")
        for text in sorted(set(left)):
            print(f"OPEN  {text}")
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
    elif a.traps:
        if not a.sides or a.m < 2 or a.moves != 'SHO':
            sys.exit('--traps needs --sides, at least two bands and the three moves')
        every = (random_trap_tables(a.m, a.sample, a.seed) if a.sample
                 else list(trap_tables(a.m)))
        for t in every[:200]:
            assert has_trap(t, a.m)
        tabs = [t for t in every if classify_zone(t, a.m) == 'open']
        which = (f"{len(every)} same-colour tables with a trap, drawn at random" if a.sample
                 else f"the {len(every)} same-colour tables with a trap (up to symmetry)")
        what = (f"{which}: {len(every) - len(tabs)} have an endless simple run, "
                f"the other {len(tabs)} are explored")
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
    done, spent = 0, 0.0
    key = {'what': what, 'caps': caps, 'chunk': a.chunk}
    if a.checkpoint and os.path.exists(a.checkpoint):
        ck = json.load(open(a.checkpoint))
        if ck['key'] != key:
            sys.exit(f"{a.checkpoint} belongs to another run")
        done, spent = ck['done'], ck['seconds']
        left = [(None, n, closed, text) for n, closed, text in ck['left']]
        print(f"resuming after {done} candidates ({len(left)} not refuted so far)", flush=True)
    step = a.chunk if a.checkpoint else max(1, len(tabs))
    with mp.Pool(a.procs, initializer=init,
                 initargs=(a.m, moves, not a.no_flight, a.sides, a.monotone)) as pool:
        while done < len(tabs):
            part = tabs[done:done + step]
            for f, ref, n, closed in pool.imap_unordered(job, [(t, caps) for t in part],
                                                         chunksize=4):
                if not ref:
                    left.append((f, n, closed, show(f, a.m)))
                    print(f"NOT REFUTED states={n} closed={closed}  {show(f, a.m)}", flush=True)
            done += len(part)
            if a.checkpoint:
                total = spent + time.time() - t0
                tmp = a.checkpoint + '.tmp'
                with open(tmp, 'w') as fh:
                    json.dump({'key': key, 'done': done, 'seconds': total,
                               'left': [(n, closed, text) for _, n, closed, text in left]}, fh)
                os.replace(tmp, a.checkpoint)
                print(f"  {done}/{len(tabs)} explored, {len(left)} not refuted, "
                      f"{total:.0f}s so far", flush=True)
    print(f"done: {len(tabs)} candidates, {len(left)} not refuted by the own-colour adversary "
          f"({sum(1 for x in left if x[2])} with a closed exploration), "
          f"{spent + time.time() - t0:.0f}s")


if __name__ == '__main__':
    main()
