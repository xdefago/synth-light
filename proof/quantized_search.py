#!/usr/bin/env python3
"""Fixed units: the own-colour adversary against moves of REPEATED LENGTH.

`RegularLights.no_rendezvous_of_countable_lengths_near` and `..._lt_two`
(lean/RegularLights/Fractions.lean) refute every algorithm whose same-colour moves
are fractions lambda(x) of the way towards the other robot, in [0, 1] near zero or
in [0, 2) everywhere, as long as each nonzero length of move x * lambda(x) is taken
at countably many distances x only. What they leave out is a length taken at
uncountably many distances, a move of fixed length on a range of distances being
the typical case.

This script tests the scale-invariant version of such moves on the octave
algorithms of `own_colour_search.py` (band = floor(log2 x) mod m, unit 1). Besides
Stay / ToHalf / ToOther (S, H, O) it offers two QUANTIZED moves:

    Q   move 2^floor(log2 x) towards the other robot  (fraction in (1/2, 1],
        reaching it exactly at powers of 2)
    q   move 2^(floor(log2 x) - 1)                     (fraction in (1/4, 1/2],
        halving exactly at powers of 2)

Each length is taken on a whole octave of distances, so the choice of a point in
`exists_generic` does not apply. Tables are classified first by the Lean theorems:
Theorem 27 when there is no quantized move; `no_rendezvous_of_quantized`
(lean/RegularLights/Lengths.lean, Theorem 28) when there is no ToOther, since the
moves S, H, Q, q are rational fractions other than 1 or rational lengths;
`no_rendezvous_of_quantized_reach` (LengthsReach.lean, Theorem 29) when no colour
flips both in place and with ToOther; `no_rendezvous_of_quantized_stepoff` (same
file, Theorem 30) when, wherever such a colour flips with ToOther, the other
colour heads for the midpoint (it steps off by a fraction); then those that
refute every algorithm, whatever its moves (no flip-and-halve entry, endless
keep-run, stay or reach at one distance, no flip zone, flip zones); and two
that look only at the powers of 2, where Q reaches and q halves exactly: a
colour that keeps with H or q in some band keeps and halves at arbitrarily small
distances (`no_rendezvous_of_keep_halve_nearby`), and a table in which, in every
band, one colour flips with S, O or Q and the other flips with H or q is refuted
by the lattice adversary (`no_rendezvous_of_lattice_quantized`, Lattice.lean),
and so is one where the first colour may also flip with H or q, but not in two
adjacent bands (`no_rendezvous_of_lattice_halve_quantized`, LatticeHalve.lean);
and four patterns of period 3 and 36 of period 4 at the powers of 2 are refuted one
by one (`no_rendezvous_of_lattice_period3_*`, LatticeCycles.lean, and
`no_rendezvous_of_lattice_period4_*`, LatticeCycles4.lean). With them, every table
with at most four bands is refuted by Lean theorems (`--m 4 --all`).
So every table left has a quantized move and a colour that, on flipping, stays
at one distance and heads for the other robot at another, where the other
colour moves by a fixed length, stays or heads for the other robot. The rest are
explored with the own-colour
explorer of `own_colour_search.py` (every Look reads the looking robot's own
colour; in-flight reads at finitely many points; rigid moves): a table is refuted
when the explored graph holds a reachable fair strongly connected component with
no gathering.

Run:  python3 proof/quantized_search.py --m 2                    # seconds
      python3 proof/quantized_search.py --m 3                    # about 1 minute
      python3 proof/quantized_search.py --m 4 --all              # all 10^8 tables, 1 minute
      python3 proof/quantized_search.py --m 4 --sample 30000     # about 1 minute
      python3 proof/quantized_search.py --m 2 --no-flight        # without in-flight reads
"""
import argparse
import itertools
import multiprocessing as mp
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fixed_unit_search as fus
import own_colour_search as ocs
from fixed_unit_search import W, B, S, H, O, LOOK, BW, EW, BM, EM, LAM

Q, QH = 5, 6
fus.MOVE = 'SHOATQq'


def dest(pos, p, mv):
    if mv in (Q, QH):
        L = fus.pow2(fus.log2floor(abs(p - pos)) - (1 if mv == QH else 0))
        return pos + (L if p > pos else -L)
    return pos + (p - pos) * LAM[mv]


def successors(f, st, i):
    """own-colour reads only; as in own_colour_search.py, with the quantized moves"""
    me, ot = st[i], st[1 - i]
    pos, col, ph, ncol, dst, land, _ = me
    res = []
    if ph == LOOK:
        if col in fus.readable_cols(ot):
            for p in fus.readable_places(ot, pos, i):
                if p == pos:
                    continue
                c, mv = f[col][ocs.cell(i, pos, p)]
                res.append(((pos, col, BW, c, dest(pos, p, mv), pos, 0), ot))
    elif ph == BW:
        res.append(((pos, col, EW, ncol, dst, pos, 0), ot))
    elif ph == EW:
        res.append(((pos, ncol, BM, ncol, dst, pos, 0), ot))
    elif ph == BM:
        res.append(((pos, col, EM, ncol, dst, dst, 0), ot))
    else:
        res.append((ocs.idle(land, col), ot))
    return [((a, b) if i == 0 else (b, a)) for a, b in res]


ocs.successors = successors


# the patterns of LatticeCycles.lean (period 3) and LatticeCycles4.lean (period 4), as
# octave tables: (W moves, B moves) by band; every entry flips. The same lists are in
# lattice_cycles.py, which generates the two Lean files.
PERIOD3 = [('SHH', 'HOS'), ('SHO', 'HOH'), ('SHH', 'HSO'), ('SOH', 'HHO')]
PERIOD4 = [
    ('SSHH', 'HHSO'), ('SSHH', 'HHOS'), ('SSHO', 'HHSH'), ('SSHO', 'HHOH'),
    ('SSOH', 'HHHS'), ('SSOH', 'HHHO'), ('SHSH', 'HSHO'), ('SHSO', 'HSHH'),
    ('SHSO', 'HOHH'), ('SHHH', 'HSHO'), ('SHHH', 'HSOH'), ('SHHH', 'HSOO'),
    ('SHHH', 'HHSO'), ('SHHH', 'HHOS'), ('SHHH', 'HOSH'), ('SHHH', 'HOSO'),
    ('SHHH', 'HOHS'), ('SHHH', 'HOOS'), ('SHHO', 'HSOH'), ('SHHO', 'HHHH'),
    ('SHHO', 'HHOH'), ('SHHO', 'HOSH'), ('SHHO', 'HOHH'), ('SHHO', 'HOOH'),
    ('SHOH', 'HSHO'), ('SHOH', 'HHHO'), ('SHOH', 'HOHH'), ('SHOH', 'HOHO'),
    ('SHOO', 'HOHH'), ('SOHH', 'HHSO'), ('SOHH', 'HHHH'), ('SOHH', 'HHHO'),
    ('SOHH', 'HHOH'), ('SOHH', 'HHOO'), ('SOHO', 'HHOH'), ('SOOH', 'HHHO'),
]


def image_pattern(same, m):
    """at the powers of 2 (Q reaches, q halves), every entry flips and the table is one
    of the PERIOD3 or PERIOD4 patterns, up to swapping the colours and shifting the
    bands: the period, or None"""
    img = {Q: O, QH: H}
    if any(same[k][b][0] == k for k in (W, B) for b in range(m)):
        return None
    rows = [''.join('SHO'[img.get(same[k][b][1], same[k][b][1])] for b in range(m)) for k in (W, B)]
    for p, pats in ((3, PERIOD3), (4, PERIOD4)):
        if m % p:
            continue
        for pw, pb in pats:
            for a, c in ((pw, pb), (pb, pw)):
                for sh in range(p):
                    ra = ''.join(a[(b + sh) % p] for b in range(m))
                    rc = ''.join(c[(b + sh) % p] for b in range(m))
                    if rows == [ra, rc]:
                        return p
    return None


def lean_covers(same, m, with_reach=True, lattice=True):
    """the Lean theorem that refutes the table, or None (with_reach=False: without
    Theorems 29 and 30, as reach_check.py uses it; lattice=False: without the
    lattice theorems, as lattice_periodic.py uses it)"""
    keep = lambda k, b: same[k][b][0] == k
    mv = lambda k, b: same[k][b][1]
    ent = [(k, b) for k in (W, B) for b in range(m)]
    if not any(mv(k, b) in (Q, QH) for k, b in ent):
        return 'no quantized move: countable fractions (Theorem 27)'
    if not any(mv(k, b) == O for k, b in ent):
        return 'no ToOther: rational fractions or lengths (no_rendezvous_of_quantized)'
    flipmoves = lambda k: {mv(k, b) for b in range(m) if not keep(k, b)}
    both = [k for k in (W, B) if O in flipmoves(k) and S in flipmoves(k)]
    if with_reach and not both:
        return 'no colour flips both in place and with ToOther (no_rendezvous_of_quantized_reach)'
    if with_reach and all(mv(1 - k, b) == H for k in both for b in range(m)
                          if not keep(k, b) and mv(k, b) == O):
        return 'step-off by a fraction (no_rendezvous_of_quantized_stepoff)'
    if not any((not keep(k, b)) and mv(k, b) in (H, QH) for k, b in ent):
        return 'no flip-and-halve entry (no_rendezvous_of_no_halve_flip)'
    if any(keep(k, b) and mv(k, b) in (S, O, Q) for k, b in ent):
        return 'endless keep-run (no_rendezvous_of_endless_keep_run)'
    if any(all(mv(k, b) in (S, O, Q) for k in (W, B)) for b in range(m)):
        return 'stay or reach at a power of 2 (no_rendezvous_of_stay_or_reach_at)'
    zones = [k for k in (W, B) if all(not keep(k, b) for b in range(m))]
    if not zones:
        return 'no flip zone (no_rendezvous_of_keeps_nearby)'
    if all(all(mv(k, b) not in (O, Q) for b in range(m)) and
           all(not ((not keep(1 - k, b)) and mv(1 - k, b) == S) for b in range(m))
           for k in zones):
        return 'flip zones (no_rendezvous_of_flip_zones)'
    # at the powers of 2, Q reaches and q halves exactly
    if any(keep(k, b) and mv(k, b) in (H, QH) for k, b in ent):
        return 'keep and halve at powers of 2 (no_rendezvous_of_keep_halve_nearby)'
    if not lattice:
        return None
    if any(all(not keep(k, b) and mv(k, b) in (S, O, Q) and
               not keep(1 - k, b) and mv(1 - k, b) in (H, QH) for b in range(m))
           for k in (W, B)):
        return 'the dyadic lattice (no_rendezvous_of_lattice_quantized)'
    halves = lambda k, b: mv(k, b) in (H, QH)
    if any(all(not keep(k, b) and not keep(1 - k, b) and halves(1 - k, b) and
               not (halves(k, b) and halves(k, (b + 1) % m)) for b in range(m))
           for k in (W, B)):
        return 'the dyadic lattice, with halving (no_rendezvous_of_lattice_halve_quantized)'
    p = image_pattern(same, m)
    if p:
        return f'a periodic lattice pattern (no_rendezvous_of_lattice_period{p}_*)'
    return None


def canon(same, m):
    """the representative of a table up to colour swap and band shift, as in
    own_colour_search.classes"""
    variants = []
    for sw in (0, 1):
        for rot in range(m):
            s2 = [[None] * m for _ in (0, 1)]
            for k in (W, B):
                for b in range(m):
                    c, mv = same[k][b]
                    s2[k ^ sw][(b + rot) % m] = (c ^ sw, mv)
            variants.append(tuple(tuple(r) for r in s2))
    return min(variants)


def all_job(args):
    """--all: every table with this prefix through lean_covers; the theorems used
    (counted on tables) and the classes left"""
    prefix, m, acts = args
    cov, left = {}, set()
    for tail in itertools.product(acts, repeat=2 * m - len(prefix)):
        flat = prefix + tail
        same = (flat[:m], flat[m:])
        c = lean_covers(same, m)
        if c:
            cov[c] = cov.get(c, 0) + 1
        else:
            left.add(canon(same, m))
    return cov, left


def init(m, flight):
    ocs.init(m, (S, H, O), flight, False)


def job(args):
    f, caps = args
    n, closed = 0, False
    for cap in caps:
        ref, n, closed = ocs.explore(f, cap)
        if ref or closed:
            return f, ref, n, closed
    return f, False, n, closed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=2)
    ap.add_argument('--moves', default='SHOQq')
    ap.add_argument('--sample', type=int, default=0)
    ap.add_argument('--seed', type=int, default=7)
    ap.add_argument('--caps', default='300,3000,20000,100000')
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--no-flight', action='store_true')
    ap.add_argument('--all', action='store_true',
                    help='every table through the Lean theorems, in parallel (m = 4: 10^8 '
                         'tables, about 3 minutes on 8 cores), before the explorer')
    a = ap.parse_args()
    moves = tuple(fus.MOVE.index(ch) for ch in a.moves)
    caps = [int(x) for x in a.caps.split(',')]
    init(a.m, not a.no_flight)
    acts = [(c, mv) for c in (W, B) for mv in moves]
    if a.all:
        cov, left = {}, set()
        prefixes = [p for p in itertools.product(acts, repeat=2)]
        with mp.Pool(a.procs) as pool:
            for c, l in pool.imap_unordered(all_job, [(p, a.m, acts) for p in prefixes]):
                for k, n in c.items():
                    cov[k] = cov.get(k, 0) + n
                left |= l
        todo = sorted(left)
        print(f"m={a.m} moves={a.moves} flight={not a.no_flight} "
              f"tables={len(acts) ** (2 * a.m)} (counts below are tables)")
        for c, n in sorted(cov.items(), key=lambda kv: -kv[1]):
            print(f"  {n:11d}  {c}")
        print(f"  {len(todo):11d}  classes left to the explorer", flush=True)
        reps = None
    elif a.sample:
        rng = random.Random(a.seed)
        reps = set()
        while len(reps) < a.sample:
            reps.add(tuple(tuple(rng.choice(acts) for _ in range(a.m)) for _ in (W, B)))
        reps = sorted(reps)
    else:
        reps = ocs.classes(a.m, acts)
    if reps is not None:
        cov, todo = {}, []
        for r in reps:
            c = lean_covers(r, a.m)
            if c:
                cov[c] = cov.get(c, 0) + 1
            else:
                todo.append(r)
        print(f"m={a.m} moves={a.moves} flight={not a.no_flight} "
              f"{'sampled' if a.sample else 'classes'}={len(reps)}")
        for c, n in sorted(cov.items(), key=lambda kv: -kv[1]):
            print(f"  {n:7d}  {c}")
        print(f"  {len(todo):7d}  left to the explorer", flush=True)
    t0 = time.time()
    out = {'refuted': 0, 'closed': 0, 'cap': 0}
    survivors = []
    with mp.Pool(a.procs, initializer=init, initargs=(a.m, not a.no_flight)) as pool:
        for f, ref, n, closed in pool.imap_unordered(job, [(r, caps) for r in todo], chunksize=4):
            if ref:
                out['refuted'] += 1
            else:
                out['closed' if closed else 'cap'] += 1
                survivors.append((f, n, closed))
    print(f"explored in {time.time() - t0:.0f}s: refuted {out['refuted']}, "
          f"survive (graph closed) {out['closed']}, undecided (cap) {out['cap']}")
    for f, n, closed in survivors[:20]:
        print('  survivor', ocs.show(f, a.m), n, 'closed' if closed else 'cap')


if __name__ == '__main__':
    main()
