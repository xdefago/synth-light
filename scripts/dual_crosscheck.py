"""Independent cross-check of `src/bin/dual_check.rs` against `proof/flight_model.py`.

`dual_check` is a Rust port of the exact model of `proof/flight_model.py`,
generalised to n colours.  This script re-runs the *Python* model, verbatim as
imported from `proof/`, on the same algorithms, and compares

    (number of reachable states, whether a fair gather-free SCC exists)

with what the Rust binary reports.  Nothing here is part of the soundness
argument -- it is a port-fidelity test.  A disagreement means the port is wrong.

Three deliberate differences from `proof/l3_check.py`, all of which the Rust
side shares:

  * co-located Looks are NOT forbidden; the algorithm's own co-located rules are
    consulted.  `l3_check` forbids them so that one certificate covers all 1296
    fillings of those rules (Lemma L3); here a single fully specified algorithm
    is checked, so consulting its real rules is both correct and strictly more
    powerful for the adversary.
  * n colours instead of 2.
  * the light semantics is selectable (atomic / regular / safe); `flight_model`
    hard-codes regular.

Usage:
    python3 scripts/dual_crosscheck.py 2 full  --light regular  [n_samples]
    python3 scripts/dual_crosscheck.py 3 lfull --light regular  [n_samples]
"""
import os
import random
import re
import subprocess
import sys
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'proof'))

import flight_model as M          # noqa: E402
import l3_check as C              # noqa: E402

S, H, O = M.S, M.H, M.O
MVNAME = {S: 'S', H: 'H', O: 'O'}
DEC = {'S': S, 'H': H, 'O': O}
EXE = os.path.join(ROOT, 'target', 'release', 'dual_check')


# ----------------------------------------------------------- light semantics

def colours_seen_factory(light, n):
    if light == 'atomic':
        return lambda r: (r.col,)
    if light == 'safe':
        return lambda r: tuple(range(n)) if r.phase == M.EW else (r.col,)
    return M.colours_seen        # regular, as written in flight_model.py


# ------------------------------------------------------------ code strings

def random_algo(n, class_l):
    """a random algorithm as (D, code) with D[same][me][other] = (ncol, move)"""
    tbl = {}
    for same in (True, False):
        tbl[same] = [[None] * n for _ in range(n)]
    for me in range(n):
        for ot in range(n):
            a = (random.randrange(n), random.choice([S, H, O]))
            tbl[True][me][ot] = a
            tbl[False][me][ot] = a if class_l else (random.randrange(n),
                                                    random.choice([S, H, O]))
    return tbl, code_of(tbl, n, class_l)


def code_of(tbl, n, class_l):
    gs, acts = [], []
    blocks = [(True, 's')] if class_l else [(True, 's'), (False, 'd')]
    for same, suffix in blocks:
        for me in range(n):
            for ot in range(n):
                gs.append(f"{me}{ot}" + ('' if class_l else suffix))
                c, m = tbl[same][me][ot]
                acts.append(f"{MVNAME[m]}{c}")
    return "_".join(gs) + "__" + "_".join(acts)


# -------------------------------------------------------------- exploration

def explore(tbl, n, limit, colours_seen):
    """`l3_check.explore` with co-located Looks allowed and n colours"""
    saved = M.colours_seen
    M.colours_seen = colours_seen
    try:
        starts = [(M.Robot(F(0), a), M.Robot(F(1), b))
                  for a in range(n) for b in range(n)]
        seen, order, edges = {}, [], []
        for rs in starts:
            k = M.norm_scaled(rs)
            if k not in seen:
                seen[k] = len(order)
                order.append(rs)
        qi, truncated = 0, False
        while qi < len(order):
            rs = order[qi]
            qi += 1
            out = []
            for i in (0, 1):
                for nxt in M.successors(tbl, rs, i, delta=None):
                    if M.gathered(nxt):
                        continue
                    nk = M.norm_scaled(nxt)
                    if nk not in seen:
                        if len(order) >= limit:
                            truncated = True
                            continue
                        seen[nk] = len(order)
                        order.append(nxt)
                    out.append((seen[nk], i))
            edges.append(out)
        return len(order), len(C.fair_sccs(edges)) > 0, truncated
    finally:
        M.colours_seen = saved


# ------------------------------------------------------------------- driver

def rust(code, n, class_l, light, limit):
    args = [EXE]
    if class_l:
        args.append('-L')
    args += ['full', str(n), '--light', light,
             '--samples1', 'seven', '--limit1', str(limit), '--one-async',
             '--no-sync', 'verify', code]
    out = subprocess.run(args, capture_output=True, text=True, check=True).stdout
    states, livelock = None, False
    for line in out.splitlines():
        if line.startswith('ASYNC'):
            livelock = 'LIVELOCK' in line
            m = re.search(r'\((\d+) states\)', line)
            states = int(m.group(1)) if m else None
    return states, livelock, out


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    class_l = (len(sys.argv) > 2 and sys.argv[2] == 'lfull')
    light = 'regular'
    if '--light' in sys.argv:
        light = sys.argv[sys.argv.index('--light') + 1]
    trials = int(sys.argv[-1]) if sys.argv[-1].isdigit() and len(sys.argv) > 3 else 40
    limit = 20000
    cs = colours_seen_factory(light, n)
    random.seed(20260925)
    print(f"{trials} random algorithms, {n} colours, "
          f"{'class L' if class_l else 'distance-aware'}, {light} lights, "
          f"state limit {limit}\n")
    print("   python states  rust states   python cycle  rust cycle   agree")
    bad = 0
    for t in range(trials):
        tbl, code = random_algo(n, class_l)
        ps, pc, ptr = explore(tbl, n, limit, cs)
        rs, rc, out = rust(code, n, class_l, light, limit)
        ok = (ps == rs) and (pc == rc)
        if not ok:
            bad += 1
        print(f"{t:3d}  {ps:12d}  {rs:11d}   {str(pc):>11s}  {str(rc):>10s}"
              f"   {'ok' if ok else 'MISMATCH'}")
        if not ok:
            print("     " + code)
    print()
    if bad:
        print(f"{bad} MISMATCHES -- the Rust port does not agree with proof/flight_model.py")
        sys.exit(1)
    print(f"all {trials} agree on both the state count and the verdict")


if __name__ == '__main__':
    main()
