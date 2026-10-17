"""Port-fidelity test: `src/bin/lasso_check.rs`'s ASYNC engine against
`proof/flight_model.py`.

The Rust ASYNC engine is a port of the exact model of `proof/flight_model.py`,
generalised from two colours to n and with the light semantics made selectable.
This script re-runs the *Python* model -- imported verbatim from `proof/`, not
re-implemented -- on the same algorithms and compares

    (number of reachable states, whether a fair gather-free SCC exists)

Nothing here is part of the soundness argument; `proof/check_certificate.py`
does that job, by replaying explicit lassos against a model re-derived from the
paper.  This is the complementary test: it checks that the Rust engine explores
the *same graph*, so that its UNKNOWNs mean what the Python searches' misses
mean and its state counts are comparable.

Two deliberate differences from `proof/l3_check.py`, both shared by the Rust
side, so the comparison is like for like:

  * co-located Looks are allowed and the algorithm's own co-located rules are
    consulted.  `l3_check` forbids them so one certificate covers all 1296
    fillings (Lemma L3); here a single fully specified algorithm is checked, and
    consulting its real rules gives the adversary strictly more moves.
  * n colours, and atomic / regular / safe lights.

The state count is compared only when neither side finds a cycle, because the
Rust engine stops at the first lasso and so reports a partial count otherwise.

Usage:
    python3 scripts/lasso_crosscheck.py <n_colours> <full|lfull> [--light L] [trials]
    python3 scripts/lasso_crosscheck.py <n_colours> <full|lfull> --codes FILE [trials]

The `--codes` form samples the code strings from a file instead of drawing them
at random; pointing it at the undecided set is the sharpest version of the test,
because neither side then finds a cycle and the full state counts are compared.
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
EXE = os.path.join(ROOT, 'target', 'release', 'lasso_check')


def colours_seen_factory(light, n):
    """Definition 2.3 of the paper, with the light consistency selectable"""
    if light == 'atomic':
        return lambda r: (r.col,)
    if light == 'safe':
        return lambda r: tuple(range(n)) if (r.phase == M.EW and r.ncol != r.col) \
            else (r.col,)
    return M.colours_seen        # regular, exactly as written in flight_model.py


def parse_code(code, n, class_l):
    """code string -> the table `flight_model.successors` expects"""
    gs, acts = code.split('__')
    tbl = {True: [[None] * n for _ in range(n)],
           False: [[None] * n for _ in range(n)]}
    dec = {'S': S, 'H': H, 'O': O}
    for g, a in zip(gs.split('_'), acts.split('_')):
        me, ot = int(g[0]), int(g[1])
        act = (int(a[1]), dec[a[0]])
        if class_l:
            tbl[True][me][ot] = tbl[False][me][ot] = act
        else:
            tbl[g[2] == 's'][me][ot] = act
    return tbl


def random_algo(n, class_l, rng):
    tbl = {True: [[None] * n for _ in range(n)],
           False: [[None] * n for _ in range(n)]}
    for me in range(n):
        for ot in range(n):
            a = (rng.randrange(n), rng.choice([S, H, O]))
            tbl[True][me][ot] = a
            tbl[False][me][ot] = a if class_l else (rng.randrange(n),
                                                    rng.choice([S, H, O]))
    return tbl, code_of(tbl, n, class_l)


def code_of(tbl, n, class_l):
    gs, acts = [], []
    blocks = [(True, '')] if class_l else [(True, 's'), (False, 'd')]
    for same, suffix in blocks:
        for me in range(n):
            for ot in range(n):
                gs.append(f"{me}{ot}{suffix}")
                c, m = tbl[same][me][ot]
                acts.append(f"{MVNAME[m]}{c}")
    return "_".join(gs) + "__" + "_".join(acts)


def explore(tbl, n, limit, colours_seen):
    """`l3_check.explore` with co-located Looks allowed and n colours"""
    saved = M.colours_seen
    M.colours_seen = colours_seen
    try:
        starts = [(M.Robot(F(0), a), M.Robot(F(1), b))
                  for a in range(n) for b in range(n)]
        seen, order, edges = {}, [], []
        for rs in starts:
            if M.gathered(rs):
                continue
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


def rust(code, n, class_l, light, limit):
    args = [EXE] + (['-L'] if class_l else [])
    args += ['full', str(n), '--light', light, '--skip-sync',
             '--budgets', str(limit), 'verify', code]
    out = subprocess.run(args, capture_output=True, text=True, check=True).stdout
    livelock = 'LIVELOCK' in out
    m = re.search(r'states\s*:\s*(\d+)', out)
    return (int(m.group(1)) if m else None), livelock


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    class_l = len(sys.argv) > 2 and sys.argv[2] == 'lfull'
    light = sys.argv[sys.argv.index('--light') + 1] if '--light' in sys.argv \
        else 'regular'
    trials = int(sys.argv[-1]) if sys.argv[-1].isdigit() else 40
    limit = 20000
    cs = colours_seen_factory(light, n)
    rng = random.Random(20260925)
    pool = None
    if '--codes' in sys.argv:
        path = sys.argv[sys.argv.index('--codes') + 1]
        pool = [l.strip() for l in open(path) if l.strip()]
        rng.shuffle(pool)
        pool = pool[:trials]
        trials = len(pool)
    print(f"{trials} {'algorithms from ' + path if pool else 'random algorithms'} | "
          f"{n} colours | "
          f"{'class L' if class_l else 'distance-aware'} | {light} lights | "
          f"state limit {limit}\n")
    print("      python     rust    python-cycle  rust-cycle   agree")
    bad = 0
    for t in range(trials):
        if pool:
            code = pool[t]
            tbl = parse_code(code, n, class_l)
        else:
            tbl, code = random_algo(n, class_l, rng)
        ps, pc, _ = explore(tbl, n, limit, cs)
        rs, rc = rust(code, n, class_l, light, limit)
        ok = (pc == rc) and (pc or ps == rs)
        bad += not ok
        print(f"{t:4d} {ps:9d} {rs:8d}  {str(pc):>12s}  {str(rc):>10s}"
              f"   {'ok' if ok else 'MISMATCH'}")
        if not ok:
            print("      " + code)
    print()
    if bad:
        print(f"{bad} MISMATCHES -- the Rust ASYNC engine and "
              f"proof/flight_model.py explore different graphs")
        sys.exit(1)
    print(f"all {trials} agree (state counts compared where no cycle is found)")


if __name__ == '__main__':
    main()
