"""Close the cover for one apart part, and verify it exactly.

`cover_prototype.py` establishes the mechanism: a refutation reads only one to
three of the nine co-located rules, so each covers 9^8 to 9^6 fillings.  This
drives the collection to completion and then checks, exactly rather than by
sampling, whether the patterns cover all 9^9 assignments.

The loop is counter-example guided: find an assignment no pattern covers, ask
the checker to refute that one filling, add the pattern its execution reads,
repeat.  It stops when the exact check finds nothing uncovered -- at which point
the finitely many refutations collected settle all 387 420 489 fillings of that
apart part -- or when a filling is found that the checker cannot refute, which
is the interesting failure and is reported as such.

The exact check searches for an uncovered assignment by branching on the slot
that most patterns constrain, pruning a branch as soon as some pattern is fully
satisfied.  With patterns this small it terminates immediately.
"""
from fractions import Fraction as F
import json, os, random, subprocess, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LASSO = os.path.join(ROOT, 'target', 'release', 'lasso_check')
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import check_certificate_n as C
import cover_prototype as P

N, SLOTS, VALS = 3, 9, 9          # 9 rule slots, each (ncol, mv) = 9 values
VAL = [(c, m) for c in range(3) for m in range(3)]


def uncovered(patterns):
    """an assignment (list of 9 values) covered by no pattern, or None"""
    def rec(fixed):
        live = []
        for p in patterns:
            ok = True
            for s, v in p.items():
                if s in fixed:
                    if fixed[s] != v:
                        ok = False
                        break
            if not ok:
                continue
            rest = {s: v for s, v in p.items() if s not in fixed}
            if not rest:
                return None                      # this branch is covered
            live.append(rest)
        if not live:                             # nothing constrains it
            out = list(VAL[0] for _ in range(SLOTS))
            for s, v in fixed.items():
                out[s] = v
            return out
        cnt = collections.Counter(s for p in live for s in p)
        slot = cnt.most_common(1)[0][0]
        for v in VAL:
            fixed[slot] = v
            r = rec(fixed)
            if r is not None:
                return r
            del fixed[slot]
        return None
    return rec({})


def refute(apart, filling):
    """ask the checker for a certificate refuting this one filling"""
    code = P.code_of(filling, apart)
    pr = subprocess.run([LASSO, 'full', '3', '--light', 'regular',
                         '--budgets', '20000,400000,12800000',
                         'verify', '--certificate', code],
                        capture_output=True, text=True)
    # `verify` prints its verdict lines before the certificate, so pick out the
    # JSON object rather than assuming it starts the output
    for line in pr.stdout.splitlines():
        line = line.strip()
        if line.startswith('{'):
            try:
                return json.loads(line)
            except ValueError:
                pass
    return None


def main():
    apart_code = sys.argv[1] if len(sys.argv) > 1 else open('/tmp/res576.txt').readline().strip()
    apart = P.apart_of(apart_code)
    rng = random.Random(1)
    print(f"apart part : {apart_code}")

    # seed with a sample, then close by counter-example
    fills = P.sample_fillings(200, rng)
    codes = [P.code_of(f, apart) for f in fills]
    pr = subprocess.run([LASSO, 'full', '3', '--light', 'regular',
                         '--budgets', '20000,400000', 'list', '--certificate'],
                        input='\n'.join(codes) + '\n', capture_output=True, text=True)
    pats = []
    for f, rec in zip(fills, json.loads(pr.stdout)):
        if isinstance(rec, dict) and 'loop' in rec:
            s = P.consulted(rec)
            pats.append({i * N + j: f[i * N + j] for (i, j) in s})
    print(f"seeded with {len(pats)} patterns from 200 sampled fillings")

    rounds, added, failed = 0, 0, None
    while True:
        u = uncovered(pats)
        if u is None:
            break
        rounds += 1
        rec = refute(apart, u)
        if rec is None or 'loop' not in rec:
            failed = u
            break
        s = P.consulted(rec)
        pats.append({i * N + j: u[i * N + j] for (i, j) in s})
        added += 1
        if rounds > 20000:
            print("  (stopping: more than 20000 rounds)"); failed = u; break

    sizes = collections.Counter(len(p) for p in pats)
    print(f"counter-example rounds : {rounds}   patterns added: {added}")
    print(f"patterns in the cover  : {len(pats)}   sizes: "
          + ", ".join(f"{k}->{v}" for k, v in sorted(sizes.items())))
    if failed is None:
        print(f"\nCOVER CLOSED: every one of the {9**SLOTS:,} fillings of this apart")
        print("part agrees with some collected refutation on every co-located rule")
        print("that refutation reads, so all of them are refuted.")
        return 0
    print(f"\nNOT CLOSED: no refutation found for the filling {failed}")
    print("That filling is the interesting object: it is a distance-aware")
    print("algorithm the dual cannot refute at these budgets.")
    return 1


if __name__ == '__main__':
    sys.exit(main())
