"""Do the residue's refutations admit a finite cover of the co-located rules?

Background.  At three colours with regular lights the dual procedure refutes
64 578 287 of the 64 580 166 class-L classes *without ever making a co-located
Look*.  By apart-independence each of those refutations is an execution of every
distance-aware algorithm with the same apart rules, so it settles all 9^9
fillings of the co-located rules at once.  What is left is a residue of apart
parts that need a co-located Look, and for those the question is whether the
9^9 fillings can be COVERED by finitely many refutations rather than enumerated
-- enumeration being 9^9 per apart part, which is not affordable.

The mechanism.  An execution consults only the co-located rules at the colour
pairs where it actually makes a co-located Look.  If a refutation of one filling
consults the rules at pairs S, then it is equally an execution of every filling
that agrees with that one on S, and so covers 9^(9-|S|) of them.  A set of
refutations covers the space exactly when their partial assignments do.

So the decisive quantity is |S|: how many of the nine co-located rules a typical
refutation actually reads.  If it is one or two, a handful of refutations tile
the space and the residue is cheap.  If it is most of them, covering degenerates
into enumeration and the approach is dead.  This script measures that, then
tries to build a cover and reports how much of the space it reaches.

Nothing here is sound on its own: it is a feasibility probe.  A cover it builds
would still have to be checked, and every refutation in it replayed, before
anything could be concluded.

Usage:  python3 scripts/cover_prototype.py [apart_code] [--samples N]
"""
from fractions import Fraction as F
import json, os, random, subprocess, sys, itertools, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LASSO = os.path.join(ROOT, 'target', 'release', 'lasso_check')
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import check_certificate_n as C

N = 3
GUARDS = '_'.join([f'{i}{j}s' for i in range(N) for j in range(N)] +
                  [f'{i}{j}d' for i in range(N) for j in range(N)])
MV = 'SHO'


def code_of(same, apart):
    """same/apart are 9-element lists of (ncol, mv); build the code string"""
    acts = [MV[m] + str(c) for (c, m) in same] + [MV[m] + str(c) for (c, m) in apart]
    return GUARDS + '__' + '_'.join(acts)


def apart_of(class_l_code):
    """the 9 apart rules of a class-L code string"""
    acts = class_l_code.split('__')[1].split('_')
    return [(int(a[1]), MV.index(a[0])) for a in acts]


def consulted(rec):
    """replay a certificate; return the set of co-located rule slots it reads

    Raises if the certificate does not replay, so a pattern is only ever
    reported for an execution that really is one.
    """
    n = rec["n"]
    rs = tuple(C.R(F(rec["init"][r][0], rec["init"][r][1]), rec["init"][r][2])
               for r in (0, 1))
    seen = set()
    for ev in rec["prefix"] + rec["loop"]:
        if C.KIND[ev["k"]] == C.L:
            i = ev["r"]
            p = F(ev["p"][0], ev["p"][1])
            if p == rs[i].pos:                      # a co-located Look
                seen.add((rs[i].col, ev["c"]))
        C.apply_event(rec, rs, ev, n, 'regular', [False])
    return frozenset(seen)


def sample_fillings(k, rng):
    return [[(rng.randrange(N), rng.randrange(3)) for _ in range(9)] for _ in range(k)]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    nsamp = 400
    for a in sys.argv[1:]:
        if a.startswith('--samples'):
            nsamp = int(a.split('=')[1]) if '=' in a else nsamp
    apart_code = args[0] if args else open('/tmp/res576.txt').readline().strip()
    apart = apart_of(apart_code)
    rng = random.Random(20260930)
    print(f"apart part : {apart_code}")
    print(f"fillings   : {nsamp} sampled of 9^9 = {9**9:,}\n")

    fills = sample_fillings(nsamp, rng)
    codes = [code_of(f, apart) for f in fills]
    proc = subprocess.run(
        [LASSO, 'full', '3', '--light', 'regular', '--budgets', '20000,400000',
         'list', '--certificate'],
        input='\n'.join(codes) + '\n', capture_output=True, text=True)
    try:
        certs = json.loads(proc.stdout)
    except Exception:
        print("no certificate array returned; stderr:", proc.stderr[:400]); return 1

    sizes = collections.Counter()
    patterns = []          # (frozenset of slots, dict slot->value)
    nolasso = 0
    for f, rec in zip(fills, certs):
        if not isinstance(rec, dict) or 'loop' not in rec:
            nolasso += 1
            continue
        s = consulted(rec)
        sizes[len(s)] += 1
        patterns.append({(i, j): f[i * N + j] for (i, j) in s})

    print("co-located rules a refutation actually reads:")
    for k in sorted(sizes):
        print(f"   {k} of 9 : {sizes[k]:5d}   covers 9^{9-k} = {9**(9-k):>12,} fillings each")
    print(f"   no refutation found: {nolasso}\n")

    # greedy cover, measured against fresh fillings
    uniq = []
    for p in patterns:
        if p not in uniq:
            uniq.append(p)
    uniq.sort(key=len)
    def covered(f, pats):
        return any(all(f[i * N + j] == v for (i, j), v in p.items()) for p in pats)
    trials = [sample_fillings(1, rng)[0] for _ in range(4000)]
    hit = sum(1 for t in trials if covered(t, uniq))
    print(f"distinct patterns collected : {len(uniq)}")
    print(f"fresh fillings they cover   : {hit}/{len(trials)} = {100*hit/len(trials):.1f}%")
    if sizes:
        best = min(sizes)
        print(f"\nsmallest pattern seen reads {best} rule(s); a single such pattern "
              f"already covers {100*9**(9-best)/9**9:.3f}% of the space.")
    return 0


if __name__ == '__main__':
    sys.exit(main())
