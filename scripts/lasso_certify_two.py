"""Re-derive the two-colour regular-lights impossibility with `lasso_check`, and
have `proof/check_certificate.py` validate the result.

This is the strongest available end-to-end test of the dual checker's ASYNC
engine.  `check_certificate.py` imports nothing from the rest of the project and
re-derives the model from `paper/two-colour-impossibility.tex`; it replays each
lasso event by event and re-checks, in exact rationals, that

  * every event is enabled and every observation legal,
  * no Look is co-located,
  * no configuration reached is gathered,
  * the loop closes up to an affine map of the line,
  * each robot completes at least one cycle on the loop,

and finally that the certificates cover all 1296 apart-rule-sets.  So if it
passes, `lasso_check`'s ASYNC lassos are genuine executions of the model as the
paper defines it, checked by code that shares nothing with it.

`--no-colocated` is passed so that no Look ever lands on the looker's own
position; by Lemma L3 a certificate then refutes all 1296 fillings of the
co-located rules, and the co-located part of the code strings below is dummy.
`--skip-sync` is passed so that the lassos come from the ASYNC engine and not
from the cheap FSYNC/SSYNC filters, which emit no lasso.

Usage:  python3 scripts/lasso_certify_two.py [budget]
"""
import itertools
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.join(ROOT, 'target', 'release', 'lasso_check')
MV = {0: 'S', 1: 'H', 2: 'O'}

# the four co-located rules are never consulted with --no-colocated
DUMMY = ['S0', 'S0', 'S0', 'S0']


def all_apart_codes():
    """the 1296 apart-rule-sets, as full two-colour distance-aware code strings"""
    acts = [(c, m) for m in (0, 1, 2) for c in (0, 1)]
    guards = "00s_01s_10s_11s_00d_01d_10d_11d"
    out = []
    for quad in itertools.product(acts, repeat=4):
        apart = [f"{MV[m]}{c}" for (c, m) in quad]
        out.append(guards + "__" + "_".join(DUMMY + apart))
    return out


def main():
    budget = sys.argv[1] if len(sys.argv) > 1 else "200000"
    codes = all_apart_codes()
    print(f"{len(codes)} apart-rule-sets; ASYNC budget {budget}, "
          f"no co-located Look, sync filters skipped")
    p = subprocess.run(
        [EXE, 'full', '2', '--light', 'regular', '--no-colocated',
         '--skip-sync', '--budgets', budget, 'list', '--certificate'],
        input="\n".join(codes), capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stderr[-4000:])
        sys.exit(1)
    verdicts = [l.split()[0] for l in p.stderr.splitlines() if l.strip()]
    print(f"  LIVELOCK: {verdicts.count('LIVELOCK')}   "
          f"UNKNOWN: {verdicts.count('UNKNOWN')}")
    certs = json.loads(p.stdout)
    for i, rec in enumerate(certs):
        rec['idx'] = i
    path = os.path.join(os.path.dirname(EXE), 'lasso_certificate.json')
    json.dump(certs, open(path, 'w'))
    print(f"  {len(certs)} certificates written to {path}\n")
    v = subprocess.run([sys.executable, 'check_certificate.py', path],
                       cwd=os.path.join(ROOT, 'proof'),
                       capture_output=True, text=True)
    print(v.stdout)
    if v.returncode != 0:
        print(v.stderr[-4000:])
    sys.exit(v.returncode)


if __name__ == '__main__':
    main()
