"""Same independent rebuild, but with lasso_check's COORD_CAP applied, to test
whether the coordinate cap is the whole of the difference in explored size."""
import sys
from fractions import Fraction as F
from math import gcd, lcm
sys.path.insert(0, '/Users/tixeuil/src/spin/synth-light/proof')
sys.path.insert(0, '/private/tmp/claude-501/-Users-tixeuil-src-spin-synth-light/6ce11ddb-b335-4346-9a7c-3e6bcbd7ebc4/scratchpad/fn')
import flight_model as FM
from graph_indep import parse_code, fair_gatherfree_scc

CAP = 1 << 50

def norm_int(rs):
    """lasso_check's key: translate to min 0, clear denominators, divide by gcd.
    Returns (tuple, max) or (None, None) when the max exceeds COORD_CAP."""
    vals = [rs[0].pos, rs[0].dest, rs[0].land, rs[1].pos, rs[1].dest, rs[1].land]
    lo = min(vals)
    ys = [v - lo for v in vals]
    d = 1
    for y in ys:
        d = lcm(d, y.denominator)
    ns = [int(y * d) for y in ys]
    g = 0
    for x in ns:
        g = gcd(g, x)
    if g > 1:
        ns = [x // g for x in ns]
    m = max(ns)
    if m > CAP:
        return None, None
    return (tuple(r.key() for r in rs), tuple(ns)), m

def rebuild(code, n, limit=800000):
    D = parse_code(code, n)
    seen, order, adj = {}, [], []
    for ca in range(n):
        for cb in range(n):
            rs = (FM.Robot(F(0), ca), FM.Robot(F(1), cb))
            if FM.gathered(rs):
                continue
            k, _ = norm_int(rs)
            if k not in seen:
                seen[k] = len(order); order.append(rs); adj.append([])
    qi = 0; dropped = 0
    while qi < len(order):
        rs = order[qi]
        for i in (0, 1):
            is_em = (rs[i].phase == FM.EM)
            for t in FM.successors(D, rs, i):
                if FM.gathered(t):
                    continue
                k, _ = norm_int(t)
                if k is None:
                    dropped += 1
                    continue
                if k not in seen:
                    if len(order) >= limit:
                        return None, None, None
                    seen[k] = len(order); order.append(t); adj.append([])
                adj[qi].append((seen[k], i, is_em))
        qi += 1
    return len(order), adj, dropped

n = int(sys.argv[1])
for line in sys.stdin:
    code = line.split()[-1].strip()
    if not code: continue
    ns, adj, dropped = rebuild(code, n)
    if ns is None:
        print("TRUNCATED", code); continue
    print(("LIVELOCK" if fair_gatherfree_scc(adj) else "NO-FAIR-SCC"), ns,
          f"capdropped={dropped}", code)
