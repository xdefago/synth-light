"""Does the refutation need a particular INITIAL COLOURING?

The model grants arbitrary initial colours, but part of the literature starts
every robot at a designated colour.  So the sweep is run four times, each time
seeded from ONE clean idle colour pair, to see which conventions the
impossibility survives.
"""
import sys, os
from fractions import Fraction as F
from multiprocessing import Pool
import flight_model as M, witness as W, full_sweep as FS

PAIR = None

def init(pair):
    global PAIR
    PAIR = pair
    orig = W.explore_rec
    def restricted(apart, limit):
        starts = [(M.Robot(F(0), PAIR[0]), M.Robot(F(1), PAIR[1]))]
        seen, order, edges = {}, [], []
        for rs in starts:
            seen[M.norm_scaled(rs)] = len(order); order.append(rs)
        qi = 0
        while qi < len(order):
            rs = order[qi]; qi += 1
            out = []
            for i in (0, 1):
                for j, nxt in enumerate(W.C.succs(apart, rs, i)):
                    if M.gathered(nxt):
                        continue
                    nk = M.norm_scaled(nxt)
                    if nk not in seen:
                        if len(order) >= limit:
                            continue
                        seen[nk] = len(order); order.append(nxt)
                    out.append((seen[nk], i, j))
            edges.append(out)
        return order, edges, 1
    W.explore_rec = restricted

def work(k):
    for lim in (12000, 60000, 250000):
        idx, apart, res, err = W.check(k, lim)
        if res is not None:
            return (k, True, res[1])
    return (k, False, None)

if __name__ == '__main__':
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    COL = {0: 'W', 1: 'B'}
    print("witness from a single fixed initial colouring, all 1296 rule-sets\n")
    print("  start    verified   failed   loop min/max")
    print("  " + "-" * 46)
    fails = {}
    for pair in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        with Pool(jobs, initializer=init, initargs=(pair,)) as p:
            out = list(p.imap_unordered(work, range(1296), chunksize=2))
        ok = [r for r in out if r[1]]
        bad = sorted(r[0] for r in out if not r[1])
        fails[pair] = bad
        L = [r[2] for r in ok]
        print(f"  ({COL[pair[0]]},{COL[pair[1]]})     {len(ok):5d}     {len(bad):4d}"
              f"     {min(L)}/{max(L)}")
    same = set(fails[(0, 0)]) & set(fails[(1, 1)])
    print(f"\nrule-sets with NO witness from either same-colour start: {len(same)}")
    if same:
        fmt = lambda t: f"{FS.MV[t[1]]}{t[0]}"
        ap = FS.all_apart()
        for k in sorted(same):
            D = ap[k]
            print(f"   {k:4d}  {fmt(D[0][0])} {fmt(D[0][1])} {fmt(D[1][0])} {fmt(D[1][1])}")
