"""An explicitly replayed livelock witness for EVERY two-colour algorithm.

`full_sweep.py` reports a fair SCC for all 1296 apart-rule-sets; this runs
`witness.check` on each, so that every one of them is backed by a concrete
closed walk replayed event by event against the independent legality checks of
`witness.py`, rather than by Tarjan's verdict on a normalised graph.

A witness for an apart-rule-set holds for all 1296 fillings of the co-located
rules (no Look in it is ever co-located), so 1296 witnesses cover all
1296 x 1296 = 1,679,616 algorithms.

Usage:  python3 witness_sweep.py [jobs]
"""
import sys, os, json
from multiprocessing import Pool
import witness as W

LIMITS = (12000, 60000, 250000)


def work(k):
    for lim in LIMITS:
        idx, apart, res, err = W.check(k, lim)
        if res is not None:
            npre, nloop, cycles, sim, ev = res
            return (k, lim, npre, nloop, cycles, [str(sim[0]), str(sim[1])], None)
        last = err
    return (k, None, None, None, None, None, last)


if __name__ == '__main__':
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    ks = list(range(1296))
    print(f"replaying a witness for each of {len(ks)} apart-rule-sets, "
          f"{jobs} processes", flush=True)
    with Pool(jobs) as p:
        out = []
        for i, r in enumerate(p.imap_unordered(work, ks, chunksize=2)):
            out.append(r)
            if (i + 1) % 100 == 0:
                bad = sum(1 for x in out if x[6])
                print(f"   {i+1:4d}/{len(ks)}   failures so far: {bad}", flush=True)
    out.sort()
    bad = [r for r in out if r[6]]
    print(f"\nwitnesses verified : {len(out)-len(bad):5d} of {len(ks)}")
    print(f"failed             : {len(bad):5d}")
    for r in bad:
        print(f"   {r[0]:4d}  {r[6]}")
    loops = [r[3] for r in out if r[3]]
    print(f"\nloop length: min {min(loops)}, max {max(loops)}, "
          f"mean {sum(loops)/len(loops):.1f} events")
    from collections import Counter
    print("state limit needed:", dict(Counter(r[1] for r in out if r[1])))
    json.dump(out, open('witness_sweep.json', 'w'))
    print("\nper-rule-set records written to proof/witness_sweep.json")
