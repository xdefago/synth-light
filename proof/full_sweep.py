"""Machine-confirm the two-colour regular-lights impossibility end to end.

`l3_check.py` confirms lemma L3 constructively on the 27 apart-rule-sets it
alone covers.  That leaves L1, L2 and L4 -- covering 1235 of the 1296
apart-rule-sets -- as hand arguments taken on trust.  This script drops the
lemmas altogether and runs the same exhaustion over ALL 1296, so that the
impossibility rests on no hand argument at all.

For each apart-rule-set it looks for a fair gather-free cycle in the full model
of `flight_model.py` (regular lights, Looks able to catch a robot in flight),
under two restrictions that make a hit as strong as possible:

  * rigid motion -- every commanded move completes, so the livelock needs no
    non-rigid slack and holds for every delta at least the span;
  * no co-located Look, so the four co-located rules are never consulted and
    the livelock holds for all 1296 fillings of them.

A hit is therefore a genuine livelock for all 1296 full algorithms carrying
that apart part.  1296 apart-parts x 1296 fillings = 1,679,616 algorithms.

One-sidedness, as everywhere in this directory: a cycle FOUND is sound (every
transition is a legal transition of the model), a cycle NOT found proves
nothing -- the flight is sampled at seven points and the search is capped.

Usage:  python3 full_sweep.py [limit] [jobs]
"""
from fractions import Fraction as F
import itertools, sys, os
from multiprocessing import Pool
import flight_model as M
import l3_check as C

S, H, O = M.S, M.H, M.O
MV = {S: 'S', H: 'H', O: 'O'}


def all_apart():
    acts = [(c, m) for m in (S, H, O) for c in (0, 1)]
    return [[[q[0], q[1]], [q[2], q[3]]] for q in itertools.product(acts, repeat=4)]


def work(job):
    k, D, limit = job
    order, edges, trunc = C.explore(D, limit)
    sccs = C.fair_sccs(edges)
    return k, len(order), len(sccs), trunc


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else os.cpu_count()
    apart = all_apart()
    print(f"sweeping all {len(apart)} apart-rule-sets")
    print(f"state limit {limit}, {jobs} processes, rigid motion, no co-located Look\n")
    with Pool(jobs) as p:
        out = p.map(work, [(k, D, limit) for k, D in enumerate(apart)], chunksize=4)
    hit = [r for r in out if r[2] > 0]
    miss = [r for r in out if r[2] == 0]
    print(f"fair gather-free cycle found : {len(hit):5d} of {len(apart)}")
    print(f"none found within the bound  : {len(miss):5d} of {len(apart)}")
    if miss:
        fmt = lambda t: f"{MV[t[1]]}{t[0]}"
        print("\nthe rule-sets still open, with what the lemmas say about them:")
        import two_colour_lemmas as L
        print("   idx   (W,W) (W,B) (B,W) (B,B)   states  trunc   L1 L2 L3 L4")
        for k, n, c, t in sorted(miss):
            D = apart[k]
            ls = "".join("Y" if f(D) else "." for f in (L.L1, L.L2, L.L3, L.L4))
            print(f"  {k:4d}   {fmt(D[0][0]):5s} {fmt(D[0][1]):5s} "
                  f"{fmt(D[1][0]):5s} {fmt(D[1][1]):5s}  {n:7d}  "
                  f"{'yes' if t else ' no'}    {'  '.join(ls)}")
        with open('sweep_open.txt', 'w') as fh:
            fh.write("\n".join(str(k) for k, _, _, _ in sorted(miss)))
        print("\nindices written to proof/sweep_open.txt")
    else:
        print("\nEVERY apart-rule-set carries a livelock: the two-colour")
        print("regular-lights impossibility holds with no hand lemma used.")


if __name__ == '__main__':
    main()
