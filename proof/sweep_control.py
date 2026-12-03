"""Global control for full_sweep.py: re-run the whole sweep in the CLASSICAL
ATOMIC model (truthful lights, no in-flight observation).

`fast_check full 2 --light atomic search` independently reports that exactly two
apart-rule-sets admit a solution there.  The sweep forbids co-located Looks, so
an apart-rule-set with no livelock here is one whose refutation needs the
co-located rules -- the two `fast_check` winners must be among them.  If the
sweep instead reported a livelock for those two, its machinery would be wrong.
"""
import sys, os
from multiprocessing import Pool
import flight_model as M, full_sweep as FS, l3_check as C

TRUEC, TRUEP = M.colours_seen, M.places_seen

def init(lights, flight):
    M.colours_seen = TRUEC if lights == 'regular' else (lambda r: (r.col,))
    M.places_seen = TRUEP if flight else (lambda r: (r.pos,))

def main():
    lights = sys.argv[1]; flight = sys.argv[2] == 'on'
    limit = int(sys.argv[3]); jobs = int(sys.argv[4])
    apart = FS.all_apart()
    print(f"control sweep: lights={lights}, in-flight={'sampled' if flight else 'off'}, "
          f"limit={limit}\n")
    with Pool(jobs, initializer=init, initargs=(lights, flight)) as p:
        out = p.map(FS.work, [(k, D, limit) for k, D in enumerate(apart)], chunksize=4)
    miss = [r for r in out if r[2] == 0]
    trunc = [r for r in miss if r[3]]
    print(f"livelock found      : {len(out)-len(miss):5d} of {len(apart)}")
    print(f"no livelock found   : {len(miss):5d}   (of which truncated: {len(trunc)})")
    winners = C.atomic_winners()
    widx = [k for k, D in enumerate(apart)
            if tuple(map(tuple, map(tuple, D))) in winners]
    MVf = lambda t: f"{FS.MV[t[1]]}{t[0]}"
    print(f"\nfast_check's atomic winners are rule-sets {widx}")
    print("   idx   (W,W) (W,B) (B,W) (B,B)   states  cycles  trunc   fast_check")
    for k, n, c, t in sorted(miss):
        D = apart[k]
        print(f"  {k:4d}   {MVf(D[0][0]):5s} {MVf(D[0][1]):5s} {MVf(D[1][0]):5s} "
              f"{MVf(D[1][1]):5s}  {n:7d}  {c:5d}   {'yes' if t else ' no'}    "
              + ("PASS" if k in widx else "  . "))
    ok = all(any(k == w for k, _, _, _ in miss) for w in widx)
    print(f"\nCONTROL: both fast_check winners survive this sweep: {ok}")

if __name__ == "__main__":
    main()
