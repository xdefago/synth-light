import sys, os
from multiprocessing import Pool
import full_sweep as FS, l3_check as C, flight_model as M, two_colour_lemmas as L
MV = FS.MV
def main():
    limit = int(sys.argv[1]); jobs = int(sys.argv[2])
    idx = [int(x) for x in open('sweep_open.txt')]
    apart = FS.all_apart()
    print(f"re-running {len(idx)} rule-sets at limit {limit}, {jobs} processes\n")
    with Pool(jobs) as p:
        out = p.map(FS.work, [(k, apart[k], limit) for k in idx], chunksize=1)
    fmt = lambda t: f"{MV[t[1]]}{t[0]}"
    still = []
    print("   idx   (W,W) (W,B) (B,W) (B,B)   states  cycles  trunc")
    for k, n, c, t in sorted(out):
        D = apart[k]
        if c == 0: still.append(k)
        print(f"  {k:4d}   {fmt(D[0][0]):5s} {fmt(D[0][1]):5s} {fmt(D[1][0]):5s} "
              f"{fmt(D[1][1]):5s}  {n:7d}  {c:5d}   {'yes' if t else ' no'}")
    print(f"\nstill open: {len(still)}  {still}")
    open('sweep_open.txt','w').write("\n".join(str(k) for k in still))
if __name__ == '__main__':
    main()
