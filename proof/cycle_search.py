"""Search for a *periodic* ASYNC schedule that never gathers.

Every rule is affine in the positions, so a configuration repeating up to
translation and scaling gives a genuine infinite execution.  A cycle that
activates both robots is a fair, gather-free execution: a proof that the
algorithm fails, realisable in the plane, with no appeal to the model checker.

Two robots at the same point are *not* yet gathered if one still carries a
destination fixed while they were apart: it will move away.  Rendezvous needs
them together with nothing pending.  The search allows such transient meetings
but never lets a robot Look while co-located, so the co-located rules are never
consulted and the livelock holds whatever they are.

Cycles are found by iterative deepening, which reaches the short ones quickly.
"""
from fractions import Fraction as F
import async_search as A

def pending(r):
    return None if r.phase == A.LOOK else r.dest

def gathered(rs):
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(pending(r) in (None, p) for r in rs)

def legal(rs, i):
    return not (rs[i].phase == A.LOOK and rs[0].pos == rs[1].pos)

def norm(rs):
    d0, d1 = pending(rs[0]), pending(rs[1])
    pts = (rs[0].pos, rs[1].pos, rs[0].pos if d0 is None else d0,
           rs[1].pos if d1 is None else d1)
    lo, hi = min(pts), max(pts)
    sp = hi - lo if hi != lo else F(1)
    g = lambda x: (x - lo) / sp
    return (rs[0].key(), rs[1].key(), g(rs[0].pos), g(rs[1].pos),
            None if d0 is None else g(d0), None if d1 is None else g(d1))

def find_cycle(D, c1, c2, maxlen=40):
    """iterative deepening for a fair cycle of length <= maxlen"""
    start = (A.Robot(F(0), c1), A.Robot(F(1), c2))
    for depth in range(2, maxlen + 1, 2):
        onpath, acts = {}, []
        def go(rs, d):
            k = norm(rs)
            if k in onpath:
                j = onpath[k]
                seg = acts[j:]
                return (acts[:j], seg) if (0 in seg and 1 in seg) else None
            if d == 0:
                return None
            onpath[k] = len(acts)
            for i in (0, 1):
                if not legal(rs, i):
                    continue
                nxt = A.step(D, rs, i)
                if gathered(nxt):
                    continue
                acts.append(i)
                r = go(nxt, d - 1)
                if r is not None:
                    return r
                acts.pop()
            del onpath[k]
            return None
        r = go(start, depth)
        if r is not None:
            return r
    return None

if __name__ == '__main__':
    import blind_schedule
    res = blind_schedule.residue()
    MV = {0:'S',1:'H',2:'O'}; f = lambda t: f"{MV[t[1]]}{t[0]}"
    won, hard = 0, []
    print("      (0,0) (0,1) (1,0) (1,1)   periodic livelock")
    for idx, Dd in enumerate(res):
        D = {True: [[(0,A.S),(0,A.S)],[(1,A.S),(1,A.S)]], False: Dd}
        hit = None
        for c1, c2 in [(0,0),(0,1),(1,0),(1,1)]:
            cyc = find_cycle(D, c1, c2)
            if cyc:
                hit = (c1, c2, cyc[1], cyc[0]); break
        if hit: won += 1
        else:   hard.append(idx)
        print(f"{idx:3d}   {f(Dd[0][0]):4s}  {f(Dd[0][1]):4s}  {f(Dd[1][0]):4s}  {f(Dd[1][1]):4s}   "
              + (f"period {len(hit[2]):2d} from colours ({hit[0]},{hit[1]})" if hit else "none of length <= 40"))
    print(f"\nperiodic livelock found for {won} of {len(res)};  unresolved rows: {hard}")
