"""Look for a *periodic* ASYNC schedule.

Every rule of the model is affine in the positions, so a configuration that
repeats up to translation and scaling gives a genuine infinite livelock: the
continuation is the affine image of what came before.  A cycle that activates
both robots is therefore a fair, gather-free execution, i.e. a proof that the
algorithm fails -- realisable in the plane, with no appeal to the model checker.
"""
from fractions import Fraction as F
import async_search as A

def norm(rs):
    d0 = rs[0].dest if rs[0].phase != A.LOOK else rs[0].pos
    d1 = rs[1].dest if rs[1].phase != A.LOOK else rs[1].pos
    pts = (rs[0].pos, rs[1].pos, d0, d1)
    lo, hi = min(pts), max(pts)
    sp = hi - lo if hi != lo else F(1)
    g = lambda x: (x - lo) / sp
    return (rs[0].key(), rs[1].key(), g(rs[0].pos), g(rs[1].pos), g(d0), g(d1))

def find_cycle(D, c1, c2, limit=400000):
    """iterative DFS; returns (cycle, 'found'|'exhausted'|'limit')"""
    start = (A.Robot(F(0), c1), A.Robot(F(1), c2))
    seen = set()
    stack = [(start, norm(start), iter((0, 1)))]
    onpath = {norm(start): 0}
    acts = []
    seen.add(norm(start))
    while stack:
        if len(seen) > limit:
            return None, 'limit'
        rs, k, it = stack[-1]
        nxt_i = next(it, None)
        if nxt_i is None:
            stack.pop(); del onpath[k]
            if acts: acts.pop()
            continue
        nxt = A.step(D, rs, nxt_i)
        if nxt[0].pos == nxt[1].pos:
            continue                                  # adversary loses here
        nk = norm(nxt)
        if nk in onpath:                              # closed a loop
            seg = acts[onpath[nk]:] + [nxt_i]
            if 0 in seg and 1 in seg:
                return seg, 'found'
            continue                                  # unfair loop, keep looking
        if nk in seen:
            continue
        seen.add(nk)
        acts.append(nxt_i)
        onpath[nk] = len(acts)
        stack.append((nxt, nk, iter((0, 1))))
    return None, 'exhausted'

if __name__ == '__main__':
    import blind_schedule
    res = blind_schedule.residue()
    MV = {0:'S',1:'H',2:'O'}; f = lambda t: f"{MV[t[1]]}{t[0]}"
    won = 0
    print("      (0,0) (0,1) (1,0) (1,1)   periodic livelock")
    for idx, Dd in enumerate(res):
        D = {True: [[(0,A.S),(0,A.S)],[(1,A.S),(1,A.S)]], False: Dd}
        hit, why = None, []
        for c1, c2 in [(0,0),(0,1),(1,0),(1,1)]:
            cyc, st = find_cycle(D, c1, c2)
            why.append(st)
            if cyc: hit = (c1, c2, cyc); break
        if hit: won += 1
        print(f"{idx:3d}   {f(Dd[0][0]):4s}  {f(Dd[0][1]):4s}  {f(Dd[1][0]):4s}  {f(Dd[1][1]):4s}   "
              + (f"period {len(hit[2])} from ({hit[0]},{hit[1]})" if hit
                 else f"NONE ({','.join(sorted(set(why)))})"))
    print(f"\nperiodic livelock found for {won} of {len(res)}")
