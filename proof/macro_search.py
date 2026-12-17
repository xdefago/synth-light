"""Search the clean-to-clean macro dynamics for a livelock.

Every rule below delta is affine in the positions, so a macro state that repeats
UP TO TRANSLATION AND SCALING continues as the affine image of what came before:
an infinite gather-free execution.  Each macro-step activates both robots, so
any such cycle is fair.

Usage:  python3 macro_search.py [depth] [grid]
"""
import sys
from fractions import Fraction as F
import macro_model as M


def grid(q, v, n):
    """sample the other robot's flight path"""
    if q == v:
        return [q]
    return [q + F(k, n) * (v - q) for k in range(n + 1)]


def search(start, depth, n):
    """depth-first search for a repeated normalised state"""
    onpath, path = {}, []

    def go(st, d):
        k = M.norm(st)
        if k in onpath:
            return path[onpath[k]:]
        if d == 0:
            return None
        onpath[k] = len(path)
        c, p, u, q, v = st
        for first in (0, 1):
            pp, uu, qq, vv = (q, v, p, u) if first else (p, u, q, v)
            for r in grid(qq, vv, n):
                nxt = M.step(st, first, r)
                if nxt is None:
                    continue
                if M.gathers_now(nxt):
                    continue
                # the two intermediate gathering checks of the schedule
                if uu == qq and vv == qq:
                    continue
                path.append((st, first, r, nxt))
                res = go(nxt, d - 1)
                if res is not None:
                    return res
                path.pop()
        del onpath[k]
        return None

    return go(start, depth)


if __name__ == '__main__':
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    starts = []
    for c in (M.W, M.B):
        # fresh-ish clean states: no pending move
        starts.append((c, F(0), F(0), F(1), F(1)))
        # and with pending moves, a few shapes
        for u in (F(0), F(1,2), F(1)):
            for v in (F(0), F(1,2), F(1)):
                starts.append((c, F(0), u, F(1), v))
    seen = set()
    for st in starts:
        k = M.norm(st)
        if k in seen:
            continue
        seen.add(k)
        res = search(st, depth, n)
        tag = "CYCLE" if res else "none"
        print(f"  start {st}: {tag}"
              + (f" of {len(res)} macro-steps" if res else ""))
        if res:
            for (s, first, r, nxt) in res:
                print(f"     {s}  first={first} r={r}  ->  {nxt}")
            break
