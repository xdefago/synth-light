"""Look for a livelock for the last rule-set, now that Looks can catch a robot
in flight."""
from fractions import Fraction as F
import flight_model as M
import sys

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}

def find_cycle(c1, c2, span, maxlen, delta, key):
    start = (M.Robot(F(0), c1), M.Robot(F(span), c2))
    for depth in range(2, maxlen + 1, 2):
        onpath, acts = {}, []
        def go(rs, d):
            k = key(rs)
            if k in onpath:
                seg = acts[onpath[k]:]
                return (acts[:onpath[k]], seg) if (0 in seg and 1 in seg) else None
            if d == 0: return None
            onpath[k] = len(acts)
            for i in (0, 1):
                for nxt in M.successors(D, rs, i, delta=delta):
                    if M.gathered(nxt): continue
                    acts.append(i)
                    r = go(nxt, d - 1)
                    if r is not None: return r
                    acts.pop()
            del onpath[k]
            return None
        r = go(start, depth)
        if r is not None: return r
    return None

if __name__ == '__main__':
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print(f"last rule-set, Looks may catch a robot in flight, cycles up to {maxlen}\n")
    hit = False
    print("-- below delta (arrival forced, scale-invariant) --")
    for c1, c2 in [(0,0),(0,1),(1,0),(1,1)]:
        r = find_cycle(c1, c2, F(1), maxlen, None, M.norm_scaled)
        print(f"   colours ({c1},{c2}): " + (f"CYCLE period {len(r[1])}" if r else "none"))
        hit |= bool(r)
    print("-- above delta (partial moves allowed) --")
    for span in (F(2), F(4), F(8)):
        for c1, c2 in [(0,0),(0,1),(1,0),(1,1)]:
            r = find_cycle(c1, c2, span, maxlen, F(1), M.norm_trans)
            print(f"   span {str(span):>2s} colours ({c1},{c2}): " + (f"CYCLE period {len(r[1])}" if r else "none"))
            hit |= bool(r)
    print("\n=> LIVELOCK FOUND" if hit else "\n=> still no livelock")
