"""The decisive test for the last rule-set: partial moves AND regular lights.

Above delta the adversary may stop a robot anywhere at distance >= delta along
the way; it is offered the two extremes.  delta fixes the scale, so a livelock
needs a cycle that repeats *exactly* (up to translation), which in particular
means it has to preserve the span exactly -- the span can never grow.
"""
from fractions import Fraction as F
import regular_model as M

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}
DELTA = F(1)

def norm(rs):
    d0, d1 = M.pending(rs[0]), M.pending(rs[1])
    pts = [rs[0].pos, rs[1].pos] + [x for x in (d0, d1) if x is not None]
    lo = min(pts)
    g = lambda x: x - lo
    return (rs[0].key(), rs[1].key(), g(rs[0].pos), g(rs[1].pos),
            None if d0 is None else g(d0), None if d1 is None else g(d1))

def find_cycle(c1, c2, span, maxlen):
    start = (M.Robot(F(0), c1), M.Robot(F(span), c2))
    for depth in range(2, maxlen + 1, 2):
        onpath, acts = {}, []
        def go(rs, d):
            k = norm(rs)
            if k in onpath:
                seg = acts[onpath[k]:]
                return (acts[:onpath[k]], seg) if (0 in seg and 1 in seg) else None
            if d == 0: return None
            onpath[k] = len(acts)
            for i in (0, 1):
                for nxt in M.successors(D, rs, i, delta=DELTA):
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
    import sys
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    print(f"last rule-set, regular lights + partial moves, cycles up to length {maxlen}\n")
    any_found = False
    for span in (F(2), F(3), F(4), F(6), F(10)):
        for c1, c2 in [(0,0),(0,1),(1,0),(1,1)]:
            r = find_cycle(c1, c2, span, maxlen)
            print(f"  span {str(span):>2s}  colours ({c1},{c2}): "
                  + (f"CYCLE period {len(r[1])}" if r else "none"))
            if r: any_found = True
    print("\n=> livelock found" if any_found else
          "\n=> no livelock of that length: the algorithm survives every schedule tried")
