"""Attack the last rule-set with partial (non-rigid) moves.

Above `delta` a commanded move need not arrive: the adversary may stop the robot
anywhere at distance `>= delta` along the way.  Here it is offered the two
extreme choices, `delta` exactly or the whole way, which is enough to build
livelocks if any exist in that regime.  Below `delta` arrival is forced.

`delta` fixes the scale, so unlike `cycle_search.py` a cycle has to repeat
*exactly* (up to translation only).  The span of the positions and pending
destinations never grows -- every destination is a point one of the robots has
occupied, or a midpoint of two of them -- so a cycle has to preserve it exactly.
"""
from fractions import Fraction as F
import async_search as A

DELTA = F(1)
LOOK, WRITE, MOVE = A.LOOK, A.WRITE, A.MOVE


def pending(r):
    return None if r.phase == LOOK else r.dest


def gathered(rs):
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(pending(r) in (None, p) for r in rs)


def steps(D, rs, i, allow_colocated_look):
    """all successors of advancing robot i by one event"""
    me = rs[i]
    if me.phase == LOOK:
        if rs[0].pos == rs[1].pos and not allow_colocated_look:
            return []
        return [A.step(D, rs, i)]
    if me.phase == WRITE:
        return [A.step(D, rs, i)]
    # MOVE: the adversary picks how far
    out = []
    gap = me.dest - me.pos
    if gap == 0:
        out.append(A.step(D, rs, i))
        return out
    sgn = 1 if gap > 0 else -1
    if abs(gap) <= DELTA:
        cands = [me.dest]                       # forced to arrive
    else:
        cands = [me.pos + sgn * DELTA, me.dest]  # minimal, or the whole way
    for c in cands:
        n = (rs[0].copy(), rs[1].copy())
        n[i].pos = c
        n[i].phase = LOOK
        out.append(n)
    return out


def norm(rs):
    """translation-invariant key; delta fixes the scale so no rescaling"""
    d0, d1 = pending(rs[0]), pending(rs[1])
    pts = [rs[0].pos, rs[1].pos] + [x for x in (d0, d1) if x is not None]
    lo = min(pts)
    g = lambda x: x - lo
    return (rs[0].key(), rs[1].key(), g(rs[0].pos), g(rs[1].pos),
            None if d0 is None else g(d0), None if d1 is None else g(d1))


def find_cycle(D, c1, c2, span, maxlen=30, allow_colocated_look=False):
    start = (A.Robot(F(0), c1), A.Robot(F(span), c2))
    for depth in range(2, maxlen + 1, 2):
        onpath, acts = {}, []

        def go(rs, d):
            k = norm(rs)
            if k in onpath:
                seg = acts[onpath[k]:]
                return (acts[:onpath[k]], seg) if (0 in seg and 1 in seg) else None
            if d == 0:
                return None
            onpath[k] = len(acts)
            for i in (0, 1):
                for nxt in steps(D, rs, i, allow_colocated_look):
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


# the last rule-set: (W,W)->ToHalf/B  (W,B)->ToOther/W  (B,W)->Stay/B  (B,B)->ToOther/W
LAST = [[(1, A.H), (0, A.O)], [(1, A.S), (0, A.O)]]

if __name__ == '__main__':
    import itertools
    acts6 = [(c, m) for m in (A.S, A.H, A.O) for c in (0, 1)]
    print("last rule-set, partial moves allowed above delta = 1\n")
    found = []
    for span in (F(2), F(3), F(4), F(5), F(8), F(16)):
        for c1, c2 in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            D = {True: [[(0, A.S), (0, A.S)], [(1, A.S), (1, A.S)]], False: LAST}
            r = find_cycle(D, c1, c2, span)
            print(f"  span {str(span):>3s}  colours ({c1},{c2}): "
                  + (f"CYCLE of period {len(r[1])} after {len(r[0])} events" if r else "none"))
            if r:
                found.append((span, c1, c2, r))
    print("\nlivelock found" if found else "\nno livelock with these move choices")
