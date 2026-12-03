"""Search for pure-ASYNC livelocks in the exact continuous model.

Once the two robots are within delta of each other every commanded move is
forced to arrive exactly (the destination -- the other robot's recorded position,
or a midpoint -- always lies inside the segment they span, which never grows).
So in that regime there is no non-rigid freedom left, positions are exact
rationals, and the adversary's only remaining choice is the schedule.  That is
the regime a livelock has to survive, because repeated moves drive the distance
below delta whatever the adversary does.

Each robot runs Look -> Write -> Move for ever:

    Look   observe (own colour, the other's *current* light, co-located?) and
           fix both the new colour and the destination;
    Write  publish the new colour                  (before moving: this is what
    Move   travel to the destination fixed at Look  the counter-examples exploit)

Lights are atomic here: a Look returns the other's light as it stands.  The
adversary picks, at each step, which robot advances by one event.

A configuration with the two robots at the same point is counted as a loss for
the adversary, which is conservative: from a common point every destination is
that point, so they could never separate again.
"""
from fractions import Fraction as F
import itertools, sys

S, H, O = 0, 1, 2
LOOK, WRITE, MOVE = 0, 1, 2


class Robot:
    __slots__ = ('pos', 'col', 'phase', 'ncol', 'dest')

    def __init__(self, pos, col):
        self.pos, self.col, self.phase = pos, col, LOOK
        self.ncol, self.dest = col, pos

    def copy(self):
        r = Robot(self.pos, self.col)
        r.phase, r.ncol, r.dest = self.phase, self.ncol, self.dest
        return r

    def key(self):
        return (self.col, self.phase, self.ncol)


def step(D, rs, i):
    """advance robot i by one event; returns a fresh pair of robots"""
    rs = (rs[0].copy(), rs[1].copy())
    me, ot = rs[i], rs[1 - i]
    if me.phase == LOOK:
        same = me.pos == ot.pos
        ncol, mv = D[same][me.col][ot.col]
        me.ncol = ncol
        me.dest = me.pos if mv == S else ((me.pos + ot.pos) / 2 if mv == H else ot.pos)
        me.phase = WRITE
    elif me.phase == WRITE:
        me.col = me.ncol
        me.phase = MOVE
    else:
        me.pos = me.dest          # within delta: arrival is forced
        me.phase = LOOK
    return rs


def search(D, c1, c2, budget=60000, horizon=240):
    """depth-first search for a schedule of `horizon` events with no co-location"""
    start = (Robot(F(0), c1), Robot(F(1), c2))
    seen = set()
    calls = [0]

    def norm(rs):
        """configuration up to translation and scaling, plus the discrete part"""
        a, b = rs[0].pos, rs[1].pos
        lo, hi = min(a, b, rs[0].dest, rs[1].dest), max(a, b, rs[0].dest, rs[1].dest)
        sp = hi - lo if hi != lo else F(1)
        g = lambda x: (x - lo) / sp
        return (rs[0].key(), rs[1].key(), g(a), g(b), g(rs[0].dest), g(rs[1].dest))

    def dfs(rs, depth, acts):
        calls[0] += 1
        if calls[0] > budget:
            return None
        if depth >= horizon:
            return [] if min(acts) >= horizon // 8 else None   # fair enough
        k = norm(rs)
        if (k, min(depth, 40)) in seen:
            return None
        seen.add((k, min(depth, 40)))
        for i in (0, 1):
            nxt = step(D, rs, i)
            if nxt[0].pos == nxt[1].pos:
                continue                                   # adversary loses
            a2 = list(acts)
            a2[i] += 1
            tail = dfs(nxt, depth + 1, tuple(a2))
            if tail is not None:
                return [i] + tail
        return None

    return dfs(start, 0, (0, 0))


def main():
    import blind_schedule
    res = blind_schedule.residue()
    MV = {0: 'S', 1: 'H', 2: 'O'}
    f = lambda t: f"{MV[t[1]]}{t[0]}"
    # the eight the blindness search already settles
    print("searching pure-ASYNC livelocks for the residue\n")
    print("      (0,0) (0,1) (1,0) (1,1)   livelock found?")
    won = 0
    for idx, Dd in enumerate(res):
        # co-located rules are irrelevant to a livelock that never co-locates;
        # fill them with anything
        D = {True: [[(0, S), (0, S)], [(1, S), (1, S)]], False: Dd}
        best = None
        for c1, c2 in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            sch = search(D, c1, c2)
            if sch is not None:
                best = (c1, c2, sch)
                break
        if best:
            won += 1
        print(f"{idx:3d}   {f(Dd[0][0]):4s}  {f(Dd[0][1]):4s}  {f(Dd[1][0]):4s}  {f(Dd[1][1]):4s}   "
              + (f"YES from colours ({best[0]},{best[1]})" if best else "no"))
    print(f"\nlivelock found for {won} of {len(res)}")


if __name__ == '__main__':
    main()
