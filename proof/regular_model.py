"""The continuous model with an explicit write window, i.e. regular lights.

Each robot cycles through four events:

    Look        observe the other's light, fix the new colour and the destination
    BeginWrite  open the window: from here the light is in transition
    EndWrite    close it: the new colour is now published
    Move        travel to the destination fixed at Look

A Look taken while the other robot sits between BeginWrite and EndWrite returns
either the old or the new colour, the adversary choosing.  With two colours a
write that flips the colour therefore publishes nothing at all.

Positions are exact rationals.  Below `delta` every move is forced to arrive, so
in that regime the schedule (and the reads) are the adversary's only choices.
"""
from fractions import Fraction as F

S, H, O = 0, 1, 2
LOOK, BW, EW, MOVE = 0, 1, 2, 3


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


def writing(r):
    """is this robot's light in transition?"""
    return r.phase == EW


def visible(r):
    """the colours a Look may return for r"""
    if writing(r) and r.ncol != r.col:
        return (r.col, r.ncol)          # regular light: either value
    return (r.col,)


def pending(r):
    return None if r.phase == LOOK else r.dest


def gathered(rs):
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(pending(r) in (None, p) for r in rs)


def successors(D, rs, i, delta=None, colocated_look=True):
    """every way of advancing robot i by one event"""
    me = rs[i]
    out = []
    if me.phase == LOOK:
        if rs[0].pos == rs[1].pos and not colocated_look:
            return []
        same = rs[0].pos == rs[1].pos
        for seen in visible(rs[1 - i]):
            n = (rs[0].copy(), rs[1].copy())
            ncol, mv = D[same][n[i].col][seen]
            n[i].ncol = ncol
            n[i].dest = (n[i].pos if mv == S else
                         ((n[i].pos + n[1 - i].pos) / 2 if mv == H else n[1 - i].pos))
            n[i].phase = BW
            out.append(n)
    elif me.phase == BW:
        n = (rs[0].copy(), rs[1].copy()); n[i].phase = EW; out.append(n)
    elif me.phase == EW:
        n = (rs[0].copy(), rs[1].copy()); n[i].col = n[i].ncol; n[i].phase = MOVE
        out.append(n)
    else:
        gap = me.dest - me.pos
        if gap == 0 or delta is None or abs(gap) <= delta:
            cands = [me.dest]                                   # forced to arrive
        else:
            sgn = 1 if gap > 0 else -1
            cands = [me.pos + sgn * delta, me.dest]
        for c in cands:
            n = (rs[0].copy(), rs[1].copy()); n[i].pos = c; n[i].phase = LOOK
            out.append(n)
    return out


def norm_scaled(rs):
    """translation- and scale-invariant key (valid below delta, where every rule
    is affine and no move is ever stopped short)"""
    d0, d1 = pending(rs[0]), pending(rs[1])
    pts = (rs[0].pos, rs[1].pos, rs[0].pos if d0 is None else d0,
           rs[1].pos if d1 is None else d1)
    lo, hi = min(pts), max(pts)
    sp = hi - lo if hi != lo else F(1)
    g = lambda x: (x - lo) / sp
    return (rs[0].key(), rs[1].key(), g(rs[0].pos), g(rs[1].pos),
            None if d0 is None else g(d0), None if d1 is None else g(d1))
