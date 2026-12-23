"""The continuous model with movement that takes time.

Five events per cycle:

    Look        observe the other (colour, and *where it currently is*)
    BeginWrite / EndWrite   the window in which the light is in transition
    BeginMove   commit to a landing point, and start travelling
    EndMove     arrive there

Between BeginMove and EndMove the robot is in flight: a Look taken then sees it
at some point strictly along the way.  That is the phenomenon the Promela model
abstracts as MISS, and it is the one the earlier searches were missing -- there a
robot's position jumped atomically.

Regular lights: a Look during the other's write window returns either the old or
the new colour.  With two colours that is any colour at all.
"""
from fractions import Fraction as F

S, H, O = 0, 1, 2
LOOK, BW, EW, BM, EM = 0, 1, 2, 3, 4


class Robot:
    __slots__ = ('pos', 'col', 'phase', 'ncol', 'dest', 'land')

    def __init__(self, pos, col):
        self.pos, self.col, self.phase = pos, col, LOOK
        self.ncol, self.dest, self.land = col, pos, pos

    def copy(self):
        r = Robot(self.pos, self.col)
        r.phase, r.ncol, r.dest, r.land = self.phase, self.ncol, self.dest, self.land
        return r

    def key(self):
        return (self.col, self.phase, self.ncol)


def colours_seen(r):
    if r.phase == EW and r.ncol != r.col:
        return (r.col, r.ncol)
    return (r.col,)


FLIGHT_SAMPLES = (F(0), F(1,4), F(1,3), F(1,2), F(2,3), F(3,4), F(1))

def places_seen(r):
    """where a Look may find r: in flight, anywhere along the way.

    The true set is the whole segment; we sample it.  Sampling is sound for
    *finding* a livelock (each sample is a realisable observation) but cannot
    establish that none exists."""
    if r.phase == EM and r.land != r.pos:
        return tuple(r.pos + t * (r.land - r.pos) for t in FLIGHT_SAMPLES)
    return (r.pos,)


def pending(r):
    if r.phase in (LOOK,):
        return None
    return r.land if r.phase == EM else r.dest


def gathered(rs):
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(pending(r) in (None, p) for r in rs)


def successors(D, rs, i, delta=None):
    me = rs[i]
    out = []
    if me.phase == LOOK:
        for seen_c in colours_seen(rs[1 - i]):
            for seen_p in places_seen(rs[1 - i]):
                n = (rs[0].copy(), rs[1].copy())
                same = n[i].pos == seen_p
                ncol, mv = D[same][n[i].col][seen_c]
                n[i].ncol = ncol
                n[i].dest = (n[i].pos if mv == S else
                             ((n[i].pos + seen_p) / 2 if mv == H else seen_p))
                n[i].phase = BW
                out.append(n)
    elif me.phase == BW:
        n = (rs[0].copy(), rs[1].copy()); n[i].phase = EW; out.append(n)
    elif me.phase == EW:
        n = (rs[0].copy(), rs[1].copy()); n[i].col = n[i].ncol; n[i].phase = BM
        out.append(n)
    elif me.phase == BM:
        gap = me.dest - me.pos
        if gap == 0:
            cands = [me.pos]
        elif delta is None or abs(gap) <= delta:
            cands = [me.dest]
        else:
            sgn = 1 if gap > 0 else -1
            cands = [me.pos + sgn * delta, me.dest]
        for c in cands:
            n = (rs[0].copy(), rs[1].copy()); n[i].land = c; n[i].phase = EM
            out.append(n)
    else:
        n = (rs[0].copy(), rs[1].copy()); n[i].pos = n[i].land; n[i].phase = LOOK
        out.append(n)
    return out


def norm_trans(rs):
    """translation-invariant key (delta fixes the scale)"""
    vals = []
    for r in rs:
        vals += [r.pos, r.dest, r.land]
    lo = min(vals)
    g = lambda x: x - lo
    return tuple((r.key(), g(r.pos), g(r.dest), g(r.land)) for r in rs)


def norm_scaled(rs):
    """translation- and scale-invariant (valid below delta)"""
    vals = []
    for r in rs:
        vals += [r.pos, r.dest, r.land]
    lo, hi = min(vals), max(vals)
    sp = hi - lo if hi != lo else F(1)
    g = lambda x: (x - lo) / sp
    return tuple((r.key(), g(r.pos), g(r.dest), g(r.land)) for r in rs)
