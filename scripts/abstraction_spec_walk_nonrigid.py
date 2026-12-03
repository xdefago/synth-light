"""Non-rigid exact walk with an explicit delta, against AbsFar."""
import random, sys, os
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from simulate_abstraction import (Algo, R, SAME, NEAR, FAR, M_STAY, M_MISS,
                                  readable_colours, readable_positions,
                                  pending, exact_gathered, why,
                                  L, BW, EW, BM, EM, STAY, TOHALF, TOOTHER)
from abstraction_spec_nonrigid import AbsFar

DELTA = F(1, 4)


def cls(rs):
    d = abs(rs[0].pos - rs[1].pos)
    return SAME if d == 0 else (NEAR if d <= DELTA else FAR)


def pend_classes(me, other):
    if me.phase == L:
        return {M_STAY}
    d = pending(me)
    ok = {M_MISS}
    if d == me.pos:
        ok.add(0)
    if d == other.pos:
        ok.add(2)
    if 2 * d == me.pos + other.pos:
        ok.add(1)
    return ok


def compat(ab, rs, s):
    pos, ra, rb = ab.dec(s)
    if pos != cls(rs):
        return False
    for r, packed, other in ((rs[0], ra, rs[1]), (rs[1], rb, rs[0])):
        ph, c, nc, p = ab.un(packed)
        if ph != r.phase or c != r.col or nc != r.ncol:
            return False
        if p not in pend_classes(r, other):
            return False
    return True


def step(a, rs, i, rng):
    me, other = rs[i], rs[1 - i]
    k = me.phase
    if k == L:
        c = rng.choice(sorted(readable_colours(other, a.n, a.light)))
        kind, lo, hi = readable_positions(other)
        if kind == 'pt':
            p = lo
        else:
            cands = [x for x in [lo, hi, (lo + hi) / 2,
                                 (me.pos + other.pos) / 2,
                                 2 * other.pos - me.pos, me.pos]
                     if lo <= x <= hi]
            cands.append(lo + (hi - lo) * F(rng.randint(1, 99), 100))
            p = rng.choice(cands)
        sp = (p == me.pos)
        ncol, mv = (a.same if sp else a.apart)[me.col][c]
        me.ncol = ncol
        me.dest = (me.pos if mv == STAY else
                   ((me.pos + p) / 2 if mv == TOHALF else p))
        me.phase = BW
    elif k == BW:
        me.phase = EW
    elif k == EW:
        me.col = me.ncol; me.phase = BM
    elif k == BM:
        span = me.dest - me.pos
        if span == 0:
            me.land = me.pos
        else:
            lo = min(DELTA, abs(span))          # |land - pos| >= lo
            cands = [me.dest, other.pos, (me.pos + other.pos) / 2,
                     me.pos + span * F(1, 2)]
            cands = [x for x in cands
                     if min(me.pos, me.dest) <= x <= max(me.pos, me.dest)
                     and abs(x - me.pos) >= lo]
            t = F(rng.randint(1, 100), 100)
            x = me.pos + span * t
            if abs(x - me.pos) >= lo:
                cands.append(x)
            me.land = rng.choice(cands) if cands else me.dest
        me.phase = EM
    else:
        me.pos = me.land; me.phase = L
    return 1 if i == 0 else 2


def run(code, n, light, nwalks=200, nsteps=250, seed=1):
    rng = random.Random(seed)
    ab = AbsFar(n, light, 'far')
    a = Algo(code, n); a.light = light
    bad = 0; sites = {}
    for _ in range(nwalks):
        rs = (R(F(0), rng.randrange(n)), R(F(1), rng.randrange(n)))
        S = {s for s in ab.init_states(a) if compat(ab, rs, s)}
        assert S
        for _t in range(nsteps):
            if exact_gathered(rs):
                break
            i = rng.randrange(2)
            ph = rs[i].phase
            prevS = set(S)
            lab = step(a, rs, i, rng)
            cand = {w for s in prevS for w, l in ab.succs(a, s) if l == lab}
            S = {s for s in cand if compat(ab, rs, s)}
            if not S:
                bad += 1
                tag = ["Look", "bCompute", "eCompute", "bMove", "eMove"][ph]
                sites[tag] = sites.get(tag, 0) + 1
                break
    return bad, sites
