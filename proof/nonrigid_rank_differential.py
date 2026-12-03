"""Step the witness execution and the abstraction together, delta-aware.

For a PASS to be a proof the abstraction must have, for every exact transition,
a matching abstract one, and the acceptance condition must accept the resulting
run.  Carry the SET of abstract states compatible with the exact configuration
and step both sides together, once with the honest non-rigid relation and once
with the ranking condition's pruned relation.  If the pruned set empties, the
pruned relation does not simulate the exact model on this execution.

The compatibility relation is the repo's own (scripts/simulate_abstraction.py),
with the position class made delta-aware: SAME / NEAR (0<d<=delta) / FAR (d>delta).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'scripts'))
from fractions import Fraction as F
from nonrigid_rank_check import AbsRank, Algo2, tables
from simulate_abstraction import (SAME, NEAR, FAR, M_STAY, M_HALF, M_OTHER,
                                  M_MISS, P_LOOK, P_BCOMP, P_ECOMP, P_BMOVE,
                                  P_EMOVE)
import nonrigid_short_far_witness as W

PH = {W.L_: P_LOOK, W.BW_: P_BCOMP, W.EW_: P_ECOMP, W.BM_: P_BMOVE, W.EM_: P_EMOVE}


def snap(sim):
    return [(r.pos, r.col, r.ncol, r.dest, r.land, r.phase) for r in sim.r]


def pend(t):
    pos, col, ncol, dest, land, ph = t
    if ph == W.L_:
        return None
    return land if ph == W.EM_ else dest


def pend_cls(t, o):
    if t[5] == W.L_:
        return {M_STAY}
    d = pend(t)
    ok = {M_MISS}
    if d == t[0]:
        ok.add(M_STAY)
    if d == o[0]:
        ok.add(M_OTHER)
    if 2 * d == t[0] + o[0]:
        ok.add(M_HALF)
    return ok


def pos_cls(st):
    d = abs(st[0][0] - st[1][0])
    return SAME if d == 0 else (NEAR if d <= W.DELTA else FAR)


def short_bits(st):
    return tuple(1 if (t[5] == W.EM_ and t[4] != t[3]) else 0 for t in st)


def compat(ab, st, s_sh):
    s, sh = s_sh
    if sh != short_bits(st):
        return False
    pos, ra, rb = ab.dec(s)
    if pos != pos_cls(st):
        return False
    for t, packed, o in ((st[0], ra, st[1]), (st[1], rb, st[0])):
        ph, c, nc, p = ab.un(packed)
        if ph != PH[t[5]] or c != t[1] or nc != t[2]:
            return False
        if p not in pend_cls(t, o):
            return False
    return True


def run(nrounds=12, prune=False):
    sim = W.Sim(F(0), F(100))
    recs = [snap(sim)]

    def ev(i, kind, **kw):
        W.Sim.step(sim, i, kind, **kw)
        recs.append(snap(sim))
    A, B = sim.r
    ev(1, W.L_, obs_p=A.pos, obs_c=A.col); ev(1, W.BW_); ev(1, W.EW_)
    for k in range(nrounds):
        a0, b = A.pos, B.pos
        eps = F(100) / F(2) ** (k + 8)
        ev(1, W.BM_, land=a0 + (eps if b > a0 else -eps))
        while abs(A.pos - b) > 2 * W.DELTA:
            mid = (A.pos + b) / 2
            ev(0, W.L_, obs_p=b, obs_c=B.col); ev(0, W.BW_); ev(0, W.EW_)
            ev(0, W.BM_, land=mid); ev(0, W.EM_)
        ev(0, W.L_, obs_p=b, obs_c=B.col); ev(0, W.BW_); ev(0, W.EW_)
        ev(0, W.BM_, land=A.dest); ev(0, W.EM_)
        ev(1, W.EM_)
        ev(1, W.L_, obs_p=A.pos, obs_c=A.col); ev(1, W.BW_); ev(1, W.EW_)

    n = 2
    # move codes are STAY/ToHalf/ToOther = 0/1/2: apart(0,0) = (keep 0, ToOther)
    ap = [[(0, 2) if (me, ot) == (0, 0) else (0, 0) for ot in range(n)]
          for me in range(n)]
    co = [[(0, 0) for _ in range(n)] for _ in range(n)]
    a = Algo2(ap, co, n)
    ab = AbsRank(n, light='regular', variant='nonrigid')

    cur = {x for x in ab.init2(a) if compat(ab, recs[0], x)}
    assert cur, 'no abstract state matches the initial configuration'
    for idx in range(1, len(recs)):
        nxt = set()
        for s in cur:
            for w, lab, bad in ab.succs2(a, s):
                if prune and bad:
                    continue
                if compat(ab, recs[idx], w):
                    nxt.add(w)
        if not nxt:
            return idx, len(recs), recs[idx - 1], recs[idx]
        cur = nxt
    return None, len(recs), None, None


if __name__ == '__main__':
    for prune in (False, True):
        r = run(12, prune=prune)
        name = 'ranking (pruned)' if prune else 'honest non-rigid'
        if r[0] is None:
            print(f'{name:<18}: followed all {r[1]} exact states, no unmatched transition')
        else:
            idx, tot, before, after = r
            print(f'{name:<18}: UNMATCHED at exact event {idx} of {tot}')
            print(f'   before {[(str(t[0]), t[5], str(t[3]), str(t[4])) for t in before]}')
            print(f'   after  {[(str(t[0]), t[5], str(t[3]), str(t[4])) for t in after]}')
