"""Random exact executions vs the abstraction, by subset construction.

Carries the SET of abstract states compatible with the exact state (the same
generous relation as scripts/simulate_abstraction.py: MISS is compatible with
any destination), steps both sides together, and reports the first event whose
abstract successor set is empty -- a certain missing transition.
"""
import random, sys, os
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from simulate_abstraction import (Abs, Algo, R, SAME, NEAR, P_LOOK, P_EMOVE,
                                  M_STAY, M_MISS, readable_colours,
                                  readable_positions, pending, exact_gathered,
                                  compat_set, why, show_exact,
                                  L, BW, EW, BM, EM, STAY, TOHALF, TOOTHER)
from abstraction_spec import AbsSpec

PHN = ["Look", "bCompute", "eCompute", "bMove", "eMove"]


def mk_abs(n, light, variant):
    return (AbsSpec(n, light, variant) if 'spec' in variant
            else Abs(n, light, variant))


def step(a, rs, i, rng, rigid=True):
    """one exact event of robot i, adversary choices made at random"""
    me, other = rs[i], rs[1 - i]
    k = me.phase
    if k == L:
        c = rng.choice(sorted(readable_colours(other, a.n, a.light)))
        kind, lo, hi = readable_positions(other)
        if kind == 'pt':
            p = lo
        else:
            cands = [lo, hi, (lo + hi) / 2, (me.pos + other.pos) / 2,
                     2 * other.pos - me.pos, me.pos]
            cands = [x for x in cands if lo <= x <= hi]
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
        if rigid or me.dest == me.pos:
            me.land = me.dest
        else:
            cands = [me.dest, (me.pos + me.dest) / 2, other.pos,
                     (me.pos + other.pos) / 2]
            lo, hi = min(me.pos, me.dest), max(me.pos, me.dest)
            cands = [x for x in cands if lo <= x <= hi and x != me.pos]
            cands.append(me.pos + (me.dest - me.pos) * F(rng.randint(1, 99), 100))
            me.land = rng.choice(cands)
        me.phase = EM
    else:
        me.pos = me.land; me.phase = L
    return 1 if i == 0 else 2


class A2(Algo):
    pass


def run(code, n, light, variant, nwalks=200, nsteps=300, seed=1, rigid=True,
        verbose=0):
    rng = random.Random(seed)
    ab = mk_abs(n, light, variant)
    a = Algo(code, n); a.light = light
    bad = 0; firsts = []
    maxsucc = 0
    for w in range(nwalks):
        rs = (R(F(0), rng.randrange(n)), R(F(1), rng.randrange(n)))
        S = compat_set(ab, rs, set(ab.init_states(a)))
        if not S:
            firsts.append(('no initial state', None)); bad += 1; continue
        for t in range(nsteps):
            if exact_gathered(rs):
                break
            i = rng.randrange(2)
            prev = tuple(r.clone() for r in rs)
            prevS = set(S)
            lab = step(a, rs, i, rng, rigid)
            cand = set()
            for s in prevS:
                sc = ab.succs(a, s)
                maxsucc = max(maxsucc, len(sc))
                cand |= {w2 for w2, l in sc if l == lab}
            S = compat_set(ab, rs, cand)
            if not S:
                bad += 1
                rsn = {why(ab, rs, s) for s in cand} or {'(no successor at all)'}
                tag = PHN[prev[i].phase] + ': ' + sorted(rsn)[0].split(' but ')[0]
                firsts.append((tag, (prev, rs, prevS, cand, i)))
                break
    return bad, firsts, maxsucc


def summary(firsts):
    from collections import Counter
    c = Counter(t for t, _ in firsts)
    return dict(c)
