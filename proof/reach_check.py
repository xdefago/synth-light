#!/usr/bin/env python3
"""Fixed units, fixed lengths together with ToOther: the adversary of LengthsReach.lean.

`RegularLights.no_rendezvous_of_field_stepoff` (lean/RegularLights/LengthsReach.lean,
Theorem 30 of the note) proves that, with a common known unit, an algorithm fails
if, at every distance outside a countable field K, each same-colour entry is a
fraction of K (ToOther included) or a length of K, and, wherever a colour that
also flips in place flips and heads for the other robot (at distances outside
K), the other colour steps off by a fraction of K (in (0, 2) if it flips; the
fractions of the first colour then in [0, 2]). The fraction is never 0 or 1: the
first colour reaches at that distance, so each colour would stay or reach there
(`no_rendezvous_of_stay_or_reach_at`). Theorem 29
(`no_rendezvous_of_field_reach`) is the case where no colour flips both in place
and with ToOther.

This script runs that adversary, step for step, in the event model of
fractions_check.py, and checks its invariants exactly at every step:
  HeldR  : u - w and v - w not in K; if the idle robot has the colour the frozen
           one leaves and v != u, the end w' of its keep-run and the destination
           D' from there have v - w', v - D' not in K; if v = u, the frozen
           robot's colour was recorded flipping in place at a point outside K
  FlyingK: x - l not in K
K is played by the rationals whose denominator has no prime factor but 2, 3, 5;
the start and the points read in flight have a large prime in their denominator.
Steps: keep-run and handover; the frozen robot takes off (a flight); a flight is
read at a point avoiding c + K, or, when the landing robot's keep-run would end
by heading for the reader, the RESTART: it lands, runs that keep-run while the
reader waits, and the two robots cross, which gives a flight again; and the
STEP-OFF: when a keep-run ends by heading for a frozen robot that stays, the
handover leaves that robot on the new frozen robot's destination, and it steps
off by its entry (a fraction of K) before anything else. The next HeldR check
then verifies exactly that it does not come back to that point modulo K.

The tables are the octave tables of quantized_search.py (moves S H O Q q, m bands)
that no other theorem refutes (`lean_covers(..., with_reach=False)`) and that
satisfy the hypothesis of Theorem 30 (in this family: the other colour heads for
the midpoint wherever a colour that flips in place flips with ToOther); they are
reported in two groups, those that Theorem 29 already covers (no colour flips
both in place and with ToOther) and the others. Outcomes per table: ok (all
starts ran all steps); refuted (an endless keep-run, or a keep entry that stays
or reaches: `no_rendezvous_of_endless_keep_run`); anything else should not
happen.

Run:  python3 proof/reach_check.py            # m = 2, 150 steps, seconds
      python3 proof/reach_check.py 3 120      # m = 3 (1,973 tables), about 8 minutes
      python3 proof/reach_check.py 3 120 new  # m = 3, the 310 tables Theorem 29 leaves, 2 minutes
"""
import os, sys, random, collections
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, look, step, upto, finish, solo, LOOK, BW, EW, BM, EM
import lengths_check as lc
from lengths_check import inM, log2floor, PR


class OctTable:
    """an octave table: rep[k][b] = (next colour, move), moves S H O Q q"""
    def __init__(self, rep, m):
        self.rep, self.m = rep, m

    def __call__(self, c, y):
        b = log2floor(y) % self.m
        nc, mv = self.rep[c][b]
        keep = nc == c
        kind = 'SHOATQq'[mv]
        if kind == 'S': lam = F(0)
        elif kind == 'H': lam = F(1, 2)
        elif kind == 'O': lam = F(1)
        elif kind == 'Q': lam = F(2) ** log2floor(y) / y
        elif kind == 'q': lam = F(2) ** (log2floor(y) - 1) / y
        else: raise ValueError(kind)
        if keep and lam in (0, 1):
            raise lc.Refuted('keep and stay or reach')
        return keep, lam


def points(a, b, rng, n):
    lo, hi = min(a, b), max(a, b)
    out = []
    for _ in range(n):
        P = rng.choice(PR)
        out.append(lo + (hi - lo) * F(rng.randint(1, P - 1), P))
    return out


class Stop(Exception): pass

def keep_run(T, u, w, c):
    for _ in range(300):
        keep, s = T(c, abs(u - w))
        if not keep:
            return w, s
        w = w + (u - w) * s
    raise lc.Refuted('endless keep run')

def check_held(T, st, i, rec):
    u, f, ph, nf, v, _ = st[i]
    w, kap = st[1 - i][0], st[1 - i][1]
    assert ph == EW and nf != f and st[1 - i][2] == LOOK
    if inM(u - w) or inM(v - w): raise Stop('HeldR: gap in K')
    if kap == f and v != u:
        w1, s = keep_run(T, u, w, f)
        D1 = w1 + (u - w1) * s
        if inM(v - w1) or inM(v - D1): raise Stop('HeldR: keep-run condition')
    if v == u and not rec.get(i):
        raise Stop('HeldR: stay without record')

def check_fly(T, st, z):
    a, k, ph, _, _, l = st[z]
    x, kx, phx = st[1 - z][0], st[1 - z][1], st[1 - z][2]
    assert ph == EM and phx == LOOK and k == kx
    if a == l or inM(x - l): raise Stop('FlyingK: gap in K')

def cross_pre(T, st, i):
    """i frozen at u heading for v (reach); other on v, same colour, reach: up to the flight"""
    o = 1 - i
    u, v = st[i][0], st[o][0]
    st = step(look(T, st, o, u), o)
    st = finish(st, i)
    return upto(st, o, EM)

def flying_step(T, st, z, rng, rec):
    x_ = 1 - z
    a, k, l, xp = st[z][0], st[z][1], st[z][5], st[x_][0]
    lN, s = keep_run(T, xp, l, k)
    if s == 1:                                   # the restart
        st = finish(st, z)                       # land
        for _ in range(300):
            if not T(k, abs(xp - st[z][0]))[0]: break
            st = solo(T, st, z)
        assert st[z][0] == lN
        st = step(look(T, st, z, xp), z)         # heads for xp, frozen
        return cross_pre(T, st, z), 'restart'
    DN = lN + (xp - lN) * s
    for p in points(a, l, rng, 200):
        if inM(p - xp): continue
        keep, lam = T(k, abs(p - xp))
        D = xp + (p - xp) * lam
        if inM(D - l) or inM(D - lN) or inM(D - DN): continue
        if keep:
            st = upto(look(T, st, x_, p), x_, EM)
            return finish(st, z), 'read keep'
        st = finish(step(look(T, st, x_, p), x_), z)
        if D == xp: rec[x_] = True
        return st, 'read flip'
    raise Stop('no generic point')

def held_step(T, st, i, rng, rec):
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    w, kap = st[o][0], st[o][1]
    if kap == f:
        for _ in range(301):
            if not T(f, abs(u - st[o][0]))[0]: break
            st = solo(T, st, o)
        else:
            raise lc.Refuted('endless keep run')
        w1 = st[o][0]
        keep, s = T(f, abs(u - w1))
        st = finish(step(look(T, st, o, u), o), i)
        if v == u and s == 1:
            # the step-off: i stands on o's destination u, with colour !f
            assert rec[i]          # robot i (frozen, staying) was recorded
            rec[o] = rec[i] = False
            keep2, s2 = T(1 - f, abs(w1 - u))
            if s2 in (0, 1):
                raise lc.Refuted('both colours stay or reach at one distance')
            if inM(s2 * abs(w1 - u)):
                raise Stop('step-off not by a fraction (excluded by the hypothesis)')
            if not keep2 and not (0 < s2 < 2):
                raise Stop('flipping step-off outside (0, 2) (excluded by the hypothesis)')
            st = solo(T, st, i)
            return st, 'step-off ' + ('keep' if keep2 else 'flip')
        rec[o] = (s == 0); rec[i] = False
        return st, 'handover'
    if v != u:
        st = upto(st, i, EM)
        return flying_step(T, st, i, rng, rec)
    keep, s = T(1 - f, abs(u - w))
    if keep:
        st = upto(look(T, st, o, u), o, EM)
        return finish(st, i), 'S keep'
    if s == 1:
        st = finish(step(look(T, st, o, u), o), i)
        return cross_pre(T, st, o), 'S cross'
    if s == F(1, 2):
        return solo(T, st, o), 'S halve'
    st = finish(step(look(T, st, o, u), o), i)
    rec[o] = (s == 0); rec[i] = False
    return st, 'S handover'

def run_from(T, st, rec, rng, steps, events=None):
    for n in range(steps):
        held = [i for i in (0, 1) if st[i][2] == EW and st[i][3] != st[i][1] and st[1-i][2] == LOOK]
        if held:
            check_held(T, st, held[0], rec)
            st, nm = held_step(T, st, held[0], rng, rec)
            if events is not None and nm.startswith('step-off'): events[nm] += 1
        else:
            z = [z for z in (0, 1) if st[z][2] == EM and st[1-z][2] == LOOK]
            if not z: raise Stop(f'no form {st}')
            check_fly(T, st, z[0])
            st, nm = flying_step(T, st, z[0], rng, rec)
    return 'ok'

def run(T, rng, steps, events=None):
    rec = {0: False, 1: False}
    for _ in range(100):
        d = F(rng.randint(1, 2 ** 20), 1000003) * rng.choice([1, 4, 16, 64, 256])
        for k in (0, 1):
            keep, s = T(k, d)
            if keep or s != F(1, 2):
                st = (idle(F(0), k), idle(d, k))
                if keep:
                    st = upto(look(T, st, 0, d), 0, EM)
                else:
                    st = step(look(T, st, 0, d), 0)
                    if s == 1: st = cross_pre(T, st, 0)
                    else: rec[0] = (s == 0)
                return run_from(T, st, rec, rng, steps, events)
    return 'no start'

def stress(T, f, rng, steps, events=None):
    """start in the held form S-: robot 0 frozen at 0, leaving colour f (which flips
    in place somewhere: the record), owing no move; robot 1 idle with colour f at a
    point outside K in each band, so that its keep-run may end by heading for robot 0"""
    for b in range(T.m):
        P = rng.choice(PR)
        w = F(2) ** b * (1 + F(rng.randint(1, P - 1), P))
        st = ((F(0), f, EW, 1 - f, F(0), F(0)), idle(w, f))
        run_from(T, st, {0: True, 1: False}, rng, steps, events)
    return 'ok'

if __name__ == '__main__':
    import quantized_search as qs
    import own_colour_search as ocs
    from fixed_unit_search import W, B, S, H, O
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    qs.init(m, True)
    moves = tuple(qs.fus.MOVE.index(ch) for ch in 'SHOQq')
    acts = [(c, mv) for c in (W, B) for mv in moves]
    def flipmoves(r, f):
        return {r[f][b][1] for b in range(m) if r[f][b][0] != f}
    def nostay(r):
        return not any(S in flipmoves(r, f) and O in flipmoves(r, f) for f in (W, B))
    def stepoff(r):
        for f in (W, B):
            if S in flipmoves(r, f) and O in flipmoves(r, f):
                for b in range(m):
                    if r[f][b][0] != f and r[f][b][1] == O and r[1 - f][b][1] != H:
                        return False
        return True
    only_new = len(sys.argv) > 3 and sys.argv[3] == 'new'
    sel = [r for r in ocs.classes(m, acts)
           if qs.lean_covers(r, m, with_reach=False) is None and stepoff(r)
           and not (only_new and nostay(r))]
    res = collections.Counter(); ex = {}; events = collections.Counter()
    for r in sel:
        T = OctTable(r, m)
        outs = []
        jobs = [lambda rng: run(T, rng, steps, events)] * 3
        jobs += [lambda rng, f=f: stress(T, f, rng, steps, events) for f in (W, B)
                 if S in flipmoves(r, f) and O in flipmoves(r, f)]
        for sd, job in enumerate(jobs):
            try:
                outs.append(job(random.Random(sd)))
            except lc.Refuted: outs.append('refuted')
            except Stop as e: outs.append('STOP ' + str(e)[:50])
            except (fc.Stuck, AssertionError) as e: outs.append('MODEL ' + str(e)[:50])
        b = 'ok' if all(o == 'ok' for o in outs) else ('refuted' if 'refuted' in outs else outs[0])
        if b != 'ok' and b != 'refuted' and 'ok' in outs: b = 'mixed: ' + b
        grp = 'Theorem 29' if nostay(r) else 'step-off needed'
        res[(grp, b)] += 1; ex.setdefault((grp, b), ocs.show(r, m))
    print(f"m={m}: {len(sel)} tables that only Theorems 29 and 30 refute:")
    for k, v in sorted(res.items()): print(f"    {v:5d}  {k[0]:16s} {k[1]:10s} e.g. {ex[k]}")
    print("    step-offs run:", events.get('step-off keep', 0), "keeping,",
          events.get('step-off flip', 0), "flipping")
