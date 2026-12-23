#!/usr/bin/env python3
"""Fixed frames, fixed lengths and ToOther, with keep-and-reach entries: Theorem 66.

Runs, event by event, the adversary of Theorem 66 (lean/RegularLights/
OrientedLengthsReach.lean) with mirror frames, on tables that have entries that
keep the colour and head exactly for the other robot (keep-and-reach), and checks
its invariants exactly. K is the field of rationals whose denominators are
products of 2, 3 and 5; generic offsets have other primes in their denominators.
The steps that keep-and-reach entries need:
  * restart: before a robot in flight is read, if its keep-run towards the reader,
    after landing, ends by reaching the reader (keeping or flipping), it lands,
    runs the keep-run, and the two cross;
  * the frozen robot owes no move and the active robot has the colour it writes:
    keep-and-reach -> the frozen robot completes and the two cross; halve, when
    the keep-run of the leaving colour from the midpoint ends with keep-and-reach
    -> the halving route (both Look and halve, one lands on the midpoint, runs
    its keep-run onto the other, which is still writing, and that one takes off);
  * a step-off that keeps and reaches -> the two swap;
  * a step-off that flips in place -> it reads the frozen robot again, and the two
    cross;
  * start: keep-and-reach -> the two cross.
A run ends 'ok' after the given number of steps, 'refuted' when a keep-run is
endless (the algorithm then fails by Lemma osimple), or 'STOP ...' when the
adversary has no step: the one such case is a step-off that flips followed by a
keep-run ending with keep-and-reach, which Theorem 66 excludes by hypothesis.
(The step-off to H here is a step-off that flips and moves.)

Usage: python3 proof/oreach_check.py MODE [N] [STEPS]
  oct29   side-aware octave tables (moves S H O Q q, 1 to 3 bands), with
          keep-and-reach, where no colour flips both in place and with ToOther
  oct30   the same where some colour does, and the other colour steps off with H,
          keeps with O, or flips with S
  oct30r  oct30 under the hypothesis of Theorem 66 (no keep-and-reach for that
          colour when the step-off flips and moves)
  hash29  one entry per exact coordinate (more moves), case of oct29
  wide    hash tables with fractions outside [0, 1] (3/2, -1/2, 2, 3)
  N tables per band count (default 200), STEPS adversary steps per run (150).
  --eps1  in the step-off, try every way out before stopping (for oct30)
Expected: oct29, oct30r and hash29 give no STOP; oct30 stops only after a
step-off that flips.
"""
import os, sys, random, collections, hashlib
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, step, upto, finish, LOOK, BW, EW, BM, EM
from lengths_check import inM, log2floor, PR

SG = (1, -1)
EPS1 = '--eps1' in sys.argv

class Refuted(Exception): pass
class Stop(Exception): pass

def co(i, p, me):
    return SG[i] * (p - me)

def mlook(T, st, i, p):
    me, ot = st[i], st[1 - i]
    assert me[2] == LOOK, 'not idle'
    assert me[1] == ot[1] or (ot[2] == EW and me[1] == ot[3]), 'own colour not readable'
    assert p == ot[0] or (ot[2] == EM and min(ot[0], ot[5]) <= p <= max(ot[0], ot[5])), \
        'position not readable'
    assert p != me[0], 'co-located Look'
    y = co(i, p, me[0])
    assert not inM(y), 'Look at a coordinate in K'
    keep, lam = T(me[1], y)
    nc = me[1] if keep else 1 - me[1]
    return fc.put(st, i, (me[0], me[1], BW, nc, me[0] + (p - me[0]) * lam, me[5]))

def solo(T, st, o):
    return finish(mlook(T, st, o, st[1 - o][0]), o)

# ------------------------------------------------------------------ tables
MV = 'SHOQq'
def lam_of(kind, y):
    a = abs(y)
    if kind == 'S': return F(0)
    if kind == 'H': return F(1, 2)
    if kind == 'O': return F(1)
    if kind == 'Q': return F(2) ** log2floor(a) / a
    if kind == 'q': return F(2) ** (log2floor(a) - 1) / a
    if kind == 'T': return F(3, 2)
    if kind == 'N': return F(-1, 2)
    if kind == 'D': return F(2)
    if kind == 'E': return F(3)
    if kind == 'L': return F(-3, 2) * F(2) ** log2floor(a) / a     # a length away
    raise ValueError(kind)

class OctTable:
    """rep[c][side][b] = (next colour, move); side 0: y > 0, side 1: y < 0"""
    def __init__(self, rep, m):
        self.rep, self.m = rep, m
    def __call__(self, c, y):
        s = 0 if y > 0 else 1
        nc, mv = self.rep[c][s][log2floor(abs(y)) % self.m]
        keep = nc == c
        lam = lam_of(MV[mv], y)
        if keep and lam == 0:
            raise Refuted('keep and stay')
        return keep, lam

class HashTable:
    """entry drawn independently at every exact coordinate"""
    def __init__(self, seed, flipmoves, keepmoves):
        self.seed, self.fm, self.km = seed, flipmoves, keepmoves
        r = random.Random(seed)
        self.pk = r.choice([0.2, 0.4, 0.6])
    def __call__(self, c, y):
        h = hashlib.sha256(f'{self.seed}|{c}|{y}'.encode()).digest()
        r = random.Random(h)
        if r.random() < self.pk:
            kind = r.choice(self.km); keep = True
        else:
            kind = r.choice(self.fm[c]); keep = False
        return keep, lam_of(kind, y)

def flipmoves_oct(rep, f, m):
    return {rep[f][s][b][1] for s in (0, 1) for b in range(m) if rep[f][s][b][0] != f}

# ------------------------------------------------------------------ adversary
def keep_run(T, u, w, c, o):
    """robot o at w reads a robot standing at u, with colour c, until a flip or a
    keep-and-reach: returns (w_end, lam, 'flip' | 'kr')"""
    for _ in range(300):
        keep, s = T(c, co(o, u, w))
        if not keep:
            return w, s, 'flip'
        if s == 1:
            return w, s, 'kr'
        w = w + (u - w) * s
        if inM(u - w): raise Stop('keep-run left the generic offsets')
    raise Refuted('endless keep run')

def run_keep(T, st, o, c):
    """robot o runs solo keep cycles reading the other robot where it stands"""
    for _ in range(301):
        keep, s = T(c, co(o, st[1 - o][0], st[o][0]))
        if not keep or s == 1:
            return st
        st = solo(T, st, o)
    raise Refuted('endless keep run')

def check_held(T, st, i, rec):
    u, f, ph, nf, v, _ = st[i]
    w, kap = st[1 - i][0], st[1 - i][1]
    assert ph == EW and nf != f and st[1 - i][2] == LOOK
    if inM(u - w) or inM(v - w): raise Stop('Held: gap in K')
    if kap == f:
        w1, s, kind = keep_run(T, u, w, f, 1 - i)
        if kind == 'kr': raise Stop('F1: keep-run towards a frozen robot ends with keep-and-reach')
        D1 = w1 + (u - w1) * s
        if v != u and (inM(v - w1) or inM(v - D1)): raise Stop('Held: keep-run condition')
    if v == u and not rec.get(i):
        raise Stop('Held: stay without record')

def check_fly(T, st, z):
    a, k, ph, _, _, l = st[z]
    x, kx, phx = st[1 - z][0], st[1 - z][1], st[1 - z][2]
    assert ph == EM and phx == LOOK and k == kx
    if a == l or inM(x - l): raise Stop('Flying: gap in K')

def cross(T, st, a):
    """robot a has Looked (phase BW) at an entry heading exactly for robot b, which is
    idle with the colour a shows: b reads the same entry, a lands on b, b takes off"""
    b = 1 - a
    st = mlook(T, st, b, st[a][0])
    assert st[b][4] == st[a][0], 'crossing: b does not head back'
    st = finish(st, a)
    return upto(st, b, EM)

def cross_pre(T, st, i):
    """i frozen (EW) heading for o's position; o idle with i's leaving colour"""
    o = 1 - i
    st = step(mlook(T, st, o, st[i][0]), o)
    st = finish(st, i)
    return upto(st, o, EM)

def flying_step(T, st, z, rng, rec, ev):
    x_ = 1 - z
    a, k, l, xp = st[z][0], st[z][1], st[z][5], st[x_][0]
    lN, s, kind = keep_run(T, xp, l, k, z)
    if s == 1:                                   # restart (flip- or keep-and-reach)
        ev['restart ' + kind] += 1
        st = finish(st, z)
        st = run_keep(T, st, z, k)
        assert st[z][0] == lN
        st = mlook(T, st, z, xp)                 # heads for xp
        return cross(T, st, z), 'restart'
    DN = lN + (xp - lN) * s
    for _ in range(400):
        P = rng.choice(PR)
        p = min(a, l) + abs(l - a) * F(rng.randint(1, P - 1), P)
        if p == xp or inM(p - xp): continue
        keep, lam = T(k, co(x_, p, xp))
        D = xp + (p - xp) * lam
        if inM(D - l) or inM(D - lN) or inM(D - DN): continue
        if keep:
            st = upto(mlook(T, st, x_, p), x_, EM)
            ev['read keep' + (' reach' if lam == 1 else '')] += 1
            return finish(st, z), 'read keep'
        st = finish(step(mlook(T, st, x_, p), x_), z)
        if D == xp: rec[x_] = True
        ev['read flip'] += 1
        return st, 'read flip'
    raise Stop('no generic point')

def held_step(T, st, i, rng, rec, ev, both_ways):
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    w, kap = st[o][0], st[o][1]
    if kap == f:
        st = run_keep(T, st, o, f)
        w1 = st[o][0]
        keep, s = T(f, co(o, u, w1))
        assert not keep
        st = finish(step(mlook(T, st, o, u), o), i)
        if v == u and s == 1:
            assert rec[i]
            rec[o] = rec[i] = False
            y = co(i, w1, u)
            keep2, s2 = T(1 - f, y)
            if keep2 and s2 == 1:
                # the step-off keeps and heads for the frozen robot: the two swap
                ev['step-off kr swap'] += 1
                return cross_pre(T, st, o), 'step-off swap'
            if not keep2 and s2 == 0:
                # the step-off flips in place: it reads the frozen robot again, with
                # the colour f that robot is leaving, at the same coordinate, the
                # entry that sent the frozen robot here, so the two cross
                st = solo(T, st, i)
                assert st[i][1] == f and st[i][0] == u
                ev['step-off stay-flip cross'] += 1
                return cross_pre(T, st, o), 'step-off stay cross'
            if s2 in (0, 1) or inM(s2 * y):
                raise Stop('step-off not by a fraction (excluded by the hypothesis)')
            if not keep2 and not (0 < s2 < 2):
                raise Stop('flipping step-off outside (0, 2) (excluded)')
            if not keep2 and EPS1:
                u1 = u + (w1 - u) * s2
                if keep_run(T, w1, u1, f, i)[2] == 'kr':
                    # (eps1): o completes its write and takes off for u; i reads it in flight
                    st2 = upto(st, o, EM)
                    for _ in range(400):
                        P = rng.choice(PR)
                        p = min(u, w1) + abs(w1 - u) * F(rng.randint(1, P - 1), P)
                        if p == u: continue
                        kk, ll = T(1 - f, co(i, p, u))
                        D = u + (p - u) * ll
                        if kk and not inM(D - u):
                            st2 = upto(mlook(T, st2, i, p), i, EM)
                            ev['eps1'] += 1
                            return finish(st2, o), 'eps1'
                    raise Stop('S-flip then keep-and-reach, and no keep read in flight')
            st = solo(T, st, i)
            ev['step-off ' + ('keep' if keep2 else 'flip')] += 1
            return st, 'step-off ' + ('keep' if keep2 else 'flip')
        rec[o] = (s == 0); rec[i] = False
        ev['handover'] += 1
        return st, 'handover'
    if v != u:
        st = upto(st, i, EM)
        return flying_step(T, st, i, rng, rec, ev)
    y = co(o, u, w)
    keep, s = T(1 - f, y)
    if keep and s != 1:
        st = upto(mlook(T, st, o, u), o, EM)
        ev['S keep'] += 1
        return finish(st, i), 'S keep'
    if keep:                                     # keep-and-reach: crossing
        st = mlook(T, st, o, u)
        st = finish(st, i)                       # frozen robot completes, stays
        ev['S keep-reach cross'] += 1
        return cross(T, st, o), 'S kr cross'
    if s == 1:
        st = finish(step(mlook(T, st, o, u), o), i)
        ev['S cross'] += 1
        return cross_pre(T, st, o), 'S cross'
    if s == F(1, 2):
        m_ = (u + w) / 2
        _, _, kind = keep_run(T, u, m_, f, o)
        if kind == 'flip':
            ev['S halve'] += 1
            return solo(T, st, o), 'S halve'
        # the halve route
        ev['S halve route'] += 1
        st = finish(st, i)                       # i completes (no move): idle, colour !f
        st = mlook(T, st, o, u)                  # both Look: halve and flip
        st = mlook(T, st, i, w)
        st = finish(st, o)                       # o lands on the midpoint, colour f
        st = step(st, i)                         # i in its write window (shows both)
        st = run_keep(T, st, o, f)
        kk, ss = T(f, co(o, st[i][0], st[o][0]))
        assert kk and ss == 1
        st = finish(mlook(T, st, o, st[i][0]), o)   # o lands on i, which owes a move
        return upto(st, i, EM), 'halve route'
    st = finish(step(mlook(T, st, o, u), o), i)
    rec[o] = (s == 0); rec[i] = False
    ev['S handover'] += 1
    return st, 'S handover'

def run_from(T, st, rec, rng, steps, ev, both_ways):
    nm = 'start'
    for n in range(steps):
        held = [i for i in (0, 1) if st[i][2] == EW and st[i][3] != st[i][1] and st[1-i][2] == LOOK]
        if held:
            try:
                check_held(T, st, held[0], rec)
            except Stop as e:
                raise Stop(str(e)[:2] + ' after ' + nm)
            st, nm = held_step(T, st, held[0], rng, rec, ev, both_ways)
        else:
            z = [z for z in (0, 1) if st[z][2] == EM and st[1-z][2] == LOOK]
            if not z: raise Stop(f'no form {st}')
            check_fly(T, st, z[0])
            st, nm = flying_step(T, st, z[0], rng, rec, ev)
    return 'ok'

def run(T, rng, steps, ev, both_ways=False):
    rec = {0: False, 1: False}
    for _ in range(100):
        P = rng.choice(PR)
        d = F(rng.randint(1, 2 ** 20), P) * rng.choice([1, 4, 16, 64, 256]) * rng.choice([1, -1])
        for k in (0, 1):
            keep, s = T(k, d)
            if keep or s != F(1, 2):
                st = (idle(F(0), k), idle(d, k))
                if keep and s != 1:
                    st = upto(mlook(T, st, 0, d), 0, EM)
                elif keep:
                    st = cross(T, mlook(T, st, 0, d), 0)
                    ev['start kr cross'] += 1
                else:
                    st = step(mlook(T, st, 0, d), 0)
                    if s == 1: st = cross_pre(T, st, 0)
                    else: rec[0] = (s == 0)
                return run_from(T, st, rec, rng, steps, ev, both_ways)
    return 'no start'

def stress(T, f, rng, steps, ev, m):
    """held form with the frozen robot staying (colour f recorded flipping in place)"""
    for b in range(m):
        for sgn in (1, -1):
            P = rng.choice(PR)
            w = sgn * F(2) ** b * (1 + F(rng.randint(1, P - 1), P))
            if keep_run(T, F(0), w, f, 1)[2] == 'kr':
                continue                     # the adversary never builds this form
            st = ((F(0), f, EW, 1 - f, F(0), F(0)), idle(w, f))
            run_from(T, st, {0: True, 1: False}, rng, steps, ev, True)
    return 'ok'

def classify(T, jobs):
    outs = []
    for sd, job in enumerate(jobs):
        try:
            outs.append(job(random.Random(sd)))
        except Refuted: outs.append('refuted')
        except Stop as e: outs.append('STOP ' + str(e)[:70])
        except (fc.Stuck, AssertionError) as e: outs.append('MODEL ' + str(e)[:70])
    if all(o == 'ok' for o in outs): return 'ok'
    bad = [o for o in outs if o not in ('ok', 'refuted')]
    if not bad: return 'refuted'
    return ('mixed: ' if ('ok' in outs or 'refuted' in outs) else '') + bad[0]

def oct_tables(n, m, rng, mode, refined=False):
    """random side-aware octave tables with at least one keep-and-reach entry;
    mode 29: no colour flips both with S and O; mode 30: some colour does, and
    where it flips with O the other colour heads for the midpoint (keeps or flips),
    keeps with O, or flips with S"""
    out = []
    tries = 0
    while len(out) < n and tries < 200000:
        tries += 1
        rep = [[[None] * m for _ in (0, 1)] for _ in (0, 1)]
        for c in (0, 1):
            for s in (0, 1):
                for b in range(m):
                    nc = rng.randint(0, 1); mv = rng.randrange(5)
                    if nc == c and mv == 0: mv = rng.randrange(1, 5)
                    rep[c][s][b] = (nc, mv)
        if not any(rep[c][s][b] == (c, 2) for c in (0, 1) for s in (0, 1) for b in range(m)):
            continue
        both = [f for f in (0, 1) if {0, 2} <= flipmoves_oct(rep, f, m)]
        if mode == 29 and both: continue
        if mode == 30:
            if not both: continue
            ok = True
            for f in both:
                for s in (0, 1):
                    for b in range(m):
                        if rep[f][s][b] == (1 - f, 2) and rep[1 - f][s][b][1] != 1 \
                                and rep[1 - f][s][b] != (1 - f, 2) \
                                and rep[1 - f][s][b] != (f, 0):
                            ok = False
            if not ok: continue
            if refined:
                # no keep-and-reach for a both-ways colour whose partner flips at a step-off
                for f in both:
                    flips_off = any(rep[f][s][b] == (1 - f, 2) and rep[1 - f][s][b][0] == f
                                    and rep[1 - f][s][b][1] != 0
                                    for s in (0, 1) for b in range(m))
                    if flips_off and any(rep[f][s][b] == (f, 2) for s in (0, 1) for b in range(m)):
                        ok = False
                if not ok: continue
        out.append(rep)
    return out

def hash_tables_wide(n, rng):
    out = []
    for k in range(n):
        seed = rng.randrange(10 ** 9)
        fm = [rng.choice([['S', 'H', 'Q', 'T', 'N', 'L'], ['H', 'O', 'q', 'D', 'E'], ['S', 'N', 'q', 'E'], ['O', 'H', 'T', 'L']]) for _ in (0, 1)]
        km = rng.choice([['H', 'O', 'T', 'N', 'L'], ['O', 'D'], ['O', 'E', 'q'], ['O', 'N']])
        out.append(HashTable(seed, fm, km))
    return out

def hash_tables(n, rng, mode):
    out = []
    for k in range(n):
        seed = rng.randrange(10 ** 9)
        if mode == 29:
            fm = [rng.choice([['S', 'H', 'Q', 'q'], ['H', 'O', 'Q', 'q'], ['S', 'H', 'q'], ['O', 'H', 'Q']]) for _ in (0, 1)]
        else:
            fm = [['S', 'H', 'O', 'Q', 'q'], ['S', 'H', 'O', 'Q', 'q']]
        km = rng.choice([['H', 'O', 'Q', 'q'], ['O', 'Q'], ['O', 'q', 'H'], ['O']])
        out.append(HashTable(seed, fm, km))
    return out

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'oct29'
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    steps = int(sys.argv[3]) if len(sys.argv) > 3 else 150
    rng = random.Random(1)
    res = collections.Counter(); ev = collections.Counter(); ex = {}
    if what.startswith('oct'):
        mode = int(what[3:5])
        for m in (1, 2, 3):
            for rep in oct_tables(n, m, rng, mode, what.endswith('r')):
                T = OctTable(rep, m)
                jobs = [lambda r, T=T: run(T, r, steps, ev)] * 3
                jobs += [lambda r, T=T, f=f: stress(T, f, r, steps, ev, m) for f in (0, 1)
                         if {0, 2} <= flipmoves_oct(rep, f, m)]
                b = classify(T, jobs)
                res[(m, b)] += 1; ex.setdefault((m, b), rep)
    else:
        tabs = hash_tables_wide(n, rng) if what == 'wide' else hash_tables(n, rng, int(what[4:]))
        for T in tabs:
            jobs = [lambda r, T=T: run(T, r, steps, ev)] * 3
            b = classify(T, jobs)
            res[('hash', b)] += 1
    for k, v in sorted(res.items(), key=str):
        print(f'{v:6d}  {k}')
    print(dict(ev))
