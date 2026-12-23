#!/usr/bin/env python3
"""The walk of Theorem 30(3) on quantized octave tables, and steering.

Theorem 30(3) of the note (`RegularLights.no_rendezvous_of_field_walk`,
lean/RegularLights/LengthsReach.lean) lets the robot that stands on the frozen
robot's destination step off by lengths of K, as long as its walk ends well;
Theorem 30(4) (`no_rendezvous_of_field_walk_null`, LengthsNull.lean) only outside
a null set of distances.
The walk is read off the frozen robot, which shows both colours: flips in place
and moves by lengths of K go on, and the walk ends well at an entry (a), (b),
(c) or at an escape (d). The exit it leaves out is an entry of the frozen
robot's new colour that flips and heads for it: the two robots then cross and
end idle with DIFFERENT colours at a distance outside K, from which a
leader-follower rule on the entries for the other colour would gather them.

This script extends the adversary of reach_check.py with the walk (a step-off
by a length of K) and runs it on the octave tables of quantized_search.py
(moves S H O Q q, band = floor(log2 x) mod m) that no other theorem refutes and
that have such a step-off. It then shows that the bad exit is avoided by an
adversary that chooses its reads in flight with a look-ahead.

Modes:
  --digits      the walk as an automaton on the binary digits of x, on the
                three-band example WW0:SB WW1:qB WW2:OB BB0:HW BB1:OW BB2:qW:
                the walk from x ends badly exactly when the mantissa of x lies
                in [5/4, 3/2), a set of positive measure (seconds)
  --example     on that table: the plain adversary from 40 starts (400 steps),
                then the look-ahead adversary from 10 starts (150 segments, one
                segment of look-ahead, 6 candidate reads), with the number of
                step-offs by a length (half a minute)
  --trace       on that table: the step-off distances (mantissa) that 12
                candidate reads at one flight lead to, and their walks (seconds)
  --all M       all classes with M bands (M <= 3): plain adversary, then
                look-ahead on the tables it fails (M = 3: 58 tables, 1 fails
                the plain adversary, the example; under a minute)
  --sample M N  N tables with M bands drawn at random (seed 11), the same
                (M = 4, N = 300: 14 fail the plain adversary, all at the bad
                exit; the look-ahead gets through all of them, one held start
                needing two segments of look-ahead: --table below; 5 minutes)
  --table SPEC  look-ahead on one table, e.g.
                --table "WW0:qB WW1:OB WW2:SB WW3:QB BB0:OW BB1:qW BB2:HW BB3:qW" --depth 2
  --endless     with --all M or --sample M N: instead of the adversaries, the walks
                exactly, as an automaton on the binary digits of x whose free digits
                are fair coins: whether some walk never stops, only at rational x
                (in K = Q), on a null set, or on a set of positive measure, and
                whether the bad exit has positive measure (a reachable state).
                M = 3: of 58 tables, 13 have endless walks, all on null sets with
                irrational points, 3 a bad exit of positive measure, and 12 end well
                outside a null set but not at every irrational x: Theorem 30(4)
                covers them, 30(3) does not (half a minute). Sampled, M = 4: 78 of
                300 null, 27 bad, 68 for 30(4) alone; M = 5: 69, 30 and 55
                (a few minutes). No table has endless walks of positive measure.
Options: --segments S (60), --depth D (1), --cands C (6).

A run of the look-ahead adversary: at every flight it tries C read points,
follows each one through the held steps up to the next flight, D segments
deep, and keeps one whose continuation stops nowhere. Every invariant of
reach_check.py is checked exactly on the path it keeps. "STOP before any
choice" means that the start itself leads to the bad exit before the first
read in flight; another start distance avoids it.
"""
import os, sys, random, collections, argparse, itertools
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reach_check as rc
from reach_check import *
import fractions_check as fc
import lengths_check as lc
from lengths_check import inM

EV = collections.Counter()
LOG = []          # step-off distances by a length, in order

# ---------------------------------------------------------------- the walk

def check_held2(T, st, i, rec):
    u, f, ph, nf, v, _ = st[i]
    w, kap = st[1 - i][0], st[1 - i][1]
    assert ph == EW and nf != f and st[1 - i][2] == LOOK
    if inM(u - w): raise Stop('HeldR: gap in K')
    if kap != f and inM(v - w): raise Stop('HeldR: gap v-w in K')
    if kap == f and v != u:
        w1, s = keep_run(T, u, w, f)
        D1 = w1 + (u - w1) * s
        if inM(v - w1) or inM(v - D1): raise Stop('HeldR: keep-run condition')
    if v == u and not rec.get(i):
        raise Stop('HeldR: stay without record')

def held_step2(T, st, i, rng, rec, ev):
    """reach_check.held_step, with the walk after a step-off by a length of K"""
    o = 1 - i
    u, f, _, _, v, _ = st[i]
    w, kap = st[o][0], st[o][1]
    if kap == f:
        for _ in range(301):
            if not T(f, abs(u - st[o][0]))[0]: break
            st = solo(T, st, o)
        w1 = st[o][0]
        keep, s = T(f, abs(u - w1))
        st = finish(step(look(T, st, o, u), o), i)
        if v == u and s == 1:
            rec[o] = rec[i] = False
            x = abs(w1 - u)
            keep2, s2 = T(1 - f, x)
            if not inM(s2 * x):            # a fraction: the step-off of Theorem 30(2)
                ev['step-off fraction'] += 1
                return solo(T, st, i), 'step-off'
            # a length of K: the walk. M reads the frozen robot A (at w1, leaving
            # f, writing !f, owing u) while it stays in u + K
            st = solo(T, st, i)
            LOG.append(x)
            ev['step-off by a length'] += 1
            for n in range(200):
                p, c = st[i][0], st[i][1]
                if not inM(p - u):
                    raise Stop('walk: generic position without exit (bug)')
                d = abs(w1 - p)
                kk, ll = T(c, d)
                frac = not inM(ll * d)
                if kk and ll in (0, 1):
                    raise lc.Refuted('keep and stay or reach')
                if c == f and not kk and (ll == 1 or (frac and ll != 0)):
                    # (a): M takes off, then A lands on u: a flight
                    st = look(T, st, i, w1)
                    st = finish(st, o)
                    st = upto(st, i, EM)
                    ev['walk exit (a)'] += 1
                    return st, 'walk exit fly'
                if c != f and kk and frac:
                    # (b): M moves with A's new colour, A takes off
                    st = solo(T, st, i)
                    st = upto(st, o, EM)
                    ev['walk exit (b)'] += 1
                    return st, 'walk exit take-off'
                if frac and ll not in (0, 1):
                    # (c): M has colour f after a fraction; the held form, whose
                    # condition the next check verifies exactly
                    st = solo(T, st, i)
                    ev['walk exit (c)'] += 1
                    return st, 'walk exit held'
                if c != f and not kk and ll == 1:
                    raise Stop('walk: !f flips and heads for A (bad exit)')
                if not kk and ll == 0 and not T(1 - c, d)[0] and T(1 - c, d)[1] == 0:
                    raise lc.Refuted('both stay at d (Cor fixed(3))')
                st = solo(T, st, i)                # S-flip or a K-length: stays in u + K
                ev['walk step'] += 1
            raise Stop('walk: endless')
        rec[o] = (s == 0); rec[i] = False
        return st, 'handover'
    return rc.held_step(T, st, i, rng, rec)

def run_from2(T, st, rec, rng, steps, ev):
    nm = "start"
    for n in range(steps):
        held = [i for i in (0, 1) if st[i][2] == EW and st[i][3] != st[i][1] and st[1-i][2] == LOOK]
        if held:
            try: check_held2(T, st, held[0], rec)
            except Stop as e: raise Stop(str(e) + ' after ' + nm)
            st, nm = held_step2(T, st, held[0], rng, rec, ev)
        else:
            z = [z for z in (0, 1) if st[z][2] == EM and st[1-z][2] == LOOK]
            if not z: raise Stop('no form')
            try: check_fly(T, st, z[0])
            except Stop as e: raise Stop(str(e) + ' after ' + nm)
            st, nm = flying_step(T, st, z[0], rng, rec)
    return 'ok'
rc.run_from = lambda T, st, rec, rng, steps, events=None: run_from2(T, st, rec, rng, steps, EV)

# ------------------------------------------------------------- look-ahead

def advance(T, st, rec, rng, budget=50):
    """held steps up to a flight; returns the state and the robot in flight"""
    for _ in range(budget):
        held = [i for i in (0, 1) if st[i][2] == EW and st[i][3] != st[i][1] and st[1-i][2] == LOOK]
        if not held:
            z = [z for z in (0, 1) if st[z][2] == EM and st[1-z][2] == LOOK]
            if not z: raise Stop('no form')
            check_fly(T, st, z[0])
            return st, z[0]
        check_held2(T, st, held[0], rec)
        st, _ = held_step2(T, st, held[0], rng, rec, EV)
    raise Stop('advance budget')

def segment(T, st, z, rec, sd):
    r2 = dict(rec); rng = random.Random(sd)
    st2, _ = flying_step(T, st, z, rng, r2)
    st2, z2 = advance(T, st2, r2, rng)
    return st2, z2, r2

def survives(T, st, z, rec, seed, depth, ncand):
    if depth == 0: return True
    for c in range(ncand):
        try: st2, z2, r2 = segment(T, st, z, rec, seed * 1000 + c)
        except (Stop, lc.Refuted): continue
        if survives(T, st2, z2, r2, seed * 7 + c + 1, depth - 1, ncand): return True
    return False

def la_run(T, st, rec, seed, segments, depth, ncand):
    """the look-ahead adversary; returns (outcome, step-offs by a length)"""
    global EV
    try: st, z = advance(T, st, rec, random.Random(seed))
    except Stop as e: return 'STOP before any choice: ' + str(e)[:40], 0
    nlen = 0
    for n in range(segments):
        ok = False
        for c in range(ncand):
            sd = seed * 1000 + n * 31 + c
            try: st2, z2, r2 = segment(T, st, z, rec, sd)
            except (Stop, lc.Refuted): continue
            if survives(T, st2, z2, r2, seed + n + c, depth - 1, ncand):
                save = EV; EV = collections.Counter()      # count the kept segment
                segment(T, st, z, rec, sd)
                nlen += EV['step-off by a length']; EV = save
                st, z, rec, ok = st2, z2, r2, True
                break
        if not ok: return f'stuck at segment {n}', nlen
    return 'ok', nlen

def start_run(T, rng):
    """the start of reach_check.run, without running"""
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
                    if s == 1: st = rc.cross_pre(T, st, 0)
                    else: rec[0] = (s == 0)
                return st, rec
    return None, None

def starts_stress(T, f, rng):
    """the starts of reach_check.stress (held form, frozen robot staying)"""
    out = []
    for b in range(T.m):
        P = rng.choice(PR)
        w = F(2) ** b * (1 + F(rng.randint(1, P - 1), P))
        out.append((((F(0), f, EW, 1 - f, F(0), F(0)), idle(w, f)), {0: True, 1: False}))
    return out

# ----------------------------------------------------------------- tables

import quantized_search as qs, own_colour_search as ocs
from fixed_unit_search import W, B, S, H, O

EXAMPLE = "WW0:SB WW1:qB WW2:OB BB0:HW BB1:OW BB2:qW"

def parse(spec):
    ent = dict(e.split(':') for e in spec.split())
    m = len(ent) // 2
    qs.init(m, True)
    MV = qs.fus.MOVE
    rep = tuple(tuple(((W if ent[f'{c}{c}{b}'][1] == 'W' else B), MV.index(ent[f'{c}{c}{b}'][0]))
                      for b in range(m)) for c in 'WB')
    return rep, m

def flipmoves(r, f, m):
    return {r[f][b][1] for b in range(m) if r[f][b][0] != f}

def klen(r, m):
    """some colour flips both in place and with O, and wherever it flips with O
    the other colour moves by Q or q somewhere and by H elsewhere (Theorem 30(2))"""
    Qm, qm = qs.fus.MOVE.index('Q'), qs.fus.MOVE.index('q')
    found = False
    for f in (W, B):
        if S in flipmoves(r, f, m) and O in flipmoves(r, f, m):
            for b in range(m):
                if r[f][b][0] != f and r[f][b][1] == O:
                    if r[1 - f][b][1] in (Qm, qm): found = True
                    elif r[1 - f][b][1] != H: return False
    return found

def plain_fails(r, m, steps=200):
    T = OctTable(r, m)
    jobs = [lambda rng: run(T, rng, steps)] * 3
    jobs += [lambda rng, f=f: stress(T, f, rng, steps) for f in (W, B)
             if S in flipmoves(r, f, m) and O in flipmoves(r, f, m)]
    for sd, job in enumerate(jobs):
        try: job(random.Random(sd))
        except lc.Refuted: pass
        except Stop as e: return str(e)[:50]
    return None

def lookahead_table(r, m, segments, depth, ncand, nstarts=3):
    T = OctTable(r, m)
    starts = []
    for sd in range(nstarts):
        st, rec = start_run(T, random.Random(sd))
        if st is not None: starts.append(('start', st, rec))
    for f in (W, B):
        if S in flipmoves(r, f, m) and O in flipmoves(r, f, m):
            starts += [('held start',) + s for s in starts_stress(T, f, random.Random(f))]
    outs = []
    for sd, (kind, st, rec) in enumerate(starts):
        try: out, _ = la_run(T, st, dict(rec), sd, segments, depth, ncand)
        except lc.Refuted: out = 'refuted'
        outs.append(out)
    return outs

def report(sel, m, a):
    fails = [(r, why) for r in sel for why in [plain_fails(r, m)] if why]
    print(f'm={m}: {len(sel)} tables with a step-off by a length of K, '
          f'{len(fails)} fail the plain adversary', flush=True)
    res = collections.Counter()
    for r, why in fails:
        outs = lookahead_table(r, m, a.segments, a.depth, a.cands)
        c = collections.Counter(o if not o.startswith('STOP') else 'STOP before any choice'
                                for o in outs)
        res['look-ahead stuck' if any(o.startswith('stuck') for o in outs) else 'look-ahead ok'] += 1
        print('  ', ocs.show(r, m), '| plain:', why, '| look-ahead:', dict(c), flush=True)
    print(' ', dict(res))

# ------------------------------------------------- endless walks, exactly

def walk_succ(r, f, m, st):
    """one step of the walk of !f as an automaton on the binary digits of the
    distance: state (colour, band mod m, whether the next digit is forced to 0);
    the free digits are fair coins. None: the walk stops well (or the table is
    refuted there); 'bad': the bad exit; otherwise the successor states, each
    taken with positive probability."""
    Qm, qm = qs.fus.MOVE.index('Q'), qs.fus.MOVE.index('q')
    c, b, z = st
    nc, mv = r[c][b]; keep = nc == c
    if keep and mv in (S, O): return None                 # refuted
    if mv == H: return None                               # (a), (b) or (c)
    if mv == O: return None if c == f else 'bad'          # (a), or the bad exit
    if mv == S:
        if r[1 - c][b][0] != 1 - c and r[1 - c][b][1] == S:
            return None                                   # both flip in place: refuted
        return [(1 - c, b, z)]
    if mv == Qm:                                          # subtract the leading digit
        j0 = 1 if z else 0                                # then skip j zeros
        return [(nc, (b - j - 1) % m, False) for j in range(j0, j0 + m)]
    out = [(nc, (b - 1) % m, False)]                      # q: second digit 0
    if not z: out.append((nc, b, True))                   # q: second digit 1
    return out

RANK = {'none': 0, 'rational': 1, 'null': 2, 'pos': 3}

def walk_measure(r, m):
    """over the step-off bands: (endless walks: 'none' | 'rational' (only at
    rational distances, which lie in K = Q) | 'null' (on a null set with
    irrational points) | 'pos' (on a set of positive measure), bad exit on a set
    of positive measure)"""
    Qm = qs.fus.MOVE.index('Q')
    res, bad = 'none', False
    for f in (W, B):
        if not (S in flipmoves(r, f, m) and O in flipmoves(r, f, m)): continue
        for b0 in range(m):
            if not (r[f][b0][0] != f and r[f][b0][1] == O): continue
            start = (1 - f, b0, False)
            seen, stack, edges, exits = set(), [start], {}, set()
            while stack:
                s = stack.pop()
                if s in seen: continue
                seen.add(s)
                nx = walk_succ(r, f, m, s)
                if nx is None or nx == 'bad':
                    edges[s] = []; exits.add(s); bad |= nx == 'bad'
                else:
                    edges[s] = nx; stack.extend(nx)
            rev = {s: [] for s in seen}
            for s in seen:
                for t in edges[s]: rev[t].append(s)
            done, todo = set(exits), list(exits)
            while todo:
                t = todo.pop()
                for s in rev[t]:
                    if s not in done: done.add(s); todo.append(s)
            if len(done) < len(seen):       # a reachable state that never stops
                res = 'pos'; continue
            # states on a cycle: the endless walks. A cycle through a Q step (any
            # number of zeros) or a branching cycle gives irrational distances;
            # a single cycle of q steps and flips, eventually periodic digits.
            after = {}
            for s0 in seen:
                acc, todo = set(), list(edges[s0])
                while todo:
                    t = todo.pop()
                    if t not in acc: acc.add(t); todo.extend(edges[t])
                after[s0] = acc
            kind = 'none'
            for s0 in seen:
                if s0 not in after[s0]: continue
                comp = [t for t in edges[s0] if s0 in after[t] or t == s0]
                if r[s0[0]][s0[1]][1] == Qm or len(set(comp)) >= 2: kind = 'null'
                elif kind == 'none': kind = 'rational'
            if RANK[kind] > RANK[res]: res = kind
    return res, bad

def endless_report(sel, m):
    cnt = collections.Counter(); nbad = 0; only4 = []
    for r in sel:
        e, bad = walk_measure(r, m)
        cnt[e] += 1; nbad += bad
        if e == 'null' and not bad: only4.append(r)
    print(f'm={m}: {len(sel)} tables with a step-off by a length of K; endless walks: '
          f'none {cnt["none"]}, only at rational distances {cnt["rational"]}, on a null set '
          f'with irrational distances {cnt["null"]}, on a set of positive measure {cnt["pos"]}; '
          f'bad exit on a set of positive measure: {nbad}')
    print(f'  walks that end well outside a null set, but not at every irrational distance '
          f'(Theorem 30(4), not 30(3)): {len(only4)}')
    for r in only4[:3]: print('   ', ocs.show(r, m))

# ------------------------------------------------------------------ modes

def digit_walk(spec, f, bits, k):
    """the walk of !f from x = 2^k (1.bits): its outcome, from the digits alone"""
    ent = dict(e.split(':') for e in spec.split())
    m = len(ent) // 2
    col = 'WB'
    x = F(2) ** k * (1 + sum(F(b, 2 ** (i + 1)) for i, b in enumerate(bits)))
    d, c = x, 1 - f
    for _ in range(200):
        e = d.numerator.bit_length() - d.denominator.bit_length()
        if F(2) ** e > d: e -= 1
        mv, nc = ent[f'{col[c]}{col[c]}{e % m}']
        nc = col.index(nc); keep = nc == c
        if mv == 'S':
            if keep: return 'refuted'
            c = nc; continue
        if mv in 'Qq':
            l = F(2) ** e if mv == 'Q' else F(2) ** (e - 1)
            d -= l; c = nc; continue
        lam = {'H': F(1, 2), 'O': F(1)}[mv]
        if c == f and not keep: return '(a)'
        if c != f and keep: return '(b)'
        if lam != 1: return '(c)'
        return 'BAD'
    return 'endless'

def mode_digits():
    print(f'{EXAMPLE}: W flips with S in band 0 and with O in band 2, where B moves by q.')
    print('Walk of B from x in band 2 (k = 2), by the first binary digits of the mantissa:')
    L = 8
    cnt = collections.Counter(); first = {}
    for bits in itertools.product((0, 1), repeat=L):
        out = digit_walk(EXAMPLE, W, list(bits) + [1], 2)
        cnt[out] += 1
        first.setdefault(out, []).append(bits)
    for out in sorted(cnt):
        lo = min(first[out]); hi = max(first[out])
        mlo = 1 + sum(F(b, 2 ** (i + 1)) for i, b in enumerate(lo))
        mhi = 1 + sum(F(b, 2 ** (i + 1)) for i, b in enumerate(hi)) + F(1, 2 ** L)
        print(f'  {out:4s}: measure {F(cnt[out], 2 ** L)} of the band, mantissa in [{mlo}, {mhi})'
             )

def mode_example(a):
    r, m = parse(EXAMPLE)
    T = OctTable(r, m)
    c = collections.Counter()
    for sd in range(40):
        try: c[run(T, random.Random(sd), 400)] += 1
        except lc.Refuted: c['refuted'] += 1
        except Stop as e: c['STOP ' + str(e)[:45]] += 1
    print(f'{EXAMPLE}\n  plain adversary, 40 starts x 400 steps: {dict(c)}')
    res = collections.Counter(); nlen = 0
    for sd in range(10):
        st, rec = start_run(T, random.Random(100 + sd))
        out, n = la_run(T, st, dict(rec), 100 + sd, 150, 1, 6)
        res[out.split(':')[0]] += 1; nlen += n
    print(f'  look-ahead (1 segment, 6 candidates), 10 starts x 150 segments: {dict(res)}, '
          f'{nlen} step-offs by a length on the paths kept')

def mode_trace():
    r, m = parse(EXAMPLE)
    T = OctTable(r, m)
    def mant(x):
        e = x.numerator.bit_length() - x.denominator.bit_length()
        if F(2) ** e > x: e -= 1
        return e, x / F(2) ** e
    def outcome(x):
        e, mt = mant(x); y = mt - 1; bits = []
        for _ in range(40):
            y *= 2; b = int(y >= 1); bits.append(b); y -= b
        return digit_walk(EXAMPLE, W, bits, e)
    st, rec = start_run(T, random.Random(0))
    st, z = advance(T, st, rec, random.Random(0))
    for n in range(12):
        line = []; kept = None
        for c in range(12):
            LOG.clear()
            try:
                st2, z2, r2 = segment(T, st, z, rec, n * 31 + c)
                if kept is None: kept = (st2, z2, r2)
            except (Stop, lc.Refuted): pass
            line += [f'{float(mant(x)[1]):.3f}{outcome(x)}' for x in LOG]
        print(f'  flight {n:2d}: step-offs reached by 12 reads:', ' '.join(line) or '-')
        if kept is None: print('  stuck'); break
        st, z, rec = kept

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--digits', action='store_true')
    ap.add_argument('--example', action='store_true')
    ap.add_argument('--trace', action='store_true')
    ap.add_argument('--all', type=int)
    ap.add_argument('--sample', type=int, nargs=2)
    ap.add_argument('--table')
    ap.add_argument('--endless', action='store_true')
    ap.add_argument('--segments', type=int, default=60)
    ap.add_argument('--depth', type=int, default=1)
    ap.add_argument('--cands', type=int, default=6)
    a = ap.parse_args()
    if a.digits: mode_digits()
    if a.example: mode_example(a)
    if a.trace: mode_trace()
    if a.all or a.sample:
        m = a.all or a.sample[0]
        qs.init(m, True)
        moves = tuple(qs.fus.MOVE.index(ch) for ch in 'SHOQq')
        if a.all:
            acts = [(c, mv) for c in (W, B) for mv in moves]
            sel = [r for r in ocs.classes(m, acts)
                   if klen(r, m) and qs.lean_covers(r, m, with_reach=False, lattice=False) is None]
        else:
            rng = random.Random(11); sel = []
            while len(sel) < a.sample[1]:
                r = tuple(tuple((rng.randint(0, 1), rng.choice(moves)) for b in range(m)) for k in (W, B))
                if klen(r, m) and qs.lean_covers(r, m, with_reach=False, lattice=False) is None:
                    sel.append(r)
        if a.endless: endless_report(sel, m)
        else: report(sel, m, a)
    if a.table:
        r, m = parse(a.table)
        print(ocs.show(r, m), '| plain:', plain_fails(r, m))
        print('  look-ahead:', lookahead_table(r, m, a.segments, a.depth, a.cands, nstarts=6))
