#!/usr/bin/env python3
"""Fixed units, quantized tables with any number of bands: the lattice adversary
of Theorem 31 needs rounds of unbounded length, and relays provide them.

lattice_periodic.py refutes every periodic pattern of period at most 10 with
rounds found inside windows of 5, 8 or 11 scales. This script shows why no fixed
window suffices, and what replaces it.

(1) A window round reads a bounded number W of scales, so the sequences over
the five letters HS, HO, HH, SH, OH (the moves at the scales d / 2^n) that
window-W rounds refute form an omega-regular set, and so do the sequences in
which some colour stays and reaches infinitely often. If window-W rounds missed
one of the latter, they would miss an ultimately periodic one, and the adversary
may start in its periodic part, a periodic pattern with an S-and-O row: so they
refute all such sequences exactly when they refute all such periodic patterns.
(Without S and O no lattice round helps: the alternation HO/OH resists them, and
Theorem 29 covers it.) They do not, for any W: the pattern

    P_k = SH HO (OH HO)^(k-2) OH OH HO        (period 2k + 1)

(colour 1 alternates H and O, colour 0 stays once and otherwise reaches where
colour 1 halves, and the odd period forces the defect OH OH) is refuted with
2k + 2 scales and not with 2k + 1, for k = 2..5; the searches with one scale
fewer run to completion (`--family`). The round that appears at depth 2k + 2
spans one whole period: a relay.

(2) A relay: robot F is frozen in its write window, so it shows both colours,
and robot M, idle at a lattice distance from it, reads its own colour off F at
every scale; while its entry halves (or flips in place) it goes on, one scale
down each time, and when its entry reaches it lands on F's point (F still owes
its move, so they are not gathered). The explorer below (the BFS of
lattice_periodic.py, Looks at any lattice distance down to 60 scales, plus each
relay as ONE step of any length) refutes every P_k up to period 19 with two
rounds: M walks down the whole period to the defect and lands on F, reads F in
flight one scale below, and F then walks down the same chain (`--relay`). Every
cycle of rounds it uses is replayed event by event, the relays expanded, with
the independent look/step of fractions_check.py, which also checks that the
robots never gather.

Relays alone do not cover the other single-defect patterns (A B)^k A, A in
{SH, OH}, where the SH is elsewhere: 1, 4 and 9 of them resist at periods 11, 13
and 15, as they resist windows of 11 scales. Their full-period round (windows
of 2k + 2 scales) starts with a crossing, in which one robot reads the other in
flight just short of its landing point, at the scale where the relay that
follows will stop, and stays frozen there while the other relays down the
period. With reads in flight at every lattice distance over a whole period
(`deep', kfl = period + 2) the relay search refutes all of them up to period 15
(442 patterns at periods 11, 13 and 15).

(3) Window rounds of 5 scales together with these relay rounds refute every
pattern of period at most 8 (`--all 8`, under 4 minutes on 8 cores: 2, 2, 26
and 106 patterns of periods 5 to 8 need relays, of up to 11 Looks), where
lattice_periodic.py needed windows of 8 scales. At period 9 they leave one
pattern, SH HO HO OH HO OH HO OH HO, and at period 10 thirty (`--all 10 --pmin
10`, half an hour); windows of 8 scales refute all of these, though not the
21 patterns of period 10 that need 11. So windows of 8 scales with relays
refute every pattern of period at most 10. A theorem for every number of
bands would combine bounded rounds with relays of unbounded length.

(4) The double relay, in closed form (`--double`), as LatticeRelay.lean proves
it for any walk: from both robots idle with colour c at scale n, where c
halves, both head for the midpoint; robot 0 lands and walks down to robot 1,
frozen in its write window, reaching with colour c at scale e; it reads robot 1
in flight at scale e + 1 (where 1 - c reaches) or e (where 1 - c halves);
robot 1 lands and walks down the same chain but its last step; robot 0
completes its move. The round ends at (c, e + 1). It refutes every P_k (the
script checks k <= 30; Lean every k), and, on its own, 26 to 38 % of the
patterns of each period from 3 to 10; with window-5 rounds it leaves 0, 2, 0,
55, 288 and 1608 patterns of periods 5 to 10 (`--double 10`, six minutes on 8
cores). Every double relay used is replayed event by event with
fractions_check.py.

Run:  python3 proof/lattice_relay.py --family 5   # depth 2k+2 for P_2..P_5 (a minute)
      python3 proof/lattice_relay.py --relay 9    # P_2..P_9 with relays, replayed (2 minutes)
      python3 proof/lattice_relay.py --all 8      # every pattern up to period 8 (4 minutes)
      python3 proof/lattice_relay.py --double 10  # double relays in closed form (6 minutes)
"""
import argparse
import collections
import itertools
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, look, step, finish, LOOK, BW, EW, BM, EM
from lattice_check import succ as wsucc, log2exact, gathered, S, H, O
import lattice_periodic as lp

LAM = {S: F(0), H: F(1, 2), O: F(1)}
DMAX = 60      # deepest lattice distance 2^-DMAX at which a robot Looks
KFL = 3        # reads in flight: the KFL + 1 lattice distances below the far end of the flight


def P(k):
    SH, HO, OH = (S, H), (H, O), (O, H)
    return tuple([SH, HO] + [OH, HO] * (k - 2) + [OH, OH, HO])


def alive_set(adj):
    al = set(adj)
    while True:
        dead = {v for v in al if not (adj[v] & al)}
        if not dead:
            return al
        al -= dead


# ------------------------------------------------- (1) window rounds, exactly

def wends(args):
    """lattice_periodic.ends, with a flag: did the search run to completion?"""
    w, lim = args
    W = len(w)
    T = {}
    for j, (m0, m1) in enumerate(w):
        T[(0, -j)] = (1, m0)
        T[(1, -j)] = (0, m1)
    JS = list(range(-(W - 1), 1))
    start = ((idle(F(0), 0), idle(F(1), 0)), 0)
    seen = {start}
    dq = collections.deque([start])
    out = set()
    while dq and len(seen) < lim:
        st, fl = dq.popleft()
        for i in (0, 1):
            for ns, _ in wsucc(T, st, i, JS):
                nf = fl | ((1 << i) if st[i][2] == EM else 0)
                nx = (ns, nf)
                if nx in seen:
                    continue
                seen.add(nx)
                a, b = ns
                if nf == 3 and a[2] == LOOK and b[2] == LOOK and a[1] == b[1]:
                    j = log2exact(abs(a[0] - b[0]))
                    if j is not None and -W < j <= 0:
                        out.add((-j, a[1]))
                dq.append(nx)
    return w, frozenset(out), not dq


def mode_family(K, pool, lim=3000000):
    for k in range(2, K + 1):
        p = P(k)
        t0 = time.time()
        for W in (2 * k + 1, 2 * k + 2):
            wins = sorted({w for _, _, w in lp.windows(p, W)})
            R = pool.map(wends, [(w, lim) for w in wins], chunksize=1)
            E = {w: e for w, e, _ in R}
            ok = bool(lp.alive(p, E, W))
            full = all(c for _, _, c in R)
            print(f'  P_{k} = {lp.show(p)} (period {2 * k + 1}), {W} scales: '
                  f'{"refuted" if ok else "not refuted"}'
                  f'{", search complete" if full else ", search cut off"} ({time.time() - t0:.0f}s)',
                  flush=True)


# ------------------------------------------------- (2) relays as macro steps

class Tab:
    """the entry of colour c at distance 2^-j, in a pattern started at scale n0
    with colour c0 renamed 0"""
    def __init__(self, p, c0, n0):
        self.p, self.c0, self.n0 = p, c0, n0

    def __call__(self, c, j):
        if j < 0:
            return None
        letter = self.p[(self.n0 + j) % len(self.p)]
        return 1 - c, letter[c ^ self.c0]        # every entry flips


def readable(col, ot):
    return col == ot[1] or (ot[2] == EW and col == ot[3])


def msucc(T, st, i):
    me, ot = st[i], st[1 - i]
    pos, col, ph, ncol, dest, land = me
    out = []
    if ph == LOOK:
        if readable(col, ot):
            if ot[2] == EM and ot[0] != ot[5]:
                lo, hi = min(ot[0], ot[5]), max(ot[0], ot[5])
                places = set()
                far = max(abs(lo - pos), abs(hi - pos))
                j0 = 0
                while F(1, 2 ** (j0 + 1)) >= far:
                    j0 += 1
                for j in range(j0, min(DMAX, j0 + KFL + 1)):
                    for y in (pos + F(1, 2 ** j), pos - F(1, 2 ** j)):
                        if lo <= y <= hi:
                            places.add(y)
            else:
                places = {ot[0]}
            for q in places:
                if q == pos:
                    continue
                j = log2exact(abs(q - pos))
                if j is None or j > 0:
                    continue
                e = T(col, -j)
                if e is None:
                    continue
                nc, mv = e
                out.append(((pos, col, BW, nc, pos + (q - pos) * LAM[mv], pos), ('L', i, q)))
            if ot[2] == EW:                       # the relay, as one step
                q = ot[0]
                c, x, n = col, abs(q - pos), 0
                while True:
                    j = log2exact(x)
                    if j is None or j > 0 or -j > DMAX:
                        break
                    nc, mv = T(c, -j)
                    n += 1
                    if mv == O:
                        if n > 1:
                            out.append(((q, nc, LOOK, nc, q, q), ('R', i, n)))
                        break
                    if mv == H:
                        x = x / 2
                    c = nc
                    if n > 4 * DMAX:
                        break
    elif ph == BW:
        out.append(((pos, col, EW, ncol, dest, land), ('s', i)))
    elif ph == EW:
        out.append(((pos, ncol, BM, ncol, dest, land), ('s', i)))
    elif ph == BM:
        out.append(((pos, col, EM, ncol, dest, dest), ('s', i)))
    else:
        out.append(((land, col, LOOK, col, land, land), ('s', i)))
    res = []
    for r, lab in out:
        ns = (r, ot) if i == 0 else (ot, r)
        if not gathered(ns):
            res.append((ns, lab))
    return res


def mpaths(p, c0, n0, lim):
    """the round ends from both idle with colour c0 at scale n0, each with the
    events that reach it"""
    T = Tab(p, c0, n0)
    start = ((idle(F(0), 0), idle(F(1), 0)), 0)
    prev = {start: None}
    dq = collections.deque([start])
    out = {}
    while dq and len(prev) < lim:
        node = dq.popleft()
        st, fl = node
        for i in (0, 1):
            for ns, lab in msucc(T, st, i):
                moved = (st[i][2] == EM) or lab[0] == 'R'
                nf = fl | ((1 << i) if moved else 0)
                nx = (ns, nf)
                if nx in prev:
                    continue
                prev[nx] = (node, lab)
                a, b = ns
                if nf == 3 and a[2] == LOOK and b[2] == LOOK and a[1] == b[1]:
                    j = log2exact(abs(a[0] - b[0]))
                    if j is not None and j <= 0 and (-j, a[1]) not in out:
                        labs, cur = [], nx
                        while prev[cur] is not None:
                            pn, lb = prev[cur]
                            labs.append(lb)
                            cur = pn
                        out[(-j, a[1])] = (labs[::-1], ns)
                dq.append(nx)
    return out


def replay(p, c0, n0, labs, end):
    """the round again, event by event, relays expanded, with fractions_check"""
    def T(c, x):
        j = log2exact(x)
        assert j is not None and j <= 0, ('off the lattice', x)
        mv = p[(n0 - j) % len(p)][c ^ c0]
        return False, LAM[mv]                     # every entry flips
    st = (idle(F(0), 0), idle(F(1), 0))
    moved, nrel = set(), 0
    for lab in labs:
        if lab[0] == 'L':
            st = look(T, st, lab[1], lab[2])
        elif lab[0] == 's':
            if st[lab[1]][2] == EM:
                moved.add(lab[1])
            st = step(st, lab[1])
        else:
            i = lab[1]
            nrel = max(nrel, lab[2])
            for _ in range(lab[2]):
                assert st[1 - i][2] == EW
                st = finish(look(T, st, i, st[1 - i][0]), i)
            moved.add(i)
            assert st[i][0] == st[1 - i][0], 'the relay did not land on the frozen robot'
    assert moved == {0, 1}
    a, b = st
    assert a[2] == LOOK and b[2] == LOOK and a[1] == b[1]
    assert (a[0], b[0], a[1]) == (end[0][0], end[1][0], end[0][1])
    return nrel


def refute(p, lim, E5=None, kfl=3):
    """None, or (rounds in the cycle replayed, longest relay): relay rounds, and
    window-5 rounds if E5 is given (those are executions found event by event);
    reads in flight at the kfl + 1 lattice distances below the far end"""
    global KFL
    KFL = kfl
    m = len(p)
    edge = {}
    if E5 is not None:
        for c, n, w in lp.windows(p, 5):
            edge[(c, n)] = {(c ^ cc, (n + j) % m): None for j, cc in E5[w]}
    for c in (0, 1):
        for n in range(m):
            e = edge.setdefault((c, n), {})
            for (j, cc), path in mpaths(p, c, n, lim).items():
                e.setdefault((c ^ cc, (n + j) % m), (c, n, path))
    al = alive_set({v: set(e) for v, e in edge.items()})
    if not al:
        return None
    v, seen, longest = min(al), [], 0
    while v not in seen:
        seen.append(v)
        nv = min(u for u in edge[v] if u in al)
        if edge[v][nv] is not None:
            c, n, (labs, end) = edge[v][nv]
            longest = max(longest, replay(p, c, n, labs, end))
        v = nv
    return len(seen) - seen.index(v), longest


def job_relay(args):
    k, lim = args
    t0 = time.time()
    return k, refute(P(k), lim), time.time() - t0


def mode_relay(K, pool, lim=20000):
    for k, r, t in pool.imap(job_relay, [(k, lim) for k in range(2, K + 1)]):
        print(f'  P_{k} (period {2 * k + 1}): ' + ('not refuted' if r is None else
              f'refuted, a cycle of {r[0]} rounds replayed, longest relay {r[1]} Looks')
              + f' ({t:.0f}s)', flush=True)


# ------------------------------------------------- (3) every pattern

E5G = None


def job_all(args):
    """relays with shallow reads in flight; failing that, reads in flight over a
    whole period (deep)"""
    p, lim = args
    r = refute(p, lim, E5G) or refute(p, 10 * lim, E5G)
    if r is not None:
        return p, r, False
    return p, refute(p, 10 * lim, E5G, kfl=len(p) + 2), True


def init_all(E5):
    global E5G
    E5G = E5


def mode_all(PMAX, procs, lim=6000, PMIN=1):
    t0 = time.time()
    with mp.Pool(procs) as pool:
        E5 = dict(pool.map(lp.ends, [(w, lp.LIMITS[5]) for w in itertools.product(lp.SIG, repeat=5)],
                           chunksize=16))
    print(f'window round ends, 5 scales: {len(E5)} windows ({time.time() - t0:.0f}s)', flush=True)
    total = 0
    with mp.Pool(procs, initializer=init_all, initargs=(E5,)) as pool:
        for m in range(PMIN, PMAX + 1):
            pats = lp.patterns(m)
            left = [p for p in pats if not lp.alive(p, E5, 5)]
            bad, longest, deep = [], 0, 0
            for p, r, d in pool.imap_unordered(job_all, [(p, lim) for p in left], chunksize=2):
                if r is None:
                    bad.append(p)
                else:
                    longest = max(longest, r[1])
                    deep += d
            print(f'period {m}: {len(pats)} patterns, {len(pats) - len(left)} refuted by window-5 '
                  f'rounds, {len(left) - len(bad)} more with relays ({deep} with deep reads in '
                  f'flight; cycles replayed, longest relay {longest} Looks); not refuted: {len(bad)} '
                  f'({time.time() - t0:.0f}s)', flush=True)
            for p in bad:
                print('   ', lp.show(p))
            total += len(bad)
    print('every pattern refuted' if total == 0 else f'{total} patterns not refuted')



# ------------------------------------------------- (4) double relays, in closed form

def walk(p, b, t):
    """the walk from colour b at scale t next to a frozen robot: its states
    (colour, scale), the last one reaching; None if it never reaches"""
    m = len(p)
    out = []
    for _ in range(4 * m + 4):
        out.append((b, t))
        mv = p[t % m][b]
        if mv == O:
            return out
        if mv == H:
            t += 1
        b = 1 - b
    return None


def dr_edges(p, c, n):
    """the double relays from node (c, n), as in LatticeRelay.lean (DRel): c
    halves at n, the walk from (1 - c, n + 1) reaches with colour c at e, and
    1 - c reaches at e + 1 (the read in flight at e + 1) or halves at e (read at
    e); the round ends at (c, e + 1)"""
    m = len(p)
    if p[n % m][c] != H:
        return []
    w = walk(p, 1 - c, n + 1)
    if w is None or w[-1][0] != c:
        return []
    e = w[-1][1]
    out = []
    if p[(e + 1) % m][1 - c] == O:
        out.append(((c, (e + 1) % m), (w, e + 1)))
    if p[e % m][1 - c] == H:
        out.append(((c, (e + 1) % m), (w, e)))
    return out


def dr_replay(p, c, n, w, f):
    """the double relay event by event with fractions_check: both Look, robot 0
    lands on the midpoint, walks down and lands on robot 1, reads it in flight
    at distance 2^-(f-n), robot 1 lands and walks down the same chain but its
    last step, robot 0 completes its move; returns the end node"""
    m = len(p)

    def T(col, x):
        j = log2exact(x)
        assert j is not None and j <= 0, ('off the lattice', x)
        return False, LAM[p[(n - j) % m][col]]       # every entry flips

    st = [(idle(F(0), c), idle(F(1), c))]

    def ev(fn, *a):
        st[0] = fn(*a)
        assert not gathered(st[0]), 'gathered'
    ev(look, T, st[0], 0, F(1))
    ev(look, T, st[0], 1, F(0))
    ev(finish, st[0], 0)
    ev(step, st[0], 1)                                 # robot 1 frozen in its write window
    for _ in w:
        assert st[0][1][2] == EW
        ev(look, T, st[0], 0, st[0][1][0])
        ev(finish, st[0], 0)
    assert st[0][0][0] == st[0][1][0] == F(1), 'no landing'
    ev(step, st[0], 1)
    ev(step, st[0], 1)                                 # robot 1 in flight
    ev(look, T, st[0], 0, F(1) - F(1, 2 ** (f - n)))
    ev(step, st[0], 0)                                 # robot 0 frozen
    ev(finish, st[0], 1)
    for _ in w[:-1]:
        assert st[0][0][2] == EW
        ev(look, T, st[0], 1, st[0][0][0])
        ev(finish, st[0], 1)
    ev(finish, st[0], 0)
    a, b = st[0]
    assert a[2] == LOOK and b[2] == LOOK and a[1] == b[1] == c
    j = log2exact(abs(a[0] - b[0]))
    assert j is not None and j < 0
    return a[1], (n - j) % m


def dr_graph(p, check=True):
    m = len(p)
    adj, nedges = {}, 0
    for c in (0, 1):
        for n in range(m):
            adj[(c, n)] = set()
            for e, (w, f) in dr_edges(p, c, n):
                if check:
                    assert dr_replay(p, c, n, w, f) == e
                nedges += 1
                adj[(c, n)].add(e)
    return adj, nedges


def job_double(p):
    adj, ne = dr_graph(p)
    adj5 = {(c, n): adj[(c, n)] | {(c ^ cc, (n + j) % len(p)) for j, cc in E5G[w]}
            for c, n, w in lp.windows(p, 5)}
    return bool(alive_set(adj)), bool(alive_set(adj5)), ne


def mode_double(PMAX, KMAX, procs):
    print('double relays on P_k:')
    for k in range(2, KMAX + 1):
        adj, _ = dr_graph(P(k))
        al = alive_set(adj)
        assert al
        if k <= 5 or k == KMAX:
            print(f'  P_{k} (period {2 * k + 1}): refuted, alive nodes {sorted(al)}', flush=True)
    print(f'  every P_k with k <= {KMAX} refuted, every edge replayed')
    t0 = time.time()
    with mp.Pool(procs) as pool:
        E5 = dict(pool.map(lp.ends, [(w, lp.LIMITS[5]) for w in itertools.product(lp.SIG, repeat=5)],
                           chunksize=16))
    print(f'window round ends, 5 scales: {len(E5)} windows ({time.time() - t0:.0f}s)', flush=True)
    with mp.Pool(procs, initializer=init_all, initargs=(E5,)) as pool:
        for m in range(1, PMAX + 1):
            pats = lp.patterns(m)
            n5 = sum(1 for p in pats if lp.alive(p, E5, 5))
            R = pool.map(job_double, pats, chunksize=64)
            print(f'period {m}: {len(pats)} patterns; double relays alone refute {sum(r[0] for r in R)}, '
                  f'window-5 rounds {n5}, both {sum(r[1] for r in R)} ({sum(r[2] for r in R)} double '
                  f'relays replayed, {time.time() - t0:.0f}s)', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--family', type=int)
    ap.add_argument('--relay', type=int)
    ap.add_argument('--all', type=int)
    ap.add_argument('--double', type=int)
    ap.add_argument('--kmax', type=int, default=30)
    ap.add_argument('--pmin', type=int, default=1)
    ap.add_argument('--procs', type=int, default=8)
    a = ap.parse_args()
    if a.family or a.relay:
        with mp.Pool(a.procs) as pool:
            if a.family:
                print('window rounds on P_k:')
                mode_family(a.family, pool)
            if a.relay:
                print('relay rounds on P_k:')
                mode_relay(a.relay, pool)
    if a.all:
        mode_all(a.all, a.procs, PMIN=a.pmin)
    if a.double:
        mode_double(a.double, a.kmax, a.procs)


if __name__ == '__main__':
    main()
