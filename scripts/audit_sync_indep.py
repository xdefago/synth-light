"""Independent FSYNC / SSYNC livelock verifier, built on proof/flight_model.py.

lasso_check decides the FSYNC and SSYNC stages with a hand-written case
analysis on colour pairs (fsync_livelock / ssync_livelock in
src/bin/lasso_check.rs).  Those verdicts carry no certificate, so they are the
part of the sound-NO claim that nothing replays.  This module recomputes both
from scratch by *replaying the actual event sequences* through flight_model,
checking gathered() after every single event.

    round_fsync : a.L b.L a.BW a.EW b.BW b.EW a.BM b.BM a.EM b.EM
    round_solo  : a.L a.BW a.EW a.BM a.EM              (b idle throughout)

Both are legal asynchronous schedules and no Look in either overlaps a write
window or a flight, so the verdicts hold under any light consistency.
"""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'proof'))
import flight_model as FM

MV = {'S': FM.S, 'H': FM.H, 'O': FM.O}


def parse_code(code, n):
    gs, acts = code.split('__')
    gs, acts = gs.split('_'), acts.split('_')
    class_l = len(gs[0]) == 2
    D = {True: [[None] * n for _ in range(n)], False: [[None] * n for _ in range(n)]}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        mv, nc = MV[a[0]], int(a[1])
        if class_l:
            D[True][me][ot] = D[False][me][ot] = (nc, mv)
        else:
            D[g[2] == 's'][me][ot] = (nc, mv)
    return D


def apply_event(D, rs, i):
    """advance robot i by one event; the choice must be unique"""
    succ = FM.successors(D, rs, i)
    assert len(succ) == 1, f'{len(succ)} successors -- schedule is not deterministic'
    rs = succ[0]
    return rs, FM.gathered(rs)


def run_schedule(D, rs, sched):
    """returns (rs, gathered_anywhere)"""
    g = False
    for i in sched:
        rs, gg = apply_event(D, rs, i)
        g = g or gg
    return rs, g


FSYNC_SCHED = [0, 1, 0, 0, 1, 1, 0, 1, 0, 1]   # a.L b.L a.BW a.EW b.BW b.EW a.BM b.BM a.EM b.EM
SOLO = lambda i: [i] * 5


def renorm(rs):
    """map the two positions to 0 and 1 by an affine map (Lemma L1).
    Only legal at a round boundary, where both robots are idle."""
    for r in rs:
        assert r.phase == FM.LOOK and r.dest == r.pos and r.land == r.pos
    a, b = rs[0].pos, rs[1].pos
    assert a != b
    return (FM.Robot(F(0), rs[0].col), FM.Robot(F(1), rs[1].col))


def round_result(D, ca, cb, sched):
    """one round from (0, ca), (1, cb); -> (nca, ncb, gathered_anywhere)"""
    rs = (FM.Robot(F(0), ca), FM.Robot(F(1), cb))
    assert not FM.gathered(rs)
    rs, g = run_schedule(D, rs, sched)
    if g or rs[0].pos == rs[1].pos:
        return None, None, True
    rs = renorm(rs)
    return rs[0].col, rs[1].col, False


def fsync_livelock(D, n):
    """some start colour pair whose FSYNC run never gathers"""
    for ca in range(n):
        for cb in range(n):
            x, y = ca, cb
            seen = {}
            for t in range(n * n + 2):
                if (x, y) in seen:
                    return (ca, cb)
                seen[(x, y)] = t
                x, y, g = round_result(D, x, y, FSYNC_SCHED)
                if g:
                    break
    return None


def ssync_graph(D, n):
    """edges (s -> t, label) of the SSYNC round graph; label 1 = a acted,
    2 = b acted, 3 = both.  Rounds that gather are simply absent."""
    edges = {}
    for ca in range(n):
        for cb in range(n):
            s = (ca, cb)
            out = []
            for sched, lab in ((FSYNC_SCHED, 3), (SOLO(0), 1), (SOLO(1), 2)):
                x, y, g = round_result(D, ca, cb, sched)
                if not g:
                    out.append(((x, y), lab))
            edges[s] = out
    return edges


def fair_scc(edges):
    """some SCC carrying an a-activation and a b-activation"""
    nodes = list(edges)
    idx = {v: k for k, v in enumerate(nodes)}
    import sys as _s
    _s.setrecursionlimit(10000)
    index, low, onstk, stack, comp = {}, {}, set(), [], {}
    counter = [0, 0]

    def strong(v):
        index[v] = low[v] = counter[0]; counter[0] += 1
        stack.append(v); onstk.add(v)
        for (w, _) in edges[v]:
            if w not in index:
                strong(w); low[v] = min(low[v], low[w])
            elif w in onstk:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            cid = counter[1]; counter[1] += 1
            while True:
                w = stack.pop(); onstk.discard(w); comp[w] = cid
                if w == v:
                    break
    for v in nodes:
        if v not in index:
            strong(v)
    ok = {}
    for v in nodes:
        for (w, lab) in edges[v]:
            if comp[w] == comp[v]:
                a, b = ok.get(comp[v], (False, False))
                ok[comp[v]] = (a or bool(lab & 1), b or bool(lab & 2))
    for cid, (a, b) in ok.items():
        if a and b:
            return cid
    return None


def verdict(code, n):
    D = parse_code(code, n)
    f = fsync_livelock(D, n)
    s = fair_scc(ssync_graph(D, n))
    return f is not None, s is not None


if __name__ == '__main__':
    n = int(sys.argv[1])
    for line in sys.stdin:
        code = line.split()[-1].strip()
        if not code or code.startswith('#'):
            continue
        f, s = verdict(code, n)
        print(f"{'FSYNC' if f else '-':<6} {'SSYNC' if s else '-':<6} {code}")
