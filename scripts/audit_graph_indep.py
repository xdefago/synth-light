"""Rebuild lasso_check's ASYNC quotient graph from proof/flight_model.py and
compare it, state for state and edge for edge, with what lasso_check explored.

lasso_check stores a configuration modulo the *positive* affine group: the six
coordinates translated so the minimum is 0 and divided by their gcd.  The same
equivalence is (x - lo) / (hi - lo) over the rationals, which is what this file
uses.  Gathered successors are dropped, exactly as lasso_check does.

If lasso_check ever had an edge flight_model does not have, that edge is a
potential false NO; this compares the whole relation, not just the one lasso a
certificate exhibits.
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


def key(rs):
    vals = [rs[0].pos, rs[0].dest, rs[0].land, rs[1].pos, rs[1].dest, rs[1].land]
    lo, hi = min(vals), max(vals)
    assert hi != lo, 'degenerate configuration'
    sp = hi - lo
    return (tuple(r.key() for r in rs), tuple((v - lo) / sp for v in vals))


def rebuild(code, n, limit=400000):
    D = parse_code(code, n)
    start = []
    for ca in range(n):
        for cb in range(n):
            rs = (FM.Robot(F(0), ca), FM.Robot(F(1), cb))
            if not FM.gathered(rs):
                start.append(rs)
    seen = {}
    order = []
    for rs in start:
        k = key(rs)
        if k not in seen:
            seen[k] = len(order); order.append(rs)
    qi = 0
    nedges = 0
    while qi < len(order):
        rs = order[qi]; qi += 1
        for i in (0, 1):
            for t in FM.successors(D, rs, i):
                if FM.gathered(t):
                    continue
                nedges += 1
                k = key(t)
                if k not in seen:
                    if len(order) >= limit:
                        return None, None      # truncated; not comparable
                    seen[k] = len(order); order.append(t)
    return len(order), nedges


if __name__ == '__main__':
    n = int(sys.argv[1])
    for line in sys.stdin:
        code = line.split()[-1].strip()
        if not code or code.startswith('#'):
            continue
        ns, ne = rebuild(code, n)
        print(f"{ns} {ne} {code}")


def rebuild_full(code, n, limit=400000):
    """same graph, with labelled edges; returns (nstates, adj) or (None, None)"""
    D = parse_code(code, n)
    seen, order, adj = {}, [], []
    for ca in range(n):
        for cb in range(n):
            rs = (FM.Robot(F(0), ca), FM.Robot(F(1), cb))
            if FM.gathered(rs):
                continue
            k = key(rs)
            if k not in seen:
                seen[k] = len(order); order.append(rs); adj.append([])
    qi = 0
    while qi < len(order):
        rs = order[qi]
        for i in (0, 1):
            is_em = (rs[i].phase == FM.EM)
            for t in FM.successors(D, rs, i):
                if FM.gathered(t):
                    continue
                k = key(t)
                if k not in seen:
                    if len(order) >= limit:
                        return None, None
                    seen[k] = len(order); order.append(t); adj.append([])
                adj[qi].append((seen[k], i, is_em))
        qi += 1
    return len(order), adj


def fair_gatherfree_scc(adj):
    """iterative Tarjan; True if some SCC has an internal EM edge of each robot"""
    ns = len(adj)
    index = [-1] * ns; low = [0] * ns; onstk = [False] * ns; comp = [-1] * ns
    stack = []; nxt = 0; nc = 0
    for s0 in range(ns):
        if index[s0] != -1:
            continue
        frames = [(s0, 0)]
        index[s0] = low[s0] = nxt; nxt += 1
        stack.append(s0); onstk[s0] = True
        while frames:
            v, i = frames[-1]
            if i < len(adj[v]):
                frames[-1] = (v, i + 1)
                w = adj[v][i][0]
                if index[w] == -1:
                    index[w] = low[w] = nxt; nxt += 1
                    stack.append(w); onstk[w] = True
                    frames.append((w, 0))
                elif onstk[w]:
                    low[v] = min(low[v], index[w])
            else:
                frames.pop()
                if frames:
                    low[frames[-1][0]] = min(low[frames[-1][0]], low[v])
                if low[v] == index[v]:
                    cid = nc; nc += 1
                    members = []
                    while True:
                        w = stack.pop(); onstk[w] = False; comp[w] = cid
                        members.append(w)
                        if w == v:
                            break
                    ea = eb = False
                    for m in members:
                        for (w, r, is_em) in adj[m]:
                            if is_em and comp[w] == cid:
                                if r == 0: ea = True
                                else: eb = True
                    if ea and eb:
                        return True
    return False
