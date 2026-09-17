#!/usr/bin/env python3
"""Question 3 of HAND_PROOF.md 10: does NON-RIGID MOTION ALONE break the
algorithm -- atomic (truthful) lights, atomic moves, partial moves the only
adversary freedom besides the interleaving?

Search: forward exploration from each of the four clean idle starts, in the
model of audit_independent.py with

    window = 'narrow'          the light never lies (atomic lights)
    flier_at_takeoff = True    a Look never catches a robot mid-flight
                               (a move is atomic: the position jumps at EndMove)
    partial landings           at  pos + k*delta  for k in the given set,
                               plus the complete move

and Tarjan for a fair (both robots active) gather-free cycle.  Positions are
exact; states are normalised by TRANSLATION only, since delta fixes the scale.

A cycle found here would be a third refutation, needing neither regular lights
nor in-flight observation.  Nothing found is NOT a proof: the set of landing
points is sampled, and the exploration is capped.

Run:  python3 proof/atomic_search.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from audit_independent import State, run, visible, Bad, W, B, LOOK, BM  # noqa

OPTS = dict(window='narrow', flier_at_takeoff=True)


def key(st):
    lo = min(st.pos + st.dst + st.lnd)
    return (tuple(x - lo for x in st.pos), tuple(st.col), tuple(st.new),
            tuple(x - lo for x in st.dst), tuple(x - lo for x in st.lnd),
            tuple(st.ph))


def clone(st):
    n = State(st.pos[0], st.col[0], st.pos[1], st.col[1])
    n.new, n.dst, n.lnd, n.ph = list(st.new), list(st.dst), list(st.lnd), list(st.ph)
    return n


def moves(st, delta, ks):
    for i in (0, 1):
        ev = st.ph[i]
        if ev == LOOK:
            for c in visible(st, 1 - i, 'narrow'):
                yield (i, ev, {'colour': c})
        elif ev == BM:
            yield (i, ev, {})
            gap = st.dst[i] - st.pos[i]
            if gap != 0 and abs(gap) > delta:
                sgn = 1 if gap > 0 else -1
                for k in ks:
                    land = st.pos[i] + sgn * k * delta
                    if abs(land - st.pos[i]) < abs(gap):
                        yield (i, ev, {'land': land})
        else:
            yield (i, ev, {})


def explore(span, delta, cols, ks, cap):
    st0 = State(F(0), cols[0], span, cols[1])
    seen = {key(st0): 0}
    order, edges = [st0], []
    qi = 0
    while qi < len(order):
        if len(order) > cap:
            return None, None
        st = order[qi]
        qi += 1
        out = []
        for mv in moves(st, delta, ks):
            c = clone(st)
            try:
                run(c, [mv], delta, **OPTS)
            except Bad:
                continue
            if c.gathered(False):
                continue
            k = key(c)
            if k not in seen:
                seen[k] = len(order)
                order.append(c)
            out.append((seen[k], mv[0]))
        edges.append(out)
    return order, edges


def fair_cycle(order, edges):
    n = len(order)
    index = [None] * n
    low = [0] * n
    on = [False] * n
    comp = [None] * n
    stack, idx, nc = [], [0], [0]
    for s in range(n):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = idx[0]
                idx[0] += 1
                stack.append(v)
                on[v] = True
            rec = False
            for j in range(pi, len(edges[v])):
                w = edges[v][j][0]
                if index[w] is None:
                    work[-1] = (v, j + 1)
                    work.append((w, 0))
                    rec = True
                    break
                elif on[w]:
                    low[v] = min(low[v], index[w])
            if rec:
                continue
            if low[v] == index[v]:
                mem = []
                while True:
                    w = stack.pop()
                    on[w] = False
                    comp[w] = nc[0]
                    mem.append(w)
                    if w == v:
                        break
                labs = {lab for m in mem for (w, lab) in edges[m]
                        if comp[w] == nc[0]}
                if {0, 1} <= labs:
                    return mem
                nc[0] += 1
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
    return None


def main():
    delta = F(1)
    print('atomic (truthful) lights + atomic moves + non-rigid motion, delta = 1')
    print('landing points sampled at pos + k*delta;  "-" = exploration capped\n')
    for ks in [(F(1),), (F(1), F(3, 2)), (F(1), F(3, 2), F(2), F(5, 2))]:
        print('  k in %s' % (tuple(str(k) for k in ks),))
        for span in (F(2), F(4), F(10), F(5, 2)):
            for cols, nm in (((W, W), 'W,W'), ((B, B), 'B,B'),
                             ((W, B), 'W,B'), ((B, W), 'B,W')):
                order, edges = explore(span, delta, cols, ks, 300000)
                if order is None:
                    print('    span=%-5s %s : capped' % (span, nm))
                    continue
                c = fair_cycle(order, edges)
                print('    span=%-5s %s : %6d states, fair gather-free cycle: %s'
                      % (span, nm, len(order), 'YES' if c else 'no'))
        print()
    print('Nothing found is not a proof: the landing points are sampled.')


if __name__ == '__main__':
    main()
