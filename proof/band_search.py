#!/usr/bin/env python3
"""The band that HAND_PROOF.md leaves open:  clean idle (W,W), delta < span <= 2*delta.

Theorem 1 defeats the algorithm from any clean idle (B,B) configuration, at any
span and any delta, using only COMPLETE moves.  So the band is closed the moment
the adversary can steer a clean idle (W,W) configuration to a clean idle (B,B)
one with the robots apart -- a finite reachability question.

This script asks that question by forward exploration of the repository's own
flight model (regular lights, in-flight observation sampled at 7 fractions,
non-rigid motion with the given delta), from the clean idle (W,W) start, and
reports:

  * whether a clean idle (B,B) apart configuration is reachable  (=> the band
    FAILS, by Theorem 1);
  * whether any clean idle same-colour apart configuration is reachable at all;
  * whether the exploration closes, and if so whether it holds a fair
    gather-free cycle.

Positions are exact; states are normalised by TRANSLATION only (delta fixes the
scale, so scaling may not be quotiented out here).

Run:  python3 proof/band_search.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import flight_model as FM                                    # noqa: E402

W, B = 0, 1
S, H, O = FM.S, FM.H, FM.O

# the rule-set under test, in flight_model's D[colocated][me][seen] layout
D = [[[(B, H), (W, O)], [(B, S), (W, O)]],          # apart
     [[(W, S), (W, S)], [(B, S), (B, S)]]]          # co-located: stay, keep


def clean_idle(rs):
    """both robots between EndMove and Look, no pending colour flip"""
    return all(r.phase == FM.LOOK for r in rs)


def explore(span, delta, cap=400000, colours=(W, W)):
    start = (FM.Robot(F(0), colours[0]), FM.Robot(span, colours[1]))
    seen = {FM.norm_trans(start): 0}
    order = [start]
    edges = []
    hits = {'BB': None, 'WW': None, 'mixed': None}
    qi = 0
    while qi < len(order):
        if len(order) > cap:
            return None, None, hits, len(order)
        rs = order[qi]
        qi += 1
        out = []
        for i in (0, 1):
            for nxt in FM.successors(D, rs, i, delta):
                if FM.gathered(nxt):
                    continue                     # absorbing success
                if clean_idle(nxt) and nxt[0].pos != nxt[1].pos:
                    c = (nxt[0].col, nxt[1].col)
                    tag = ('BB' if c == (B, B) else
                           'WW' if c == (W, W) else 'mixed')
                    if hits[tag] is None:
                        hits[tag] = (nxt[0].pos, nxt[1].pos)
                k = FM.norm_trans(nxt)
                if k not in seen:
                    seen[k] = len(order)
                    order.append(nxt)
                out.append((seen[k], i))
        edges.append(out)
    return order, edges, hits, len(order)


def fair_cycle(order, edges):
    """an SCC carrying edges of both robots (Tarjan, iterative)"""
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
    print('delta = 1;  the open band is 1 < span <= 2\n')
    for span in [F(11, 10), F(5, 4), F(3, 2), F(7, 4), F(2), F(9, 5), F(21, 20),
                 F(199, 100)]:
        order, edges, hits, n = explore(span, delta)
        tag = 'closed with %6d states' % n if order is not None else \
              'DID NOT CLOSE (> %d states)' % n
        cyc = ''
        if order is not None:
            c = fair_cycle(order, edges)
            cyc = '  fair gather-free cycle: %s' % ('YES' if c else 'no')
        print('  span=%-8s %s%s' % (span, tag, cyc))
        print('      clean idle apart reachable:  (B,B) %s   (W,W) %s   mixed %s'
              % (hits['BB'], hits['WW'], hits['mixed']))

    print('\nfor comparison, outside the band:')
    for span, lbl in [(F(1), 'span = delta   (claimed to gather)'),
                      (F(4), 'span = 4*delta (Theorem 2 lives here)')]:
        order, edges, hits, n = explore(span, delta)
        tag = 'closed with %6d states' % n if order is not None else \
              'DID NOT CLOSE (> %d states)' % n
        cyc = ''
        if order is not None:
            c = fair_cycle(order, edges)
            cyc = '  fair gather-free cycle: %s' % ('YES' if c else 'no')
        print('  %-34s %s%s' % (lbl, tag, cyc))
        print('      clean idle apart reachable:  (B,B) %s   (W,W) %s   mixed %s'
              % (hits['BB'], hits['WW'], hits['mixed']))


if __name__ == '__main__':
    main()
