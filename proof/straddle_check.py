#!/usr/bin/env python3
"""A unit for each robot: a lock with unequal shares.  Exhaustive check.

Experiment of 2026-12-23, not in the paper.  It shows that the proof of Theorem thm:zones,
case 3, cannot be carried over as it stands to two robots with different units: the null
form, transposed, is not a state from which the adversary always gets out.

The table fragment (readings below 1.8, in the unit of the robot that reads; a robot
reads its own colour):

    colour 0   above 1.2                    flips in place
               (0.5, 0.55) and (0.9, 1)     flips and reaches
    colour 1   (1.2, 1.5)                   flips, moves by 1/3
               1.5 and above                flips, moves by 2/3
               (0.45, 0.5) and (1, 1.1)     flips and reaches
    both       everywhere else              flip and halve

No entry keeps its colour, at no reading do both colours stay or reach (Corollary
thm:fixed(3), checked by h2_ok), and no solo run is periodic.

Robot 0 has unit 1 and robot 1 has unit rho close to 1.  Both are idle with colour 0 at a
distance e that robot 0 and robot 1 read on either side of 1.5.  Both flip in place; then
one moves by two thirds and the other by one third, to the same point m; and each of them,
once at m, reads the place that the other one left at a reading where its colour reaches.
With one unit this cannot happen: the two robots would read the same number, and Corollary
thm:fixed(3) forbids that both colours reach there.

explore() goes through every schedule in which each Look reads the colour of the robot
that Looks (model of fractions_check.py: Look, BeginWrite, EndWrite, BeginMove, EndMove,
regular lights, rigid moves; a robot in flight is read at GRID + 1 points of its path).
A Look at a robot that stands at the same point is left out: an algorithm may answer it by
staying with its colour.  A schedule ends when the robots are gathered, or when they are
idle with different colours, where the adversary of the paper has nothing left to play.

Result: with units 1 : rho for rho = 21/20, 11/10, 101/100, 20/21, 1009/1000 and with 4, 8,
16 or 37 read points per flight, every schedule ends in one of these two ways (300 to
1,610 states, no cycle, no Look outside the fragment).  With units 1 : 1 the same fragment
does not stop the adversary: the search is cut at CAP states.

The fragment is not an algorithm, and it is no counterexample to the conjecture: as
completed here every move goes towards the other robot, so it fails with a common unit by
Theorem thm:zones, case 1.

    python3 straddle_check.py            (a few seconds)
"""
import sys
from fractions import Fraction as F
import fractions_check as fc
from fractions_check import idle, look, step, LOOK, BW, EW, BM, EM

class Outside(Exception): pass
GRID = 8
CAP = 20000

def table(c, y):
    """(keep, lam) at reading y in (0, 1.8); colour 0 = plateau colour. No entry keeps."""
    if not (0 < y < F(18, 10)): raise Outside((c, y))
    if c == 0:
        if F(12, 10) < y: return (False, F(0))                               # flips in place
        if F(1, 2) < y < F(55, 100) or F(9, 10) < y < 1: return (False, F(1))   # flips, reaches
    else:
        if F(12, 10) < y < F(15, 10): return (False, F(1, 3))
        if F(15, 10) <= y: return (False, F(2, 3))
        if F(45, 100) < y < F(1, 2) or 1 < y < F(11, 10): return (False, F(1))
    return (False, F(1, 2))                                                  # elsewhere: flips, halves

def h2_ok():
    """at no reading do both colours stay or reach"""
    for k in range(1, 1800):
        y = F(k, 1000) + F(1, 7919)
        if all(table(c, y)[1] in (0, 1) for c in (0, 1)): return False
    return True

def readable(st, i):
    """positions at which robot i may read the other one with its own colour"""
    me, ot = st[i], st[1 - i]
    if me[2] != LOOK: return []
    if not (me[1] == ot[1] or (ot[2] == EW and me[1] == ot[3])): return []
    if ot[2] == EM:
        a, b = ot[0], ot[5]
        pts = [a + (b - a) * F(k, GRID) for k in range(GRID + 1)]
    else:
        pts = [ot[0]]
    return [p for p in pts if p != me[0]]

def explore(units, e, show=False):
    T = [lambda c, d, u=u: table(c, d / u) for u in units]
    start = (idle(F(0), 0), idle(e, 0))
    seen, stack = {start: None}, [start]
    out = {'gathered': 0, 'mixed idle': 0, 'outside': [], 'edges': {}, 'capped': False}
    while stack:
        if len(seen) > CAP: out['capped'] = True; break
        st = stack.pop()
        succ = []
        for i in (0, 1):
            if st[i][2] == LOOK:
                for p in readable(st, i):
                    try: succ.append(('L%d' % i, look(T[i], st, i, p)))
                    except Outside as x: out['outside'].append((st, i, x.args[0]))
                    except fc.Stuck: out['gathered'] += 1
            else:
                try: succ.append(('s%d' % i, step(st, i)))
                except fc.Stuck: out['gathered'] += 1
        if not succ and st[0][2] == LOOK and st[1][2] == LOOK and st[0][1] != st[1][1]:
            out['mixed idle'] += 1
        out['edges'][st] = succ
        for _, n in succ:
            if n not in seen:
                seen[n] = st; stack.append(n)
    # a cycle in the graph would be an endless schedule
    color, cyc = {}, [False]
    def dfs(s):
        color[s] = 1
        for _, n in out['edges'][s]:
            if color.get(n) == 1: cyc[0] = True
            elif n not in color: dfs(n)
        color[s] = 2
    sys.setrecursionlimit(100000)
    if not out['capped']: dfs(start)
    dead = [s for s, su in out['edges'].items() if not su and not (s[0][2] == LOOK and s[1][2] == LOOK and s[0][1] != s[1][1])]
    return len(seen), out['gathered'], out['mixed idle'], len(out['outside']), cyc[0], len(dead), out

CASES = [(F(21, 20), F(31, 20)), (F(11, 10), F(8, 5)), (F(101, 100), F(151, 100)),
         (F(20, 21), F(31, 21)), (F(1009, 1000), F(1507, 1000))]

if __name__ == '__main__':
    print('Corollary thm:fixed(3) holds on the fragment:', h2_ok())
    bad = 0
    for grid in (4, 8, 16, 37):
        GRID, CAP = grid, 400000
        for rho, e in CASES:
            n, g, m, o, cyc, dead, out = explore((F(1), rho), e)
            ok = o == 0 and not cyc and dead == 0 and not out['capped']
            bad += not ok
            print(f'{grid:2d} read points, units 1:{rho}, distance {e}: {n} states, {g} ends gathered, '
                  f'{m} ends with different colours' + ('' if ok else
                  f'  NOT LOCKED: {o} Looks outside, cycle {cyc}, {dead} other dead ends, capped {out["capped"]}'))
    print('every schedule ends gathered or with two idle robots of different colours:', bad == 0)
    GRID, CAP = 8, 20000
    n, g, m, o, cyc, dead, out = explore((F(1), F(1)), F(31, 20))
    print(f'control, units 1:1, distance 31/20: {n} states' + (', cut at the cap: the adversary goes on'
          if out['capped'] else f', {g} ends gathered, {m} ends with different colours'))
    sys.exit(0 if bad == 0 else 1)
