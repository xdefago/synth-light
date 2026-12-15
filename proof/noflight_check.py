"""Case 4 of the main theorem without reading a robot in flight, rigid moves.

Section "Which powers the adversary uses" of paper/two-colour-impossibility.tex.
A model checker written from Definitions 1-9 of the paper, for frame-free
two-colour algorithms given by a rule table:

  apart       T[colour][read colour] = (next colour, fraction in {0, 1/2, 1})
  co-located  the robot stays and adopts C[colour][read colour]

Regular lights (a Look inside a flipping write window reads either colour).
Moves are rigid (land = dest).  A Look finds a robot in flight only at the
points listed in `samples`, as fractions of its path: [0] is "no reading in
flight", Pos(o) = {o.pos}; [0, 1] adds the landing point; [0, 1/2, 1] adds the
midpoint.  Configurations are identified up to translation and positive
scaling: the algorithm does not depend on the frame and every move is rigid, so
the dynamics commute with these maps.  Exploration starts from both robots idle
at 0 and 1 with each of the four colour pairs, which is every initial
configuration up to that identification.

An algorithm SOLVES rendezvous in this model when the exploration closes and no
strongly connected component holds events of both robots without a gathered
configuration (gathered configurations are not expanded: from there both robots
stay for ever).  A LIVELOCK is such a component, which repeated for ever is a
fair execution that never reaches rendezvous.

Default run: apart-rule-set 1112 = (W,W) ToOther/B, (W,B) Stay/W,
(B,W) ToOther/B, (B,B) ToHalf/W, which is 802 with the colours renamed.
  1. the 16 co-location colour rules, no reading in flight;
  2. keep-the-colour, with Looks that may also see the landing point;
  3. any co-location rule, if no Look is taken at co-location;
  4. keep-the-colour, with Looks that may see the midpoint of a flight;
  5. the same as 1 for 802 with keep-the-colour, as a check of the renaming.
Expected: only keep-the-colour solves in 1 (735 configurations); 2 solves
(843); 3 solves (471); 4 and the other 15 rules of 1 have livelocks; 5 gives
735 again.  About three minutes in all.

  python3 noflight_check.py                  # the default run
  python3 noflight_check.py 'H1 O0 S1 O0'    # 1 only, for another rule-set
"""
from fractions import Fraction as F
import itertools
import sys

LOOK, BW, EW, BM, EM = range(5)   # the event the robot performs next
HALF = F(1, 2)
MOVES = {'S': F(0), 'H': HALF, 'O': F(1)}


def table(spec):
    """'O1 S0 O1 H0' gives the entries (W,W) (W,B) (B,W) (B,B); W = 0, B = 1."""
    a = spec.split()
    ent = lambda s: (int(s[1]), MOVES[s[0]])
    return [[ent(a[0]), ent(a[1])], [ent(a[2]), ent(a[3])]]


# a robot is (pos, col, phase, ncol, dest, land)

def norm(c):
    (p0, c0, ph0, n0, d0, l0), (p1, c1, ph1, n1, d1, l1) = c
    pts = [p0, d0, l0, p1, d1, l1]
    lo, hi = min(pts), max(pts)
    s = hi - lo
    if s == 0:
        s = F(1)
    f = lambda x: (x - lo) / s
    return ((f(p0), c0, ph0, n0, f(d0), f(l0)), (f(p1), c1, ph1, n1, f(d1), f(l1)))


def settled(r, p):
    pos, col, ph, ncol, dest, land = r
    if ph == LOOK:
        return True
    if ph == EM:
        return land == p
    return dest == p


def gathered(c):
    r0, r1 = c
    return r0[0] == r1[0] and settled(r0, r0[0]) and settled(r1, r0[0])


def col_set(o):
    pos, col, ph, ncol, dest, land = o
    return {col, ncol} if ph == EW else {col}


def pos_set(o, samples):
    pos, col, ph, ncol, dest, land = o
    if ph == EM:
        return {pos + t * (land - pos) for t in samples}
    return {pos}


def successors(c, T, C, samples, colocated_looks=True):
    res = []
    for i in (0, 1):
        me, o = c[i], c[1 - i]
        pos, col, ph, ncol, dest, land = me
        news = []
        if ph == LOOK:
            for g in sorted(col_set(o)):
                for p in sorted(pos_set(o, samples)):
                    if p == pos:
                        if colocated_looks:
                            news.append((pos, col, BW, C[col][g], pos, land))
                    else:
                        nc, mu = T[col][g]
                        news.append((pos, col, BW, nc, pos + mu * (p - pos), land))
        elif ph == BW:
            news.append((pos, col, EW, ncol, dest, land))
        elif ph == EW:
            news.append((pos, ncol, BM, ncol, dest, land))
        elif ph == BM:
            news.append((pos, col, EM, ncol, dest, dest))          # rigid
        else:
            news.append((land, col, LOOK, ncol, dest, land))
        for new in news:
            res.append((i, (new, c[1]) if i == 0 else (c[0], new)))
    return res


def starts():
    return [((F(0), a, LOOK, a, F(0), F(0)), (F(1), b, LOOK, b, F(1), F(1)))
            for a, b in itertools.product((0, 1), repeat=2)]


def explore(T, C, samples, colocated_looks=True, limit=200_000):
    index, order, edges = {}, [], []
    for s in starts():
        k = norm(s)
        if k not in index:
            index[k] = len(order)
            order.append(k)
    q, truncated = 0, False
    while q < len(order):
        c = order[q]
        q += 1
        es = []
        for i, nxt in successors(c, T, C, samples, colocated_looks):
            if gathered(nxt):
                continue
            k = norm(nxt)
            if k not in index:
                if len(order) >= limit:
                    truncated = True
                    continue
                index[k] = len(order)
                order.append(k)
            es.append((index[k], i))
        edges.append(es)
    return order, edges, truncated


def fair_sccs(edges):
    """strongly connected components holding an edge of each robot (Tarjan,
    iterative)"""
    n = len(edges)
    index = [None] * n
    low = [0] * n
    on = [False] * n
    comp = [-1] * n
    st, res, ctr, nc = [], [], 0, 0
    for s in range(n):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0 and index[v] is None:
                index[v] = low[v] = ctr
                ctr += 1
                st.append(v)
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
            work.pop()
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                mem = []
                while True:
                    w = st.pop()
                    on[w] = False
                    comp[w] = nc
                    mem.append(w)
                    if w == v:
                        break
                labs = {l for m in mem for (w, l) in edges[m] if comp[w] == nc}
                if {0, 1} <= labs:
                    res.append(mem)
                nc += 1
    return res


def verdict(T, C, samples, colocated_looks=True, limit=200_000):
    order, edges, tr = explore(T, C, samples, colocated_looks, limit)
    n = len(fair_sccs(edges))
    v = 'livelock' if n else ('SOLVES' if not tr else 'unknown (cap reached)')
    return len(order), v


KEEP = [[0, 0], [1, 1]]
WB = 'WB'


def colo_name(C):
    return ' '.join(f"({WB[a]},{WB[b]})->{WB[C[a][b]]}" for a in (0, 1) for b in (0, 1))


def sweep(spec):
    T = table(spec)
    print(f"apart-rule-set {spec}, rigid moves, no reading in flight:")
    for bits in itertools.product((0, 1), repeat=4):
        C = [[bits[0], bits[1]], [bits[2], bits[3]]]
        n, v = verdict(T, C, [F(0)])
        print(f"  co-located {colo_name(C)}  configurations {n:7d}  {v}", flush=True)


if __name__ == '__main__':
    if len(sys.argv) > 1:
        sweep(sys.argv[1])
        sys.exit()
    sweep('O1 S0 O1 H0')
    T = table('O1 S0 O1 H0')
    n, v = verdict(T, KEEP, [F(0), F(1)])
    print(f"\nkeep the colour, a flight may be seen at its landing point too: "
          f"configurations {n}, {v}")
    n, v = verdict(T, KEEP, [F(0)], colocated_looks=False)
    print(f"no Look at co-location (any co-location rule): configurations {n}, {v}")
    n, v = verdict(T, KEEP, [F(0), HALF, F(1)])
    print(f"keep the colour, a flight may be seen at its midpoint: "
          f"configurations {n}, {v}")
    n, v = verdict(table('H1 O0 S1 O0'), KEEP, [F(0)])
    print(f"802 with keep the colour, no reading in flight: configurations {n}, {v}")
