"""Case 4 without reading a robot in flight: one partial move is enough.

Section "Which powers the adversary uses" of paper/two-colour-impossibility.tex.
The model of noflight_check.py (regular lights, no reading in flight,
configurations up to translation and positive scaling), in which the adversary
may also stop at most `k` moves short, at the fractions TS of the way.

A strongly connected component with events of both robots and no gathered
configuration is a genuine livelock in the paper's model, for every delta small
enough: the budget never grows, so the partial moves all happen in a finite
prefix, before the configuration has shrunk; the moves after them are rigid,
which is always allowed; and a loop that returns to its configuration up to a
similarity repeats for ever, because a frame-free algorithm with rigid moves
commutes with similarities.  Take delta at most the length of the partial
moves.

The script searches with k = 1 from both robots idle at 0 and 1, takes the
smallest such component, and writes the shortest loop in it with events of
both robots, preceded by a shortest path to it, as a list of adversary choices
in noflight_lasso.txt.  noflight_verify.py replays that file independently.

  python3 noflight_partial.py          # 20 seconds; rewrites noflight_lasso.txt
"""
from collections import deque
from fractions import Fraction as F
import sys
import noflight_check as N

LOOK, BW, EW, BM, EM = N.LOOK, N.BW, N.EW, N.BM, N.EM
T = N.table('O1 S0 O1 H0')       # apart-rule-set 1112
C = N.KEEP                       # never consulted by the loop found
TS = [F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4)]


def succ(c, budget):
    out = [(i, nxt, budget) for i, nxt in N.successors(c, T, C, [F(0)])]
    if budget > 0:
        for i in (0, 1):
            pos, col, ph, ncol, dest, land = c[i]
            if ph == BM and dest != pos:
                for t in TS:
                    new = (pos, col, EM, ncol, dest, pos + t * (dest - pos))
                    nxt = (new, c[1]) if i == 0 else (c[0], new)
                    out.append((i, nxt, budget - 1))
    return out


def explore(k, limit):
    index, order, edges = {}, [], []
    for s in N.starts():
        key = (N.norm(s), k)
        if key not in index:
            index[key] = len(order)
            order.append(key)
    q = 0
    while q < len(order):
        c, b = order[q]
        q += 1
        es = []
        for i, nxt, nb in succ(c, b):
            if N.gathered(nxt):
                continue
            key = (N.norm(nxt), nb)
            if key not in index:
                if len(order) >= limit:
                    continue        # a truncated graph has fewer edges: any
                index[key] = len(order)   # component found in it is genuine
                order.append(key)
            es.append((index[key], i))
        edges.append(es)
    return order, edges


def shortest_loop(edges, mem, v):
    """shortest closed walk at v inside mem with an edge of each robot"""
    start = (v, 0)
    pr = {start: None}
    dq = deque([start])
    while dq:
        x, m = dq.popleft()
        for w, l in edges[x]:
            if w not in mem:
                continue
            y = (w, m | (1 << l))
            if y == (v, 3):
                walk = [(x, l, v)]
                cur = (x, m)
                while pr[cur] is not None:
                    (u, mu), lu = pr[cur]
                    walk.append((u, lu, cur[0]))
                    cur = (u, mu)
                return walk[::-1]
            if y not in pr:
                pr[y] = ((x, m), l)
                dq.append(y)
    return None


def choice(i, a, b):
    """the adversary's choice that takes configuration a to b by robot i"""
    me, nb = a[i], b[i]
    ph = me[2]
    if ph == LOOK:
        o = a[1 - i]
        for g in sorted(N.col_set(o)):
            p = o[0]
            if p == me[0]:
                res = (C[me[1]][g], me[0])
            else:
                nc, mu = T[me[1]][g]
                res = (nc, me[0] + mu * (p - me[0]))
            if res == (nb[3], nb[4]):
                return f"look {N.WB[g]}"
        raise RuntimeError
    if ph == BM:
        return f"bm {nb[5]}"
    return {BW: 'bw', EW: 'ew', EM: 'em'}[ph]


def main(limit=400_000):
    order, edges = explore(1, limit)
    sccs = N.fair_sccs(edges)
    print(f"{len(order)} configurations explored, {len(sccs)} livelock components")
    mem = set(min(sccs, key=len))
    print(f"smallest component: {len(mem)} configurations")
    dist, pred = {}, {}
    dq = deque()
    for s in range(4):
        dist[s] = 0
        pred[s] = None
        dq.append(s)
    while dq:
        v = dq.popleft()
        for w, l in edges[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                pred[w] = (v, l)
                dq.append(w)
    best = None
    for v in mem:
        walk = shortest_loop(edges, mem, v)
        if walk and (best is None or (len(walk), dist[v]) < best[0]):
            best = ((len(walk), dist[v]), v, walk)
    _, v, loop = best
    path, x = [], v
    while pred[x] is not None:
        u, l = pred[x]
        path.append((u, l, x))
        x = u
    path.reverse()
    # replay with exact, unnormalised coordinates
    cur, bud = order[x]
    events = []
    for (u, l, w) in path + loop:
        for i, nxt, nb in succ(cur, bud):
            if i == l and (N.norm(nxt), nb) == order[w]:
                events.append(f"{i} {choice(i, cur, nxt)}")
                cur, bud = nxt, nb
                break
        else:
            raise RuntimeError("replay failed")
    (p0, c0, *_), (p1, c1, *_) = order[x][0]
    with open('noflight_lasso.txt', 'w') as f:
        f.write("# apart-rule-set 1112: (W,W) ToOther/B (W,B) Stay/W (B,W) ToOther/B (B,B) ToHalf/W\n")
        f.write("# written by noflight_partial.py, replayed by noflight_verify.py\n")
        f.write("# start: robot 0 at pos with colour, robot 1 at pos with colour, both idle\n")
        f.write(f"start {p0} {N.WB[c0]} {p1} {N.WB[c1]}\n")
        f.write(f"# the loop starts after {len(path)} events\n")
        f.write(f"prefix {len(path)}\n")
        f.write("# robot event [colour read | landing point]\n")
        for e in events:
            f.write(e + "\n")
    print(f"prefix {len(path)} events, loop {len(loop)} events; written to noflight_lasso.txt")


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 400_000)
