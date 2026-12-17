"""Is the last rule-set *correct* once the robots are within delta?

Below delta every commanded move is forced to arrive, the span of the positions
and pending destinations never grows, so the regime is closed: an execution that
enters it stays in it.  Positions are exact rationals and the only remaining
choice is the schedule.

If the whole reachable state space (normalised by translation and scaling, which
is legitimate because every rule is affine) can be explored and contains no fair
cycle, then every infinite execution would have to repeat a state -- so there is
no infinite gather-free execution, i.e. the algorithm gathers from every
configuration of this regime.  That is a correctness proof for the regime.

Co-located Looks are allowed here, so the co-located rules matter and are given
explicitly.
"""
from fractions import Fraction as F
import async_search as A, cycle_search as C

LAST = [[(1, A.H), (0, A.O)], [(1, A.S), (0, A.O)]]
# co-located: stay put and keep the colour
COLO = [[(0, A.S), (0, A.S)], [(1, A.S), (1, A.S)]]
D = {True: COLO, False: LAST}


def explore(limit=2_000_000):
    """reachable normalised states, and the edges between them"""
    starts = []
    for c1 in (0, 1):
        for c2 in (0, 1):
            starts.append((A.Robot(F(0), c1), A.Robot(F(1), c2)))
    seen, order, edges = {}, [], []
    stack = list(starts)
    for rs in starts:
        k = C.norm(rs)
        if k not in seen:
            seen[k] = len(order); order.append((k, rs))
    qi = 0
    while qi < len(order):
        k, rs = order[qi]; qi += 1
        if len(order) > limit:
            return None, None
        out = []
        for i in (0, 1):
            nxt = A.step(D, rs, i)
            if C.gathered(nxt):
                continue                       # absorbing success
            nk = C.norm(nxt)
            if nk not in seen:
                seen[nk] = len(order); order.append((nk, nxt))
            out.append((seen[nk], i))
        edges.append(out)
    return order, edges


def fair_cycle(order, edges):
    """Tarjan: any non-trivial SCC carrying both activations is a livelock"""
    n = len(order)
    index = [None]*n; low = [0]*n; on = [False]*n; comp = [None]*n
    stack, out, idx, nc = [], [], [0], [0]
    for s in range(n):
        if index[s] is not None: continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = idx[0]; idx[0] += 1
                stack.append(v); on[v] = True
            recurse = False
            for j in range(pi, len(edges[v])):
                w = edges[v][j][0]
                if index[w] is None:
                    work[-1] = (v, j+1); work.append((w, 0)); recurse = True; break
                elif on[w]:
                    low[v] = min(low[v], index[w])
            if recurse: continue
            if low[v] == index[v]:
                members = []
                while True:
                    w = stack.pop(); on[w] = False; comp[w] = nc[0]; members.append(w)
                    if w == v: break
                labs = {lab for m in members for (w, lab) in edges[m] if comp[w] == nc[0]}
                if {0, 1} <= labs:
                    out.append(members)
                nc[0] += 1
            work.pop()
            if work:
                u = work[-1][0]; low[u] = min(low[u], low[v])
    return out


if __name__ == '__main__':
    order, edges = explore()
    if order is None:
        print("state space too large - inconclusive")
    else:
        cyc = fair_cycle(order, edges)
        print(f"reachable normalised states: {len(order)}")
        print(f"fair gather-free cycles:     {len(cyc)}")
        if not cyc:
            print("\n=> no infinite gather-free execution exists in this regime:")
            print("   the algorithm GATHERS from every configuration with span <= delta.")
        else:
            print("\n=> livelock exists; the algorithm fails already in this regime")
