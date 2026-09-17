"""Exhaust the forced-arrival regime with REGULAR lights.

If the whole reachable state space can be explored and holds no fair
gather-free cycle, then no infinite gather-free execution exists there, so the
algorithm gathers from every configuration whose span is at most delta -- even
against the regular-light adversary.
"""
from fractions import Fraction as F
import regular_model as M

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]

def explore(D, limit=3_000_000):
    starts = [(M.Robot(F(0), c1), M.Robot(F(1), c2)) for c1 in (0,1) for c2 in (0,1)]
    seen, order, edges = {}, [], []
    for rs in starts:
        k = M.norm_scaled(rs)
        if k not in seen:
            seen[k] = len(order); order.append((k, rs))
    qi = 0
    while qi < len(order):
        if len(order) > limit: return None, None
        k, rs = order[qi]; qi += 1
        out = []
        for i in (0, 1):
            for nxt in M.successors(D, rs, i):
                if M.gathered(nxt): continue
                nk = M.norm_scaled(nxt)
                if nk not in seen:
                    seen[nk] = len(order); order.append((nk, nxt))
                out.append((seen[nk], i))
        edges.append(out)
    return order, edges

def fair_cycles(order, edges):
    n = len(order); index=[None]*n; low=[0]*n; on=[False]*n; comp=[None]*n
    stack, res, idx, nc = [], [], [0], [0]
    for s in range(n):
        if index[s] is not None: continue
        work=[(s,0)]
        while work:
            v,pi = work[-1]
            if pi==0:
                index[v]=low[v]=idx[0]; idx[0]+=1; stack.append(v); on[v]=True
            rec=False
            for j in range(pi,len(edges[v])):
                w=edges[v][j][0]
                if index[w] is None:
                    work[-1]=(v,j+1); work.append((w,0)); rec=True; break
                elif on[w]: low[v]=min(low[v],index[w])
            if rec: continue
            if low[v]==index[v]:
                mem=[]
                while True:
                    w=stack.pop(); on[w]=False; comp[w]=nc[0]; mem.append(w)
                    if w==v: break
                labs={lab for m in mem for (w,lab) in edges[m] if comp[w]==nc[0]}
                if {0,1}<=labs: res.append(mem)
                nc[0]+=1
            work.pop()
            if work: low[work[-1][0]]=min(low[work[-1][0]],low[v])
    return res

if __name__ == '__main__':
    for name, colo in [("stay/keep", COLO),
                       ("all flip",  [[(1,M.S),(1,M.S)],[(0,M.S),(0,M.S)]])]:
        D = {True: colo, False: LAST}
        order, edges = explore(D)
        if order is None:
            print(f"co-located rules {name}: state space too large"); continue
        cyc = fair_cycles(order, edges)
        print(f"co-located rules {name:10s}: {len(order):6d} states, {len(cyc)} fair gather-free cycles"
              + ("   => GATHERS in this regime" if not cyc else "   => livelock"))
