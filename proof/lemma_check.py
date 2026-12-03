"""Machine check of the two lemmas of the hand proof.

Lemma A: from a clean mixed configuration the robots gather.
Lemma B: from a clean agreement they gather or reach a clean mixed one.

Exhaustive over the reachable state space below delta, with regular lights and
with Looks able to catch a robot in flight (sampled).
"""
from fractions import Fraction as F
import flight_model as M

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}

def clean(rs):
    return all(not (r.phase in (M.EW,) and r.ncol != r.col) for r in rs)

def mixed(rs):
    return rs[0].col != rs[1].col

def explore(starts, stop_on_clean_mixed, limit=400000):
    seen, order, edges = {}, [], []
    for rs in starts:
        k = M.norm_scaled(rs)
        if k not in seen:
            seen[k] = len(order); order.append((k, rs))
    qi = 0
    while qi < len(order):
        if len(order) > limit: return None, None
        k, rs = order[qi]; qi += 1
        if stop_on_clean_mixed and qi > 1 and clean(rs) and mixed(rs) \
           and all(r.phase == M.LOOK for r in rs):
            edges.append([]); continue          # reached the target: stop here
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

def fair_cycle(order, edges):
    n=len(order); idx=[None]*n; low=[0]*n; on=[False]*n; comp=[None]*n
    st,res,c,nc=[],[],[0],[0]
    for s in range(n):
        if idx[s] is not None: continue
        work=[(s,0)]
        while work:
            v,pi=work[-1]
            if pi==0: idx[v]=low[v]=c[0]; c[0]+=1; st.append(v); on[v]=True
            rec=False
            for j in range(pi,len(edges[v])):
                w=edges[v][j][0]
                if idx[w] is None: work[-1]=(v,j+1); work.append((w,0)); rec=True; break
                elif on[w]: low[v]=min(low[v],idx[w])
            if rec: continue
            if low[v]==idx[v]:
                mem=[]
                while True:
                    w=st.pop(); on[w]=False; comp[w]=nc[0]; mem.append(w)
                    if w==v: break
                labs={l for m in mem for (w,l) in edges[m] if comp[w]==nc[0]}
                if {0,1}<=labs: res.append(mem)
                nc[0]+=1
            work.pop()
            if work: low[work[-1][0]]=min(low[work[-1][0]],low[v])
    return res

if __name__ == '__main__':
    mk = lambda c1,c2: (M.Robot(F(0),c1), M.Robot(F(1),c2))
    print("Lemma A -- clean mixed configurations")
    o,e = explore([mk(0,1), mk(1,0)], False)
    print(f"   {len(o)} states, {len(fair_cycle(o,e))} fair gather-free cycles"
          + ("   => always gathers" if not fair_cycle(o,e) else "   => FAILS"))
    print("Lemma B -- clean agreements, stopping at a clean mixed configuration")
    o,e = explore([mk(0,0), mk(1,1)], True)
    if o is None:
        print("   the exploration does NOT close (> 400000 states)")
        print("   => Lemma B is not checkable this way -- and it is in fact FALSE:")
        print("      see HAND_PROOF.md section 6 and Theorem 1, whose blocks live")
        print("      in this very state space and never reach a clean mixed state.")
    else:
        print(f"   {len(o)} states, {len(fair_cycle(o,e))} fair gather-free cycles"
              + ("   => gathers or reaches clean mixed" if not fair_cycle(o,e) else "   => FAILS"))
