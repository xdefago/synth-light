"""Verify lemma L3 where it actually carries the argument.

L3 -- "total blindness" -- is the only one of the four reduction lemmas that is
specific to REGULAR lights: with two colours a flipping write publishes nothing,
so the adversary may schedule every Look inside the other's write window and
choose both readings.  It is also the lemma the whole atomic/regular separation
rests on:

    survivors of L1,L2,L4 (all valid for atomic lights)  : 61
    survivors of L1,L2,L3,L4 (regular lights)            : 34
    killed by L3 alone, i.e. alive under atomic lights   : 27

and the two apart-rule-sets that provably solve rendezvous under atomic lights
(162 full algorithms, per `fast_check full 2 --light atomic search`) are among
those 27.  So if L3 is unsound, a two-colour regular-lights algorithm lives in
this set.  Here each of the 27 is attacked directly, in the full model of
`flight_model.py` -- regular lights AND in-flight observation -- instead of
being taken on trust from L3's hand argument.

Soundness direction.  Every transition offered here is a legal transition of the
model, so a fair gather-free cycle FOUND is a genuine livelock and confirms L3's
verdict for that rule-set.  The converse does not hold: the flight segment is
sampled at seven points and the exploration is capped, so finding no cycle
proves nothing and merely flags the rule-set for closer work.

Two deliberate restrictions make a positive result as strong as possible:

  * no Look is ever co-located, so the four co-located rules are never
    consulted and the livelock holds for all 1296 fillings of them;
  * motion is rigid (every move completes), so the livelock needs no non-rigid
    slack and holds for every delta >= the span.

`flight_model.successors` is used verbatim for every phase but Look, whose
branch is re-written here only to drop the co-located readings.
"""
from fractions import Fraction as F
import itertools, sys
import flight_model as M
import two_colour_lemmas as L

S, H, O = M.S, M.H, M.O
DUMMY_COLO = [[(0, S), (0, S)], [(1, S), (1, S)]]      # never consulted


def succs(apart, rs, i):
    """legal successors of advancing robot i, with co-located Looks dropped"""
    me = rs[i]
    if me.phase != M.LOOK:
        return M.successors({True: DUMMY_COLO, False: apart}, rs, i, delta=None)
    out = []
    for seen_c in M.colours_seen(rs[1 - i]):
        for seen_p in M.places_seen(rs[1 - i]):
            if me.pos == seen_p:
                continue                                # would consult D[True]
            n = (rs[0].copy(), rs[1].copy())
            ncol, mv = apart[n[i].col][seen_c]
            n[i].ncol = ncol
            n[i].dest = (n[i].pos if mv == S else
                         ((n[i].pos + seen_p) / 2 if mv == H else seen_p))
            n[i].phase = M.BW
            out.append(n)
    return out


def explore(apart, limit):
    """reachable sub-graph from the four clean idle starts, up to `limit` states"""
    starts = [(M.Robot(F(0), c1), M.Robot(F(1), c2))
              for c1 in (0, 1) for c2 in (0, 1)]
    seen, order, edges = {}, [], []
    for rs in starts:
        k = M.norm_scaled(rs)
        if k not in seen:
            seen[k] = len(order); order.append(rs)
    qi, truncated = 0, False
    while qi < len(order):
        rs = order[qi]; qi += 1
        out = []
        for i in (0, 1):
            for nxt in succs(apart, rs, i):
                if M.gathered(nxt):
                    continue
                nk = M.norm_scaled(nxt)
                if nk not in seen:
                    if len(order) >= limit:
                        truncated = True
                        continue                        # drop the edge, keep going
                    seen[nk] = len(order); order.append(nxt)
                out.append((seen[nk], i))
        edges.append(out)
    return order, edges, truncated


def fair_sccs(edges):
    """Tarjan; keep the SCCs carrying an edge of each robot (fair + gather-free)"""
    n = len(edges)
    index = [None] * n; low = [0] * n; on = [False] * n; comp = [None] * n
    stack, res, ctr, nc = [], [], [0], [0]
    for s in range(n):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = ctr[0]; ctr[0] += 1
                stack.append(v); on[v] = True
            rec = False
            for j in range(pi, len(edges[v])):
                w = edges[v][j][0]
                if index[w] is None:
                    work[-1] = (v, j + 1); work.append((w, 0)); rec = True; break
                elif on[w]:
                    low[v] = min(low[v], index[w])
            if rec:
                continue
            if low[v] == index[v]:
                mem = []
                while True:
                    w = stack.pop(); on[w] = False; comp[w] = nc[0]; mem.append(w)
                    if w == v:
                        break
                labs = {l for m in mem for (w, l) in edges[m] if comp[w] == nc[0]}
                if {0, 1} <= labs:
                    res.append(mem)
                nc[0] += 1
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
    return res


def cycle_uses(apart, order, scc):
    """does a state of this SCC offer an ambiguous colour read / an in-flight read?"""
    mem = set(scc)
    amb = flight = False
    for v in mem:
        rs = order[v]
        for i in (0, 1):
            if rs[i].phase != M.LOOK:
                continue
            other = rs[1 - i]
            if len(M.colours_seen(other)) > 1:
                amb = True
            if other.phase == M.EM and other.land != other.pos:
                flight = True
    return amb, flight


MV = {S: 'S', H: 'H', O: 'O'}
fmt = lambda t: f"{MV[t[1]]}{t[0]}"


def residue_27():
    """apart-rule-sets killed by L3 alone -- alive under atomic lights"""
    acts = [(c, m) for m in (S, H, O) for c in (0, 1)]
    out = []
    for quad in itertools.product(acts, repeat=4):
        D = [[quad[0], quad[1]], [quad[2], quad[3]]]
        if L.L1(D) or L.L2(D) or L.L4(D):
            continue
        if L.L3(D):
            out.append(D)
    return out


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 120000
    only = None
    if len(sys.argv) > 2:
        only = set(int(x) for x in sys.argv[2].split(','))
    res = residue_27()
    print(f"{len(res)} apart-rule-sets killed by L3 alone "
          f"(alive under atomic lights)\n")
    print(f"state limit {limit} per rule-set; rigid motion; no co-located Look\n")
    print("     (W,W) (W,B) (B,W) (B,B)  atomic  states   fair cycles   uses")
    print("     " + "-" * 66)
    import subprocess
    atomic = atomic_winners()
    confirmed, open_ = [], []
    for k, D in enumerate(res):
        if only is not None and k not in only:
            continue
        order, edges, trunc = explore(D, limit)
        sccs = fair_sccs(edges)
        tag = "PASS" if tuple(map(tuple, map(tuple, D))) in atomic else "  . "
        if sccs:
            amb, fl = cycle_uses(D, order, max(sccs, key=len))
            uses = ",".join([x for x in (("ambig" if amb else None),
                                         ("flight" if fl else None)) if x]) or "none"
            verdict = f"{len(sccs):5d}"
            confirmed.append(k)
        else:
            uses = "-"
            verdict = "    0" + ("*" if trunc else "")
            open_.append(k)
        print(f"{k:3d}  {fmt(D[0][0]):5s} {fmt(D[0][1]):5s} {fmt(D[1][0]):5s} "
              f"{fmt(D[1][1]):5s}  {tag}  {len(order):6d}   {verdict}      {uses}")
    print()
    print(f"livelock found (L3's verdict confirmed constructively): "
          f"{len(confirmed)} of {len(res)}")
    print(f"no livelock found within the bound (INCONCLUSIVE)     : "
          f"{len(open_)} of {len(res)}   {open_}")
    print("\n* = exploration truncated at the state limit")


def atomic_winners():
    """the apart-parts that PASS `fast_check full 2 --light atomic search`"""
    dec = {'S': S, 'H': H, 'O': O}
    import subprocess, os
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    exe = os.path.join(root, 'target', 'release', 'fast_check')
    try:
        out = subprocess.run([exe, 'full', '2', '--light', 'atomic', 'search'],
                             capture_output=True, text=True, timeout=600).stdout
    except Exception:
        return set()
    w = set()
    for line in out.splitlines():
        if not line.startswith('SOLUTION'):
            continue
        f = line.split('__')[1].split('_')[4:8]
        g = lambda t: (int(t[1]), dec[t[0]])
        w.add(((g(f[0]), g(f[1])), (g(f[2]), g(f[3]))))
    return w


if __name__ == '__main__':
    main()
