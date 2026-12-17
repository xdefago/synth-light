"""Independent exact-rational quotient search, for auditing lasso_check.

Shares NO code with src/bin/lasso_check.rs.  It uses proof/flight_model.py
verbatim (exact Fractions, five-event cycle, regular/atomic/safe reading rules,
seven-point flight sampling) and a DIFFERENT affine normal form:
flight_model.norm_scaled, which translates the minimum to 0 and divides by the
hull width, in exact rationals -- no integer x24 frame, no gcd, no coordinate
cap.  Two configurations get the same key iff they are positive-affine images of
one another, exactly the relation lasso_check's integer `normalise` is supposed
to implement.

Fairness is the same predicate as lasso_check's: an SCC carrying an EndMove edge
of robot 0 and an EndMove edge of robot 1.

Usage:  exact_audit.py <n_colours> <L|full> <atomic|regular|safe> <limit> < codes
"""
import sys, os
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'proof'))
import flight_model as M

S, H, O = M.S, M.H, M.O
MV = {'S': S, 'H': H, 'O': O}


def parse(code, n, class_l):
    """code -> D[same][me][other] = (ncol, mv)"""
    gs, acts = code.split('__')
    gs, acts = gs.split('_'), acts.split('_')
    D = {True: [[None] * n for _ in range(n)], False: [[None] * n for _ in range(n)]}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        mv, c = MV[a[0]], int(a[1])
        if class_l:
            D[True][me][ot] = (c, mv)
            D[False][me][ot] = (c, mv)
        else:
            D[g[2] == 's'][me][ot] = (c, mv)
    for sp in (True, False):
        for me in range(n):
            for ot in range(n):
                assert D[sp][me][ot] is not None, (code, sp, me, ot)
    return D


def colours_seen(r, n, light):
    """reading rule, re-derived here rather than taken from flight_model"""
    if r.phase == M.EW and r.ncol != r.col:
        if light == 'atomic':
            return (r.col,)
        if light == 'regular':
            return (r.col, r.ncol)
        return tuple(range(n))          # safe: any colour of the palette
    return (r.col,)


def succs(D, rs, i, n, light):
    """legal successors of advancing robot i by one event"""
    me = rs[i]
    if me.phase != M.LOOK:
        return M.successors(D, rs, i, delta=None)
    out = []
    for seen_c in colours_seen(rs[1 - i], n, light):
        for seen_p in M.places_seen(rs[1 - i]):
            nxt = (rs[0].copy(), rs[1].copy())
            same = nxt[i].pos == seen_p
            ncol, mv = D[same][nxt[i].col][seen_c]
            nxt[i].ncol = ncol
            nxt[i].dest = (nxt[i].pos if mv == S else
                           ((nxt[i].pos + seen_p) / 2 if mv == H else seen_p))
            nxt[i].phase = M.BW
            out.append(nxt)
    return out


def explore(D, n, light, limit):
    """breadth-first reachable quotient, edges labelled (target, robot, is_em)"""
    starts = [(M.Robot(F(0), c1), M.Robot(F(1), c2))
              for c1 in range(n) for c2 in range(n)]
    seen, order, edges = {}, [], []
    for rs in starts:
        if M.gathered(rs):
            continue
        k = M.norm_scaled(rs)
        if k not in seen:
            seen[k] = len(order)
            order.append(rs)
    qi, truncated = 0, False
    while qi < len(order):
        rs = order[qi]
        qi += 1
        out = []
        for i in (0, 1):
            is_em = rs[i].phase == M.EM
            for nxt in succs(D, rs, i, n, light):
                if M.gathered(nxt):
                    continue
                nk = M.norm_scaled(nxt)
                if nk not in seen:
                    if len(order) >= limit:
                        truncated = True
                        continue
                    seen[nk] = len(order)
                    order.append(nxt)
                out.append((seen[nk], i, is_em))
        edges.append(out)
    return order, edges, truncated


def fair_scc(edges):
    """Tarjan; True iff some SCC carries an EndMove edge of each robot"""
    nn = len(edges)
    index = [None] * nn
    low = [0] * nn
    on = [False] * nn
    comp = [None] * nn
    stack, ctr, nc = [], [0], [0]
    for s in range(nn):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = ctr[0]
                ctr[0] += 1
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
                cid = nc[0]
                nc[0] += 1
                ea = eb = False
                for m in mem:
                    for (w, r, em) in edges[m]:
                        if em and comp[w] == cid:
                            if r == 0:
                                ea = True
                            else:
                                eb = True
                if ea and eb:
                    return True
            work.pop()
            if work:
                pv = work[-1][0]
                low[pv] = min(low[pv], low[v])
    return False


def fair_scc_comp(edges):
    """as fair_scc, but return (component id, comp array) of a fair SCC"""
    nn = len(edges)
    index = [None] * nn
    low = [0] * nn
    on = [False] * nn
    comp = [None] * nn
    stack, ctr, nc = [], [0], [0]
    for s in range(nn):
        if index[s] is not None:
            continue
        work = [(s, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = ctr[0]
                ctr[0] += 1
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
                cid = nc[0]
                nc[0] += 1
                ea = eb = False
                for m in mem:
                    for (w, r, em) in edges[m]:
                        if em and comp[w] == cid:
                            if r == 0:
                                ea = True
                            else:
                                eb = True
                if ea and eb:
                    return cid, comp
            work.pop()
            if work:
                pv = work[-1][0]
                low[pv] = min(low[pv], low[v])
    return None


def _bfs_to(edges, comp, cid, frm, goal):
    prev, q, seen = {}, [frm], {frm}
    while q:
        v = q.pop(0)
        for e in edges[v]:
            w = e[0]
            if comp[w] != cid:
                continue
            if goal(e):
                path = [(w, e[1])]
                c = v
                while c in prev:
                    p, pr = prev[c]
                    path.append((c, pr))
                    c = p
                path.reverse()
                return path
            if w in seen:
                continue
            seen.add(w)
            prev[w] = (v, e[1])
            q.append(w)
    return None


def verify_loop(D, n, light, order, edges, cid, comp):
    """extract a concrete closed walk and check every condition Lemma L2 needs"""
    start = next(v for v in range(len(edges)) if comp[v] == cid)
    walk, at = [], start
    for want in (0, 1):
        seg = _bfs_to(edges, comp, cid, at, lambda e: e[2] and e[1] == want)
        if seg is None:
            return None, 'no EndMove of robot %d reachable inside the SCC' % want
        walk += seg
        at = seg[-1][0]
    if at != start:
        seg = _bfs_to(edges, comp, cid, at, lambda e: e[0] == start)
        if seg is None:
            return None, 'cannot return to the start of the walk'
        walk += seg
    # replay concretely, in exact rationals, from the representative of `start`
    rs = tuple(r.copy() for r in order[start])
    head = tuple(r.copy() for r in rs)
    ev_count = [0, 0]
    phases = [set(), set()]
    for (tgt, who) in walk:
        was = rs[who].phase
        cands = [x for x in succs(D, rs, who, n, light)
                 if not M.gathered(x) and M.norm_scaled(x) == M.norm_scaled(order[tgt])]
        if not cands:
            return None, 'the quotient edge does not lift to a concrete transition'
        rs = cands[0]
        ev_count[who] += 1
        phases[who].add(was)
    m = affine_close(head, rs)
    if m is None:
        return None, 'the closed walk does not close up to an affine map'
    if min(ev_count) < 5 or len(phases[0]) < 5 or len(phases[1]) < 5:
        return None, f'the walk is not a full cycle for both robots: {ev_count} {[len(p) for p in phases]}'
    return (len(walk), m, ev_count), None


def affine_close(a, b):
    if tuple((r.col, r.phase, r.ncol) for r in a) != tuple((r.col, r.phase, r.ncol) for r in b):
        return None
    xs = [x for r in a for x in (r.pos, r.dest, r.land)]
    ys = [y for r in b for y in (r.pos, r.dest, r.land)]
    piv = next((i for i in range(len(xs)) if xs[i] != xs[0]), None)
    if piv is None:
        return None
    alpha = (ys[piv] - ys[0]) / (xs[piv] - xs[0])
    if alpha == 0:
        return None
    beta = ys[0] - alpha * xs[0]
    if any(y != alpha * x + beta for x, y in zip(xs, ys)):
        return None
    return alpha, beta


def main_verify():
    n = int(sys.argv[2])
    class_l = sys.argv[3] == 'L'
    light = sys.argv[4]
    limit = int(sys.argv[5])
    for line in sys.stdin:
        code = line.strip()
        if not code or code.startswith('#'):
            continue
        D = parse(code, n, class_l)
        order, edges, trunc = explore(D, n, light, limit)
        hit = fair_scc_comp(edges)
        if hit is None:
            print(f"NO-LOOP    trunc={int(trunc)} states={len(order)} {code}", flush=True)
            continue
        cid, comp = hit
        res, err = verify_loop(D, n, light, order, edges, cid, comp)
        if err:
            print(f"BAD        {err} {code}", flush=True)
        else:
            nw, (al, be), ec = res
            print(f"VERIFIED   walk={nw} alpha={al} events={ec} {code}", flush=True)


def main():
    if sys.argv[1] == 'verify':
        return main_verify()
    n = int(sys.argv[1])
    class_l = sys.argv[2] == 'L'
    light = sys.argv[3]
    limit = int(sys.argv[4])
    for line in sys.stdin:
        code = line.strip()
        if not code or code.startswith('#'):
            continue
        D = parse(code, n, class_l)
        order, edges, trunc = explore(D, n, light, limit)
        hit = fair_scc(edges)
        print(f"{'LIVELOCK' if hit else 'UNKNOWN':<9} "
              f"states={len(order):<7} trunc={int(trunc)} {code}", flush=True)


if __name__ == '__main__':
    main()
