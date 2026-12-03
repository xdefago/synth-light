"""Audit lasso_check's exact-FSYNC and exact-SSYNC filters against the exact model.

`fsync_livelock` / `ssync_livelock` in src/bin/lasso_check.rs throw positions
away entirely and reason on an n^2-state colour graph, justified by a hand
argument in the comments: "the configuration is again two distinct points, i.e.
0 and 1 up to an affine map", and "every round gives each robot a full cycle".

Here that is not assumed.  For every algorithm the filter calls a livelock, the
corresponding synchronous schedule is REPLAYED in proof/flight_model.py with
exact Fractions, and the three things the pumping lemma actually needs are
checked on the replay:

    (a) no configuration along the execution is gathered
        -- checked after EVERY event, including the transient co-locations
           between the two EndMoves of a round;
    (b) the execution returns to an affine image z -> alpha*z + beta of an
        earlier configuration, with alpha != 0 (non-degenerate);
    (c) each robot performs at least one EndMove in the loop, i.e. a full cycle.

Usage:  sync_audit.py <n> <L|full> <fsync|ssync> < codes
"""
import sys, os, itertools
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'proof'))
import flight_model as M

S, H, O = M.S, M.H, M.O
MV = {'S': S, 'H': H, 'O': O}


def parse(code, n, class_l):
    gs, acts = code.split('__')
    gs, acts = gs.split('_'), acts.split('_')
    D = {True: [[None] * n for _ in range(n)], False: [[None] * n for _ in range(n)]}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        mv, c = MV[a[0]], int(a[1])
        if class_l:
            D[True][me][ot] = D[False][me][ot] = (c, mv)
        else:
            D[g[2] == 's'][me][ot] = (c, mv)
    return D


def step(D, rs, i, trace):
    """advance robot i by one event; the schedule is built so this is unique"""
    out = M.successors(D, rs, i, delta=None)
    if len(out) != 1:
        raise AssertionError(f"synchronous event is not deterministic: {len(out)} successors")
    nxt = out[0]
    if M.gathered(nxt):
        raise Gathered()
    trace.append(nxt)
    return nxt


class Gathered(Exception):
    pass


def round_fsync(D, rs, trace):
    """one fully synchronous round: both Look, both write, both move"""
    ems = [0, 0]
    for ev in range(5):
        for i in (0, 1):
            was_em = rs[i].phase == M.EM
            rs = step(D, rs, i, trace)
            if was_em:
                ems[i] += 1
    return rs, ems


def round_ssync(D, rs, who, trace):
    """one SSYNC round activating the robots in `who` (a tuple)"""
    ems = [0, 0]
    for ev in range(5):
        for i in who:
            was_em = rs[i].phase == M.EM
            rs = step(D, rs, i, trace)
            if was_em:
                ems[i] += 1
    return rs, ems


def shape(rs):
    return tuple((r.col, r.phase, r.ncol) for r in rs)


def affine_map(a, b):
    """the unique z -> alpha*z + beta carrying a to b, alpha != 0, or None"""
    if shape(a) != shape(b):
        return None
    xs = [x for r in a for x in (r.pos, r.dest, r.land)]
    ys = [y for r in b for y in (r.pos, r.dest, r.land)]
    piv = next((i for i in range(len(xs)) if xs[i] != xs[0]), None)
    if piv is None:
        return None                      # degenerate: zero-width hull
    alpha = (ys[piv] - ys[0]) / (xs[piv] - xs[0])
    if alpha == 0:
        return None
    beta = ys[0] - alpha * xs[0]
    if any(y != alpha * x + beta for x, y in zip(xs, ys)):
        return None
    return alpha, beta


def audit_fsync(D, n):
    """replay every colour start; return (ok, detail) -- ok means some start
    gives a genuine fair gather-free affine loop"""
    for c1 in range(n):
        for c2 in range(n):
            rs = (M.Robot(F(0), c1), M.Robot(F(1), c2))
            if M.gathered(rs):
                continue
            hist = [tuple(r.copy() for r in rs)]
            ems_hist = [[0, 0]]
            ok = True
            try:
                for _ in range(2 * n * n + 2):
                    rs, ems = round_fsync(D, rs, [])
                    hist.append(tuple(r.copy() for r in rs))
                    ems_hist.append(ems)
            except Gathered:
                ok = False
            if not ok:
                continue
            # find a repeat up to affine equivalence
            for i in range(len(hist)):
                for j in range(i + 1, len(hist)):
                    m = affine_map(hist[i], hist[j])
                    if m is None:
                        continue
                    tot = [sum(e[k] for e in ems_hist[i + 1:j + 1]) for k in (0, 1)]
                    if min(tot) >= 1:
                        return True, (c1, c2, i, j, m[0], tot)
            return False, ('gather-free but no fair affine repeat', c1, c2)
    return False, ('every colour start gathers',)


def audit_ssync(D, n, limit=20000):
    """exact-rational quotient over SSYNC ROUND boundaries.

    Nodes are round-boundary configurations (both robots idle) modulo the affine
    group, keyed by flight_model.norm_scaled; an edge is one round activating
    {a}, {b} or {a,b}, replayed event by event with `gathered` checked after
    every single event.  A fair SCC is one carrying an activation of each robot.
    The concrete loop is then extracted and its affine closure verified with
    alpha != 0 and an EndMove of each robot."""
    seen, order, edges = {}, [], []
    for c1 in range(n):
        for c2 in range(n):
            rs = (M.Robot(F(0), c1), M.Robot(F(1), c2))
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
        for who in ((0,), (1,), (0, 1)):
            try:
                nxt, ems = round_ssync(D, tuple(r.copy() for r in rs), who, [])
            except Gathered:
                continue
            k = M.norm_scaled(nxt)
            if k not in seen:
                if len(order) >= limit:
                    truncated = True
                    continue
                seen[k] = len(order)
                order.append(nxt)
            out.append((seen[k], who, ems))
        edges.append(out)
    hit = _fair_round_scc(edges)
    if hit is None:
        return False, ('no fair gather-free SSYNC loop', f'states={len(order)}',
                       f'trunc={int(truncated)}')
    # extract a concrete loop inside the component and verify it exactly
    cid, comp = hit
    members = [v for v in range(len(edges)) if comp[v] == cid]
    loop = _extract_loop(edges, comp, cid, members[0])
    if loop is None:
        return False, ('fair SCC found but no concrete loop extracted',)
    rs = tuple(r.copy() for r in order[members[0]])
    head = tuple(r.copy() for r in rs)
    tot = [0, 0]
    for who in loop:
        rs, ems = round_ssync(D, tuple(r.copy() for r in rs), who, [])
        tot[0] += ems[0]
        tot[1] += ems[1]
    m = affine_map(head, rs)
    if m is None:
        return False, ('the extracted loop does not close up to an affine map',)
    if min(tot) < 1:
        return False, ('the extracted loop is not fair', tot)
    return True, (f'loop={len(loop)} rounds', f'alpha={m[0]}', f'endmoves={tot}')


def _fair_round_scc(edges):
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
                for mm in mem:
                    for (w, who, ems) in edges[mm]:
                        if comp[w] == cid:
                            ea |= ems[0] > 0
                            eb |= ems[1] > 0
                if ea and eb:
                    return cid, comp
            work.pop()
            if work:
                pv = work[-1][0]
                low[pv] = min(low[pv], low[v])
    return None


def _extract_loop(edges, comp, cid, start):
    """a closed walk from `start` through an activation of each robot"""
    walk = []
    at = start
    for want in (0, 1):
        seg = _bfs(edges, comp, cid, at, lambda e: e[2][want] > 0)
        if seg is None:
            return None
        walk += [w for (_, w) in seg]
        at = seg[-1][0]
    if at != start:
        seg = _bfs(edges, comp, cid, at, lambda e: e[0] == start)
        if seg is None:
            return None
        walk += [w for (_, w) in seg]
    return walk


def _bfs(edges, comp, cid, frm, goal):
    prev = {}
    q = [frm]
    seen = {frm}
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
                    p, pw = prev[c]
                    path.append((c, pw))
                    c = p
                path.reverse()
                return path
            if w in seen:
                continue
            seen.add(w)
            prev[w] = (v, e[1])
            q.append(w)
    return None


def main():
    n = int(sys.argv[1])
    class_l = sys.argv[2] == 'L'
    mode = sys.argv[3]
    for line in sys.stdin:
        code = line.strip()
        if not code or code.startswith('#'):
            continue
        D = parse(code, n, class_l)
        if mode == 'fsync':
            ok, detail = audit_fsync(D, n)
        else:
            ok, detail = audit_ssync(D, n)
        print(f"{'CONFIRMED' if ok else 'NOT-CONFIRMED':<14} {detail} {code}", flush=True)


if __name__ == '__main__':
    main()
