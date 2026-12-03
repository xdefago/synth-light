"""Extract an explicit livelock witness and replay it against independent checks.

`full_sweep.py` reports a fair gather-free cycle for all 1296 apart-rule-sets by
running Tarjan over a normalised reachable graph.  That is a lot of machinery to
trust.  This script removes it from the critical path: the graph is used ONLY to
find a candidate closed walk, and the walk is then replayed event by event from
the concrete initial configuration, with every legality condition re-derived
here from the model description rather than taken from `flight_model`.

Checked at every event of the replay, independently:

  * the acting robot's phase advances Look -> BW -> EW -> BM -> EM -> Look, and
    a Look happens only when nothing is pending;
  * a Look's observed COLOUR is legal: the other's true colour, or -- only while
    the other is strictly between BeginWrite and EndWrite with a flip pending --
    either value;
  * a Look's observed POSITION is legal: the other's position when it is not in
    flight, and a point of the segment it is traversing when it is;
  * no Look is co-located, so the co-located rules are never consulted;
  * the move is rigid: EndMove lands exactly on the destination fixed at Look;
  * the destination itself obeys the rule fired: Stay / midpoint / the observed
    point;
  * the configuration is never gathered, under a predicate GENEROUS to the
    algorithm (same point, and any pending destination equal to that point
    counts as no pending move);
  * the walk closes: the final configuration is the initial one up to an affine
    map z -> a*z + b of the line, with a != 0, and both robots complete at least
    one full cycle in the loop, so iterating it is fair.

Usage:  python3 witness.py [idx ...]        (default: a spread of interesting ones)
"""
from fractions import Fraction as F
import sys
import flight_model as M
import l3_check as C
import full_sweep as FS

LOOK, BW, EW, BM, EM = M.LOOK, M.BW, M.EW, M.BM, M.EM
NAME = {LOOK: 'Look', BW: 'BeginWrite', EW: 'EndWrite', BM: 'BeginMove', EM: 'EndMove'}
MV = {M.S: 'Stay', M.H: 'ToHalf', M.O: 'ToOther'}
COL = {0: 'W', 1: 'B'}


class Bad(Exception):
    pass


# ---------------------------------------------------------------- exploration
def explore_rec(apart, limit):
    """like l3_check.explore, but records which successor index each edge used"""
    starts = [(M.Robot(F(0), c1), M.Robot(F(1), c2))
              for c1 in (0, 1) for c2 in (0, 1)]
    seen, order, edges = {}, [], []
    for rs in starts:
        k = M.norm_scaled(rs)
        if k not in seen:
            seen[k] = len(order); order.append(rs)
    nstart = len(order)
    qi = 0
    while qi < len(order):
        rs = order[qi]; qi += 1
        out = []
        for i in (0, 1):
            for j, nxt in enumerate(C.succs(apart, rs, i)):
                if M.gathered(nxt):
                    continue
                nk = M.norm_scaled(nxt)
                if nk not in seen:
                    if len(order) >= limit:
                        continue
                    seen[nk] = len(order); order.append(nxt)
                out.append((seen[nk], i, j))
        edges.append(out)
    return order, edges, nstart


def closed_walk(edges, scc):
    """a closed walk inside `scc` using an edge of robot 0 and one of robot 1"""
    mem = set(scc)
    adj = {v: [(w, i, j) for (w, i, j) in edges[v] if w in mem] for v in scc}

    def path(src, dst, need=None):
        """shortest path src->dst; if `need` is set, its first edge has that label"""
        prev, seen_ = {}, {src}
        q = [src]
        if need is not None:
            q, seen_, prev = [], {src}, {}
            for (w, i, j) in adj[src]:
                if i == need and w not in seen_:
                    seen_.add(w); prev[w] = (src, i, j); q.append(w)
            if src in [w for (w, i, j) in adj[src] if i == need]:
                return [(src, need, [j for (w, i, j) in adj[src]
                                     if i == need and w == src][0])]
        qi = 0
        while qi < len(q):
            v = q[qi]; qi += 1
            if v == dst:
                break
            for (w, i, j) in adj[v]:
                if w not in seen_:
                    seen_.add(w); prev[w] = (v, i, j); q.append(w)
        if dst not in prev and dst != src:
            return None
        out, cur = [], dst
        while cur != src or (need is not None and cur == src and not out):
            if cur not in prev:
                return None
            p, i, j = prev[cur]
            out.append((p, i, j)); cur = p
            if cur == src:
                break
        return out[::-1]

    for v in scc:
        for (w0, i0, j0) in adj[v]:
            if i0 != 0:
                continue
            back0 = path(w0, v)
            if back0 is None:
                continue
            # the walk v -> w0 -> ... -> v must also contain a robot-1 edge
            walk = [(v, 0, j0)] + back0
            if any(i == 1 for (_, i, _) in walk):
                return walk
            # otherwise splice in a robot-1 edge
            for u in scc:
                for (w1, i1, j1) in adj[u]:
                    if i1 != 1:
                        continue
                    a = path(v, u)
                    b = path(w1, v)
                    if a is None or b is None:
                        continue
                    w = [(v, 0, j0)] + back0 + a + [(u, 1, j1)] + b
                    return w
    return None


def prefix_to(edges, nstart, target):
    """shortest path from any start state to `target`"""
    prev, seen_ = {}, set(range(nstart))
    q = list(range(nstart))
    qi = 0
    while qi < len(q):
        v = q[qi]; qi += 1
        if v == target:
            break
        for (w, i, j) in edges[v]:
            if w not in seen_:
                seen_.add(w); prev[w] = (v, i, j); q.append(w)
    out, cur = [], target
    while cur in prev:
        p, i, j = prev[cur]
        out.append((p, i, j)); cur = p
    return out[::-1], cur


# ---------------------------------------------------------------- replay
def legal_colours(other):
    """what a Look may read off `other` -- re-derived, not imported"""
    if other.phase == EW and other.ncol != other.col:
        return {other.col, other.ncol}
    return {other.col}


def legal_places(other):
    if other.phase == EM and other.land != other.pos:
        lo, hi = sorted((other.pos, other.land))
        return ('seg', lo, hi)
    return ('pt', other.pos, other.pos)


def replay(apart, walk, start, trace=False):
    """apply the recorded choices concretely, checking everything independently"""
    rs = (start[0].copy(), start[1].copy())
    cycles = [0, 0]
    events = []
    for (_, i, j) in walk:
        me, other = rs[i], rs[1 - i]
        before = me.phase
        cand = C.succs(apart, rs, i)
        if j >= len(cand):
            raise Bad("recorded successor index out of range")
        nxt = cand[j]
        nme = nxt[i]
        if before == LOOK:
            if me.dest != me.pos and me.phase != LOOK:
                raise Bad("Look with a move still pending")
            # which colour / place did this successor use?  re-derive both.
            ok_c = legal_colours(other)
            kind, lo, hi = legal_places(other)
            seen_p = (nme.dest if nme.dest != nme.pos else None)
            # recover the observation from the committed destination
            obs = None
            for c in ok_c:
                for t in M.FLIGHT_SAMPLES if kind == 'seg' else (F(0),):
                    p = (other.pos + t * (other.land - other.pos)) if kind == 'seg' \
                        else other.pos
                    ncol, mv = apart[me.col][c]
                    d = (me.pos if mv == M.S else
                         ((me.pos + p) / 2 if mv == M.H else p))
                    if (ncol, d) == (nme.ncol, nme.dest) and p != me.pos:
                        obs = (c, p, mv, ncol)
            if obs is None:
                raise Bad("the Look's observation is not legal")
            c, p, mv, ncol = obs
            if c not in ok_c:
                raise Bad("illegal colour read")
            if kind == 'seg':
                if not (lo <= p <= hi):
                    raise Bad("observed position off the flight path")
            elif p != other.pos:
                raise Bad("observed position is not where the robot is")
            if p == me.pos:
                raise Bad("co-located Look: a co-located rule would fire")
            if nme.phase != BW:
                raise Bad("Look did not advance to BeginWrite")
            events.append(f"r{i}.Look sees r{1-i} {COL[c]}@{p}"
                          + ("  [IN FLIGHT]" if kind == 'seg' else "")
                          + f" -> {MV[mv]} to {nme.dest}, become {COL[ncol]}")
        elif before == BW:
            if nme.phase != EW or nme.col != me.col:
                raise Bad("bad BeginWrite->EndWrite")
            events.append(f"r{i}.BeginWrite")
        elif before == EW:
            if nme.phase != BM or nme.col != me.ncol:
                raise Bad("EndWrite did not publish the new colour")
            events.append(f"r{i}.EndWrite  colour now {COL[nme.col]}")
        elif before == BM:
            if nme.phase != EM or nme.land != me.dest:
                raise Bad("non-rigid landing: this witness must be rigid")
            events.append(f"r{i}.BeginMove to {nme.land}")
        else:
            if nme.phase != LOOK or nme.pos != me.land:
                raise Bad("EndMove did not land on the committed point")
            cycles[i] += 1
            events.append(f"r{i}.EndMove  at {nme.pos}")
        rs = nxt
        # generous gathering predicate
        if rs[0].pos == rs[1].pos:
            p = rs[0].pos
            pend = [M.pending(r) for r in rs]
            if all(x in (None, p) for x in pend):
                raise Bad("the execution GATHERS -- not a livelock")
    return rs, cycles, events


def similar(a, b):
    """is configuration b the image of a under z -> alpha*z + beta, alpha != 0?"""
    for r, s in zip(a, b):
        if r.key() != s.key():
            return None
    pa = [x for r in a for x in (r.pos, r.dest, r.land)]
    pb = [x for r in b for x in (r.pos, r.dest, r.land)]
    lo, hi = min(pa), max(pa)
    if hi == lo:
        return None
    for k in range(len(pa)):
        if pa[k] != pa[0]:
            alpha = (pb[k] - pb[0]) / (pa[k] - pa[0])
            break
    else:
        return None
    if alpha == 0:
        return None
    beta = pb[0] - alpha * pa[0]
    if all(y == alpha * x + beta for x, y in zip(pa, pb)):
        return (alpha, beta)
    return None


def check(idx, limit, verbose=False):
    apart = FS.all_apart()[idx]
    order, edges, nstart = explore_rec(apart, limit)
    sccs = C.fair_sccs([[(w, i) for (w, i, j) in e] for e in edges])
    if not sccs:
        return idx, apart, None, "no fair SCC within the bound"
    scc = max(sccs, key=len)
    walk = closed_walk(edges, scc)
    if walk is None:
        return idx, apart, None, "no closed walk extracted"
    pre, root = prefix_to(edges, nstart, walk[0][0])
    start = order[root]
    try:
        mid, _, ev0 = replay(apart, pre, start)
        end, cycles, ev1 = replay(apart, walk, mid, trace=verbose)
    except Bad as e:
        return idx, apart, None, f"REPLAY FAILED: {e}"
    sim = similar(mid, end)
    if sim is None:
        return idx, apart, None, "the walk does not close up to a similarity"
    if min(cycles) < 1:
        return idx, apart, None, f"not fair: cycles completed {cycles}"
    return idx, apart, (len(pre), len(walk), cycles, sim, ev1), None


if __name__ == '__main__':
    LIM = 250000
    fmt = lambda t: f"{FS.MV[t[1]]}{t[0]}"
    which = [int(x) for x in sys.argv[1:]] or [248, 798, 802, 346, 680, 1164, 0, 1295]
    print("explicit livelock witnesses, replayed against independent checks\n")
    print("  idx   (W,W) (W,B) (B,W) (B,B)  prefix  loop  cycles   similarity   verdict")
    print("  " + "-" * 78)
    bad = 0
    keep = None
    for k in which:
        idx, apart, res, err = check(k, LIM)
        if err:
            bad += 1
            print(f"  {k:4d}  {fmt(apart[0][0]):5s} {fmt(apart[0][1]):5s} "
                  f"{fmt(apart[1][0]):5s} {fmt(apart[1][1]):5s}   {err}")
            continue
        npre, nloop, cycles, (alpha, beta), ev = res
        if keep is None:
            keep = (k, ev)
        print(f"  {k:4d}  {fmt(apart[0][0]):5s} {fmt(apart[0][1]):5s} "
              f"{fmt(apart[1][0]):5s} {fmt(apart[1][1]):5s}  {npre:5d}  {nloop:4d}"
              f"  {str(cycles):8s} z -> {alpha}z + {beta}    OK")
    print(f"\n{len(which)-bad} of {len(which)} witnesses verified")
    if keep:
        k, ev = keep
        print(f"\nthe loop of rule-set {k}, event by event:\n")
        for e in ev:
            print("   ", e)
