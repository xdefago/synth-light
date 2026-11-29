#!/usr/bin/env python3
"""Fixed frames, three moves, tables with a trap: a cover by patterns.

`own_colour_search.py --sides --traps --classify` takes the tables with a trap one by one
and finds, for each, a theorem or a closed set of macro-steps. That stops at four bands:
with five there are 4 076 863 488 tables. But a refutation reads few entries of a table:

  * an endless simple run reads the entries of its nodes;
  * the keep-and-halve chain reads one entry;
  * the relay on one side reads the entries of that side;
  * a closed set is a cycle of macro-steps (`MStep`, `FRun`), and reads the entries that
    its steps consult.

Every table with the same entries is refuted by the same argument. So this script walks the
tables depth first, one band at a time, and each time it reaches a table that no earlier
refutation covers, it classifies that table and records the entries read, as a *pattern*.
Subtrees whose tables all extend a pattern are skipped. The walk ends with a list of
patterns that covers every table with a trap, and with the tables for which no refutation
was found, if any.

The search for a cycle is the one of the classifier (same steps, same choices of the
adversary's parameters, same order). When it fails, two more attempts are made: a finer
choice of the parameters (more values of theta, more coordinates at which a flight is
read), then longer flight runs.

`--verify N` draws, for each pattern, N random tables that agree with it and classifies
each of them from scratch.

Run:  python3 proof/trap_cover.py --m 2          # 29 patterns
      python3 proof/trap_cover.py --m 3          # 113 patterns, 3 seconds
      python3 proof/trap_cover.py --m 4          # 559 patterns, 30 seconds
      python3 proof/trap_cover.py --m 5          # 2336 patterns, 5 minutes
      python3 proof/trap_cover.py --m 4 --verify 5
"""
import argparse
import sys
import time
from fractions import Fraction as F

import fixed_unit_search as fus
import own_colour_search as ocs
from own_colour_search import W, B, S, H, O, LAM, THETAS


def cellof(m, z):
    return 2 * (fus.log2floor(abs(z)) % m) + (0 if z > 0 else 1)


# A finer choice of the adversary's parameters, tried when the one of the classifier fails.
FINE_THETAS = THETAS + [F(i, 16) for i in (1, 3, 5, 7, 9, 11, 13, 15)] + [F(1, 32), F(31, 32)]


def fine_reads(s, t, m):
    """more coordinates at which a flight is read than `ocs.flight_reads`"""
    lo, hi = min(s, t), max(s, t)
    out = {s + f * (t - s) for f in (F(0), F(1, 8), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4),
                                     F(7, 8), F(1))}
    j0 = fus.log2floor(max(abs(lo), abs(hi)))
    for sg in (1, -1):
        for j in range(j0, j0 - 2 * m - 2, -1):
            for r in (F(1), F(9, 8), F(5, 4), F(3, 2), F(7, 4), F(15, 8)):
                c = sg * r * fus.pow2(j)
                if lo <= c <= hi:
                    out.add(c)
    out.discard(0)
    return out


# ------------------------------------------------- refutations, with the entries they read
def simple_run(same, m):
    """a cycle of solo and sync steps (`classify_zone`), as the set of its entries"""
    nodes = [(k, b, sd) for k in (W, B) for b in range(m) for sd in (0, 1)]
    ent = lambda v: same[v[0]][2 * v[1] + v[2]]
    nxt = {}
    for v in nodes:
        k, b, sd = v
        nc, mv = ent(v)
        out = []
        if nc == k:
            if mv == S: out.append(v)
            if mv == H: out.append((k, (b - 1) % m, sd))
            if mv == O: out.append((k, b, 1 - sd))
        else:
            if mv == S: out.append((1 - k, b, sd))
            if mv == O: out.append((1 - k, b, 1 - sd))
        nxt[v] = out
    colour = {}
    for r in nodes:
        if r in colour:
            continue
        path, stack = [r], [(r, 0)]
        colour[r] = 1
        while stack:
            v, i = stack[-1]
            if i < len(nxt[v]):
                stack[-1] = (v, i + 1)
                w = nxt[v][i]
                if colour.get(w) == 1:
                    cyc = path[path.index(w):]
                    return frozenset((k, 2 * b + sd) for k, b, sd in cyc)
                if w not in colour:
                    colour[w] = 1
                    stack.append((w, 0))
                    path.append(w)
            else:
                colour[v] = 2
                stack.pop()
                path.pop()
    return None


def steps_with_support(same, m, k, y, depth, fine=False):
    """the macro-steps of `ocs.macro_steps` and `ocs.flight_steps` from [k, y], each with
    the set of entries (colour, cell) that it reads"""
    THETAS = FINE_THETAS if fine else ocs.THETAS
    reads = fine_reads if fine else ocs.flight_reads
    def ent(c, z):
        ce = cellof(m, z)
        nc, mv = same[c][ce]
        return nc == c, LAM[mv], (c, ce)
    out = []
    kp, lam, e0 = ent(k, y)
    nu, o = (k if kp else 1 - k), 1 - k
    if lam != F(1, 2):
        out.append((nu, (1 - 2 * lam) * y, {e0}))
    if kp and lam != 1:
        out.append((k, (1 - lam) * y, {e0}))
    if (not kp) and lam == F(1, 2):
        for th in THETAS:
            kp2, l2, e2 = ent(o, th * (y / 2))
            if kp2 and l2 != 0:
                out.append((o, -(l2 * (th * (y / 2))), {e0, e2}))
        kp1, l1, e1 = ent(o, y / 2)
        if (not kp1) and l1 != 1:
            kp2, l2, e2 = ent(k, (1 - l1) * (y / 2))
            if (not kp2) and l1 + (1 - l1) * l2 != 0:
                out.append((o, -((l1 + (1 - l1) * l2) * (y / 2)), {e0, e1, e2}))
    if lam == 1:
        c = o if not kp else k
        kp3, l3, e3 = ent(c, -y)
        if not kp3:
            for th in THETAS:
                kp2, l2, e2 = ent(c, -(th * y))
                if (not kp2) and l2 * th + l3 != 1:
                    out.append((1 - c, (l2 * th + l3 - 1) * y, {e0, e3, e2}))
    if kp:
        for th in THETAS:
            if th >= 1 - lam:
                kp2, l2, e2 = ent(k, th * y)
                if kp2 and 1 - lam - l2 * th != 0:
                    out.append((k, (1 - lam - l2 * th) * y, {e0, e2}))
    if lam != 0:
        for f in [F(0)] + THETAS:
            th = 1 - lam - f * lam
            if th != 0:
                kp2, l2, e2 = ent(nu, th * y)
                if kp2 and 1 - 2 * lam - l2 * th != 0:
                    out.append((nu, (1 - 2 * lam - l2 * th) * y, {e0, e2}))
    if depth:
        acc = {}

        def run(k, s, t, d, sup):
            if t != 0 and ((k, t) not in acc or len(sup) < len(acc[(k, t)])):
                acc[(k, t)] = sup
            if d == 0:
                return
            for c in reads(s, t, m):
                kpc, mu, ec = ent(k, c)
                if kpc:
                    run(k, s - mu * c, t - mu * c, d - 1, sup | {ec})
                elif t != 0:
                    kp3, l3, e3 = ent(k, t)
                    if not kp3:
                        if l3 != 0:
                            run(1 - k, t - mu * c, (1 - l3) * t - mu * c, d - 1, sup | {ec, e3})
                        if mu != 0:
                            run(1 - k, (1 - l3) * t, (1 - l3) * t - mu * c, d - 1, sup | {ec, e3})

        if lam != 0:
            run(nu, (1 - lam) * y, (1 - 2 * lam) * y, depth, frozenset({e0}))
            if kp:
                run(k, y, (1 - lam) * y, depth, frozenset({e0}))
        out += [(k2, t2, set(sup)) for (k2, t2), sup in acc.items()]
    return out


def cycle_support(same, m, cap, depth, fine=False):
    """a cycle of macro-steps, as the set of entries that its steps read; None if the
    search finds no cycle"""
    def norm(k, y):
        return k, y * fus.pow2(-m * (fus.log2floor(abs(y)) // m))
    index, order, adj = {}, [], []
    for k in (W, B):
        for y0 in (F(1), F(3, 2), F(5, 4), F(7, 4)):
            for sg in (1, -1):
                for b in range(m):
                    st = norm(k, sg * y0 * fus.pow2(b))
                    if st not in index:
                        index[st] = len(order); order.append(st); adj.append([])

    def cycle(n):
        colour = [0] * n
        for r in range(n):
            if colour[r]:
                continue
            path, stack = [], [(r, 0)]
            colour[r] = 1
            while stack:
                v, i = stack[-1]
                if i < len(adj[v]):
                    stack[-1] = (v, i + 1)
                    w, sup = adj[v][i]
                    if w >= n:
                        continue
                    if colour[w] == 1:
                        # the edges of the path from w to v, and the edge back to w
                        nodes = [x for x, _ in stack]
                        j = nodes.index(w)
                        sups = [e for e in path[j:]] + [sup]
                        return frozenset().union(*sups)
                    if colour[w] == 0:
                        colour[w] = 1
                        stack.append((w, 0))
                        path.append(sup)
                else:
                    colour[v] = 2
                    stack.pop()
                    if path:
                        path.pop()
        return None

    qi, look = 0, 8
    while qi < len(order) and len(order) <= cap:
        k, y = order[qi]
        for nk, ny, sup in steps_with_support(same, m, k, y, depth, fine):
            st = norm(nk, ny)
            j = index.get(st)
            if j is None:
                j = len(order); index[st] = j; order.append(st); adj.append([])
            adj[qi].append((j, frozenset(sup)))
        qi += 1
        if qi == look:
            c = cycle(qi)
            if c is not None:
                return c
            look *= 2
    return cycle(qi)


def refute(same, m):
    """(reason, entries read): a pattern that refutes every table with these entries"""
    sup = simple_run(same, m)
    if sup is not None:
        return 'endless simple run', sup
    for o in (W, B):
        for sd in (0, 1):
            if all(same[o][2 * b + sd] == (1 - o, S) and same[1 - o][2 * b + sd] == (o, H)
                   for b in range(m)):
                return 'relay on one side', frozenset((c, 2 * b + sd) for c in (W, B) for b in range(m))
    for k in (W, B):
        for c in range(2 * m):
            if same[k][c] == (k, H):
                return 'keep-and-halve chain on one side', frozenset({(k, c)})
    sup = cycle_support(same, m, 3000, 0)
    if sup is not None:
        return 'closed set of macro-steps', sup
    for depth in (1, 2, 3):
        sup = cycle_support(same, m, 1500, depth)
        if sup is not None:
            return f'closed set, flight runs with at most {depth} keeps or flips', sup
    # the classifier stops here; two more attempts
    for depth in (1, 2, 3):
        sup = cycle_support(same, m, 3000, depth, fine=True)
        if sup is not None:
            return f'closed set, flight runs with at most {depth} keeps or flips, finer parameters', sup
    for depth in (4, 5):
        sup = cycle_support(same, m, 1500, depth)
        if sup is not None:
            return f'closed set, flight runs with at most {depth} keeps or flips', sup
    return 'open', None


# ------------------------------------------------- the walk
def cover(m, limit=None, log=None):
    pos_band, neg_band = ocs.trap_bands()
    # variables: positive bands 0..m-1 (cells 2b), then negative bands 1..m-2 (cells 2b+1)
    var = [('p', b) for b in range(m)] + [('n', b) for b in range(1, m - 1)]
    dom = [pos_band] * m + [neg_band] * (m - 2)
    fixed = {(W, 1): (B, S), (B, 1): (W, H),
             (W, 2 * (m - 1) + 1): (B, O), (B, 2 * (m - 1) + 1): (W, O)}
    cell_var = {}
    for i, (kind, b) in enumerate(var):
        ce = 2 * b + (0 if kind == 'p' else 1)
        cell_var[ce] = i
    # a pattern is a dict {variable index: {colour: entry}}; it is stored under its deepest variable
    by_last = [[] for _ in var]
    patterns, reasons, opens = [], {}, []
    assign = [None] * len(var)

    def hit(i):
        """some pattern whose deepest variable is i matches the current assignment"""
        for pat in by_last[i]:
            ok = True
            for j, conds in pat.items():
                pair = assign[j]
                for c, e in conds.items():
                    if pair[c] != e:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return True
        return False

    def table():
        same = [[None] * (2 * m), [None] * (2 * m)]
        for (c, ce), e in fixed.items():
            same[c][ce] = e
        for i, (kind, b) in enumerate(var):
            ce = 2 * b + (0 if kind == 'p' else 1)
            same[W][ce], same[B][ce] = assign[i]
        return (tuple(same[W]), tuple(same[B]))

    t0 = time.time()
    always = [False]              # a pattern with no free entry: every table is covered
    covered_to = [None]           # the new pattern covers the current values of variables 0..d

    def walk(i):
        if always[0]:
            return
        if i == len(var):
            same = table()
            reason, sup = refute(same, m)
            if sup is None:
                opens.append(ocs.show(same, m))
                # block this single table
                sup = frozenset((c, ce) for c in (W, B) for ce in range(2 * m))
            pat = {}
            for (c, ce) in sup:
                if (c, ce) in fixed:
                    continue
                pat.setdefault(cell_var[ce], {})[c] = same[c][ce]
            reasons[reason] = reasons.get(reason, 0) + 1
            patterns.append((reason, pat))
            if log and len(patterns) % 500 == 0:
                print(f"  {len(patterns)} patterns, {len(opens)} open, {time.time() - t0:.0f}s",
                      file=log, flush=True)
            if not pat:
                always[0] = True
                return
            by_last[max(pat)].append(pat)
            covered_to[0] = max(pat)
            return
        for pair in dom[i]:
            assign[i] = pair
            if hit(i):
                continue
            walk(i + 1)
            if always[0] or (limit and len(patterns) >= limit):
                break
            if covered_to[0] is not None:
                if covered_to[0] < i:
                    break                 # the values of earlier variables are covered already
                covered_to[0] = None      # this value of variable i is covered: next value
        assign[i] = None

    walk(0)
    return patterns, reasons, opens, time.time() - t0


def verify(m, patterns, n, seed=1):
    """for each pattern, n random tables with a trap that agree with it: the pattern says
    that each of them is refuted; classify them one by one, from scratch"""
    import random
    rng = random.Random(seed)
    pos_band, neg_band = ocs.trap_bands()
    dom = [pos_band] * m + [neg_band] * (m - 2)
    bad = done = 0
    for reason, pat in patterns:
        if reason == 'open':
            continue
        for _ in range(n):
            choice = []
            for i, d in enumerate(dom):
                ok = [pair for pair in d
                      if all(pair[c] == e for c, e in pat.get(i, {}).items())]
                choice.append(rng.choice(ok))
            same = ocs.trap_table(m, choice[:m], choice[m:])
            done += 1
            if refute(same, m)[0] == 'open':
                bad += 1
                print("PATTERN FAILS on", ocs.show(same, m), "|", reason)
    return done, bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=3)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--verify', type=int, default=0)
    a = ap.parse_args()
    ocs.init(a.m, (S, H, O), True, True)
    patterns, reasons, opens, secs = cover(a.m, a.limit or None, sys.stderr)
    pos_band, neg_band = ocs.trap_bands()
    total = len(pos_band) ** a.m * len(neg_band) ** (a.m - 2)
    print(f"m={a.m}: {total} tables with a trap, covered by {len(patterns)} patterns ({secs:.0f}s)")
    for r, v in sorted(reasons.items(), key=lambda kv: -kv[1]):
        print(f"  {v:>7}  {r}")
    sizes = {}
    for _, pat in patterns:
        n = sum(len(c) for c in pat.values())
        sizes[n] = sizes.get(n, 0) + 1
    print("  free entries read by a pattern:", ', '.join(f"{n}: {v}" for n, v in sorted(sizes.items())))
    for t in opens:
        print("OPEN ", t)
    if a.verify:
        done, bad = verify(a.m, patterns, a.verify)
        print(f"  check: {done} random tables drawn from the patterns, {bad} not refuted")


if __name__ == '__main__':
    main()
