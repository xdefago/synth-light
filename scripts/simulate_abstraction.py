"""Replay an exact-model lasso certificate against the ABSTRACTION of
`src/bin/fast_check.rs`, and report the first transition the abstraction cannot
match.

For a PASS of `fast_check` to be a proof, its abstraction must SIMULATE the
exact model of Section 2 of `paper/two-colour-impossibility.tex`: every exact
transition must have a matching abstract one.  A certificate from
`src/bin/lasso_check.rs` is a concrete exact execution, so if the abstraction
certifies the algorithm it must fail to follow that execution somewhere.  This
script finds where.

It holds

  * a faithful Python port of `Checker::succs` and of the PASS/fail verdict
    (reachability + Tarjan, same acceptance condition).  The port is validated
    against the Rust binaries, not trusted: `variant="base"` reproduces
    `fast_check` and `variant="fix"` reproduces `fast_check_fix` -- measured
    agreement on 582 algorithms over the three light semantics;
  * the exact five-event replayer of `scripts/check_certificate_n.py`, in exact
    rationals, re-derived here rather than imported;
  * a subset construction over the simulation relation: carry the SET of
    abstract states compatible with the exact state, step both sides together,
    and stop at the first event where that set empties.  The relation is
    deliberately generous (MISS is compatible with any pending destination,
    NEAR and FAR are both compatible with "apart"), so an empty set is a
    certain missing transition, not an artefact of a tight relation.

The loop of a certificate closes only up to an affine z -> alpha*z + beta, so
later passes replay it with the observation points carried through that map.

Variants, as flags in the `variant` string:

  base         `fast_check.rs` as it stands
  fix          + `fast_check_fix.rs`: when the other robot is in flight, offer
               BOTH the apart and the co-located rule
  ..._stay     + a Look that observes the other AT one's own position computes
               one's own position as its destination, whatever the rule's move
               says, so its pending is STAY and not MISS
  ..._up       + at END_MOVE the other robot's stale destination may be exactly
               where the lander came to rest, so ToOther is a possible outcome
               for it.  `Robots.pml` only ever downgrades it to MISS.
  ..._em[:mos] + a MISS pending may itself land on the other robot (SAME)

Nothing here imports from the Rust side or from proof/.
"""
from fractions import Fraction as F
import json
import sys

# ---------------------------------------------------------------- abstraction

SAME, NEAR, FAR = 0, 1, 2
P_LOOK, P_BCOMP, P_ECOMP, P_BMOVE, P_EMOVE = 0, 1, 2, 3, 4
M_STAY, M_HALF, M_OTHER, M_MISS = 0, 1, 2, 3
POSN = ["SAME", "NEAR", "FAR"]
PHN = ["Look", "bCompute", "eCompute", "bMove", "eMove"]
PN = ["-", "ToHalf", "ToOther", "MISS"]

# ------------------------------------------------------------- exact replayer
# (same five-event cycle and conventions as scripts/check_certificate_n.py)
L, BW, EW, BM, EM = 0, 1, 2, 3, 4
KIND = {'L': L, 'BW': BW, 'EW': EW, 'BM': BM, 'EM': EM}
STAY, TOHALF, TOOTHER = 0, 1, 2
MVDEC = {'S': STAY, 'H': TOHALF, 'O': TOOTHER}


def tables_of_code(code, n):
    gs, acts = code.split('__')
    apart = [[None] * n for _ in range(n)]
    same = [[None] * n for _ in range(n)]
    for g, a in zip(gs.split('_'), acts.split('_')):
        me, ot = int(g[0]), int(g[1])
        act = (int(a[1]), MVDEC[a[0]])
        if len(g) == 2:
            apart[me][ot] = same[me][ot] = act
        elif g[2] == 's':
            same[me][ot] = act
        else:
            apart[me][ot] = act
    return apart, same


class Algo:
    def __init__(self, code, n):
        self.n = n
        self.apart, self.same = tables_of_code(code, n)
        self.code = code

    def get(self, sp, me, ot):
        """(new colour, move), as Algo::get(same_position, me, other)"""
        return (self.same if sp else self.apart)[me][ot]


class Abs:
    """the abstract system of fast_check.rs"""

    def __init__(self, n, light='regular', variant='base'):
        self.n = n
        self.light = light
        self.variant = variant
        self.rmul = 5 * n * n * 4

    # packed robot state ((phase*n+color)*n+ncol)*4+pend
    def mk(self, ph, c, nc, p):
        return ((ph * self.n + c) * self.n + nc) * 4 + p

    def un(self, r):
        n = self.n
        return (r // (n * n * 4), (r // (n * 4)) % n, (r // 4) % n, r % 4)

    def enc(self, pos, ra, rb):
        return (pos * self.rmul + ra) * self.rmul + rb

    def dec(self, s):
        return (s // self.rmul // self.rmul, (s // self.rmul) % self.rmul,
                s % self.rmul)

    def show(self, s):
        pos, ra, rb = self.dec(s)
        def one(r):
            ph, c, nc, p = self.un(r)
            col = f"{{{c}->{nc}}}" if (ph == P_ECOMP and nc != c) else f"{{{c}}}"
            return f"{col:<7} {PHN[ph]:<8} {PN[p]}"
        return f"{POSN[pos]:<4} | A: {one(ra)} | B: {one(rb)}"

    @staticmethod
    def end_move(pos, p, op):
        """Effect of END_MOVE -- a line-for-line port of fn end_move"""
        if pos == FAR:
            return (NEAR, M_MISS if op != M_STAY else op)
        if p == M_MISS:
            return (NEAR, M_MISS if op != M_STAY else op)
        if p == M_OTHER:
            return (SAME, M_MISS if (op != M_STAY and pos != SAME) else op)
        return (pos, {M_HALF: M_OTHER, M_STAY: M_STAY}.get(op, M_MISS))

    def em_ops(self, opend):
        """which pendings the other robot may have after a MISS lands on it;
        the variant name carries the letters: m=MISS, o=unchanged, s=STAY"""
        tag = self.variant.split(':')[1] if ':' in self.variant else 'mos'
        out = set()
        if 'm' in tag:
            out.add(M_MISS)
        if 'o' in tag:
            out.add(opend)
        if 's' in tag:
            out.add(M_STAY)
        return out

    def succs(self, a, s):
        """port of Checker::succs -- returns [(successor, label)], label 1 = A"""
        pos, ra, rb = self.dec(s)
        if pos == SAME and (ra % 4) == M_STAY and (rb % 4) == M_STAY:
            return []
        out = []
        for actor in (0, 1):
            me, ot = (ra, rb) if actor == 0 else (rb, ra)
            lab = 1 if actor == 0 else 2
            def push(me2, ot2, npos):
                out.append((self.enc(npos, me2, ot2) if actor == 0
                            else self.enc(npos, ot2, me2), lab))
            ph, mycol, myncol, mypend = self.un(me)
            oph, oc, on, opend = self.un(ot)
            if ph == P_LOOK:
                sp = pos == SAME
                other_moving = oph == P_EMOVE and opend != M_STAY
                other_computing = oph == P_ECOMP
                if not other_computing or self.light == 'atomic':
                    seen = [oc]
                elif self.light == 'regular':
                    seen = [oc] if on == oc else [oc, on]
                else:
                    seen = list(range(self.n))
                if self.variant == 'base':
                    sp_choices = [sp]
                else:                       # fast_check_fix.rs and beyond
                    sp_choices = [False, True] if other_moving else [sp]
                for spc in sp_choices:
                    for c in seen:
                        nc, mv = a.get(spc, mycol, c)
                        if spc and (not other_moving or 'stay' in self.variant):
                            # observing the other AT one's own position means the
                            # computed destination is one's own position, whatever
                            # the rule's move says
                            p = M_STAY
                        elif other_moving and mv in (M_HALF, M_OTHER):
                            p = M_MISS
                        else:
                            p = mv
                        push(self.mk(P_BCOMP, mycol, nc, p), ot, pos)
            elif ph == P_BCOMP:
                push(self.mk(P_ECOMP, mycol, myncol, mypend), ot, pos)
            elif ph == P_ECOMP:
                push(self.mk(P_BMOVE, myncol, myncol, mypend), ot, pos)
            elif ph == P_BMOVE:
                push(self.mk(P_EMOVE, mycol, myncol, mypend), ot, pos)
            else:
                if mypend != M_STAY:
                    outcomes = [self.end_move(pos, mypend, opend)]
                    if 'em' in self.variant and mypend == M_MISS and pos != SAME:
                        # a stale destination may be exactly where the other
                        # robot now stands: landing on it is a legal outcome
                        outcomes += [(SAME, q) for q in self.em_ops(opend)]
                    if 'up' in self.variant and opend != M_STAY:
                        # the lander may have landed exactly ON the other's
                        # stale destination, which makes that destination the
                        # lander's position: the other's pending is ToOther.
                        # END_MOVE in Robots.pml only ever downgrades to MISS.
                        base = self.end_move(pos, mypend, opend)
                        outcomes.append((base[0], M_OTHER))
                    for npos, nop in outcomes:
                        push(self.mk(P_LOOK, mycol, myncol, M_STAY),
                             ot - (ot % 4) + nop, npos)
                else:
                    push(self.mk(P_LOOK, mycol, myncol, M_STAY), ot, pos)
        return out

    def init_states(self, a):
        return [self.enc(pos, self.mk(P_LOOK, ca, ca, M_STAY),
                         self.mk(P_LOOK, cb, cb, M_STAY))
                for pos in (SAME, NEAR, FAR)
                for ca in range(self.n) for cb in range(self.n)]

    def check(self, a):
        """PASS iff no reachable SCC holds an A-edge, a B-edge and a non-SAME
        configuration -- the acceptance condition of Checker::bad_scc."""
        order, seen, queue = [], {}, []
        for s in self.init_states(a):
            if s not in seen:
                seen[s] = len(order); order.append(s); queue.append(s)
        edges = []
        qi = 0
        while qi < len(queue):
            s = queue[qi]; qi += 1
            si = seen[s]
            while len(edges) <= si:
                edges.append([])
            for w, lab in self.succs(a, s):
                if w not in seen:
                    seen[w] = len(order); order.append(w); queue.append(w)
                edges[si].append((seen[w], lab))
        while len(edges) < len(order):
            edges.append([])
        n = len(order)
        index = [-1] * n; low = [0] * n; onstk = [False] * n; comp = [-1] * n
        stack = []; nxt = [0]; ncomp = [0]
        for s0 in range(n):
            if index[s0] != -1:
                continue
            frames = [[s0, 0]]
            index[s0] = low[s0] = nxt[0]; nxt[0] += 1
            stack.append(s0); onstk[s0] = True
            while frames:
                v, i = frames[-1]
                if i < len(edges[v]):
                    w = edges[v][i][0]; frames[-1][1] += 1
                    if index[w] == -1:
                        index[w] = low[w] = nxt[0]; nxt[0] += 1
                        stack.append(w); onstk[w] = True
                        frames.append([w, 0])
                    elif onstk[w] and index[w] < low[v]:
                        low[v] = index[w]
                else:
                    frames.pop()
                    if frames and low[v] < low[frames[-1][0]]:
                        low[frames[-1][0]] = low[v]
                    if low[v] == index[v]:
                        cid = ncomp[0]; ncomp[0] += 1
                        members = []
                        while True:
                            w = stack.pop(); onstk[w] = False
                            comp[w] = cid; members.append(w)
                            if w == v:
                                break
                        ea = eb = bad = False
                        for m in members:
                            bad |= self.dec(order[m])[0] != SAME
                            for w, lab in edges[m]:
                                if comp[w] == cid:
                                    ea |= bool(lab & 1); eb |= bool(lab & 2)
                        if ea and eb and bad:
                            return False
        return True


# ----------------------------------------------------------- exact-model state

class R:
    __slots__ = ('pos', 'col', 'phase', 'ncol', 'dest', 'land')

    def __init__(self, pos, col):
        self.pos, self.col, self.phase = pos, col, L
        self.ncol, self.dest, self.land = col, pos, pos

    def clone(self):
        r = R(self.pos, self.col)
        r.phase, r.ncol, r.dest, r.land = self.phase, self.ncol, self.dest, self.land
        return r


def readable_colours(o, n, light):
    if o.phase == EW and o.ncol != o.col:
        if light == 'regular':
            return {o.col, o.ncol}
        if light == 'safe':
            return set(range(n))
    return {o.col}


def readable_positions(o):
    if o.phase == EM and o.land != o.pos:
        lo, hi = (o.pos, o.land) if o.pos <= o.land else (o.land, o.pos)
        return ('seg', lo, hi)
    return ('pt', o.pos, o.pos)


def pending(r):
    if r.phase == L:
        return None
    return r.land if r.phase == EM else r.dest


def apply_event(tabs, rs, ev, n, light):
    """one exact event; returns a short description of what it did"""
    apart, same = tabs
    i = ev["r"]
    me, other = rs[i], rs[1 - i]
    k = KIND[ev["k"]]
    assert me.phase == k, f"robot {i} due {me.phase}, event {k}"
    info = {}
    if k == L:
        c = ev["c"]
        p = F(ev["p"][0], ev["p"][1])
        assert c in readable_colours(other, n, light), "illegal colour read"
        kind, lo, hi = readable_positions(other)
        if kind == 'seg':
            assert lo <= p <= hi, "observed point off the flight path"
        else:
            assert p == lo, "observed point is not where the other is"
        sp = (p == me.pos)
        ncol, mv = (same if sp else apart)[me.col][c]
        me.ncol = ncol
        me.dest = (me.pos if mv == STAY else
                   ((me.pos + p) / 2 if mv == TOHALF else p))
        me.phase = BW
        info = dict(obs_point=p, obs_col=c, rule='same' if sp else 'apart',
                    mv=mv, ncol=ncol, dest=me.dest,
                    other_inflight=(kind == 'seg'))
    elif k == BW:
        me.phase = EW
    elif k == EW:
        me.col = me.ncol
        me.phase = BM
    elif k == BM:
        me.land = me.dest
        me.phase = EM
    else:
        me.pos = me.land
        me.phase = L
    return info


def exact_gathered(rs):
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(x in (None, p) for x in (pending(rs[0]), pending(rs[1])))


# -------------------------------------------------------- simulation relation

def pend_classes(me, other):
    """abstract pending values compatible with `me`'s exact pending destination.
    MISS is always allowed (it is the abstraction's "destination unrelated to
    either robot"), which only makes the tracer more generous."""
    if me.phase == L:
        return {M_STAY}
    d = pending(me)
    ok = {M_MISS}
    if d == me.pos:
        ok.add(M_STAY)
    if d == other.pos:
        ok.add(M_OTHER)
    if 2 * d == me.pos + other.pos:
        ok.add(M_HALF)
    return ok


def compat(ab, rs, s):
    """is abstract state `s` a legal abstraction of exact state `rs`?"""
    pos, ra, rb = ab.dec(s)
    if (pos == SAME) != (rs[0].pos == rs[1].pos):
        return False
    for r, packed, other in ((rs[0], ra, rs[1]), (rs[1], rb, rs[0])):
        ph, c, nc, p = ab.un(packed)
        if ph != r.phase or c != r.col or nc != r.ncol:
            return False
        if p not in pend_classes(r, other):
            return False
    return True


def compat_set(ab, rs, cand):
    return {s for s in cand if compat(ab, rs, s)}


def loop_passes(rec, n, light, nloops):
    """The certificate's loop closes only up to an affine z -> alpha*z + beta,
    so the recorded observation points are valid for the first pass only.  Pass
    k replays the loop with every point carried through phi^(k-1)."""
    tabs = tables_of_code(rec["code"], n)
    rs = tuple(R(F(rec["init"][r][0], rec["init"][r][1]), rec["init"][r][2])
               for r in (0, 1))
    for ev in rec["prefix"]:
        apply_event(tabs, rs, ev, n, light)
    head = tuple(r.clone() for r in rs)
    for ev in rec["loop"]:
        apply_event(tabs, rs, ev, n, light)
    xs = [x for r in head for x in (r.pos, r.dest, r.land)]
    ys = [y for r in rs for y in (r.pos, r.dest, r.land)]
    piv = next(i for i in range(len(xs)) if xs[i] != xs[0])
    alpha = (ys[piv] - ys[0]) / (xs[piv] - xs[0])
    beta = ys[0] - alpha * xs[0]
    assert alpha != 0 and all(y == alpha * x + beta for x, y in zip(xs, ys))
    out = []
    for k in range(nloops):
        for ev in rec["loop"]:
            if ev["k"] == 'L':
                p = F(ev["p"][0], ev["p"][1])
                for _ in range(k):
                    p = alpha * p + beta
                ev = dict(ev, p=[p.numerator, p.denominator])
            out.append(ev)
    return out


def trace(rec, light='regular', nloops=3, verbose=True, variant='base'):
    """replay the certificate against the abstraction.  Returns the index of
    the first event the abstraction cannot match, or None."""
    n = rec["n"]
    ab = Abs(n, light, variant)
    a = Algo(rec["code"], n)
    tabs = (a.apart, a.same)
    rs = tuple(R(F(rec["init"][r][0], rec["init"][r][1]), rec["init"][r][2])
               for r in (0, 1))
    # the abstract initial states compatible with the exact initial state
    S = compat_set(ab, rs, set(ab.init_states(a)))
    assert S, "no abstract initial state abstracts the exact initial state"
    events = list(rec["prefix"]) + loop_passes(rec, n, light, nloops)
    history = [(tuple(r.clone() for r in rs), set(S))]
    for idx, ev in enumerate(events):
        prev_rs = tuple(r.clone() for r in rs)
        prevS = set(S)
        info = apply_event(tabs, rs, ev, n, light)
        assert not exact_gathered(rs), "certificate reaches rendezvous"
        lab = 1 if ev["r"] == 0 else 2
        cand = {w for s in prevS for w, l in ab.succs(a, s) if l == lab}
        S = compat_set(ab, rs, cand)
        if not S:
            if verbose:
                report(ab, a, rec, idx, ev, info, prev_rs, prevS, rs, cand,
                       len(rec["prefix"]), len(rec["loop"]))
            return idx, prev_rs, prevS, ev, info, rs
        history.append((tuple(r.clone() for r in rs), set(S)))
    return None


def show_exact(rs):
    def one(r):
        ph = ["Look", "bCompute", "eCompute", "bMove", "eMove"][r.phase]
        col = f"{{{r.col}->{r.ncol}}}" if r.ncol != r.col else f"{{{r.col}}}"
        d = pending(r)
        return (f"x={str(r.pos):>7} {col:<8} {ph:<9} "
                f"dest={'-' if d is None else str(d)}")
    return f"A: {one(rs[0])}\n          B: {one(rs[1])}"


def why(ab, rs, s):
    pos, ra, rb = ab.dec(s)
    if (pos == SAME) != (rs[0].pos == rs[1].pos):
        return ("position class SAME" if pos == SAME else "position class apart") + \
            (" but the robots are apart" if pos == SAME else " but the robots coincide")
    for nm, r, packed, other in (("A", rs[0], ra, rs[1]), ("B", rs[1], rb, rs[0])):
        ph, c, nc, p = ab.un(packed)
        if ph != r.phase:
            return f"{nm} phase {PHN[ph]} vs exact {PHN[r.phase]}"
        if c != r.col or nc != r.ncol:
            return f"{nm} colour ({c},{nc}) vs exact ({r.col},{r.ncol})"
        cl = pend_classes(r, other)
        if p not in cl:
            d = pending(r)
            return (f"{nm} pending {PN[p]} but the exact destination is "
                    f"{d} with x_{nm}={r.pos}, x_other={other.pos} "
                    f"(compatible: {sorted(PN[q] for q in cl)})")
    return "?"


def report(ab, a, rec, idx, ev, info, prev_rs, prevS, rs, cand, npre, nloop):
    where = (f"prefix event {idx}" if idx < npre else
             f"loop event {(idx - npre) % nloop} of pass "
             f"{(idx - npre) // nloop + 1}")
    print(f"\n=== first unmatched transition: event #{idx} ({where}) ===")
    print(f"event     : robot {ev['r']} {ev['k']}" +
          (f"  observes colour {ev['c']} at x={F(*ev['p'])}" if ev['k'] == 'L' else ""))
    if info:
        print(f"            other robot in flight: {info['other_inflight']}; "
              f"fires the {info['rule'].upper()} rule "
              f"({['Stay','ToHalf','ToOther'][info['mv']]}, colour {info['ncol']}); "
              f"destination {info['dest']}")
    print(f"exact before: {show_exact(prev_rs)}")
    print(f"exact after : {show_exact(rs)}")
    print(f"abstract states compatible with the exact state before: {len(prevS)}")
    for s in sorted(prevS):
        print(f"    {ab.show(s)}")
    print(f"their successors for that actor: {len(cand)} -- none compatible:")
    for s in sorted(cand):
        print(f"    {ab.show(s)}")
        print(f"        rejected: {why(ab, rs, s)}")
