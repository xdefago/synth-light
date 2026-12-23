"""Validate an n-colour lasso certificate from first principles.

`proof/check_certificate.py` does this for the two-colour apart-rule-sets of
`paper/two-colour-impossibility.tex`.  This is the same checker generalised to
n colours, to atomic / regular / safe lights, and to Looks that are allowed to
be co-located (in which case the algorithm's own co-located rules fire and the
certificate refutes only that one algorithm, not a family).

It imports nothing from `proof/` and nothing from the Rust side.  It re-derives
the model from Section 2 of the paper -- the five-event cycle, the readable
colours, the readable positions, the three moves, rigid motion, `gathered` --
and replays each certificate event by event in exact rationals, re-checking
that

  1. every event is enabled and every observation is legal,
  2. no configuration reached is gathered,
  3. the loop closes up to an affine z -> alpha*z + beta with alpha != 0,
  4. each robot performs at least one EndMove on the loop,

and, additionally, that the rule the replay fires at each Look is the one the
certificate's own rule table gives, and that that table is the one the code
string denotes.  Conditions 3 and 4 are Lemma L2's hypotheses, condition 1-2
make the replay a legal gather-free execution, so a certificate that passes
exhibits a fair gather-free infinite execution: the algorithm does not solve
rendezvous.

Nothing here can establish the converse.  A certificate that fails to validate
means the producer is wrong; the absence of a certificate means nothing at all.

Usage:  python3 scripts/check_certificate_n.py <file.json> [--light regular]
        (the file is the JSON array `lasso_check ... list --certificate` prints)
"""
from fractions import Fraction as F
import json
import sys

L, BW, EW, BM, EM = 0, 1, 2, 3, 4
KIND = {'L': L, 'BW': BW, 'EW': EW, 'BM': BM, 'EM': EM}
STAY, TOHALF, TOOTHER = 0, 1, 2
MVDEC = {'S': STAY, 'H': TOHALF, 'O': TOOTHER}


class Bad(Exception):
    pass


class R:
    __slots__ = ('pos', 'col', 'phase', 'ncol', 'dest', 'land')

    def __init__(self, pos, col):
        self.pos, self.col, self.phase = pos, col, L
        self.ncol, self.dest, self.land = col, pos, pos

    def clone(self):
        r = R(self.pos, self.col)
        r.phase, r.ncol, r.dest, r.land = self.phase, self.ncol, self.dest, self.land
        return r

    def shape(self):
        return (self.col, self.phase, self.ncol)


def readable_colours(o, n, light):
    """Definition 2.3.  Outside the write window a Look reads the light
    truthfully.  Inside it -- o has done BeginWrite and not yet EndWrite, with a
    flip pending -- an atomic light still reads truthfully (it changes at the
    single instant EndWrite), a regular light may return the old or the new
    value, and a safe light may return anything."""
    if o.phase == EW and o.ncol != o.col:
        if light == 'regular':
            return {o.col, o.ncol}
        if light == 'safe':
            return set(range(n))
    return {o.col}


def readable_positions(o):
    """Definition 2.4: o's position, or -- between BeginMove and EndMove -- any
    point of the segment it is traversing."""
    if o.phase == EM and o.land != o.pos:
        lo, hi = (o.pos, o.land) if o.pos <= o.land else (o.land, o.pos)
        return ('seg', lo, hi)
    return ('pt', o.pos, o.pos)


def pending(r):
    if r.phase == L:
        return None
    return r.land if r.phase == EM else r.dest


def gathered(rs):
    """Definition 2.6, generous to the algorithm: a pending destination equal to
    the common point counts as no pending move."""
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(x in (None, p) for x in (pending(rs[0]), pending(rs[1])))


def apply_event(rec, rs, ev, n, light, colocated_seen):
    i = ev["r"]
    me, other = rs[i], rs[1 - i]
    k = KIND[ev["k"]]
    if me.phase != k:
        raise Bad(f"robot {i} is due to perform {me.phase}, not {k}")
    if k == L:
        if "c" not in ev or "p" not in ev:
            raise Bad("Look event carries no observation")
        c = ev["c"]
        p = F(ev["p"][0], ev["p"][1])
        if c not in readable_colours(other, n, light):
            raise Bad("the observed colour is not readable off the other light")
        kind, lo, hi = readable_positions(other)
        if kind == 'seg':
            if not (lo <= p <= hi):
                raise Bad("the observed position is not on the flight path")
        elif p != lo:
            raise Bad("the observed position is not where the other robot is")
        same = (p == me.pos)
        colocated_seen[0] |= same
        tbl = rec["same"] if same else rec["apart"]
        ncol, mv = tbl[me.col][c]
        if not (0 <= ncol < n) or mv not in (STAY, TOHALF, TOOTHER):
            raise Bad("malformed rule")
        me.ncol = ncol
        me.dest = (me.pos if mv == STAY else
                   ((me.pos + p) / 2 if mv == TOHALF else p))
        me.phase = BW
    elif k == BW:
        me.phase = EW
    elif k == EW:
        me.col = me.ncol
        me.phase = BM
    elif k == BM:
        me.land = me.dest                    # rigid motion: the move completes
        me.phase = EM
    else:
        me.pos = me.land
        me.phase = L
    if gathered(rs):
        raise Bad("the execution reaches rendezvous: not a livelock")


def affine_map(a, b):
    """the unique z -> alpha*z + beta carrying configuration a to b, or None"""
    for r, s in zip(a, b):
        if r.shape() != s.shape():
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


def tables_of_code(code, n):
    """re-derive (apart, same) from the code string, independently of the
    producer's own copy of them in the certificate"""
    gs, acts = code.split('__')
    apart = [[None] * n for _ in range(n)]
    same = [[None] * n for _ in range(n)]
    for g, a in zip(gs.split('_'), acts.split('_')):
        me, ot = int(g[0]), int(g[1])
        act = [int(a[1]), MVDEC[a[0]]]
        if len(g) == 2:                       # class L: one table for both
            apart[me][ot] = same[me][ot] = act
        elif g[2] == 's':
            same[me][ot] = act
        else:
            apart[me][ot] = act
    return apart, same


def check_one(rec, light):
    if "error" in rec:
        raise Bad(rec["error"])
    n = rec["n"]
    apart, same = tables_of_code(rec["code"], n)
    if [[list(x) for x in row] for row in rec["apart"]] != apart or \
       [[list(x) for x in row] for row in rec["same"]] != same:
        raise Bad("the certificate's rule tables are not the ones its code denotes")
    rs = tuple(R(F(rec["init"][r][0], rec["init"][r][1]), rec["init"][r][2])
               for r in (0, 1))
    if rs[0].col >= n or rs[1].col >= n:
        raise Bad("initial colour out of range")
    if gathered(rs):
        raise Bad("the initial configuration is already gathered")
    colocated = [False]
    for ev in rec["prefix"]:
        apply_event(rec, rs, ev, n, light, colocated)
    head = tuple(r.clone() for r in rs)
    moves = [0, 0]
    for ev in rec["loop"]:
        apply_event(rec, rs, ev, n, light, colocated)
        if KIND[ev["k"]] == EM:
            moves[ev["r"]] += 1
    m = affine_map(head, rs)
    if m is None:
        raise Bad("the loop does not close up to an affine map of the line")
    if min(moves) < 1:
        raise Bad(f"the loop is not fair: cycles completed {moves}")
    return len(rec["prefix"]), len(rec["loop"]), moves, m, colocated[0]


def main():
    path = sys.argv[1]
    light = sys.argv[sys.argv.index('--light') + 1] if '--light' in sys.argv \
        else 'regular'
    data = json.load(open(path))
    print(f"validating {path}   ({light} lights)\n")
    ok, bad, stats, coloc = 0, 0, [], 0
    for j, rec in enumerate(data):
        try:
            npre, nloop, moves, m, cl = check_one(rec, light)
        except Bad as e:
            bad += 1
            print(f"  record {j} ({rec.get('code', '?')}): FAILED -- {e}")
            continue
        ok += 1
        coloc += cl
        stats.append((npre, nloop, moves, m))
    print(f"  certificates validated : {ok} of {len(data)}   (failed: {bad})")
    if stats:
        loops = [s[1] for s in stats]
        print(f"  loop length            : min {min(loops)}, max {max(loops)}, "
              f"total {sum(loops)} events")
        print(f"  prefix length          : max {max(s[0] for s in stats)}")
        print(f"  using a co-located Look: {coloc}")
        print(f"  contracting loops      : "
              f"{sum(1 for s in stats if abs(s[3][0]) < 1)}")
    print()
    if bad == 0 and ok == len(data) and ok > 0:
        print("  ALL CHECKS PASSED -- every certificate replays to a fair,")
        print("  gather-free infinite execution, so none of these algorithms")
        print("  solves rendezvous.  (Silence about any other algorithm.)")
        return 0
    print("  CHECKS FAILED")
    return 1


if __name__ == '__main__':
    sys.exit(main())
