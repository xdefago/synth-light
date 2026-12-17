"""Validate proof/certificate.json from first principles.

This file imports NOTHING from the rest of `proof/`.  It reads the certificate
and re-derives the whole model -- the five-event cycle, the regular-light
reading rule, the in-flight reading rule, the three moves, rigid motion and the
rendezvous predicate -- from the description in the paper.  If it prints
ALL CHECKS PASSED then, subject to that model being the intended one, no
two-colour algorithm solves rendezvous of two robots in ASYNC with regular
lights.

It is deliberately written as a checker a formal development can mirror: every
step is decidable rational arithmetic, there is no search, and no real numbers
are needed -- the observed positions are given explicitly in the certificate and
only have to be shown to lie on the relevant segment.

Run:  python3 check_certificate.py [certificate.json]
"""
from fractions import Fraction as F
import json, sys, os, itertools

# phases: the event the robot will perform next
L, BW, EW, BM, EM = 0, 1, 2, 3, 4
KIND = {'L': L, 'BW': BW, 'EW': EW, 'BM': BM, 'EM': EM}
STAY, TOHALF, TOOTHER = 0, 1, 2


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


def readable_colours(o):
    """a Look reads o's light truthfully, except between BeginWrite and EndWrite
    with a flip pending, where either value may come back (regular lights)"""
    if o.phase == EW and o.ncol != o.col:
        return {o.col, o.ncol}
    return {o.col}


def readable_positions(o):
    """where a Look may find o: its position, or -- between BeginMove and
    EndMove -- any point of the segment it is traversing"""
    if o.phase == EM and o.land != o.pos:
        lo, hi = (o.pos, o.land) if o.pos <= o.land else (o.land, o.pos)
        return ('seg', lo, hi)
    return ('pt', o.pos, o.pos)


def pending(r):
    if r.phase == L:
        return None
    return r.land if r.phase == EM else r.dest


def gathered(rs):
    """generous to the algorithm: a pending destination equal to the common
    point counts as no pending move"""
    if rs[0].pos != rs[1].pos:
        return False
    p = rs[0].pos
    return all(x in (None, p) for x in (pending(rs[0]), pending(rs[1])))


def apply_event(apart, rs, ev):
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
        if c not in readable_colours(other):
            raise Bad("the observed colour is not readable off the other light")
        kind, lo, hi = readable_positions(other)
        if kind == 'seg':
            if not (lo <= p <= hi):
                raise Bad("the observed position is not on the flight path")
        elif p != lo:
            raise Bad("the observed position is not where the other robot is")
        if p == me.pos:
            raise Bad("co-located Look: a co-located rule would fire")
        ncol, mv = apart[me.col][c]
        if ncol not in (0, 1) or mv not in (STAY, TOHALF, TOOTHER):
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
        return None                       # degenerate: every point coincides
    alpha = (ys[piv] - ys[0]) / (xs[piv] - xs[0])
    if alpha == 0:
        return None
    beta = ys[0] - alpha * xs[0]
    if any(y != alpha * x + beta for x, y in zip(xs, ys)):
        return None
    return alpha, beta


def check_one(rec):
    if "error" in rec:
        raise Bad(rec["error"])
    apart = [[tuple(rec["apart"][a][b]) for b in (0, 1)] for a in (0, 1)]
    rs = tuple(R(F(rec["init"][r][0], rec["init"][r][1]), rec["init"][r][2])
               for r in (0, 1))
    if gathered(rs):
        raise Bad("the initial configuration is already gathered")
    for ev in rec["prefix"]:
        apply_event(apart, rs, ev)
    head = tuple(r.clone() for r in rs)
    moves = [0, 0]
    for ev in rec["loop"]:
        apply_event(apart, rs, ev)
        if KIND[ev["k"]] == EM:
            moves[ev["r"]] += 1
    m = affine_map(head, rs)
    if m is None:
        raise Bad("the loop does not close up to an affine map of the line")
    if min(moves) < 1:
        raise Bad(f"the loop is not fair: cycles completed {moves}")
    return apart, len(rec["prefix"]), len(rec["loop"]), moves, m


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), 'certificate.json')
    data = json.load(open(path))
    print(f"validating {path}\n")
    seen, stats, bad = set(), [], 0
    for rec in data:
        try:
            apart, npre, nloop, moves, m = check_one(rec)
        except Bad as e:
            bad += 1
            print(f"  rule-set {rec['idx']}: FAILED -- {e}")
            continue
        seen.add(tuple(tuple(apart[a][b]) for a in (0, 1) for b in (0, 1)))
        stats.append((npre, nloop, moves, m))
    # completeness: the certificate must cover EVERY apart-rule-set
    acts = [(c, mv) for mv in (STAY, TOHALF, TOOTHER) for c in (0, 1)]
    universe = {tuple(q) for q in itertools.product(acts, repeat=4)}
    missing = universe - seen
    print(f"  certificates validated      : {len(stats)} of {len(data)}"
          f"   (failed: {bad})")
    print(f"  distinct apart-rule-sets    : {len(seen)} of {len(universe)}")
    print(f"  apart-rule-sets NOT covered : {len(missing)}")
    if stats:
        loops = [s[1] for s in stats]
        print(f"  loop length                 : min {min(loops)}, "
              f"max {max(loops)}, total {sum(loops)} events")
        print(f"  prefix length               : max {max(s[0] for s in stats)}")
        ratios = {}
        for _, _, _, (a, b) in stats:
            ratios[abs(a) < 1] = ratios.get(abs(a) < 1, 0) + 1
        print(f"  loops that contract         : {ratios.get(True,0)}, "
              f"non-contracting: {ratios.get(False,0)}")
    ok = bad == 0 and not missing and len(stats) == len(data)
    print()
    if ok:
        print("  ALL CHECKS PASSED")
        print("  Every one of the 1296 apart-rule-sets carries a fair,")
        print("  gather-free infinite execution.  No Look in any of them is")
        print("  co-located, so the four co-located rules are never consulted")
        print("  and each certificate covers all 1296 fillings of them:")
        print("  1296 x 1296 = 1679616 algorithms.")
    else:
        print("  CHECKS FAILED")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
