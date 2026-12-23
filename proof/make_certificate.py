"""Emit a self-contained refutation certificate for all 1296 apart-rule-sets.

The search machinery of `full_sweep.py` / `witness.py` is used only to FIND the
executions.  What it writes out here is a plain data file that no longer refers
to that machinery: for each apart-rule-set, an initial configuration and an
explicit list of events, each event naming the robot that acts and -- for a Look
-- exactly which colour and which position it observes, as exact rationals.

`check_certificate.py` validates the file from first principles, and a formal
(e.g. Lean) development can do the same: replaying a certificate is decidable
rational arithmetic with no search and no real numbers.

Schema (JSON):

  {"apart": [[[nc,mv],[nc,mv]],[[nc,mv],[nc,mv]]],   # apart[my colour][seen]
   "init":  [[p,q,col],[p,q,col]],                   # position p/q, colour
   "prefix": [ev,...],      # from `init` to the head of the loop
   "loop":   [ev,...]}      # a closed walk, up to an affine map of the line

  ev = {"r": 0|1, "k": "L"|"BW"|"EW"|"BM"|"EM",
        "c": 0|1, "p": [num,den]}      # "c","p" on Look events only

  colours 0 = W, 1 = B;  moves 0 = Stay, 1 = ToHalf, 2 = ToOther.
"""
from fractions import Fraction as F
import json, sys, os
from multiprocessing import Pool
import flight_model as M
import l3_check as C
import witness as W
import full_sweep as FS

KIND = {M.LOOK: 'L', M.BW: 'BW', M.EW: 'EW', M.BM: 'BM', M.EM: 'EM'}


def look_choice(apart, rs, i, j):
    """recover the (colour, position) the j-th Look successor observed"""
    me, other = rs[i], rs[1 - i]
    idx = 0
    for seen_c in M.colours_seen(other):
        for seen_p in M.places_seen(other):
            if me.pos == seen_p:
                continue
            if idx == j:
                return seen_c, seen_p
            idx += 1
    raise RuntimeError("successor index does not name a Look")


def record(apart, walk, start):
    """replay `walk` from `start`, emitting the event list and the end state"""
    rs = (start[0].copy(), start[1].copy())
    evs = []
    for (_, i, j) in walk:
        k = KIND[rs[i].phase]
        ev = {"r": i, "k": k}
        if k == 'L':
            c, p = look_choice(apart, rs, i, j)
            ev["c"] = c
            ev["p"] = [p.numerator, p.denominator]
        evs.append(ev)
        rs = C.succs(apart, rs, i)[j]
    return evs, rs


TRUE_PLACES = M.places_seen
NO_FLIGHT = lambda r: (r.pos,)
PREFER_FULL = '--full' in sys.argv


def build(k):
    """prefer a certificate that never reads a robot in flight

    Definition 4 of the note (a Look may find a robot at an interior point of
    its path) is the most contestable modelling convention it uses, so the
    search is run first in the model WITHOUT it, and only falls back to the full
    model for the apart-rule-sets that have no in-flight-free witness."""
    order_ = ((TRUE_PLACES,) if PREFER_FULL else (NO_FLIGHT, TRUE_PLACES))
    for places in order_:
        M.places_seen = places
        r = build_in_model(k)
        if "error" not in r:
            r["inflight"] = places is TRUE_PLACES
            M.places_seen = TRUE_PLACES
            return r
    M.places_seen = TRUE_PLACES
    return r


def build_in_model(k):
    apart = FS.all_apart()[k]
    for lim in (12000, 60000, 250000):
        order, edges, nstart = W.explore_rec(apart, lim)
        sccs = C.fair_sccs([[(w, i) for (w, i, j) in e] for e in edges])
        if not sccs:
            continue
        walk = W.closed_walk(edges, max(sccs, key=len))
        if walk is None:
            continue
        pre, root = W.prefix_to(edges, nstart, walk[0][0])
        start = order[root]
        pev, mid = record(apart, pre, start)
        lev, end = record(apart, walk, mid)
        if W.similar(mid, end) is None:
            continue
        return {
            "idx": k,
            "apart": [[[apart[a][b][0], apart[a][b][1]] for b in (0, 1)]
                      for a in (0, 1)],
            "init": [[start[r].pos.numerator, start[r].pos.denominator,
                      start[r].col] for r in (0, 1)],
            "prefix": pev,
            "loop": lev,
        }
    return {"idx": k, "error": "no witness within the bound"}


if __name__ == '__main__':
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else os.cpu_count()
    with Pool(jobs) as p:
        out = list(p.imap_unordered(build, range(1296), chunksize=2))
    out.sort(key=lambda d: d["idx"])
    bad = [d for d in out if "error" in d]
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        'certificate_full.json' if PREFER_FULL else 'certificate.json')
    json.dump(out, open(path, 'w'), separators=(',', ':'))
    n = sum(len(d.get("prefix", [])) + len(d.get("loop", [])) for d in out)
    print(f"certificate written: {path}")
    print(f"  rule-sets        : {len(out)}   (failed: {len(bad)})")
    print(f"  events in total  : {n}")
    print(f"  size             : {os.path.getsize(path)} bytes")
