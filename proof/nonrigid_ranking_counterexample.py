"""Exhibit: a fair, gather-free, PERIODIC non-rigid execution at a FIXED delta
that performs infinitely many "FAR -> FAR, landed short" EndMove steps.

Refutes the progress argument quoted in src/bin/fast_check.rs, section Rigidity:
  "the gap drops by at least delta each time -- ... that cannot repeat for ever".

Model: Definition 2.4/2.5 of paper/two-colour-impossibility.tex.
Legality of every observation is checked with the repository's own
readable_positions()/readable_colours()/exact_gathered() (scripts/simulate_abstraction.py).
"""
import sys
from pathlib import Path
from fractions import Fraction as F
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from simulate_abstraction import (R, L, BW, EW, BM, EM, SAME, NEAR, FAR,
                                  M_STAY, M_HALF, M_OTHER, M_MISS,
                                  readable_colours, readable_positions,
                                  pending, exact_gathered)

DELTA = F(1)
LHULL = F(10)

# algorithm: every rule is (keep colour, ToOther), apart and co-located alike.
def rule(_mycol, _seen):
    return ('keep', 'ToOther')

def cls(rs):
    d = abs(rs[0].pos - rs[1].pos)
    return SAME if d == 0 else (NEAR if d <= DELTA else FAR)

def pend_class(me, other):
    """class of me's pending point w.r.t. the CURRENT positions"""
    d = pending(me)
    if d is None: return M_STAY
    if d == me.pos: return M_STAY
    if d == other.pos: return M_OTHER
    if 2*d == me.pos + other.pos: return M_HALF
    return M_MISS

NAMES = {M_STAY:'STAY', M_HALF:'HALF', M_OTHER:'OTHER', M_MISS:'MISS'}
CNAMES = {SAME:'SAME', NEAR:'NEAR', FAR:'FAR'}

def live_hull(rs):
    pts = [rs[0].pos, rs[1].pos]
    for r in rs:
        p = pending(r)
        if p is not None: pts.append(p)
        if r.phase in (BM, EM): pts.append(r.dest)
    return min(pts), max(pts)

log = []
def do_look(rs, i, p_pick):
    me, other = rs[i], rs[1-i]
    assert me.phase == L
    kind, lo, hi = readable_positions(other)
    assert lo <= p_pick <= hi, f"illegal observed point {p_pick} not in [{lo},{hi}]"
    cols = readable_colours(other, 2, 'regular')
    seen = sorted(cols)[0]
    _, mv = rule(me.col, seen)
    assert mv == 'ToOther'
    me.dest = p_pick
    me.ncol = me.col
    me.phase = BW
    log.append(f"  r{i}.Look     observes other at {p_pick} (segment [{lo},{hi}]) -> dest={me.dest}")

def do_bw(rs, i):
    assert rs[i].phase == BW; rs[i].phase = EW; log.append(f"  r{i}.BeginWrite")
def do_ew(rs, i):
    assert rs[i].phase == EW; rs[i].col = rs[i].ncol; rs[i].phase = BM; log.append(f"  r{i}.EndWrite")

def do_bm(rs, i, land):
    me = rs[i]
    assert me.phase == BM
    span = me.dest - me.pos
    lo_t = min(DELTA, abs(span))
    assert min(me.pos, me.dest) <= land <= max(me.pos, me.dest), "land off the segment"
    assert abs(land - me.pos) >= lo_t, f"land {land} travels < min(delta,|span|)={lo_t}"
    me.land = land
    me.phase = EM
    short = (land != me.dest)
    log.append(f"  r{i}.BeginMove land={land} (dest={me.dest}, travel={abs(land-me.pos)}"
               f" >= min(delta,|span|)={lo_t}) {'SHORT' if short else 'complete'}")
    return short

def do_em(rs, i):
    me, other = rs[i], rs[1-i]
    assert me.phase == EM
    before = cls(rs); pc = pend_class(me, other); gb = abs(rs[0].pos - rs[1].pos)
    me.pos = me.land; me.dest = me.pos; me.phase = L
    after = cls(rs); ga = abs(rs[0].pos - rs[1].pos)
    marked = (before == FAR and after == FAR)
    log.append(f"  r{i}.EndMove   pos->{me.pos}   gap {gb}->{ga}   "
               f"{CNAMES[before]}->{CNAMES[after]}  pend={NAMES[pc]}"
               f"{'   <<< FAR->FAR EndMove' if marked else ''}")
    return marked, before, after, pc

def period(rs, x, y, marks):
    """one period; robot 0 starts at x, robot 1 at y, |x-y| = LHULL"""
    assert rs[0].pos == x and rs[1].pos == y
    mid = x + (y - x) * F(3, 5)          # 6 when x=0,y=10: a SHORT landing
    do_look(rs, 0, y)                    # sees r1 stationary at y
    do_bw(rs, 0); do_ew(rs, 0)
    do_look(rs, 1, x)                    # r0 not yet in flight (phase BM): exact point
    do_bw(rs, 1); do_ew(rs, 1)
    s0 = do_bm(rs, 0, mid)               # SHORT landing
    s1 = do_bm(rs, 1, x)                 # completes
    marks.append(('r0 short landing',) + do_em(rs, 0)[1:] + (s0,))
    do_look(rs, 0, y)                    # r1 IS in flight: read it at the point it is LEAVING
    do_bw(rs, 0); do_ew(rs, 0)
    marks.append(('r1 completing',) + do_em(rs, 1)[1:] + (s1,))
    s2 = do_bm(rs, 0, y)                 # completes, back to the hull end
    marks.append(('r0 completing',) + do_em(rs, 0)[1:] + (s2,))

rs = (R(F(0), 0), R(LHULL, 0))
marks = []
hulls = []
for k in range(3):
    x, y = rs[0].pos, rs[1].pos
    log.append(f"--- period {k}:  r0@{x}  r1@{y}   gap {abs(x-y)}  delta {DELTA}")
    start = (rs[0].pos, rs[1].pos, rs[0].col, rs[1].col, rs[0].phase, rs[1].phase)
    nlog = len(log)
    period(rs, x, y, marks)
    hulls.append(live_hull(rs))
    assert not exact_gathered(rs)
    end = (rs[0].pos, rs[1].pos, rs[0].col, rs[1].col, rs[0].phase, rs[1].phase)
    # isometry: reflection z -> x+y-z maps the end config onto the start config
    refl = lambda z: x + y - z
    assert (refl(end[0]), refl(end[1])) == (start[0], start[1]), (start, end)
    assert end[2:] == start[2:]

# gather-freedom and the hull, re-checked by replaying with a guard
print("\n".join(log))
print()
print("periodic:  after each period the configuration is the reflection z -> x+y-z")
print("           of the configuration at its start, same colours, same phases.")
print("live hull after each period:", hulls)
print()
for tag, before, after, pc, short in marks:
    print(f"  {tag:18s} {CNAMES[before]:4s}->{CNAMES[after]:4s} pend={NAMES[pc]:5s} "
          f"short={short}")
nshort = sum(1 for t,b,a,p,s in marks if s and b==FAR and a==FAR)
print(f"\nFAR->FAR EndMove steps per period            : {sum(1 for t,b,a,p,s in marks if b==FAR and a==FAR)}")
print(f"of which the landing was genuinely SHORT     : {nshort}")
print("all of them carry abstract pending class MISS :",
      all(p == M_MISS for t,b,a,p,s in marks if b==FAR and a==FAR))
