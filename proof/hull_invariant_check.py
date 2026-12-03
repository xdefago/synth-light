"""Machine-check the hull invariant on random NON-RIGID exact walks.

Claim H: let  Hull(c) = convex hull of { pos_0, pos_1 } u { pending point of a
robot that has one } u { dest of a robot past its Look }.  Then every event of
Definition 2.4/2.5 maps Hull(c) into Hull(c) -- the hull never grows.
"""
import random, sys
from pathlib import Path
from fractions import Fraction as F
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from simulate_abstraction import Algo, R, L, BW, EW, BM, EM, pending, exact_gathered
import abstraction_spec_walk_nonrigid as W

def hull(rs):
    pts = []
    for r in rs:
        pts.append(r.pos)
        p = pending(r)
        if p is not None: pts.append(p)
        if r.phase in (BM, EM): pts.append(r.dest)
    return min(pts), max(pts)

def rand_code(n, rng):
    guards = "_".join(f"{i}{j}" for i in range(n) for j in range(n))
    acts = "_".join(rng.choice("SHO") + str(rng.randrange(n))
                    for _ in range(2 * n * n))
    return guards + "__" + acts

rng = random.Random(7)
events = 0; grew = 0; shrank = 0; worst = None
for light in ('atomic', 'regular', 'safe'):
    for w in range(120):
        n = rng.choice([2, 3])
        a = Algo(rand_code(n, rng), n); a.light = light
        rs = (R(F(0), rng.randrange(n)), R(F(1), rng.randrange(n)))
        for _t in range(60):
            if exact_gathered(rs): break
            lo0, hi0 = hull(rs)
            W.step(a, rs, rng.randrange(2), rng)
            lo1, hi1 = hull(rs)
            events += 1
            if lo1 < lo0 or hi1 > hi0:
                grew += 1
                if worst is None: worst = (light, (lo0, hi0), (lo1, hi1))
            elif lo1 > lo0 or hi1 < hi0:
                shrank += 1
print(f"delta                      : {W.DELTA}")
print(f"exact non-rigid events     : {events}")
print(f"events where the hull GREW : {grew}      <-- must be 0")
print(f"events where it shrank     : {shrank}")
print(f"first violation            : {worst}")
