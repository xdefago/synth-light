"""The CLEAN-TO-CLEAN macro-step, below delta.

Derived in the event model (see macro_verify.py, which replays every macro-step
as an explicit event schedule in flight_model and checks it).

Standing assumptions, both justified elsewhere:

  * Lemma A: a clean state with MIXED colours gathers.  So an infinite
    gather-free execution never contains one.
  * Lemma FB (flight_blind.py): a Look may observe the other robot in flight
    only from a clean state.

A clean state, reached when the last pending flip is published, has both robots
standing at their Look positions with a destination already fixed (phase BM).
Write it

        (c ; p, u ; q, v)          both robots colour c,
                                   robot P at p with destination u,
                                   robot Q at q with destination v.

One macro-step, with P the robot that Looks first:

    1. P flies p -> u  (forced arrival below delta) and is now at u.
    2. Q begins to fly q -> v.
    3. P Looks.  Q is unflagged, so P reads Q's true colour c = its own, and
       therefore FLIPS.  Q is in flight, so P sees it at any r in [q, v].
    4. Q lands at v and Looks inside P's write window.  P is flagged, hence
       STATIONARY at u, so Q sees u exactly, and reads c (regular light), so Q
       flips too.  Q MUST flip: if it did not, P's EndWrite would leave a clean
       mixed configuration, and Lemma A would finish the execution.
    5. Both EndWrites.  New clean state (cbar ; u, u' ; v, v').

with

    c = W :  u' = (u + r)/2        v' = (v + u)/2      (both rules are ToHalf)
    c = B :  u' = r                v' = u              (both rules are ToOther)

The adversary chooses, at each macro-step, which robot Looks first and where
along Q's flight it is seen.  r = v is the same as letting Q land first;
r = q is the same as Looking before Q starts.  Everything strictly between is
genuine in-flight observation -- the continuum the finite exhaustions cannot
reach.

Degenerate choices the adversary must avoid (each hands the proof a win):

    r == u   P sees Q at its own position -> the co-located rule (stay, keep),
             so P does not flip, and P's cycle publishes nothing;
    v == u   Q lands on top of P -> same, Q cannot flip, so P's EndWrite leaves
             a clean MIXED configuration -> Lemma A.

`step` returns None for those.
"""
from fractions import Fraction as F

W, B = 0, 1


def step(state, first, r):
    """state = (c, p, u, q, v) with P the robot listed first.

    `first` = 0 keeps P as the first looker, 1 swaps the roles.
    `r` must lie on the segment [q, v] of the other robot's flight.
    Returns the next clean state, or None if the choice is degenerate."""
    c, p, u, q, v = state
    if first:
        p, u, q, v = q, v, p, u
    lo, hi = (q, v) if q <= v else (v, q)
    if not (lo <= r <= hi):
        return None
    if u == v or r == u:
        return None                     # co-located rule fires: adversary loses
    if c == W:
        return (B, u, (u + r) / 2, v, (v + u) / 2)
    else:
        return (W, u, r, v, u)


def norm(state):
    """translation- and scale-invariant key; below delta every rule is affine
    and no move is ever stopped short, so this is exactly the right quotient"""
    c, p, u, q, v = state
    pts = (p, u, q, v)
    lo, hi = min(pts), max(pts)
    sp = hi - lo if hi != lo else F(1)
    g = lambda x: (x - lo) / sp
    # the two robots are interchangeable: canonicalise
    a = (g(p), g(u), g(q), g(v))
    b = (g(q), g(v), g(p), g(u))
    return (c,) + min(a, b)


def gathers_now(state):
    """the macro-step cannot even start: the two robots are already together
    with nothing pending"""
    c, p, u, q, v = state
    return p == q and u == p and v == p
