"""Lemma FB (flight-blindness) and the clean/unclean bookkeeping it rests on.

    flagged(r)  :  r has already decided to flip its light and has not yet
                   published the new value -- phase in {BW, EW} with ncol != col.
                   A flagged robot is STATIONARY (the write precedes the move).
    clean(s)    :  neither robot is flagged.

LEMMA FB.  If a Look observes the other robot IN FLIGHT, the state from which
that Look is taken is clean.

    Proof.  The looking robot has phase LOOK, so it is not flagged (its own
    write closed at the EW of the previous cycle, which set col := ncol).  The
    observed robot has phase EM -- between BeginMove and EndMove -- and EM is
    reached only through the EW event, which closes its write.  So neither is
    flagged.  QED

Contrapositive: under a PERMANENTLY UNCLEAN schedule -- the adversary's one
escape from Lemmas A and B -- no Look ever catches a robot in flight.  The
continuum of in-flight observation points, which makes a finite exhaustion
impossible, is simply unavailable there.

This file checks the lemma by brute force over the reachable state space of the
continuous flight model, both below delta (arrival forced) and above it (partial
moves), for every one of the four initial colour pairs.

Run:  python3 flight_blind.py
"""
from fractions import Fraction as F
import flight_model as M

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}


def flagged(r):
    return r.phase in (M.BW, M.EW) and r.ncol != r.col


def clean(rs):
    return not (flagged(rs[0]) or flagged(rs[1]))


def in_flight(r):
    return r.phase == M.EM and r.land != r.pos


def check(rs, delta, key, limit=300000):
    """explore and report any Look-with-in-flight-observation from an unclean state"""
    seen, order = {}, []
    k = key(rs)
    seen[k] = 0
    order.append(rs)
    qi, bad, flights = 0, 0, 0
    while qi < len(order):
        if len(order) > limit:
            return None, None, None
        cur = order[qi]
        qi += 1
        for i in (0, 1):
            # the only observation-bearing event is the Look
            if cur[i].phase == M.LOOK and in_flight(cur[1 - i]):
                flights += 1
                if not clean(cur):
                    bad += 1
            for nxt in M.successors(D, cur, i, delta=delta):
                if M.gathered(nxt):
                    continue
                nk = key(nxt)
                if nk not in seen:
                    seen[nk] = len(order)
                    order.append(nxt)
    return len(order), flights, bad


if __name__ == '__main__':
    print("Lemma FB -- an in-flight observation is only ever available from a CLEAN state")
    print()
    print("below delta (arrival forced, states normalised up to translation and scaling)")
    for c1 in (0, 1):
        for c2 in (0, 1):
            rs = (M.Robot(F(0), c1), M.Robot(F(1), c2))
            n, fl, bad = check(rs, None, M.norm_scaled)
            if n is None:
                print(f"   start colours ({c1},{c2}): state space too large")
            else:
                print(f"   start colours ({c1},{c2}): {n:6d} states, "
                      f"{fl:5d} states offering an in-flight Look, {bad} of them unclean")
    print()
    print("above delta (partial moves, delta = 1, states normalised up to translation)")
    for span in (F(2), F(3)):
        for c1 in (0, 1):
            for c2 in (0, 1):
                rs = (M.Robot(F(0), c1), M.Robot(F(span), c2))
                n, fl, bad = check(rs, F(1), M.norm_trans)
                if n is None:
                    print(f"   span {span} colours ({c1},{c2}): state space too large")
                else:
                    print(f"   span {span} colours ({c1},{c2}): {n:7d} states, "
                          f"{fl:6d} in-flight Looks, {bad} of them unclean")
