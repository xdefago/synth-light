"""Controls for `l3_check.py`, and a test of `fast_check`'s soundness.

The exhaustion in `l3_check.py` reports a fair gather-free cycle for all 27
rule-sets that lemma L3 alone covers.  A harness that reports a livelock for
everything would report exactly that, so the result is worthless without a
case where it must find nothing.

The control is the two apart-rule-sets that PASS
`fast_check full 2 --light atomic search`.  Under ATOMIC lights those are
proved to solve rendezvous, so switching the regular-light ambiguity off must
make the cycle disappear.  If it does not, the finding is not about L3 at all:
it would mean the full model -- which lets a Look catch a robot in flight --
breaks algorithms that `fast_check` certifies, i.e. that `fast_check`'s
abstraction is not a sound over-approximation of it.

Four models are run, factoring the two features apart:

    lights   in flight    what it is
    regular  sampled      the full model, as in l3_check.py
    atomic   sampled      L3's mechanism removed, in-flight observation kept
    regular  off          in-flight observation removed, ambiguity kept
    atomic   off          neither: the classical atomic model
"""
from fractions import Fraction as F
import sys
import flight_model as M
import l3_check as C

TRUE_COLOURS = M.colours_seen
TRUE_PLACES = M.places_seen


def set_model(lights, flight):
    M.colours_seen = (TRUE_COLOURS if lights == 'regular'
                      else (lambda r: (r.col,)))
    M.places_seen = (TRUE_PLACES if flight else (lambda r: (r.pos,)))


def run(D, limit):
    order, edges, trunc = C.explore(D, limit)
    sccs = C.fair_sccs(edges)
    return len(order), len(sccs), trunc


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 150000
    res = C.residue_27()
    winners = C.atomic_winners()
    rows = [k for k, D in enumerate(res)
            if tuple(map(tuple, map(tuple, D))) in winners]
    # the rule-set Theorem 1 refutes: not in the 27 (it survives L3)
    THM1 = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]

    print("CONTROL: the two apart-rule-sets that PASS fast_check under atomic")
    print(f"         lights are rows {rows} of the 27.\n")
    print("  row   lights   in-flight    states   fair cycles")
    print("  " + "-" * 52)
    verdict = {}
    for k in rows:
        for lights in ('regular', 'atomic'):
            for flight in (True, False):
                set_model(lights, flight)
                n, c, t = run(res[k], limit)
                verdict[(k, lights, flight)] = c
                print(f"  {k:3d}   {lights:7s}  {'sampled' if flight else 'off':9s}"
                      f"  {n:7d}   {c:5d}{'*' if t and not c else ''}")
        print()

    print("  reference: the rule-set Theorem 1 refutes (should livelock even")
    print("             with atomic lights, since Theorem 1 uses no ambiguity)")
    for lights in ('regular', 'atomic'):
        for flight in (True, False):
            set_model(lights, flight)
            n, c, t = run(THM1, limit)
            print(f"  thm1  {lights:7s}  {'sampled' if flight else 'off':9s}"
                  f"  {n:7d}   {c:5d}{'*' if t and not c else ''}")

    set_model('regular', True)
    print("\n* = exploration truncated at the state limit, so 0 is inconclusive")
    ok = all(verdict[(k, 'atomic', False)] == 0 for k in rows)
    print(f"\nCONTROL PASSES (no cycle in the classical atomic model): {ok}")
