"""Can rule-set 1112 be refuted WITHOUT in-flight observation?

The sweep with regular lights and no in-flight reading (`sweep_control.py
regular off`) settles 1294 of the 1296 apart-rule-sets and exhausts the state
space on two: 802 and 1112.  Rule-set 802 is separately refuted in the companion
note by an execution that uses regular lights and a single partial move and no
in-flight reading (`blind_counterexample.py`).  This script treated 1112 as the
only one left, but 1112 is 802 with the colours renamed, and initial colours are
arbitrary, so that execution refutes 1112 too.  `noflight_partial.py` finds a
second, periodic one for 1112, and `noflight_check.py` shows that with rigid
moves 1112 solves rendezvous without in-flight reading if co-located robots stay
and keep their colours.

That sweep forbids the adversary two things: non-rigid motion and co-located
Looks.  Here both are restored, one at a time.  With a finite delta the dynamics
are no longer scale-free, so states are identified up to TRANSLATION only
(`norm_trans`), and several spans are tried.
"""
from fractions import Fraction as F
import sys
import flight_model as M
import l3_check as C
import full_sweep as FS

TRUEP = M.places_seen
M.places_seen = lambda r: (r.pos,)          # no in-flight observation, throughout


def succs(D, rs, i, delta, colocated_ok):
    me = rs[i]
    if me.phase != M.LOOK:
        return M.successors(D, rs, i, delta=delta)
    out = []
    for seen_c in M.colours_seen(rs[1 - i]):
        for seen_p in M.places_seen(rs[1 - i]):
            same = me.pos == seen_p
            if same and not colocated_ok:
                continue
            n = (rs[0].copy(), rs[1].copy())
            ncol, mv = D[same][n[i].col][seen_c]
            n[i].ncol = ncol
            n[i].dest = (n[i].pos if mv == M.S else
                         ((n[i].pos + seen_p) / 2 if mv == M.H else seen_p))
            n[i].phase = M.BW
            out.append(n)
    return out


def run(apart, colo, delta, span, colocated_ok, limit):
    D = {True: colo, False: apart}
    starts = [(M.Robot(F(0), a), M.Robot(span, b)) for a in (0, 1) for b in (0, 1)]
    seen, order, edges = {}, [], []
    for rs in starts:
        k = M.norm_trans(rs)
        if k not in seen:
            seen[k] = len(order); order.append(rs)
    qi = 0
    while qi < len(order):
        rs = order[qi]; qi += 1
        out = []
        for i in (0, 1):
            for nxt in succs(D, rs, i, delta, colocated_ok):
                if M.gathered(nxt):
                    continue
                nk = M.norm_trans(nxt)
                if nk not in seen:
                    if len(order) >= limit:
                        continue
                    seen[nk] = len(order); order.append(nxt)
                out.append((seen[nk], i))
        edges.append(out)
    return len(order), len(C.fair_sccs(edges))


if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 1112
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    apart = FS.all_apart()[K]
    fmt = lambda t: f"{FS.MV[t[1]]}{t[0]}"
    print(f"rule-set {K}:  (W,W)->{fmt(apart[0][0])}  (W,B)->{fmt(apart[0][1])}  "
          f"(B,W)->{fmt(apart[1][0])}  (B,B)->{fmt(apart[1][1])}")
    print("no in-flight observation anywhere below; delta = 1\n")
    COLOS = {
        "stay/keep": [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]],
        "all flip":  [[(1, M.S), (1, M.S)], [(0, M.S), (0, M.S)]],
    }
    print("  co-located Look  co-located rules   span    states   fair cycles")
    print("  " + "-" * 62)
    for colocated_ok in (False, True):
        for cname, colo in ([("n/a", COLOS["stay/keep"])] if not colocated_ok
                            else list(COLOS.items())):
            for span in (F(1), F(2), F(3), F(5), F(8)):
                n, c = run(apart, colo, F(1), span, colocated_ok, limit)
                print(f"  {'allowed' if colocated_ok else 'forbidden':15s}  "
                      f"{cname:16s}  {str(span):>4s}  {n:8d}   {c:5d}"
                      + ("   <== livelock" if c else ""))
