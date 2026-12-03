"""Cross-check: replay the counter-example through THIS repository's own model.

verify_counterexample.py is deliberately standalone.  This script takes the very
same execution and checks, event by event, that each state it passes through is
one that flight_model.successors -- the model written before the counter-example
existed -- actually offers, and that flight_model.gathered is never true.

Run:  python3 replay_in_model.py
"""
from fractions import Fraction as F
import io, contextlib
import flight_model as M
import verify_counterexample as V

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}
COL = {'W': 0, 'B': 1}
PHASE = {'Look': M.LOOK, 'BeginWrite': M.BW, 'EndWrite': M.EW,
         'BeginMove': M.BM, 'EndMove': M.EM}


def to_model(ex):
    out = []
    for r in ex.rs:
        rr = M.Robot(r.pos, COL[r.col])
        rr.phase = PHASE[r.next_event]
        rr.ncol, rr.dest, rr.land = COL[r.newcol], r.target, r.land
        out.append(rr)
    return tuple(out)


def key(rs):
    return tuple((r.col, r.phase, r.ncol, r.pos, r.dest, r.land) for r in rs)


def main(periods=3):
    seq = []
    orig = V.Execution.fire

    def fire(self, i, event, **kw):
        orig(self, i, event, **kw)
        seq.append((i, to_model(self)))
        return self

    V.Execution.fire = fire
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            V.main(periods=periods)
    finally:
        V.Execution.fire = orig

    cur = to_model(V.Execution([F(0), F(1)], ['B', 'B']))
    bad = gath = 0
    for (i, nxt) in seq:
        offered = {key(s) for s in M.successors(D, cur, i, delta=None)}
        if key(nxt) not in offered:
            bad += 1
        if M.gathered(nxt):
            gath += 1
        cur = nxt
    print(f"{len(seq)} transitions replayed through flight_model.successors")
    print(f"   transitions the model does not offer : {bad}")
    print(f"   states flight_model calls gathered   : {gath}")
    print("   => the counter-example is an execution of this repository's own model"
          if bad == gath == 0 else "   => MISMATCH")
    return bad == gath == 0


if __name__ == '__main__':
    raise SystemExit(0 if main() else 1)
