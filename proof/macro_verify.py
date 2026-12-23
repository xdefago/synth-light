"""Replay a macro-step as an explicit event schedule and check every step.

Nothing here trusts macro_model: each event is checked against the rules of
flight_model directly (phase order, what a Look may legally read, forced arrival
below delta, and the gathering predicate after every single event).

The five events of a cycle are Look, BeginWrite, EndWrite, BeginMove, EndMove;
flight_model stores in `phase` the event that comes NEXT.
"""
from fractions import Fraction as F
import flight_model as M

LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}

S, H, O = M.S, M.H, M.O


class Fail(Exception):
    pass


class Run:
    def __init__(self, rs, trace=False):
        self.rs = rs
        self.log = []
        self.trace = trace

    def check(self, what):
        if M.gathered(self.rs):
            raise Fail("GATHERED after " + what)
        self.log.append((what, snapshot(self.rs)))
        if self.trace:
            print("   ", what.ljust(34), snapshot(self.rs))

    # ---- the five events -------------------------------------------------
    def look(self, i, seen_col, seen_pos):
        r, o = self.rs[i], self.rs[1 - i]
        if r.phase != M.LOOK:
            raise Fail(f"robot {i} cannot Look in phase {r.phase}")
        if seen_col not in M.colours_seen(o):
            raise Fail(f"robot {i} cannot read colour {seen_col}: "
                       f"other offers {M.colours_seen(o)}")
        if o.phase == M.EM:                       # in flight: anywhere on the way
            lo, hi = sorted((o.pos, o.land))
        else:
            lo = hi = o.pos
        if not (lo <= seen_pos <= hi):
            raise Fail(f"robot {i} cannot see the other at {seen_pos}; "
                       f"it is on [{lo},{hi}]")
        same = (r.pos == seen_pos)
        ncol, mv = D[same][r.col][seen_col]
        r.ncol = ncol
        r.dest = (r.pos if mv == S else
                  ((r.pos + seen_pos) / 2 if mv == H else seen_pos))
        r.phase = M.BW
        self.check(f"look{i} sees ({seen_col},{seen_pos}) -> dest {r.dest}")

    def bw(self, i):
        if self.rs[i].phase != M.BW:
            raise Fail(f"robot {i} cannot BeginWrite in phase {self.rs[i].phase}")
        self.rs[i].phase = M.EW
        self.check(f"bw{i}")

    def ew(self, i):
        if self.rs[i].phase != M.EW:
            raise Fail(f"robot {i} cannot EndWrite in phase {self.rs[i].phase}")
        self.rs[i].col = self.rs[i].ncol
        self.rs[i].phase = M.BM
        self.check(f"ew{i} -> colour {self.rs[i].col}")

    def bm(self, i, land=None, delta=None):
        r = self.rs[i]
        if r.phase != M.BM:
            raise Fail(f"robot {i} cannot BeginMove in phase {r.phase}")
        gap = r.dest - r.pos
        if land is None:
            land = r.dest
        if gap == 0:
            if land != r.pos:
                raise Fail("no move available")
        else:
            lo, hi = sorted((r.pos, r.dest))
            if not (lo <= land <= hi):
                raise Fail("landing point off the path")
            if delta is not None and abs(land - r.pos) < min(delta, abs(gap)):
                raise Fail("landing point too near: non-rigid motion forbids it")
            if delta is None and land != r.dest:
                raise Fail("below delta arrival is forced")
        r.land = land
        r.phase = M.EM
        self.check(f"bm{i} -> land {land}")

    def em(self, i):
        r = self.rs[i]
        if r.phase != M.EM:
            raise Fail(f"robot {i} cannot EndMove in phase {r.phase}")
        r.pos = r.land
        r.phase = M.LOOK
        self.check(f"em{i} at {r.pos}")


def snapshot(rs):
    return " | ".join(
        f"r{i}: pos={r.pos} col={r.col} ph={r.phase} ncol={r.ncol} dest={r.dest}"
        for i, r in enumerate(rs))


def macro(run, f, r, colour):
    """one clean-to-clean macro-step; f is the index of the robot that Looks
    first, r the point at which it sees the other."""
    q = 1 - f
    run.bm(f); run.em(f)            # P completes its pending move
    run.bm(q)                       # Q takes off
    run.look(f, colour, r)          # P reads its own colour -> flips
    run.bw(f)
    run.em(q)                       # Q lands
    run.look(q, colour, run.rs[f].pos)   # Q reads its own colour -> flips
    run.bw(q)
    run.ew(f)
    run.ew(q)
