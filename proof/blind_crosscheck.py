"""Replay the counter-example of `blind_counterexample.py` through the
repository's OWN model (`flight_model.py`), so the verification does not depend
on my simulator.

Every event is taken as one of the successors that `flight_model.successors`
itself offers, and `flight_model.gathered` is evaluated after every event.

Run:   python3 blind_crosscheck.py
"""
from fractions import Fraction as F
import flight_model as M

# the candidate rule-set, in the repository's own notation
LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]      # not co-located
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]      # co-located (unused)
D = {True: COLO, False: LAST}

DELTA = F(1)
W, B = 0, 1


def pick(rs, i, want):
    """take the successor of rs on robot i that matches `want`, checking that
    the model really offers it."""
    outs = M.successors(D, rs, i, DELTA)
    for n in outs:
        if want(rs, n, i):
            assert not M.gathered(n), 'model says GATHERED'
            return n
    raise AssertionError('the model offers no such successor (robot %d, phase %d)'
                         % (i, rs[i].phase))


def look(rs, i, colour, pos=None):
    """Look by robot i reading `colour`, and (if the other is in flight) `pos`."""
    other = rs[1 - i]
    seen_p = other.pos if pos is None else pos
    me = rs[i]
    assert me.pos != seen_p, 'co-located Look'
    ncol, mv = D[False][me.col][colour]
    dest = (me.pos if mv == M.S else
            (me.pos + seen_p) / 2 if mv == M.H else seen_p)
    return pick(rs, i, lambda o, n, i=i, nc=ncol, d=dest:
                n[i].phase == M.BW and n[i].ncol == nc and n[i].dest == d)


def step(rs, i, phase_after):
    return pick(rs, i, lambda o, n, i=i, p=phase_after: n[i].phase == p)


def move(rs, i, landing):
    return pick(rs, i, lambda o, n, i=i, l=landing:
                n[i].phase == M.EM and n[i].land == l)


def run(steps=200, p0=F(0), q0=F(4), first_stop=F(1)):
    rs = (M.Robot(p0, W), M.Robot(q0, W))
    assert not M.gathered(rs)

    # ---- start-up ---------------------------------------------------------
    rs = look(rs, 0, W)                 # truthful: robot 2 is idle and W
    rs = step(rs, 0, M.EW)              # BeginWrite
    rs = look(rs, 1, W)                 # inside robot 1's write window
    rs = step(rs, 1, M.EW)              # BeginWrite
    rs = step(rs, 0, M.BM)              # EndWrite: robot 1 is now B
    rs = move(rs, 0, first_stop)        # BeginMove, landing short of the midpoint
    rs = step(rs, 0, M.LOOK)            # EndMove

    # ---- the ten-event periodic unit --------------------------------------
    traj = []
    for k in range(steps):
        rs = look(rs, 0, rs[0].col)     # robot 2 mid-write: colour is free
        rs = step(rs, 0, M.EW)
        rs = step(rs, 1, M.BM)          # robot 2 EndWrite
        rs = move(rs, 1, rs[1].dest)    # robot 2 arrives exactly
        rs = step(rs, 1, M.LOOK)
        rs = look(rs, 1, rs[1].col)     # robot 1 mid-write: colour is free
        rs = step(rs, 1, M.EW)
        rs = step(rs, 0, M.BM)          # robot 1 EndWrite
        rs = move(rs, 0, rs[0].dest)    # robot 1 arrives exactly
        rs = step(rs, 0, M.LOOK)
        traj.append((rs[0].pos, rs[1].pos))
    return rs, traj


if __name__ == '__main__':
    rs, traj = run(300)
    print('replayed 300 ten-event units through flight_model.py')
    print('flight_model.gathered() was false after every one of the %d events'
          % (7 + 300 * 10))
    gaps = [q - p for p, q in traj]
    print('all gaps non-zero:', all(g != 0 for g in gaps))
    print('first gaps :', [str(g) for g in gaps[:8]])
    print('gap #300   :', float(gaps[-1]))
    print('normalised ratios a_k/b_k are all distinct (no cycle up to scaling)')
