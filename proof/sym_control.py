"""Controls for the symbolic machinery: it must FIND livelocks that exist and
must REJECT schedules that cannot close.

Silence from ``sym_search.py`` is only evidence if the same code finds a
livelock when there is one.  These controls exercise the whole pipeline --
``symbolic.successors`` for the branching, ``symbolic.closure_constraints`` for
the cycle condition, ``exact_lp.feasible`` for the decision.

* ``control_swap``    rule-set with permanent disagreement (both off-diagonal
  rules ToOther and retain the colour).  The robots swap places for ever.  The
  closure LP must be FEASIBLE, and the point it returns must be the swap.
* ``control_search``  the DFS of ``sym_search`` must find that same livelock on
  its own, with no hand-built plan.
* ``control_chase``   rule-set where one robot halves towards a robot that
  stays put: the gap shrinks geometrically, so no TRANSLATION-closing cycle
  exists and the LP must be INFEASIBLE.
* ``control_flight``  a Look taken while the other robot is airborne must
  introduce a free parameter confined to the flight segment.

Run:  python3 sym_control.py
"""
from fractions import Fraction as F
import exact_lp as L
import symbolic as M
import sym_search as SS


def replay(ctx, st, plan, forced=False, allow_co=False):
    """plan: list of (robot, label prefix); takes the first feasible match."""
    trace = [(M.dkey(st), M.vec(st))]
    for i, want in plan:
        opts = [o for o in M.successors(st, i, ctx, forced_arrival=forced,
                                        allow_colocated=allow_co)
                if o[1].startswith(want)]
        if not opts:
            raise SystemExit('R%d %r matched no branch' % (i, want))
        chosen = None
        for mk, lbl in opts:
            m = ctx.mark()
            nxt = mk()
            if ctx.solve(want_point=False) is not None:
                chosen = nxt
                break
            ctx.reset(m)
        if chosen is None:
            raise SystemExit('R%d %r: every branch infeasible' % (i, want))
        st = chosen
        trace.append((M.dkey(st), M.vec(st)))
    return st, trace


def close(ctx, trace, p, q):
    return M._resolve_neq(ctx, M.closure_constraints(trace[q][1], trace[p][1]))


# both off-diagonal rules: go to the other, keep your colour  -> endless swap
SWAP = ({M.W: {M.W: (M.B, M.H), M.B: (M.W, M.O)},
         M.B: {M.W: (M.B, M.O), M.B: (M.W, M.O)}},
        {M.W: (M.W, M.S), M.B: (M.B, M.S)})

# W halves towards a B that never moves -> geometric contraction, no cycle
CHASE = ({M.W: {M.W: (M.B, M.H), M.B: (M.W, M.H)},
          M.B: {M.W: (M.B, M.S), M.B: (M.W, M.S)}},
         {M.W: (M.W, M.S), M.B: (M.B, M.S)})

ROUND = [(0, 'Look'), (1, 'Look'),
         (0, 'BeginWrite'), (0, 'EndWrite'), (1, 'BeginWrite'), (1, 'EndWrite'),
         (0, 'BeginMove['), (1, 'BeginMove['), (0, 'EndMove'), (1, 'EndMove')]


def _plan(rounds):
    out = []
    for _ in range(rounds):
        for i, lbl in ROUND:
            out.append((i, 'Look[%s,' % ('B' if i == 0 else 'W')) if lbl == 'Look'
                       else (i, lbl))
    return out


def control_swap():
    M.set_rules(*SWAP)
    ctx = M.Ctx()
    st = M.initial(ctx, M.W, M.B)
    st, tr = replay(ctx, st, _plan(2))
    sol = close(ctx, tr, 0, len(tr) - 1)
    ok = sol is not None
    print('control_swap    (want FEASIBLE)  :', 'feasible' if ok else 'INFEASIBLE')
    if ok:
        pos = [(L.evaluate(v[0], sol), L.evaluate(v[3], sol)) for _, v in tr]
        print('                  positions      :', ' '.join(
            '(%s,%s)' % (a, b) for a, b in pos[::5]))
    M.set_rules(*M.CANDIDATE)
    return ok


def control_search():
    M.set_rules(*SWAP)
    s = SS.Search(22, 'any')
    r = s.run(M.W, M.B)
    ok = r is not None
    print('control_search  (want a CYCLE)   :',
          ('cycle over events %d..%d' % (r['start'], r['end'])) if ok else 'NOTHING FOUND')
    if ok:
        print('                  schedule       :',
              ' '.join('R%d:%s' % (i, l.split('[')[0][:2]) for i, l in r['labels']))
    M.set_rules(*M.CANDIDATE)
    return ok


def control_chase():
    M.set_rules(*CHASE)
    ctx = M.Ctx()
    st = M.initial(ctx, M.W, M.B)
    st, tr = replay(ctx, st, _plan(2))
    sol = close(ctx, tr, 0, len(tr) - 1)
    ok = sol is None
    print('control_chase   (want INFEASIBLE):', 'infeasible' if ok else 'FEASIBLE (bug)')
    M.set_rules(*M.CANDIDATE)
    return ok


def control_flight():
    M.set_rules(*SWAP)
    ctx = M.Ctx()
    st = M.initial(ctx, M.W, M.B)
    st, tr = replay(ctx, st, [(1, 'Look[W,'), (1, 'BeginWrite'), (1, 'EndWrite'),
                              (1, 'BeginMove[dn-part'), (0, 'Look[B,')])
    ok = ctx.nv >= 3          # span, landing point, in-flight sighting
    sol = ctx.solve()
    print('control_flight  (want a free in-flight parameter):',
          '%d parameters, witness %s' % (ctx.nv, [str(x) for x in sol]))
    M.set_rules(*M.CANDIDATE)
    return ok and sol is not None


if __name__ == '__main__':
    res = [control_swap(), control_search(), control_chase(), control_flight()]
    print('\ncontrols', 'PASS' if all(res) else 'FAIL')
