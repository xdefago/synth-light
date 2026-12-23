"""The counter-example re-derived through the symbolic (parametric) machinery.

The in-flight sighting is kept as a free rational PARAMETER and the span of the
starting configuration as another, so the 20-event period is replayed once, in
`symbolic.py`, with `exact_lp.py` deciding realisability.  What comes out is not
one execution but the exact set of them.

Starting configuration: both robots idle, both `K`, robot 0 at 0 and robot 1 at
a free span `s > 0`.  One period is

    R0.Look (sees K at s)            -> ToOther s, become W
    R1.Look (R0 not yet writing: K)  -> ToOther 0, become W
    R0.BeginWrite, R0.EndWrite ; R1.BeginWrite, R1.EndWrite
    R0.BeginMove, R0.EndMove         -> R0 lands on s, where R1 still stands
    R1.BeginMove                     -> R1 takes off towards 0
    R0.Look  <<< catches R1 IN FLIGHT at a free point x in [0,s]
    R1.EndMove                       -> R1 lands on 0
    R1.Look  (R0 not yet writing: W) -> ToHalf, become K
    R0.BeginWrite, R0.EndWrite ; R1.BeginWrite, R1.EndWrite
    R0.BeginMove, R0.EndMove ; R1.BeginMove, R1.EndMove

and it ends with both robots idle and both `K` again -- the same shape as the
start -- at positions (s+x)/2 and s/2.  So the configuration recurs up to the
affine map, and the period may be repeated for ever.  The span goes from `s` to
`x/2` and the two robots exchange sides, i.e. the similarity ratio is -x/(2s),
free in (-1/2, 0).

Run:  python3 symbolic_family.py
"""
from fractions import Fraction as F
import exact_lp as L
import symbolic as M

PLAN = [
    (0, 'Look[B,gt]'),          # (K,K) -> ToOther s, become W
    (1, 'Look[B,lt]'),          # R0 has not begun writing: reads K
    (0, 'BeginWrite'), (0, 'EndWrite'),
    (1, 'BeginWrite'), (1, 'EndWrite'),
    (0, 'BeginMove[up-full]'), (0, 'EndMove'),
    (1, 'BeginMove[dn-full]'),
    (0, 'Look[W,lt]'),          # <<< R1 is in flight; a fresh parameter appears
    (1, 'EndMove'),
    (1, 'Look[W,gt]'),          # R0 has not begun writing: reads W
    (0, 'BeginWrite'), (0, 'EndWrite'),
    (1, 'BeginWrite'), (1, 'EndWrite'),
    (0, 'BeginMove[dn-full]'), (0, 'EndMove'),
    (1, 'BeginMove[up-full]'), (1, 'EndMove'),
]


def show(e):
    t = []
    c = e.get(L.CONST, F(0))
    for k in sorted(k for k in e if k != L.CONST):
        v = e[k]
        if v:
            t.append('%s*%s' % (v, 'sx'[k] if k < 2 else 'v%d' % k))
    if c or not t:
        t.append(str(c))
    return ' + '.join(t)


def replay():
    ctx = M.Ctx()
    st = M.initial(ctx, M.B, M.B)          # both K (= B), R0 at 0, R1 at s > 0
    trace = [M.vec(st)]
    for i, want in PLAN:
        opts = [o for o in M.successors(st, i, ctx) if o[1] == want]
        assert len(opts) == 1, (want, [o[1] for o in M.successors(st, i, ctx)])
        st = opts[0][0]()
        assert ctx.check_or_solve(0), 'step %r is not realisable' % want
        trace.append(M.vec(st))
    return ctx, st, trace


def main():
    print(__doc__)
    print('=' * 72)
    ctx, st, trace = replay()
    print('parameters: x0 = s (the starting span), x1 = x (the in-flight sighting)')
    print('constraints accumulated along the period:')
    for e, op in ctx.cons:
        print('   %-34s %s 0' % (show(e), op))
    print('\nfinal configuration:')
    print('   robot 0 at %-14s colour %s  phase %s' %
          (show(st[0].pos), 'WB'[st[0].col], M.PHN[st[0].phase]))
    print('   robot 1 at %-14s colour %s  phase %s' %
          (show(st[1].pos), 'WB'[st[1].col], M.PHN[st[1].phase]))
    gap = L.sub(st[0].pos, st[1].pos)
    print('   signed gap %s   (the starting gap was  1*s)' % show(gap))

    # both robots are idle and both K again, exactly as at the start, so the
    # configuration recurs under the affine map that matches the two gaps
    print('\nis the recurrence non-degenerate, i.e. can the new gap be non-zero?')
    sol = ctx.solve([(L.scale(gap, -1), '<')])
    print('   gap > 0 :', 'yes, e.g. s=%s x=%s' % (sol[0], sol[1]) if sol else 'no')
    sol0 = ctx.solve([(gap, '=='), (L.scale(L.var(1), -1), '<')])
    print('   gap = 0 with x > 0 :', 'possible (bad)' if sol0 else
          'impossible -- x = 0 is the only way to gather')

    print('\nthe family, from the exact end points of the feasible interval:')
    for name, extra in (('x near the far end of the flight',
                         [(L.sub(L.var(1), L.scale(L.var(0), F(1, 100))), '<'),
                          (L.scale(L.var(1), -1), '<')]),
                        ('x near the near end of the flight',
                         [(L.sub(L.scale(L.var(0), F(99, 100)), L.var(1)), '<')])):
        sol = ctx.solve(extra)
        if sol:
            s, x = sol[0], sol[1]
            print('   %-32s s=%-6s x=%-6s ratio %s'
                  % (name, s, x, F(x, 2) / s * -1))
    print('\nSo every interior sighting works, and the similarity ratio -x/(2s)')
    print('sweeps the whole open interval (-1/2, 0).  x = 0 (the far end of the')
    print('flight) gathers; x = s (the near end) is a co-located Look.')


if __name__ == '__main__':
    main()
