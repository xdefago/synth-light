"""Take what `sym_search.py --affine` finds and prove it, in the independent model.

The symbolic search returns a discrete schedule plus a rational point for its
parameters.  This file turns that pair into a concrete list of events -- for
each Look, the colour read and the exact point at which the other robot was
seen; for each BeginMove, the exact landing point -- and replays it in
`independent_verify.Exec`, which is written from the problem statement and
imports nothing else.  The replay re-checks every legality condition and tests
for rendezvous after every single event.

The recurrence is affine: the period ends with both robots idle and the same
pair of colours it started from, at a non-zero separation, so the whole period
can be repeated under the affine map that matches the two configurations.  The
replay iterates it several times to make that concrete.

Run:  python3 verify_symbolic_hit.py
"""
from fractions import Fraction as F
import exact_lp as L
import symbolic as M
import sym_search as SS
import independent_verify as IV

EVN = {M.PH_LOOK: IV.LOOK, M.PH_BW: IV.BW, M.PH_EW: IV.EW,
       M.PH_BM: IV.BM, M.PH_EM: IV.EM}
COL = {M.W: IV.W, M.B: IV.K}


def concretise(labels, sol):
    """replay the symbolic path at `sol`, emitting concrete events"""
    for start in ((M.W, M.W), (M.B, M.B), (M.W, M.B), (M.B, M.W)):
        ctx = M.Ctx()
        st = M.initial(ctx, *start)
        seq, ok = [], True
        for i, lab in labels:
            opts = [o for o in M.successors(st, i, ctx) if o[1] == lab]
            if len(opts) != 1:
                ok = False
                break
            before = st
            nv = ctx.nv
            st = opts[0][0]()
            ev = EVN[before[i].phase]
            rec = dict(who=i, what=ev)
            if ev == IV.LOOK:
                rec['seen'] = COL[M.W if lab[5] == 'W' else M.B]
                # the observed point: a fresh parameter iff the other robot was
                # in flight, otherwise simply where it stands
                y = L.var(nv) if ctx.nv > nv else before[1 - i].pos
                rec['at'] = L.evaluate(y, sol)
            elif ev == IV.BM:
                rec['land'] = L.evaluate(st[i].land, sol)
            seq.append(rec)
        if ok and ctx.solve() is not None:
            return start, seq
    raise SystemExit('could not replay the schedule')


def run(labels, sol, rounds=4):
    start, seq = concretise(labels, sol)
    a0, b0 = F(0), L.evaluate(L.var(0), sol)
    e = IV.Exec(IV.Bot(a0, COL[start[0]], 'A'), IV.Bot(b0, COL[start[1]], 'B'), F(1))
    states = [(e.bots[0].pos, e.bots[1].pos)]
    for r in range(rounds):
        p0, p1 = e.bots[0].pos, e.bots[1].pos
        g = p1 - p0
        g0 = states[0][1] - states[0][0]
        k = g / g0                             # the affine map of this round
        sh = p0 - k * states[0][0]
        for rec in seq:
            kw = {}
            if 'seen' in rec:
                kw['seen'] = rec['seen']
                kw['at'] = k * rec['at'] + sh
            if 'land' in rec:
                kw['land'] = k * rec['land'] + sh
            e.ev(rec['who'], rec['what'], **kw)
        states.append((e.bots[0].pos, e.bots[1].pos))
    return e, states, start


def report(name, labels, sol):
    e, states, start = run(labels, sol)
    gaps = [b - a for a, b in states]
    ratios = [gaps[i + 1] / gaps[i] for i in range(len(gaps) - 1)]
    print('%s   (initial colours %s%s)' % (name, COL[start[0]], COL[start[1]]))
    print('   %d events, no rendezvous at any of the %d configurations'
          % (e.n, e.n + 1))
    print('   positions after each period:', ' '.join('(%s,%s)' % s for s in states))
    print('   signed gap                 :', [str(g) for g in gaps])
    print('   similarity ratio per period:', [str(r) for r in ratios],
          '(constant: %s)' % (len(set(ratios)) == 1))
    print('   in-flight Looks %d | ambiguous colour reads %d | short moves %d '
          '| co-located Looks %d'
          % (e.flight_looks, e.ambiguous_reads, e.short_moves, e.colocated_looks))


def main():
    print(__doc__)
    print('=' * 72)
    import sys
    starts = ([(c0, c1) for c0 in (M.W, M.B) for c1 in (M.W, M.B)]
              if '--all' in sys.argv else [(M.B, M.B)])
    found = []
    for c0, c1 in starts:
        s = SS.Search(22, 'nocleanmixed', affine=True)
        r = s.run(c0, c1)
        if r:
            found.append(('start (%s%s)' % ('KW'[c0 == M.W], 'KW'[c1 == M.W]),
                          r['labels'], r['sol']))
    if not found:
        print('the search found nothing')
        return
    for name, labels, sol in found:
        print()
        for n, (i, lab) in enumerate(labels):
            print('     %2d  R%d %s' % (n + 1, i, lab))
        report(name, labels, sol)
    print('\nAn infinite, fair, gather-free execution: the algorithm does NOT'
          ' solve rendezvous.')
    print('(pass --all to sweep the four starting colour pairs; note that an'
          ' affine\n cycle using a PARTIAL move is not repeatable -- rescaling'
          ' shrinks the move\n below delta -- which is why sym_search rejects'
          ' those.)')


if __name__ == '__main__':
    main()
