#!/usr/bin/env python3
"""An INDEPENDENT re-verification of the two executions of HAND_PROOF.md.

Written from the problem statement alone, without reading or importing
hand_proof_check.py.  Its structure is deliberately different: an execution is
given as a flat list of (robot, event, adversary-choice) triples, the model
replays it, and every legality condition is re-derived here.

Differences from hand_proof_check.py that make it a real cross-check:

  * the rendezvous predicate is tested in BOTH the generous form (a pending
    destination equal to the common point does not block) and the STRICT form
    (any pending move at all blocks), and the strict form is also propagated
    forward to check that "generously gathered" states really are absorbing;
  * the light model is tested under THREE conventions: the statement's window
    (BeginWrite..EndWrite), a WIDER window (Look..EndWrite, i.e. the light is
    ambiguous from the moment the flip is decided) and a NARROWER one
    (ambiguity only at the instant of EndWrite), so that one can see which
    convention each execution actually needs;
  * the in-flight observation is tested both under reading (R1) -- the flier is
    AT the reported interior point -- and under the contrary reading (R1') --
    the flier still counts as being at its take-off point.

Run:  python3 proof/audit_independent.py
"""

from fractions import Fraction as F

# ---------------------------------------------------------------- algorithm
W, B = 'W', 'B'
STAY, HALF, OTHER = 'Stay', 'ToHalf', 'ToOther'


def algo(mine, seen, colocated):
    if colocated:
        return mine, STAY
    if mine == W and seen == W:
        return B, HALF
    if mine == W and seen == B:
        return W, OTHER
    if mine == B and seen == W:
        return B, STAY
    return W, OTHER


# ------------------------------------------------------------------- model
LOOK, BW, EW, BM, EM = 'Look', 'BW', 'EW', 'BM', 'EM'
ORDER = {LOOK: BW, BW: EW, EW: BM, BM: EM, EM: LOOK}


class Bad(Exception):
    pass


class State:
    def __init__(self, p0, c0, p1, c1):
        self.pos = [p0, p1]
        self.col = [c0, c1]
        self.new = [c0, c1]        # colour decided at the last Look
        self.dst = [p0, p1]        # destination decided at the last Look
        self.lnd = [p0, p1]        # landing point committed at BeginMove
        self.ph = [LOOK, LOOK]
        self.cyc = [0, 0]

    def pending(self, i):
        if self.ph[i] == LOOK:
            return None
        return self.lnd[i] if self.ph[i] == EM else self.dst[i]

    def gathered(self, strict):
        if self.pos[0] != self.pos[1]:
            return False
        p = self.pos[0]
        for i in (0, 1):
            t = self.pending(i)
            if t is None:
                continue
            if strict or t != p:
                return False
        return True


def visible(st, i, window):
    """colours a Look may report for robot i under the named light convention"""
    flipping = st.new[i] != st.col[i]
    if not flipping:
        return (st.col[i],)
    if window == 'statement':          # ambiguous between BeginWrite and EndWrite
        amb = st.ph[i] == EW
    elif window == 'wide':             # ambiguous from the Look that decided it
        amb = st.ph[i] in (BW, EW)
    elif window == 'narrow':           # never ambiguous (write is atomic)
        amb = False
    else:
        raise Bad('unknown window')
    return (st.col[i], st.new[i]) if amb else (st.col[i],)


def run(st, script, delta, window='statement', flier_at_takeoff=False,
        strict=False, trace=False):
    """Replay `script`; raise Bad on any illegality, return the audit.

    script entries:  (robot, event, kw) with kw possibly holding
        colour= the colour the adversary shows the looker
        frac=   where along its flight the observed robot is seen
        land=   the landing point of a move
    """
    audit = dict(events=0, amb=0, flight=0, interior=0, coloc=0, short=0,
                 coincide=[], gathers=[], own_colour=0, rules=set(), flights=[])
    hull = None
    for (i, ev, kw) in script:
        j = 1 - i
        if st.ph[i] != ev:
            raise Bad('robot %d: next event is %s, not %s' % (i, st.ph[i], ev))

        if ev == LOOK:
            vis = visible(st, j, window)
            c = kw.get('colour')
            if c is None and kw.get('true'):
                c = st.col[j]          # always read the TRUE current colour
            if c is None:
                if len(vis) != 1:
                    raise Bad('ambiguous light, the choice must be named')
                c = vis[0]
            else:
                if c not in vis:
                    raise Bad('robot %d cannot read %s (visible %s)' % (i, c, vis))
                if len(vis) > 1:
                    audit['amb'] += 1
            fr = kw.get('frac')
            inflight = st.ph[j] == EM and st.lnd[j] != st.pos[j]
            if fr is None:
                if inflight and not flier_at_takeoff:
                    raise Bad('robot %d is in flight; the point must be named' % j)
                seen = st.pos[j]
            else:
                if not inflight:
                    raise Bad('robot %d is not in flight' % j)
                if flier_at_takeoff:
                    seen = st.pos[j]          # reading (R1'): still at take-off
                else:
                    if not (0 <= fr <= 1):
                        raise Bad('flight fraction out of range')
                    seen = st.pos[j] + fr * (st.lnd[j] - st.pos[j])
                    audit['flight'] += 1
                    if 0 < fr < 1:
                        audit['interior'] += 1
            same = (st.pos[i] == seen)
            if same:
                audit['coloc'] += 1
            if c == st.col[i]:
                audit['own_colour'] += 1
            audit['rules'].add((same, st.col[i], c))
            nc, mv = algo(st.col[i], c, same)
            st.new[i] = nc
            st.dst[i] = (st.pos[i] if mv == STAY else
                         (st.pos[i] + seen) / 2 if mv == HALF else seen)
            st.ph[i] = BW

        elif ev == BW:
            st.ph[i] = EW
        elif ev == EW:
            st.col[i] = st.new[i]
            st.ph[i] = BM
        elif ev == BM:
            land = kw.get('land', st.dst[i])
            lo, hi = sorted((st.pos[i], st.dst[i]))
            if not (lo <= land <= hi):
                raise Bad('landing %s outside [%s,%s]' % (land, lo, hi))
            if land != st.dst[i]:
                audit['short'] += 1
                if delta is None:
                    raise Bad('rigid motion: a move may not stop short')
                need = min(delta, abs(st.dst[i] - st.pos[i]))
                if abs(land - st.pos[i]) < need:
                    raise Bad('move %s shorter than min(delta,|t-p|)=%s'
                              % (abs(land - st.pos[i]), need))
            if land != st.pos[i]:
                audit['flights'].append((audit['events'] + 1, i, st.pos[i],
                                         land, st.pos[j],
                                         st.ph[j] == EM and st.lnd[j] != st.pos[j]))
            st.lnd[i] = land
            st.ph[i] = EM
        elif ev == EM:
            st.pos[i] = st.lnd[i]
            st.ph[i] = LOOK
            st.cyc[i] += 1
        else:
            raise Bad('unknown event ' + ev)

        audit['events'] += 1
        # ---- invariants, re-derived here
        pts = [st.pos[0], st.pos[1]]
        for k in (0, 1):
            t = st.pending(k)
            if t is not None:
                pts.append(t)
        h = (min(pts), max(pts))
        if hull is not None and (h[0] < hull[0] or h[1] > hull[1]):
            raise Bad('the hull grew at event %d' % audit['events'])
        hull = h
        if st.pos[0] == st.pos[1]:
            audit['coincide'].append((audit['events'], st.pos[0],
                                      st.pending(0), st.pending(1)))
        if st.gathered(strict):
            audit['gathers'].append(audit['events'])
        if trace:
            print('  %3d  r%d.%-4s  pos %s %s  col %s%s  ph %s %s'
                  % (audit['events'], i + 1, ev, st.pos[0], st.pos[1],
                     st.col[0], st.col[1], st.ph[0], st.ph[1]))
    audit['cycles'] = tuple(st.cyc)
    return audit


# --------------------------------------------------------- THEOREM 1 block
def block_script(s):
    """the 20 events of B(s), normalised to x=0, y=1 (robot 0 at x, 1 at y)"""
    return [
        (0, LOOK, {'true': True}),          # 1
        (1, LOOK, {'true': True}),          # 2
        (0, BW, {}), (0, EW, {}),           # 3,4
        (1, BW, {}), (1, EW, {}),           # 5,6
        (0, BM, {}), (0, EM, {}),           # 7,8
        (1, BM, {}),                        # 9
        (0, LOOK, {'frac': s, 'true': True}),   # 10  <- the in-flight Look
        (1, EM, {}),                        # 11
        (1, LOOK, {'true': True}),          # 12
        (0, BW, {}), (0, EW, {}),           # 13,14
        (1, BW, {}), (1, EW, {}),           # 15,16
        (0, BM, {}), (0, EM, {}),           # 17,18
        (1, BM, {}), (1, EM, {}),           # 19,20
    ]


def theorem1(x, y, ss, delta, **kw):
    """iterate the block from S(x,y) with the flight fractions in ss"""
    st = State(x, B, y, B)
    tot = dict(amb=0, flight=0, interior=0, coloc=0, short=0, own=0,
               gathers=[], coincide=[], flights=[], rules=set())
    for s in ss:
        # the block is stated for the normalised picture; for general (x,y)
        # the SAME schedule and the SAME fraction are replayed, and the
        # fraction is measured along the flier's own path, so it transports.
        a = run(st, block_script(s), delta, **kw)
        for k, t in (('amb', 'amb'), ('flight', 'flight'), ('interior', 'interior'),
                     ('coloc', 'coloc'), ('short', 'short'), ('own', 'own_colour')):
            tot[k] += a[t]
        tot['gathers'] += a['gathers']
        tot['coincide'] += a['coincide']
        tot['flights'] += a['flights']
        tot['rules'] |= a['rules']
    return st, tot


# --------------------------------------------------------- THEOREM 2 blind
def theorem2_script(units):
    sc = [(0, LOOK, {}), (0, BW, {}),
          (1, LOOK, {'colour': W}), (1, BW, {}),
          (0, EW, {}), (0, BM, {'land': 'FIRST'}), (0, EM, {})]
    for _ in range(units):
        sc += [(0, LOOK, {'colour': 'OWN'}), (0, BW, {}),
               (1, EW, {}), (1, BM, {}), (1, EM, {}),
               (1, LOOK, {'colour': 'OWN'}), (1, BW, {}),
               (0, EW, {}), (0, BM, {}), (0, EM, {})]
    return sc


def theorem2(delta, span, first_land, units, **kw):
    st = State(F(0), W, span, W)
    # resolve the two symbolic placeholders against the live state
    audit = dict(events=0)
    sc = theorem2_script(units)
    out = None
    # we must resolve 'OWN' at replay time, so run event by event
    tot = dict(amb=0, flight=0, coloc=0, short=0, gathers=[], coincide=[],
               flights=[], ab=[])
    for (i, ev, kw0) in sc:
        kw1 = dict(kw0)
        if kw1.get('colour') == 'OWN':
            kw1['colour'] = st.col[i]
        if kw1.get('land') == 'FIRST':
            kw1['land'] = first_land
        if ev == LOOK and i == 0 and st.ph[1] != LOOK:
            pass
        a = run(st, [(i, ev, kw1)], delta, **kw)
        tot['amb'] += a['amb']; tot['flight'] += a['flight']
        tot['coloc'] += a['coloc']; tot['short'] += a['short']
        tot['gathers'] += a['gathers']; tot['coincide'] += a['coincide']
        tot['flights'] += a['flights']
        tot['events'] = a['events']
    return st, tot


def theorem2_pairs(delta, span, first_land, units):
    """recompute (a_k,b_k) the way HAND_PROOF.md 8.2 defines them"""
    st = State(F(0), W, span, W)
    head = [(0, LOOK, {}), (0, BW, {}), (1, LOOK, {'colour': W}), (1, BW, {}),
            (0, EW, {}), (0, BM, {'land': first_land}), (0, EM, {})]
    run(st, head, delta)
    pairs = []
    for _ in range(units):
        p, qprev = st.pos[0], st.pos[1]
        for (i, ev) in [(0, LOOK), (0, BW), (1, EW), (1, BM), (1, EM)]:
            run(st, [(i, ev, {'colour': st.col[i]} if ev == LOOK else {})], delta)
        pairs.append((st.pos[1] - p, qprev - p))
        for (i, ev) in [(1, LOOK), (1, BW), (0, EW), (0, BM), (0, EM)]:
            run(st, [(i, ev, {'colour': st.col[i]} if ev == LOOK else {})], delta)
    return pairs


# --------------------------------------------------------------------- main
def main():
    fails = []

    def expect(name, cond, extra=''):
        print('  %-64s %s%s' % (name, 'ok' if cond else '*** FAIL ***',
                                ('  ' + extra) if extra else ''))
        if not cond:
            fails.append(name)

    print('\n== controls: the checker must reject these ==')
    for nm, fn in [
        ('colour invented with no ambiguity',
         lambda: run(State(F(0), B, F(1), B), [(0, LOOK, {'colour': W})], F(1))),
        ('flight fraction for a standing robot',
         lambda: run(State(F(0), B, F(1), B), [(0, LOOK, {'frac': F(1, 2)})], F(1))),
        ('events out of order',
         lambda: run(State(F(0), B, F(1), B), [(0, EW, {})], F(1))),
        ('move shorter than min(delta,|t-p|)',
         lambda: run(State(F(0), B, F(4), B),
                     [(0, LOOK, {}), (0, BW, {}), (0, EW, {}),
                      (0, BM, {'land': F(1, 2)})], F(1))),
        ('partial move under rigid motion',
         lambda: run(State(F(0), B, F(4), B),
                     [(0, LOOK, {}), (0, BW, {}), (0, EW, {}),
                      (0, BM, {'land': F(2)})], None)),
    ]:
        try:
            fn()
            expect('rejects: ' + nm, False)
        except Bad as e:
            expect('rejects: ' + nm, True, '(%s)' % e)

    # a positive control: two W robots that look before either writes DO gather
    st = State(F(0), W, F(1), W)
    a = run(st, [(0, LOOK, {}), (1, LOOK, {})] +
            [(0, e, {}) for e in (BW, EW, BM, EM)] +
            [(1, e, {}) for e in (BW, EW, BM, EM)], F(1))
    expect('positive control: identical midpoints gather (strict predicate)',
           run(State(F(0), W, F(1), W),
               [(0, LOOK, {}), (1, LOOK, {})] +
               [(0, e, {}) for e in (BW, EW, BM, EM)] +
               [(1, e, {}) for e in (BW, EW, BM, EM)], F(1),
               strict=True)['gathers'] != [])

    print('\n== THEOREM 1: the block B(s), exact rationals ==')
    for s in [F(1, 2), F(1, 3), F(7, 8), F(1, 100), F(99, 100), F(2, 3)]:
        st, tot = theorem1(F(0), F(1), [s] * 6, None, strict=True)
        ok = (tot['gathers'] == [] and tot['short'] == 0 and tot['amb'] == 0
              and tot['coloc'] == 0 and st.pos[0] != st.pos[1])
        expect('s=%-7s 6 blocks, rigid, STRICT predicate, no gather' % s, ok,
               'gap %s  rules used %s' % (st.pos[0] - st.pos[1],
                                          sorted(tot['rules'])))
    # general (x,y), several deltas, varying s
    ss = [F(1, 2), F(1, 3), F(3, 4), F(1, 5), F(4, 5), F(1, 7), F(6, 7), F(9, 10)]
    for (x, y) in [(F(0), F(1)), (F(5), F(-3)), (F(-2), F(-1)), (F(1, 3), F(7, 3))]:
        for delta in [None, F(1, 10 ** 6), F(1), F(10 ** 6)]:
            st, tot = theorem1(x, y, ss, delta, strict=True)
            ok = tot['gathers'] == [] and tot['short'] == 0 and tot['amb'] == 0
            expect('x=%s y=%s delta=%s, 8 varying blocks' % (x, y, delta), ok)

    # the postcondition, checked against the closed form
    print('\n  postcondition x\' = (y+u)/2, y\' = (x+y)/2:')
    for (x, y) in [(F(0), F(1)), (F(5), F(-3)), (F(1, 3), F(7, 3))]:
        for s in [F(1, 2), F(1, 4), F(5, 6)]:
            st = State(x, B, y, B)
            run(st, block_script(s), None, strict=True)
            u = y + s * (x - y)
            expect('  x=%s y=%s s=%s' % (x, y, s),
                   st.pos[0] == (y + u) / 2 and st.pos[1] == (x + y) / 2
                   and st.ph == [LOOK, LOOK] and st.col == [B, B]
                   and st.dst[0] == st.pos[0] and st.dst[1] == st.pos[1])

    print('\n  the two degeneracies:')
    for s, what in [(F(0), 'near end'), (F(1), 'far end')]:
        st = State(F(0), B, F(1), B)
        a = run(st, block_script(s), None, strict=True)
        expect('  s=%s (%s) is NOT gather-free / derails' % (s, what),
               a['gathers'] != [] or a['coloc'] > 0,
               'gathers at %s, colocated looks %d' % (a['gathers'], a['coloc']))

    print('\n  under the CONTRARY reading (R1\'): a flier counts as at take-off')
    try:
        st = State(F(0), B, F(1), B)
        a = run(st, block_script(F(1, 2)), None, flier_at_takeoff=True, strict=True)
        # under (R1') event 10 is a CO-LOCATED Look, so the block is no longer
        # the execution of Theorem 1 at all: it consults a co-located rule and
        # the postcondition fails.  That is exactly what HAND_PROOF.md 12 says.
        expect('  (R1\') turns event 10 into a co-located Look', a['coloc'] == 1,
               'and the postcondition x\'=(y+u)/2 fails: r1 at %s' % st.pos[0])
    except Bad as e:
        expect('  block still gather-free under (R1\')', False, str(e))

    print('\n  light-window conventions (the block should need none of them):')
    for wnd in ('statement', 'wide', 'narrow'):
        st, tot = theorem1(F(0), F(1), [F(1, 2)] * 4, None, window=wnd, strict=True)
        expect('  window=%-9s gather-free (every read is the TRUE colour)' % wnd,
               tot['gathers'] == [] and tot['coloc'] == 0,
               'reads that a WIDER window would call ambiguous: %d' % tot['amb'])

    print('\n== THEOREM 2: the blind schedule ==')
    cases = [(F(1), F(4), F(1)), (F(1), F(4), F(5, 4)), (F(1), F(3), F(1)),
             (F(1, 3), F(10), F(1, 3)), (F(7, 5), F(101, 10), F(7, 5)),
             (F(1), F(201, 100), F(1)), (F(3, 7), F(100), F(3, 7)),
             (F(1), F(4), F(19, 10)), (F(2), F(9), F(2)), (F(1), F(10), F(3))]
    for (d, sp, L) in cases:
        # legality of the landing point of the one partial move
        legal_L = (d <= L < sp / 2)
        try:
            st, tot = theorem2(d, sp, L, 60, strict=True)
            ok = tot['gathers'] == [] and tot['short'] == 1 and tot['flight'] == 0
            expect('delta=%-5s span=%-8s L=%-5s 60 units' % (d, sp, L),
                   ok and legal_L,
                   'amb reads %d, coloc %d, coincidences %d'
                   % (tot['amb'], tot['coloc'], len(tot['coincide'])))
        except Bad as e:
            expect('delta=%-5s span=%-8s L=%-5s' % (d, sp, L), False, str(e))

    print('\n  the recurrence M(a,b) = -(1/2)(a, a+b) and the closed form:')
    for (d, sp, L) in cases[:6]:
        pairs = theorem2_pairs(d, sp, L, 40)
        a0, b0 = sp / 2 - L, sp - L
        good = True
        for n in range(20):
            want_even = ((F(-1, 2) ** n) * a0, (F(-1, 2) ** n) * (n * a0 + b0))
            want_odd = ((F(-1, 2) ** n) * (-(n * a0 + b0)),
                        (F(-1, 2) ** n) * ((1 - n) * a0 - b0))
            if pairs[2 * n] != want_even or pairs[2 * n + 1] != want_odd:
                good = False
                break
        expect('  delta=%-5s span=%-8s L=%-5s closed form for 20 periods' % (d, sp, L),
               good, '(a0,b0)=(%s,%s)' % (a0, b0))
        expect('  ... and no component vanishes in 40 units',
               all(p[0] != 0 and p[1] != 0 for p in pairs))

    print('\n  control: a COMPLETE first move must kill the blind schedule')
    try:
        theorem2(F(1), F(4), F(2), 3)
        expect('  complete first move blocked', False)
    except Bad as e:
        expect('  complete first move blocked', True, '(%s)' % e)

    print('\n  Theorem 2 needs the regular-light ambiguity:')
    try:
        theorem2(F(1), F(4), F(1), 3, window='narrow')
        expect('  fails under atomic lights (as documented)', False)
    except Bad as e:
        expect('  fails under atomic lights (as documented)', True, '(%s)' % e)

    print('\n== generously-gathered states really are absorbing ==')
    # from pos equal and pendings in {None, p}, every continuation stays put
    import itertools
    bad = 0
    for ph0 in (LOOK, BW, EW, BM, EM):
        for ph1 in (LOOK, BW, EW, BM, EM):
            for c0 in (W, B):
                for c1 in (W, B):
                    st = State(F(0), c0, F(0), c1)
                    st.ph = [ph0, ph1]
                    st.dst = [F(0), F(0)]
                    st.lnd = [F(0), F(0)]
                    if not st.gathered(False):
                        continue
                    # run 40 arbitrary events; positions must never move
                    for k in range(40):
                        i = k % 2
                        ev = st.ph[i]
                        kw = {}
                        if ev == LOOK:
                            vis = visible(st, 1 - i, 'statement')
                            kw['colour'] = vis[-1]
                        run(st, [(i, ev, kw)], F(1))
                        if st.pos != [F(0), F(0)]:
                            bad += 1
                            break
    expect('every generously-gathered state stays gathered (100 starts)', bad == 0)

    print('\n' + ('ALL INDEPENDENT CHECKS PASSED' if not fails
                  else 'FAILURES: %s' % fails))
    return 0 if not fails else 1


if __name__ == '__main__':
    raise SystemExit(main())
