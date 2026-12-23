#!/usr/bin/env python3
"""Closes the band  delta < span <= 2*delta  that HAND_PROOF.md 10.1 left open
-- and, with it, the whole clean idle (W,W) regime above delta.

Theorem 1 of HAND_PROOF.md gives a fair gather-free infinite execution from ANY
clean idle configuration with both robots B and apart: any span, any delta,
complete moves only.  So it suffices to steer a clean idle (W,W) configuration
to a clean idle (B,B) one with the robots apart.  That is a finite reachability
question, and it has a fifteen-event answer whenever  span > delta.

    PREFIX P(span, L),  for any delta > 0, any span > delta, and any landing
    point L with  0 < L < span/2  and  L <= span - delta :

      1  r1.Look    r2 idle at `span`, truthful W      (W,W) -> ToHalf span/2, flip B
      2  r1.BW      r1's light is now flipping W -> B
      3  r2.Look    r1 mid-write: the adversary shows B (regular lights)
                    r1 is stationary at 0 (the write precedes the move)
                                                       (W,B) -> ToOther 0, keep W
      4  r2.BW      5  r2.EW    r2 republishes W (not a flip: no ambiguity spent)
      6  r2.BM      the commanded move span -> 0 is longer than delta, so it may
                    STOP SHORT: it lands at L, and |L - span| >= delta
      7  r2.EM
      8  r2.Look    r1 is STILL mid-write: the adversary now shows W
                                                       (W,W) -> ToHalf L/2, flip B
      9  r1.EW      r1 publishes B
     10  r1.BM     11  r1.EM    r1 completes 0 -> span/2
     12  r2.BW     13  r2.EW    r2 publishes B
     14  r2.BM     15  r2.EM    r2 completes L -> L/2

    Exit: r1 at span/2 and r2 at L/2, both B, both idle, apart -- and the two
    robots never once occupy the same point.  Theorem 1 takes over from there.

One partial move, two uses of the regular-light ambiguity, NO in-flight
observation.  The condition span > delta is what makes the partial move of
event 6 available, and it is exactly the complement of the one regime where the
algorithm is (still) believed to gather from a clean idle (W,W) start.

This file (a) rediscovers the prefix by breadth-first search over the model of
audit_independent.py, so that it is not merely asserted, and (b) verifies the
parametric family above, followed by three Theorem-1 blocks, over a grid of
(delta, span, L) in exact arithmetic, with every adversary choice validated.

Run:  python3 proof/band_witness.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from audit_independent import (State, run, visible, block_script, Bad,   # noqa
                               W, B, LOOK, BW, EW, BM, EM)

FRACS = (F(1, 4), F(1, 2), F(3, 4))          # interior flight samples


# ------------------------------------------------------------ the prefix P
def prefix(L):
    return [(0, LOOK, {'colour': W}), (0, BW, {}),
            (1, LOOK, {'colour': B}), (1, BW, {}), (1, EW, {}),
            (1, BM, {'land': L}), (1, EM, {}),
            (1, LOOK, {'colour': W}), (1, BW, {}),
            (0, EW, {}), (0, BM, {}), (0, EM, {}),
            (1, EW, {}), (1, BM, {}), (1, EM, {})]


def check_family():
    bad = []
    grid = []
    for d in (F(1), F(1, 7), F(10), F(3, 5), F(1, 1000), F(1000)):
        for mult in (F(101, 100), F(5, 4), F(3, 2), F(7, 4), F(2), F(5, 2),
                     F(4), F(233)):
            span = d * mult
            hi = min(span / 2, span - d)
            for frac in (F(1, 2), F(1, 10), F(9, 10)):
                L = hi * frac
                if not (0 < L < span / 2 and L <= span - d):
                    continue
                grid.append((d, span, L))
    for (d, span, L) in grid:
        st = State(F(0), W, span, W)
        try:
            a = run(st, prefix(L), d, strict=True)
        except Bad as e:
            bad.append((d, span, L, 'prefix illegal: %s' % e))
            continue
        if not (st.ph == [LOOK, LOOK] and st.col == [B, B]
                and st.pos[0] != st.pos[1]):
            bad.append((d, span, L, 'exit is not clean idle (B,B) apart'))
            continue
        if st.pos != [span / 2, L / 2]:
            bad.append((d, span, L, 'exit positions %s' % st.pos))
            continue
        if a['gathers'] or a['coincide'] or a['coloc'] or a['flight']:
            bad.append((d, span, L, 'audit: %s %s %s %s'
                        % (a['gathers'], a['coincide'], a['coloc'], a['flight'])))
            continue
        if a['short'] != 1 or a['amb'] != 2:
            bad.append((d, span, L, 'expected exactly 1 partial move and 2 '
                                    'ambiguous reads, got %d and %d'
                        % (a['short'], a['amb'])))
            continue
        # ---- and now Theorem 1 runs for ever from the exit
        try:
            for s in (F(1, 2), F(1, 3), F(3, 4), F(9, 10), F(1, 8)):
                b = run(st, block_script(s), d, strict=True)
                if b['gathers'] or b['short'] or b['amb'] or b['coloc']:
                    bad.append((d, span, L, 'Theorem 1 block audit %s' % b))
                    raise StopIteration
        except StopIteration:
            continue
        if st.pos[0] == st.pos[1]:
            bad.append((d, span, L, 'gathered after the blocks'))
    return len(grid), bad


# ------------------------------------------------- rediscovery by BFS ------
def key(st):
    return (tuple(st.pos), tuple(st.col), tuple(st.new), tuple(st.dst),
            tuple(st.lnd), tuple(st.ph))


def clone(st):
    n = State(st.pos[0], st.col[0], st.pos[1], st.col[1])
    n.new, n.dst, n.lnd, n.ph = list(st.new), list(st.dst), list(st.lnd), list(st.ph)
    return n


def moves(st, delta):
    for i in (0, 1):
        j = 1 - i
        ev = st.ph[i]
        if ev == LOOK:
            inflight = st.ph[j] == EM and st.lnd[j] != st.pos[j]
            places = [None] if not inflight else \
                [{'frac': f} for f in (F(0),) + FRACS + (F(1),)]
            for c in visible(st, j, 'statement'):
                for pl in places:
                    kw = {'colour': c}
                    if pl:
                        kw.update(pl)
                    yield (i, ev, kw)
        elif ev == BM:
            yield (i, ev, {})
            gap = st.dst[i] - st.pos[i]
            if gap != 0 and abs(gap) > delta:
                sgn = 1 if gap > 0 else -1
                for k in (F(1), F(3, 2)):
                    land = st.pos[i] + sgn * k * delta
                    if abs(land - st.pos[i]) < abs(gap):
                        yield (i, ev, {'land': land})
        else:
            yield (i, ev, {})


def search(span, delta, cap=300000):
    """shortest prefix from clean idle (W,W) to clean idle (B,B) apart"""
    st0 = State(F(0), W, span, W)
    parent = {key(st0): None}
    frontier = [(st0, key(st0))]
    while frontier and len(parent) < cap:
        nxt = []
        for (st, k) in frontier:
            for mv in moves(st, delta):
                c = clone(st)
                try:
                    run(c, [mv], delta)
                except Bad:
                    continue
                if c.gathered(False):
                    continue
                kk = key(c)
                if kk in parent:
                    continue
                parent[kk] = (k, mv)
                if (c.ph == [LOOK, LOOK] and c.col == [B, B]
                        and c.pos[0] != c.pos[1]):
                    path, cur = [], kk
                    while parent[cur] is not None:
                        pk, pm = parent[cur]
                        path.append(pm)
                        cur = pk
                    return list(reversed(path)), c
                nxt.append((c, kk))
        frontier = nxt
    return None, None


def main():
    ok = True
    print('1.  the prefix, rediscovered by breadth-first search (delta = 1)')
    for span in [F(11, 10), F(3, 2), F(2)]:
        path, end = search(span, F(1))
        if path is None:
            print('    span=%-7s no clean idle (B,B) prefix found' % span)
            ok = False
            continue
        print('    span=%-7s shortest prefix: %2d events, exit (B,B) at %s, %s'
              % (span, len(path), end.pos[0], end.pos[1]))
    print('    control, span = delta = 1 (outside the regime):')
    path, _ = search(F(1), F(1))
    print('      clean idle (B,B) apart reachable: %s  (expected False)'
          % (path is not None))
    if path is not None:
        ok = False

    print('\n2.  the parametric family P(span,L) + three Theorem-1 blocks')
    n, bad = check_family()
    print('    %d parameter triples (delta, span, L) checked, %d failures'
          % (n, len(bad)))
    for b in bad[:10]:
        print('      FAIL %s' % (b,))
    if bad:
        ok = False

    print('\n3.  the prefix is NOT available at or below delta')
    for mult in (F(1), F(1, 2), F(99, 100)):
        span = mult
        # every legal L would have to satisfy L <= span - delta <= 0
        avail = (span - F(1)) > 0
        print('    span = %-5s delta = 1 :  a partial move on ToOther is %s'
              % (span, 'available' if avail else 'NOT available (span <= delta)'))

    print('\n' + ('BAND CLOSED: clean idle (W,W) fails for EVERY span > delta'
                  if ok else '*** something did not check out ***'))
    return 0 if ok else 1


if __name__ == '__main__':
    raise SystemExit(main())
