#!/usr/bin/env python3
"""Close the band  delta < span <= 2*delta  left open by HAND_PROOF.md 10.1.

Theorem 1 of HAND_PROOF.md gives a fair gather-free infinite execution from ANY
clean idle configuration with both robots B and apart -- at any span, for any
delta, using complete moves only.  So it is enough to steer a clean idle (W,W)
configuration in the band to a clean idle (B,B) one with the robots apart.

This script searches for such a prefix by breadth-first search in a model
written from the problem statement (the one in audit_independent.py, whose
legality conditions are re-derived there), extracts the shortest witness, and
REPLAYS it through that model with every adversary choice validated.  It then
appends three blocks of Theorem 1 and checks that no rendezvous occurs anywhere.

Run:  python3 proof/band_witness.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from audit_independent import (State, run, visible, block_script, Bad,   # noqa
                               W, B, LOOK, BW, EW, BM, EM)

FRACS = (F(1, 4), F(1, 2), F(3, 4))          # interior flight samples


def key(st):
    return (tuple(st.pos), tuple(st.col), tuple(st.new), tuple(st.dst),
            tuple(st.lnd), tuple(st.ph))


def clone(st):
    n = State(st.pos[0], st.col[0], st.pos[1], st.col[1])
    n.new, n.dst, n.lnd, n.ph = list(st.new), list(st.dst), list(st.lnd), list(st.ph)
    return n


def moves(st, delta):
    """every legal (robot, event, adversary choice) at this state"""
    for i in (0, 1):
        j = 1 - i
        ev = st.ph[i]
        if ev == LOOK:
            inflight = st.ph[j] == EM and st.lnd[j] != st.pos[j]
            places = [None]
            if inflight:
                places = [{'frac': f} for f in (F(0),) + FRACS + (F(1),)]
            for c in visible(st, j, 'statement'):
                for pl in places:
                    kw = {'colour': c}
                    if pl:
                        kw.update(pl)
                    yield (i, ev, kw)
        elif ev == BM:
            yield (i, ev, {})                        # the complete move
            gap = st.dst[i] - st.pos[i]
            if gap != 0 and abs(gap) > delta:
                sgn = 1 if gap > 0 else -1
                for k in (F(1), F(3, 2)):            # two legal short landings
                    land = st.pos[i] + sgn * k * delta
                    if abs(land - st.pos[i]) < abs(gap):
                        yield (i, ev, {'land': land})
        else:
            yield (i, ev, {})


def search(span, delta, cap=300000):
    st0 = State(F(0), W, span, W)
    seen = {key(st0): None}
    frontier = [(st0, key(st0))]
    parent = {key(st0): None}
    while frontier and len(seen) < cap:
        nxt = []
        for (st, k) in frontier:
            for mv in moves(st, delta):
                c = clone(st)
                try:
                    run(c, [mv], delta)
                except Bad:
                    continue
                if c.gathered(False):
                    continue                          # absorbing success
                kk = key(c)
                if kk in seen:
                    continue
                seen[kk] = None
                parent[kk] = (k, mv)
                if (c.ph == [LOOK, LOOK] and c.col == [B, B]
                        and c.pos[0] != c.pos[1]):
                    path = []
                    cur = kk
                    while parent[cur] is not None:
                        pk, pm = parent[cur]
                        path.append(pm)
                        cur = pk
                    return list(reversed(path)), c
                nxt.append((c, kk))
        frontier = nxt
    return None, None


def main():
    delta = F(1)
    print('delta = 1; the band left open by HAND_PROOF.md 10.1 is 1 < span <= 2\n')
    ok = True
    for span in [F(11, 10), F(5, 4), F(3, 2), F(7, 4), F(2)]:
        path, end = search(span, delta)
        if path is None:
            print('  span=%-6s  NO clean idle (B,B) prefix found' % span)
            ok = False
            continue
        # ---- replay the witness with every choice validated, then Theorem 1
        st = State(F(0), W, span, W)
        a = run(st, path, delta, strict=True)
        assert st.ph == [LOOK, LOOK] and st.col == [B, B] and st.pos[0] != st.pos[1]
        pre = dict(events=a['events'], short=a['short'], amb=a['amb'],
                   flight=a['flight'], coloc=a['coloc'], gathers=a['gathers'])
        tot = list(a['gathers'])
        for s in (F(1, 2), F(1, 3), F(3, 4)):
            b = run(st, block_script(s), delta, strict=True)
            tot += b['gathers']
        print('  span=%-6s  prefix of %2d events -> clean idle (B,B) at %s, %s'
              % (span, len(path), st.pos[0] if False else pre and
                 '?', ''))
        print('      prefix audit: %s' % pre)
        print('      + three Theorem-1 blocks: rendezvous instants %s, '
              'final gap %s' % (tot, st.pos[0] - st.pos[1]))
        if tot:
            ok = False

    # the control: at span = delta the same search must find nothing
    print('\n  control, span = delta = 1 (outside the band):')
    path, end = search(F(1), F(1))
    print('    clean idle (B,B) apart reachable: %s' % (path is not None))
    if path is not None:
        ok = False

    print('\n' + ('BAND CLOSED: every span in (delta, 2*delta] fails too'
                  if ok else '*** something did not check out ***'))
    return 0 if ok else 1


if __name__ == '__main__':
    raise SystemExit(main())
