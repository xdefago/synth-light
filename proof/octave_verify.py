#!/usr/bin/env python3
"""Independent check of refutation certificates written by octave_cegis.cpp (cert=K, file OUT.certs).

A certificate gives a table (period P octaves, M breakpoints per octave), a start, and a
path then a cycle of states, each step with the robot that acts and, for a Look, the point
read and the colour read. The check re-derives every transition from the model:

  phases LOOK -> BW -> EW -> BM -> (EM ->) LOOK; the colour changes at EW -> BM; in EW a robot
  that changes colour shows either colour (regular lights); a robot in EM can be read at any
  point of its segment; rigid moves (EM -> LOOK lands on the destination).
  Entry at distance x > 0: k = floor(log2 x), unit u = 2^k, class = (k mod P, j, open) with
  x/u - 1 in [j/M, (j+1)/M), open unless x/u - 1 = j/M.  Moves, s = direction of the point read:
  STEP c: pos + s c u;  REACH c: p - s c u;  HALF: pos + s x/2.  At distance 0: stay.

and accepts a listed state if it equals the computed successor up to a translation, a mirror
and a scaling by 2^(P m) (the table is invariant under these). The cycle must close exactly,
contain steps of both robots, and no state may be gathered. Positions are integers over
U = 1009 * 2^40.

usage: octave_verify.py CERTFILE [MAX]
"""
import sys
from fractions import Fraction as F

U = 1009 * 2**40
LOOK, BW, EW, BM, EM = range(5)


def parse_table(lines, P, M):
    names = {'0': ('zero',)}
    for kp in range(P):
        for j in range(M):
            v = 2**kp * F(M + j, M)
            w = 2**kp * F(M + j + 1, M)
            names['[%g]' % float(v)] = (kp, j, 0)
            names['(%g,%g)' % (float(v), float(w))] = (kp, j, 1)
    tab = {}
    for ln in lines:
        head, rest = ln.split(':', 1)
        a, _, b = head.split()
        c, g = 'WB'.index(a), 'WB'.index(b)
        for tok in rest.split():
            key, code = tok.rsplit(':', 1)
            cls = names[key]
            nc = 'WB'.index(code[0])
            if cls == ('zero',):
                tab[(c, g, cls)] = (nc, 'Z', 0)
            elif code[1] == 'H':
                tab[(c, g, cls)] = (nc, 'H', 0)
            else:
                tab[(c, g, cls)] = (nc, code[1], F(code[2:]))
    return tab


def classify(x, P, M):
    y = F(x, U)
    k = 0
    while y >= 2**(k + 1):
        k += 1
    while y < F(2)**k:
        k -= 1
    u = F(2)**k
    r = (y / u - 1) * M
    j = r.numerator // r.denominator
    return (k % P, j, 0 if r.denominator == 1 else 1), u * U


def successor(st, who, p, g, tab, P, M):
    r = [list(st[0:5]), list(st[5:10])]   # pos, dest, col, ph, ncol
    me, ot = r[who], r[1 - who]
    ph = me[3]
    if ph == LOOK:
        if ot[3] == EM:
            lo, hi = min(ot[0], ot[1]), max(ot[0], ot[1])
            assert lo <= p <= hi, 'read point off the segment'
        else:
            assert p == ot[0], 'read point is not the idle robot'
        vis = {ot[2], ot[4]} if (ot[3] == EW) else {ot[2]}
        assert g in vis, 'colour not visible'
        x = abs(p - me[0])
        if x == 0:
            nc = tab[(me[2], g, ('zero',))][0]
            dest = me[0]
        else:
            cls, u = classify(x, P, M)
            nc, kind, c = tab[(me[2], g, cls)]
            s = 1 if p > me[0] else -1
            if kind == 'S':
                dest = me[0] + s * c * u
            elif kind == 'R':
                dest = p - s * c * u
            else:
                dest = me[0] + s * F(x, 2)
            assert dest.denominator == 1 if isinstance(dest, F) else True, 'destination not representable'
            dest = int(dest)
        me[1], me[4], me[3] = dest, nc, BW
    elif ph == BW:
        me[3] = EW
    elif ph == EW:
        me[3], me[2] = BM, me[4]
    elif ph == BM:
        me[3] = LOOK if me[1] == me[0] else EM
    else:
        me[3], me[0], me[4] = LOOK, me[1], me[2]
    return tuple(r[0] + r[1])


def similar(a, b, P):
    """b = sigma 2^(P m) a + t on the four coordinates, discrete parts equal"""
    if a[2:5] != b[2:5] or a[7:10] != b[7:10]:
        return False
    ca = [a[0], a[1], a[5], a[6]]
    cb = [b[0], b[1], b[5], b[6]]
    sa, sb = max(ca) - min(ca), max(cb) - min(cb)
    if sa == 0 or sb == 0:
        return sa == sb == 0
    ratio = F(sb, sa)
    m = 0
    q = F(1)
    while q < ratio and m < 64:
        q *= 2**P
        m += 1
    while q > ratio and m > -64:
        q /= 2**P
        m -= 1
    if q != ratio:
        return False
    for sig in (1, -1):
        t = cb[0] - sig * q * ca[0]
        if all(cb[i] == sig * q * ca[i] + t for i in range(4)):
            return True
    return False


def gathered(st):
    def settled(pos, dest, ph, pt):
        if ph == LOOK:
            return pos == pt
        if ph == EM:
            return False
        return pos == pt and dest == pt
    return settled(st[0], st[1], st[3], st[0]) and settled(st[5], st[6], st[8], st[0])


def check(block, P, M):
    tab_lines = [l for l in block if ' reads ' in l]
    tab = parse_table(tab_lines, P, M)
    body = [l for l in block if l.split()[0] in ('start', 'state', 'step', 'cycle', 'end')]
    states, steps, cyc_at = [], [], None
    for l in body:
        w = l.split()
        if w[0] == 'state':
            states.append(tuple(int(v) for v in w[1:]))
        elif w[0] == 'step':
            steps.append((int(w[1]), None if w[2] == '-' else int(w[2]), int(w[3])))
        elif w[0] == 'cycle':
            cyc_at = len(states) - 1
    s0 = states[0]
    assert s0[3] == s0[8] == LOOK and s0[2] == s0[4] and s0[7] == s0[9] and s0[0] == s0[1] and s0[5] == s0[6] \
        and s0[0] != s0[5], 'start is not initial'
    assert len(steps) == len(states) - 1
    for i, (who, p, g) in enumerate(steps):
        nxt = successor(states[i], who, p, g, tab, P, M)
        assert similar(nxt, states[i + 1], P), 'step %d does not lead to the listed state' % i
        assert not gathered(states[i + 1]), 'gathered state %d' % (i + 1)
    assert cyc_at is not None and states[-1] == states[cyc_at], 'the cycle does not close'
    whos = {w for (w, _, _) in steps[cyc_at:]}
    assert whos == {0, 1}, 'the cycle lacks steps of a robot'
    return len(steps) - cyc_at, cyc_at


def main():
    fn = sys.argv[1]
    mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    blocks, cur = [], None
    for l in open(fn):
        l = l.rstrip('\n')
        if l.startswith('# certificate'):
            cur = []
            blocks.append(cur)
        elif cur is not None:
            cur.append(l)
    ok = bad = 0
    for b in blocks[:mx]:
        hdr = [l for l in b if l.startswith('# P=')][0].split()
        P, M = int(hdr[1][2:]), int(hdr[2][2:])
        try:
            n, pre = check(b, P, M)
            ok += 1
        except AssertionError as e:
            bad += 1
            print('REJECTED:', e)
            print('\n'.join(l for l in b if ' reads ' in l))
    print('%d certificates checked: %d accepted, %d rejected' % (ok + bad, ok, bad))


if __name__ == '__main__':
    main()
