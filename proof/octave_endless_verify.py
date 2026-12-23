#!/usr/bin/env python3
"""Independent check of endless-run certificates written by octave_cegis.cpp (file OUT.endless).

A certificate line reads
  # endless MODE x in (a, b) start A B col C steps CH lasso i k scale +-2^e
followed by the table. For every x in the open interval (a, b) the offset before step 0 is
A x + B, and the colour is C. Offset o, distance d = |o|, unit u = 2^floor(log2 d), sg = sign o;
the length of an entry at o is  STEP c: sg c u,  REACH c: sg (d - c u),  HALF: o / 2.

MODE HALTS (Lean: halts_of_solves): both robots idle with colour C at distance d.
  S (solo step): the entry (C reads C) keeps C and is not REACH 0; o -> o - len.
  Y (synchronous step): the entry is not HALF; o -> o - 2 len; C -> its new colour.
MODE STOP (explicit execution): C is the colour of the mover, the other colour that of the
  stopper, idle at offset 0.
  M: the entry (stopper reads C) at d is STEP 0 keeping the stopper's colour; the entry
  (C reads stopper) keeps C and is not REACH 0; o -> o - len.

Each step needs all the offsets of the piece in one class (an open class unless the offset is
a constant) and nonzero. The lasso: the offsets after step k, times +-2^e, lie inside the
offsets after step i < k, with the same colour. The table is invariant under scaling by 2^P
and the steps commute with o -> -o, so steps i..k then repeat forever for every x of (a, b).

usage: octave_endless_verify.py FILE
"""
import sys
import re
from fractions import Fraction as F
from octave_verify import parse_table


def octave(d):
    k = 0
    while d >= F(2) ** (k + 1):
        k += 1
    while d < F(2) ** k:
        k -= 1
    return k


def cls_of(d, P, M):
    """class key and unit of a distance d > 0, and the bounds of its open class"""
    k = octave(d)
    u = F(2) ** k
    r = (d / u - 1) * M
    j = r.numerator // r.denominator
    bp = r.denominator == 1
    lo, hi = u * (1 + F(j, M)), u * (1 + F(j + 1, M))
    return (k % P, j, 0 if bp else 1), u, lo, hi


def length(ent, o, P, M):
    d = abs(o)
    sg = 1 if o > 0 else -1
    _, u, _, _ = cls_of(d, P, M)
    nc, kind, c = ent
    if kind == 'S':
        return sg * c * u
    if kind == 'R':
        return sg * (d - c * u)
    if kind == 'H':
        return o / 2
    raise AssertionError('entry at distance 0')


def check(head, lines):
    m = re.match(r'# endless (HALTS|STOP) x in \((-?\d+)/(\d+), (-?\d+)/(\d+)\) start (-?\d+)/(\d+) (-?\d+)/(\d+) '
                 r'col ([WB]) steps ([SYM]+) lasso (\d+) (\d+) scale ([+-])2\^(-?\d+)', head)
    assert m, 'bad certificate line'
    mode = m.group(1)
    a, b = F(int(m.group(2)), int(m.group(3))), F(int(m.group(4)), int(m.group(5)))
    A, B = F(int(m.group(6)), int(m.group(7))), F(int(m.group(8)), int(m.group(9)))
    col = 'WB'.index(m.group(10))
    chs = m.group(11)
    i, k = int(m.group(12)), int(m.group(13))
    sg = 1 if m.group(14) == '+' else -1
    e = int(m.group(15))
    pm = re.match(r'# P=(\d+) M=(\d+)', lines[0])
    P, M = int(pm.group(1)), int(pm.group(2))
    tab = parse_table(lines[1:5], P, M)
    assert a < b and len(chs) == k and 0 <= i < k
    maps = [(A, B, col)]
    for ch in chs:
        A, B, col = maps[-1]
        e1, e2 = A * a + B, A * b + B
        assert e1 != 0 and e2 != 0 and (e1 > 0) == (e2 > 0), 'offset reaches 0'
        d1, d2 = min(abs(e1), abs(e2)), max(abs(e1), abs(e2))
        key, u, lo, hi = cls_of((d1 + d2) / 2, P, M)
        if A != 0:
            assert key[2] == 1 and lo <= d1 and d2 <= hi, 'piece not inside one open class'
        o = (e1 + e2) / 2      # the entry is the same for all x of the piece; len is affine on it
        if mode == 'HALTS':
            ent = tab[(col, col, key)]
            nc, kind, c = ent
            if ch == 'S':
                assert nc == col and not (kind == 'R' and c == 0), 'solo step not allowed'
                f = 1
            else:
                assert ch == 'Y' and kind != 'H', 'synchronous step not allowed'
                f = 2
            ncol = col if ch == 'S' else nc
        else:
            assert ch == 'M'
            st = tab[(1 - col, col, key)]
            assert st[0] == 1 - col and st[1] == 'S' and st[2] == 0, 'the stopper does not stay'
            ent = tab[(col, 1 - col, key)]
            nc, kind, c = ent
            assert nc == col and not (kind == 'R' and c == 0), 'the mover does not keep'
            f, ncol = 1, col
        # new offset o - f len(o), affine in x on the piece
        s = 1 if e1 > 0 else -1
        if kind == 'S':
            nA, nB = A, B - f * s * c * u
        elif kind == 'R':          # len = o - s c u
            nA, nB = A - f * A, B - f * (B - s * c * u)
        else:                      # len = o / 2
            nA, nB = A - f * A / 2, B - f * B / 2
        # cross-check with the direct formula at the middle of the piece
        xm = (a + b) / 2
        assert nA * xm + nB == o - f * length(ent, o, P, M), 'affine map mismatch'
        assert not (nA == 0 and nB == 0), 'the run ends'
        maps.append((nA, nB, ncol))
    Ai, Bi, ci = maps[i]
    Ak, Bk, ck = maps[k]
    assert ci == ck, 'colours differ'
    s1, s2 = sorted((Ai * a + Bi, Ai * b + Bi))
    t1, t2 = sorted((sg * F(2) ** e * (Ak * a + Bk), sg * F(2) ** e * (Ak * b + Bk)))
    assert e % P == 0, 'scale not a power of 2^P'
    assert s1 <= t1 and t2 <= s2, 'no lasso'
    # the last state must not be 0 either
    assert t1 != 0 and t2 != 0 and (t1 > 0) == (t2 > 0)
    return mode


def main():
    txt = open(sys.argv[1]).read().split('\n')
    ok = bad = 0
    modes = {}
    j = 0
    while j < len(txt):
        if txt[j].startswith('# endless'):
            try:
                md = check(txt[j], txt[j + 1:j + 6])
                ok += 1
                modes[md] = modes.get(md, 0) + 1
            except AssertionError as ex:
                bad += 1
                print('REJECTED line %d: %s' % (j + 1, ex))
            j += 6
        else:
            j += 1
    print('%d certificates checked: %d accepted %s, %d rejected' % (ok + bad, ok, modes, bad))


if __name__ == '__main__':
    main()
