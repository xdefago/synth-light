"""Step-by-step probe of lasso_check's integer normalisation.

The Rust search never stores a rational.  It carries six i64 coordinates through
a x24 frame at every Look and renormalises (translate the minimum to 0, divide by
the gcd, drop if the maximum exceeds 2^50).  The question this probes is whether
that integer pipeline can drift away from the exact rational configuration it is
supposed to represent -- through a degenerate scale factor, a zero-width hull, an
i64 overflow or a truncating division.

So: transcribe the Rust arithmetic literally (`normalise`, the x24 Look frame,
the `same` test, `gathered`), run it in lock-step with an exact Fraction model
along random legal executions, and after EVERY event assert

    int_vector  ==  alpha * exact_vector + beta   for some alpha > 0

which is exactly the invariant the affine quotient needs.  Also record the
largest intermediate magnitude actually produced, to compare against i64.
"""
import random, sys
from fractions import Fraction as F
from math import gcd as _gcd

COORD_CAP = 1 << 50
SAMPLES = [0, 3, 4, 6, 8, 9, 12]
PH_LOOK, PH_BW, PH_EW, PH_BM, PH_EM = 0, 1, 2, 3, 4
M_STAY, M_HALF, M_OTHER = 0, 1, 2
MV = {'S': M_STAY, 'H': M_HALF, 'O': M_OTHER}

MAXMAG = [0]


def normalise(v):
    """literal transcription of `fn normalise` in src/bin/lasso_check.rs"""
    lo = min(v)
    g = 0
    for k in range(6):
        v[k] -= lo
        g = _gcd(g, abs(v[k]))
    if g > 1:
        for k in range(6):
            assert v[k] % g == 0, "gcd division is not exact"
            v[k] //= g
    return max(v) <= COORD_CAP


def parse(code, n, class_l):
    gs, acts = code.split('__')
    gs, acts = gs.split('_'), acts.split('_')
    D = {True: [[None] * n for _ in range(n)], False: [[None] * n for _ in range(n)]}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        mv, c = MV[a[0]], int(a[1])
        if class_l:
            D[True][me][ot] = D[False][me][ot] = (c, mv)
        else:
            D[g[2] == 's'][me][ot] = (c, mv)
    return D


def gathered(v, ph):
    if v[0] != v[3]:
        return False
    p = v[0]
    for i in (0, 1):
        if ph[i] == PH_LOOK:
            continue
        if ph[i] == PH_EM:
            if v[3 * i + 2] != p:
                return False
        elif v[3 * i + 1] != p:
            return False
    return True


def affine_ok(iv, xv):
    """iv (ints) must be a positive-affine image of xv (Fractions)"""
    piv = next((k for k in range(6) if xv[k] != xv[0]), None)
    if piv is None:
        return all(a == iv[0] for a in iv)          # degenerate: both constant
    alpha = F(iv[piv] - iv[0], 1) / (xv[piv] - xv[0])
    if alpha <= 0:
        return False
    beta = iv[0] - alpha * xv[0]
    return all(F(iv[k]) == alpha * xv[k] + beta for k in range(6))


def succs(D, n, light, iv, xv, ph, col, ncol, i):
    """all legal successors of advancing robot i, integer and exact in lock-step"""
    o = 1 - i
    out = []
    if ph[i] == PH_LOOK:
        if ph[o] == PH_EW and ncol[o] != col[o]:
            seen = ([col[o]] if light == 'atomic' else
                    [col[o], ncol[o]] if light == 'regular' else list(range(n)))
        else:
            seen = [col[o]]
        in_flight = ph[o] == PH_EM and iv[3 * o + 2] != iv[3 * o]
        nsamp = len(SAMPLES) if in_flight else 1
        po, lo_ = iv[3 * o], iv[3 * o + 2]
        xpo, xlo = xv[3 * o], xv[3 * o + 2]
        for si in range(nsamp):
            k = SAMPLES[si]
            q = (12 - k) * po + k * lo_
            xq = xpo * F(12 - k, 12) + xlo * F(k, 12)
            MAXMAG[0] = max(MAXMAG[0], abs(q), abs(12 * iv[3 * i]))
            same = 12 * iv[3 * i] == q
            assert same == (xv[3 * i] == xq), "the `same` test disagrees with exact rationals"
            for c in seen:
                nc, mv = D[same][col[i]][c]
                t = [x * 24 for x in iv]
                xt = list(xv)
                t[3 * i + 1] = (24 * iv[3 * i] if mv == M_STAY else
                                12 * iv[3 * i] + q if mv == M_HALF else 2 * q)
                xt[3 * i + 1] = (xv[3 * i] if mv == M_STAY else
                                 (xv[3 * i] + xq) / 2 if mv == M_HALF else xq)
                MAXMAG[0] = max(MAXMAG[0], max(abs(x) for x in t))
                nph, ncl, nnc = list(ph), list(col), list(ncol)
                nph[i], nnc[i] = PH_BW, nc
                if not normalise(t) or gathered(t, nph):
                    continue
                out.append((t, xt, nph, ncl, nnc))
    elif ph[i] == PH_BW:
        nph = list(ph); nph[i] = PH_EW
        if not gathered(iv, nph):
            out.append((list(iv), list(xv), nph, list(col), list(ncol)))
    elif ph[i] == PH_EW:
        nph, ncl = list(ph), list(col)
        nph[i], ncl[i] = PH_BM, ncol[i]
        if not gathered(iv, nph):
            out.append((list(iv), list(xv), nph, ncl, list(ncol)))
    elif ph[i] == PH_BM:
        t, xt = list(iv), list(xv)
        t[3 * i + 2] = iv[3 * i + 1]
        xt[3 * i + 2] = xv[3 * i + 1]
        nph = list(ph); nph[i] = PH_EM
        if normalise(t) and not gathered(t, nph):
            out.append((t, xt, nph, list(col), list(ncol)))
    else:
        t, xt = list(iv), list(xv)
        t[3 * i] = t[3 * i + 1] = iv[3 * i + 2]
        xt[3 * i] = xt[3 * i + 1] = xv[3 * i + 2]
        nph = list(ph); nph[i] = PH_LOOK
        if normalise(t) and not gathered(t, nph):
            out.append((t, xt, nph, list(col), list(ncol)))
    return out


def run(code, n, class_l, light, steps, rng):
    D = parse(code, n, class_l)
    col = [rng.randrange(n), rng.randrange(n)]
    ncol = list(col)
    ph = [PH_LOOK, PH_LOOK]
    iv = [0, 0, 0, 1, 1, 1]
    xv = [F(0), F(0), F(0), F(1), F(1), F(1)]
    checks = 0
    for _ in range(steps):
        cand = []
        for i in (0, 1):
            cand += succs(D, n, light, iv, xv, ph, col, ncol, i)
        if not cand:
            break
        iv, xv, ph, col, ncol = rng.choice(cand)
        if not affine_ok(iv, xv):
            raise AssertionError(f"integer state is NOT an affine image of the exact state\n"
                                 f"  int   = {iv}\n  exact = {xv}\n  code  = {code}")
        if max(iv) == 0:
            raise AssertionError(f"zero-width hull stored (degenerate scale): {code}")
        checks += 1
    return checks


def main():
    n = int(sys.argv[1]); class_l = sys.argv[2] == 'L'
    light = sys.argv[3]; ntrial = int(sys.argv[4]); steps = int(sys.argv[5])
    rng = random.Random(12345)
    gs = ("_".join(f"{a}{b}" for a in range(n) for b in range(n)) if class_l
          else "_".join(f"{a}{b}{s}" for s in "sd" for a in range(n) for b in range(n)))
    ncell = n * n if class_l else 2 * n * n
    total = 0
    for _ in range(ntrial):
        code = gs + "__" + "_".join(rng.choice("SHO") + str(rng.randrange(n))
                                    for _ in range(ncell))
        total += run(code, n, class_l, light, steps, rng)
    print(f"OK  {ntrial} executions, {total} events, every integer state an affine "
          f"image of the exact state, no zero-width hull stored")
    print(f"    largest intermediate magnitude seen: {MAXMAG[0]}  "
          f"(i64 max 9223372036854775807, headroom x{9223372036854775807 // max(1, MAXMAG[0])})")
    print(f"    worst case bound: 24 * COORD_CAP = {24 * COORD_CAP}  "
          f"(headroom x{9223372036854775807 // (24 * COORD_CAP)})")


if __name__ == '__main__':
    main()
