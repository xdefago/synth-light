#!/usr/bin/env python3
"""Fixed units, fractions or lengths from a countable field: the adversary of Lengths.lean.

`RegularLights.no_rendezvous_of_field_lengths_near` and
`RegularLights.no_rendezvous_of_field_lengths` (lean/RegularLights/Lengths.lean,
Theorem 28 of the note) prove that, with a common known unit, an algorithm fails
if each same-colour entry is a fraction of the way towards the other robot that
lies in a countable field K and is not 1, or a move whose LENGTH lies in K. This
covers steps of fixed length on whole ranges of distances, which defeat the
adversary of Theorem 27 (fractions_check.py).

This script runs the adversary of that proof, event by event, with the model of
fractions_check.py (Look, BeginWrite, EndWrite, BeginMove, EndMove; regular
lights; in-flight reads; unit Looks; every Look reads the looking robot's own
colour), on random tables. Here K is played by M, the rationals whose
denominator has no prime factor but 2, 3 and 5: the fractions and lengths of the
tables lie in M, with (1 - s) and (1 - 2s) invertible in M, so M has the
closure properties `Lengths.res` and `Lengths.sym` that the proof uses. The start
distance and the points read in flight have a large prime in their denominator,
so they are outside M.

The adversary is that of Theorem 27 without the reach cases, and every choice of
a point avoids sending the reader into c + M rather than onto c. The invariant
is checked exactly at every step (`HeldK`, `FlyingK`):
  held  : u - w and v - w not in M; if the idle robot has the colour the frozen
          one leaves and v != u, v - w' and v - D' not in M
  flying: x - l not in M
The run stops with an error if a Look is not allowed, if the robots gather, if
the invariant fails, or if no point avoids the bad sets.

Tables (keep or flip, move per band of distances; bands by octave, shifted
octave or powers of 3):
  SH+Qq    Stay, ToHalf, 2^floor(log2 x), half of it            (fractions in [0, 1])
  many     fractions 0, 1/5, 1/3, 1/2, 2/3 and quantized lengths
  lengths  Stay and quantized lengths only
  away     fractions -1, -1/2, 0, 1/2, 3/2, 2 and quantized lengths -1, 1/2, 1, 2
           times 2^floor(log2 x): moves away from the other robot and past it
           (no condition on the range; the box check is off)

Outcomes per table: ok (all steps done); refuted (the run met an endless
keep-run, or a keep entry that stays or reaches, which
`no_rendezvous_of_endless_keep_run` refutes); stuck (should not happen).

Run:  python3 proof/lengths_check.py              # 50 tables of each sort, 100 steps
      python3 proof/lengths_check.py 300 200      # about 2 minutes
"""
import hashlib, math, os, random, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fractions_check as fc
from fractions_check import idle, look, step, upto, finish, solo, LOOK, BW, EW, BM, EM, EMLOG

class Stuck(Exception): pass
class Refuted(Exception): pass

def inM(q):
    n = q.denominator
    for p in (2, 3, 5):
        while n % p == 0:
            n //= p
    return n == 1

def log2floor(y):
    k = y.numerator.bit_length() - y.denominator.bit_length()
    while F(2) ** k > y: k -= 1
    while F(2) ** (k + 1) <= y: k += 1
    return k

class Table:
    def __init__(self, seed, atoms, sort):
        r = random.Random(seed)
        self.seed, self.atoms, self.sort = seed, atoms, sort
        self.pkeep = r.choice([0.0, 0.15, 0.3, 0.5])
        self.w = [r.random() + 0.05 for _ in atoms]
        self.m = r.randint(1, 4)
        self.off = r.random()
        self.cache = {}
    def band(self, y):
        if self.sort == 'octave':
            return log2floor(y) % self.m
        if self.sort == 'shifted':
            return math.floor(math.log2(float(y)) + self.off) % self.m
        return math.floor(math.log(float(y), 3) + self.off) % self.m
    def draw(self, rng):
        return rng.random() < self.pkeep, rng.choices(self.atoms, weights=self.w)[0]
    def __call__(self, c, y):
        assert y > 0
        b = self.band(y)
        if b not in self.cache:
            rng = random.Random(hashlib.sha256(f"{self.seed}|{b}".encode()).digest())
            self.cache[b] = (self.draw(rng), self.draw(rng))
        keep, (kind, v) = self.cache[b][c]
        lam = v if kind == 'f' else v * F(2) ** log2floor(y) / y
        if lam == 1 and not inM(y):
            raise AssertionError('reach outside M: table not in the class')
        if keep and lam in (0, 1):
            raise Refuted('keep and stay or reach')
        return keep, lam

def keep_run(T, u, w, c):
    n = 0
    while True:
        keep, s = T(c, abs(u - w))
        if not keep:
            return w, w + (u - w) * s
        w = w + (u - w) * s
        n += 1
        if n > 300:
            raise Refuted('endless keep run')

PR = [1000003, 1000033, 1000037, 1000039, 1000081, 1000099, 1000117, 1000121]
def generic(a, b, rng, w, bad, dest):
    lo, hi = min(a, b), max(a, b)
    for _ in range(200):
        P = rng.choice(PR)
        p = lo + (hi - lo) * F(rng.randint(1, P - 1), P)
        if p == w:
            continue
        d = dest(p)
        if any(inM(d - c) for c in bad):
            continue
        return p
    raise Stuck('no generic point')

def check(T, form):
    kind = form[0]
    if kind == 'held':
        _, i, u, v, f, w, kap = form
        assert not inM(u - w) and not inM(v - w), 'held: gap in M'
        if kap == f and v != u:
            w1, D1 = keep_run(T, u, w, f)
            assert not inM(v - w1) and not inM(v - D1), 'held: keep-run condition'
    else:
        _, z, a, l, k, x = form
        assert a != l and not inM(x - l), 'flying: gap in M'

def held_cfg(st, i):
    """read the Held form off a configuration: i frozen in EW, flipping"""
    F_, A_ = st[i], st[1 - i]
    assert F_[2] == EW and F_[3] != F_[1] and A_[2] == LOOK
    return ('held', i, F_[0], F_[4], F_[1], A_[0], A_[1])

def fly_cfg(st, z):
    Z, X = st[z], st[1 - z]
    assert Z[2] == EM and X[2] == LOOK and Z[1] == X[1]
    return ('fly', z, Z[0], Z[5], Z[1], X[0])

def form_of(st):
    for i in (0, 1):
        r, o = st[i], st[1 - i]
        if r[2] == EW and r[3] != r[1] and o[2] == LOOK:
            return held_cfg(st, i)
    for z in (0, 1):
        if st[z][2] == EM and st[1 - z][2] == LOOK:
            return fly_cfg(st, z)
    raise Stuck(f'no form: {st}')

def adv_step(T, st, rng):
    form = form_of(st)
    check(T, form)
    if form[0] == 'held':
        _, i, u, v, f, w, kap = form
        o = 1 - i
        if kap == f:                                         # R- / S-: keep-run, then handover
            n = 0
            while T(f, abs(u - st[o][0]))[0]:
                st = solo(T, st, o)
            keep, s = T(f, abs(u - st[o][0]))
            assert s != 1
            st = finish(step(look(T, st, o, u), o), i)
            return st, 'R- handover' if v != u else 'S- handover'
        if v != u:                                           # R+: read in flight
            lN, DN = keep_run(T, w, v, 1 - f)
            st = upto(st, i, EM)
            def dest(p):
                return w + (p - w) * T(1 - f, abs(p - w))[1]
            p = generic(u, v, rng, w, [v, lN, DN], dest)
            keep, s = T(1 - f, abs(p - w))
            if keep:
                st = upto(look(T, st, o, p), o, EM)
                return finish(st, i), 'R+ keep'
            return finish(step(look(T, st, o, p), o), i), 'R+ flip'
        # S: frozen stays, other reads it where it stands
        keep, s = T(1 - f, abs(u - w))
        if keep:
            st = upto(look(T, st, o, u), o, EM)
            return finish(st, i), 'S keep'
        if s == F(1, 2):
            return solo(T, st, o), 'S halve, solo'
        assert s != 1
        return finish(step(look(T, st, o, u), o), i), 'S handover'
    _, z, a, l, k, x = form
    xo = 1 - z
    lN, DN = keep_run(T, x, l, k)
    def dest(p):
        return x + (p - x) * T(k, abs(p - x))[1]
    p = generic(a, l, rng, x, [l, lN, DN], dest)
    keep, s = T(k, abs(p - x))
    if keep:
        st = upto(look(T, st, xo, p), xo, EM)
        return finish(st, z), 'FL keep'
    return finish(step(look(T, st, xo, p), xo), z), 'FL flip'

def start(T, rng):
    ds = [F(rng.randint(10 ** 6, 4 * 10 ** 6), 1000003) for _ in range(40)]
    for d in ds:
        for k in (0, 1):
            keep, s = T(k, d)
            if keep or s != F(1, 2):
                st = (idle(F(0), k), idle(d, k))
                if keep:
                    return upto(look(T, st, 0, d), 0, EM), 'start keep', d
                return step(look(T, st, 0, d), 0), 'start flip', d
    # every sampled start flips and halves for both colours: the halve sequence
    d, k = ds[0], 0
    st = (idle(F(0), k), idle(d, k))
    st = step(look(T, st, 0, d), 0)
    st = step(look(T, st, 1, F(0)), 1)
    st = finish(st, 0)                       # 0 on d/2 with colour !k; 1 frozen towards d/2
    keep, s = T(1 - k, d / 2)
    if keep or s != F(1, 2):
        raise Stuck('start halve: not flip-and-halve at d/2')
    st = finish(look(T, st, 0, d), 0)        # 0 reads 1 (writing k -> !k) at d, halves on
    return st, 'start halve', d

def run(seed, steps, atoms, sort, box):
    T = Table(seed, atoms, sort)
    rng = random.Random(seed * 7 + 1)
    used = {}
    last, wait = [0, 0], 0
    try:
        st, nm, d = start(T, rng)
        for n in range(steps):
            del EMLOG[:]
            st, nm = adv_step(T, st, rng)
            used[nm] = used.get(nm, 0) + 1
            if box:
                for r in st:
                    for y in (r[0], r[4], r[5]):
                        if not (0 <= y <= d):
                            raise Stuck('left the box')
            for r in set(EMLOG): last[r] = n
            wait = max(wait, n - min(last))
        check(T, form_of(st))
    except Refuted as e:
        return 'refuted', str(e), used, wait
    except fc.Stuck as e:
        return 'stuck', 'model: ' + str(e), used, wait
    except (Stuck, AssertionError) as e:
        return 'stuck', f'{type(e).__name__}: {e}', used, wait
    return 'ok', '', used, wait

ATOMS = {
  'SH+Qq':     ([('f', F(0)), ('f', F(1, 2)), ('q', F(1)), ('q', F(1, 2))], True),
  'many':      ([('f', F(0)), ('f', F(1, 3)), ('f', F(1, 2)), ('f', F(2, 3)), ('f', F(1, 5)),
                 ('q', F(1, 4)), ('q', F(1, 2)), ('q', F(3, 4)), ('q', F(1)), ('q', F(1, 3))], True),
  'lengths':   ([('f', F(0)), ('q', F(1, 2)), ('q', F(1)), ('q', F(3, 4)), ('q', F(1, 3))], True),
  'away':      ([('f', F(0)), ('f', F(1, 2)), ('f', F(-1)), ('f', F(3, 2)), ('f', F(2)),
                 ('f', F(-1, 2)), ('q', F(1)), ('q', F(1, 2)), ('q', F(-1)), ('q', F(2))], False),
}

if __name__ == '__main__':
    import collections, time
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    t0 = time.time()
    for aname, (atoms, box) in ATOMS.items():
        tot = collections.Counter(); why = collections.Counter(); used = collections.Counter(); W = 0
        for sort in ('octave', 'shifted', 'log3'):
            for seed in range(N):
                r, msg, u, w = run(seed, steps, atoms, sort, box)
                tot[r] += 1; W = max(W, w)
                if r != 'ok': why[(r, msg[:60])] += 1
                used.update(u)
        print(f"{aname:8s} {dict(tot)} max wait {W} ({time.time()-t0:.0f}s)")
        for k, v in why.most_common(5): print('     ', v, k)
        print('      steps:', dict(used), flush=True)
