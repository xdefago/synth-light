"""Does a real NON-RIGID execution take infinitely many SHORT landings whose
position class is FAR both before and after?

The ranking conjecture says no: "infinitely many such steps are impossible at a
fixed delta, since the gap drops by at least delta each time".

This file exhibits one that does.  From-scratch replayer of Definition 2.5 of
paper/two-colour-impossibility.tex (five events, non-rigid BeginMove), exact
rationals, every adversary choice checked against the rule before it is applied,
`gathered` tested after every single event.  Nothing imported from the repo.

    delta = 1.  Algorithm: apart(0,0) = (keep 0, ToOther).  (Both robots stay
    colour 0 for ever and no Look is ever co-located, so every two-colour and
    three-colour algorithm with that one entry admits this execution --
    apart-independence, Lemma 3.3.)

The super-round, with the hull [L,R] and H = R-L:

  invariant I(k):  A at L, phase Look, nothing pending;
                   B at R, phase bMove, dest_B = L  (set when A was still at L);
                   H_k > 4*delta.
  1. A creeps right.  While the gap g > 2*delta: A Looks (sees B parked at R),
     ToOther, and lands SHORT at the midpoint.  g -> g/2, and both g and g/2
     exceed delta, so every one of these END_MOVEs is a short FAR -> FAR step.
     The hull does not move: B holds R with its position and L with its dest.
  2. A completes onto B: full landing at R.  Class FAR -> SAME, a FULL landing,
     so not a forbidden edge.  Not gathered: B still owes its move to L.
  3. B lands SHORT at L + eps_k.  Class SAME -> FAR, so not a forbidden edge
     either.  The hull loses exactly eps_k.
  4. B Looks (sees A at R), ToOther, and parks at bMove with dest_B = R.
     That is I(k+1) reflected, with H_{k+1} = H_k - eps_k.

  Choosing eps_k = H_0 / 2^(k+8) gives H_k decreasing to H_0*(1 - 1/128), so the
  hull is bounded away from delta for ever and step 1 never runs dry.  The gap
  therefore does NOT shrink without bound, and the execution is infinite, fair
  (B completes one move per super-round, A several) and gather-free.
"""
from fractions import Fraction as F

L_, BW_, EW_, BM_, EM_ = 'Look', 'bWrite', 'eWrite', 'bMove', 'eMove'
STAY, TOHALF, TOOTHER = 'Stay', 'ToHalf', 'ToOther'
DELTA = F(1)


def rule(colocated, mine, other):
    """apart(0,0) = (0, ToOther); everything else is never consulted here."""
    if colocated:
        raise AssertionError('co-located rule consulted -- not in this execution')
    assert (mine, other) == (0, 0), f'rule entry ({mine},{other}) consulted'
    return 0, TOOTHER


class Rob:
    def __init__(self, pos, col):
        self.pos, self.col, self.ncol = pos, col, col
        self.dest, self.land, self.phase = pos, pos, L_


class Sim:
    def __init__(self, p, q):
        self.r = [Rob(p, 0), Rob(q, 0)]
        self.events = 0
        self.short_far_far = 0      # the steps the conjecture forbids
        self.full_or_other = 0      # every other END_MOVE
        self.gaps = []

    # ---- the model ------------------------------------------------------
    def pend(self, r):
        if r.phase == L_:
            return None
        return r.land if r.phase == EM_ else r.dest

    def gathered(self):
        a, b = self.r
        if a.pos != b.pos:
            return False
        p = a.pos
        return all(x in (None, p) for x in (self.pend(a), self.pend(b)))

    def readable_positions(self, o):
        """Pos(o) of Definition 2.4."""
        if o.phase == EM_ and o.land != o.pos:
            lo, hi = sorted((o.pos, o.land))
            return ('seg', lo, hi)
        return ('pt', o.pos, o.pos)

    def readable_colours(self, o):
        """Col(o), regular lights."""
        if o.phase == EW_ and o.ncol != o.col:
            return {o.col, o.ncol}
        return {o.col}

    def cls(self):
        d = abs(self.r[0].pos - self.r[1].pos)
        return 'SAME' if d == 0 else ('NEAR' if d <= DELTA else 'FAR')

    def step(self, i, kind, obs_p=None, obs_c=None, land=None):
        me, other = self.r[i], self.r[1 - i]
        assert me.phase == kind, f'robot {i} is at {me.phase}, not {kind}'
        before = self.cls()
        if kind == L_:
            k, lo, hi = self.readable_positions(other)
            assert lo <= obs_p <= hi, 'observed point off the flight path'
            assert obs_c in self.readable_colours(other), 'illegal colour read'
            nc, mv = rule(obs_p == me.pos, me.col, obs_c)
            me.ncol = nc
            me.dest = (me.pos if mv == STAY else
                       (me.pos + obs_p) / 2 if mv == TOHALF else obs_p)
            me.phase = BW_
        elif kind == BW_:
            me.phase = EW_
        elif kind == EW_:
            me.col, me.phase = me.ncol, BM_
        elif kind == BM_:
            lo, hi = sorted((me.pos, me.dest))
            assert lo <= land <= hi, 'landing point off the segment [pos,dest]'
            assert abs(land - me.pos) >= min(DELTA, abs(me.dest - me.pos)), \
                'landing violates the delta constraint of BM'
            me.land, me.phase = land, EM_
        elif kind == EM_:
            was_short = me.land != me.dest
            me.pos, me.phase = me.land, L_
            after = self.cls()
            if was_short and before == 'FAR' and after == 'FAR':
                self.short_far_far += 1
            else:
                self.full_or_other += 1
        self.events += 1
        assert not self.gathered(), f'GATHERED after {kind} of robot {i}'
        self.gaps.append(abs(self.r[0].pos - self.r[1].pos))

    def cycle(self, i, land=None, obs=None):
        """Look .. EndMove of robot i, with the observation it is given."""
        other = self.r[1 - i]
        k, lo, hi = self.readable_positions(other)
        p = obs if obs is not None else lo
        self.step(i, L_, obs_p=p, obs_c=other.col)
        self.step(i, BW_)
        self.step(i, EW_)
        self.step(i, BM_, land=self.r[i].dest if land is None else land)
        self.step(i, EM_)


def run(nrounds, H0=F(100)):
    """A = robot 0 is always the creeper, B = robot 1 the parked one.  The
    direction of travel flips every super-round; the roles never do."""
    s = Sim(F(0), H0)
    A, B = s.r
    # prime I(0): B Looks at A (at 0), ToOther, and parks at bMove.
    s.step(1, L_, obs_p=A.pos, obs_c=A.col)
    s.step(1, BW_); s.step(1, EW_)
    creeps, hulls = [], []
    for k in range(nrounds):
        assert A.phase == L_ and B.phase == BM_ and B.dest == A.pos
        a0, b = A.pos, B.pos
        H = abs(b - a0)
        hulls.append(H)
        assert H > 4 * DELTA, 'hull ran out -- the execution would stop'
        eps = H0 / F(2) ** (k + 8)
        # ---- B commits to a SHORT landing just short of A's old position ---
        s.step(1, BM_, land=a0 + (eps if b > a0 else -eps))
        # ---- 1. A creeps: every landing short, FAR before and after --------
        n = 0
        while abs(A.pos - b) > 2 * DELTA:
            s.cycle(0, land=(A.pos + b) / 2, obs=b)
            n += 1
        creeps.append(n)
        # ---- 2. A completes onto B: a FULL landing, FAR -> SAME ------------
        s.cycle(0, obs=b)
        assert A.pos == b
        # ---- 3. B releases its short landing: SAME -> FAR ------------------
        s.step(1, EM_)
        # ---- 4. B re-arms: Look at A, ToOther, park at bMove ---------------
        s.step(1, L_, obs_p=A.pos, obs_c=A.col)
        s.step(1, BW_); s.step(1, EW_)
    return s, creeps, hulls


if __name__ == '__main__':
    N = 40
    s, creeps, hulls = run(N)
    hull = abs(s.r[0].pos - s.r[1].pos)
    print(f'super-rounds                 {N}')
    print(f'events replayed              {s.events}')
    print(f'END_MOVEs, short and FAR->FAR {s.short_far_far}')
    print(f'END_MOVEs, all others         {s.full_or_other}')
    print(f'short FAR->FAR per round      {creeps[0]} .. {creeps[-1]}')
    print(f'delta                         {DELTA}')
    print(f'hull at start                 {float(hulls[0])}')
    print(f'hull after {N} rounds          {float(hull):.6f}  '
          f'(limit >= {float(F(100) * (1 - F(1, 128))):.6f})')
    print(f'min gap ever (excl. the SAME instants) '
          f'{float(min(g for g in s.gaps if g > 0)):.6f}')
    print('gathered at any instant       no (asserted after every event)')
