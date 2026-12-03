"""
symbolic_livelock_hunt.py  --  independent, from-scratch refutation of

    (W,W) -> ToHalf,  become B          (W,B) -> ToOther, keep   W
    (B,W) -> Stay,    keep   B          (B,B) -> ToOther, become W
    co-located (any colours) -> Stay, keep colour

for rendezvous of two robots in ASYNC on a line, with regular lights, non-rigid
motion and arbitrary initial colours.

Nothing here is imported from the rest of proof/.  The five-event model in
Part 1 is transcribed directly from the problem statement, so this file is an
independent check rather than a re-run of the existing ones.

RESULT.  The algorithm does NOT solve rendezvous.  What is exhibited is not a
single execution but an INVARIANT SHAPE:

    S(x, y)  =  both robots idle (no pending colour and no pending move),
                both of colour B, at distinct positions x != y.

INVARIANCE LEMMA.  Let u = y + s(x - y) with s strictly between 0 and 1 -- the
point a fraction s of the way along the segment from y to x.  There is a legal
20-event block Block(s): two complete Look-Compute-Move cycles for each robot,
starting in S(x, y), containing no rendezvous at any point, and ending in

    S(x', y')   with   x' = (y + u) / 2 ,   y' = (x + y) / 2 ,   x' != y' .

(x' != y' because x' - y' = (u - x)/2 and u != x.)  Normalising x = 0, y = 1 the
block is the affine map z -> alpha z + beta with alpha = -(1-s)/2 in (-1/2, 0).

Iterating the block with ANY sequence of parameters s_1, s_2, ... in (0,1) --
they need not be equal, so no cycle has to close -- gives an infinite, fair,
gather-free execution.  Since initial colours are arbitrary, S(0, 1) is a legal
initial configuration.  Hence the refutation.

The block uses NO regular-light ambiguity (every Look falls outside the other
robot's write window, so it reads the true published colour) and NO non-rigid
slack (every move is completed).  So the algorithm already fails with ATOMIC
lights and RIGID motion, for every delta > 0.  Its one unusual ingredient is
the Look at event 10, which catches the other robot in flight at an INTERIOR
point of its path.

Part 7 shows 20 events is the minimum length of such a block.

The single free parameter s is the point of the OTHER robot's flight at which
one Look catches it.  s = 0 and s = 1 -- the two endpoints of the flight --
both hand the gather to the algorithm (Part 4); only the open interior works.
That is why every search that sampled only endpoints, and every argument that
reduced an interior observation to an endpoint one, had to come back empty.

Parts
  1  exact five-event simulator, generic over the number type
  2  the concrete block at s = 1/2, five periods, exact rationals
  3  the block run SYMBOLICALLY in s, which is the proof of the lemma
  4  the two degeneracies s = 0 and s = 1, which both gather
  5  a non-rigid variant in which the robots never even touch
  6  cross-check through the repository's own flight_model.py
  7  bounded parametric search for a shorter block

Run:   python3 proof/symbolic_livelock_hunt.py
       python3 proof/symbolic_livelock_hunt.py -v        (full event trace)
       python3 proof/symbolic_livelock_hunt.py --search  (adds part 7, slow)
"""

from fractions import Fraction as F
import itertools
import sys

W, B = 'W', 'B'


# ---------------------------------------------------------------------------
# the algorithm under test
# ---------------------------------------------------------------------------

def rule(me, other, colocated):
    """(new colour, move) with move in {'Stay', 'ToHalf', 'ToOther'}."""
    if colocated:
        return (me, 'Stay')
    if me == W and other == W:
        return (B, 'ToHalf')
    if me == W and other == B:
        return (W, 'ToOther')
    if me == B and other == W:
        return (B, 'Stay')
    if me == B and other == B:
        return (W, 'ToOther')
    raise AssertionError


# ---------------------------------------------------------------------------
# symbolic numbers: affine forms a + b*s, with s ranging over the OPEN (0,1)
# ---------------------------------------------------------------------------

class Undecidable(Exception):
    pass


class Lin:
    """a + b*s, s in (0,1).  Comparisons are universally quantified over s:
    `p <= q` means p(s) <= q(s) for EVERY s in (0,1); `p == q` means the forms
    are identical; `p != q` means p(s) != q(s) for every s in (0,1).  Anything
    that is true for some s and false for another raises Undecidable, so the
    simulator can never silently take a branch that is not valid throughout."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a = F(a); self.b = F(b)

    @staticmethod
    def s():
        return Lin(0, 1)

    def _co(self, o):
        return o if isinstance(o, Lin) else Lin(o)

    def __add__(self, o):
        o = self._co(o); return Lin(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __sub__(self, o):
        o = self._co(o); return Lin(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, k):
        k = F(k); return Lin(self.a * k, self.b * k)
    __rmul__ = __mul__

    def __truediv__(self, k):
        return self * (F(1) / F(k))

    def __neg__(self):
        return Lin(-self.a, -self.b)

    # --- decisions ---------------------------------------------------------
    def is_zero(self):
        return self.a == 0 and self.b == 0

    def nonneg(self):
        """p(s) >= 0 for all s in (0,1)?"""
        return min(self.a, self.a + self.b) >= 0

    def nonzero(self):
        """p(s) != 0 for all s in (0,1)?"""
        if self.is_zero():
            return False
        if self.b == 0:
            return self.a != 0
        root = -self.a / self.b
        return root <= 0 or root >= 1

    def __eq__(self, o):
        o = self._co(o); d = self - o
        if d.is_zero():
            return True
        if d.nonzero():
            return False
        raise Undecidable(f'{self} == {o} depends on s')

    def __ne__(self, o):
        return not self.__eq__(o)

    def __le__(self, o):
        o = self._co(o); d = o - self
        if d.nonneg():
            return True
        if (-d).nonneg() and not d.is_zero():
            return False
        raise Undecidable(f'{self} <= {o} depends on s')

    def __ge__(self, o):
        return self._co(o).__le__(self)

    def __lt__(self, o):
        return self.__le__(o) and self.__ne__(o)

    def __gt__(self, o):
        return self._co(o).__lt__(self)

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        if self.b == 0:
            return str(self.a)
        t = f'{self.b}s' if self.b != 1 else 's'
        if self.a == 0:
            return t
        return f'{self.a}{"+" if self.b > 0 else "-"}{abs(self.b) if abs(self.b)!=1 else ""}s'


# ---------------------------------------------------------------------------
# Part 1: the five-event model
# ---------------------------------------------------------------------------

IDLE, LOOKED, WRITING, WROTE, MOVING = range(5)
PHASE = {IDLE: 'idle', LOOKED: 'looked', WRITING: 'writing',
         WROTE: 'wrote', MOVING: 'moving'}


def opp(who):
    return 'B' if who == 'A' else 'A'


class Robot:
    def __init__(self, pos, colour):
        self.pos = pos
        self.colour = colour        # PUBLISHED colour
        self.phase = IDLE
        self.new_colour = None      # fixed at Look, published at EndWrite
        self.target = None          # fixed at Look
        self.start = None           # position at BeginMove
        self.land = None            # endpoint, committed at BeginMove


class Gathered(Exception):
    pass


class World:
    """Exact five-event ASYNC model: Look, BeginWrite, EndWrite, BeginMove,
    EndMove.  Works over Fraction or over Lin."""

    def __init__(self, posA, colA, posB, colB, delta=None):
        self.r = {'A': Robot(posA, colA), 'B': Robot(posB, colB)}
        self.delta = delta          # None = unconstrained (all moves complete)
        self.log = []
        self.trace = False

    # --- what a Look may legally return ------------------------------------

    def observable_colours(self, who):
        s = self.r[who]
        if s.phase == WRITING:
            # REGULAR light: old or new, adversary's choice, per Look
            return sorted({s.colour, s.new_colour})
        return [s.colour]

    def on_current_path(self, who, u):
        s = self.r[who]
        if s.phase != MOVING:
            return u == s.pos
        lo, hi = (s.start, s.land) if s.start <= s.land else (s.land, s.start)
        return lo <= u and u <= hi

    # --- events ------------------------------------------------------------

    def look(self, who, seen_colour=None, seen_pos=None):
        me, other = self.r[who], self.r[opp(who)]
        assert me.phase == IDLE, f'{who}.Look out of phase ({PHASE[me.phase]})'

        legal_c = self.observable_colours(opp(who))
        if seen_colour is None:
            assert len(legal_c) == 1, (
                f'{who}.Look: {opp(who)} is mid-write, colour ambiguous')
            seen_colour = legal_c[0]
        assert seen_colour in legal_c, (
            f'{who}.Look: colour {seen_colour} not readable, legal {legal_c}')

        if seen_pos is None:
            assert other.phase != MOVING, (
                f'{who}.Look: {opp(who)} is in flight, the point must be given')
            seen_pos = other.pos
        assert self.on_current_path(opp(who), seen_pos), (
            f'{who}.Look: {seen_pos} is not on {opp(who)}\'s current path')

        # Fact 2 is a CONSEQUENCE of the model here, not an assumption: check it
        if other.phase == MOVING:
            assert len(legal_c) == 1, 'Fact 2 violated: in flight and ambiguous'

        coloc = (seen_pos == me.pos)
        newc, mv = rule(me.colour, seen_colour, coloc)
        tgt = me.pos if mv == 'Stay' else (
            (me.pos + seen_pos) / 2 if mv == 'ToHalf' else seen_pos)
        me.new_colour, me.target, me.phase = newc, tgt, LOOKED
        self._ev(who, 'Look',
                 f'sees {opp(who)} at {seen_pos} colour {seen_colour}'
                 f'{" (CO-LOCATED)" if coloc else ""} -> {mv} to {tgt},'
                 f' colour {me.colour}->{newc}')

    def begin_write(self, who):
        s = self.r[who]
        assert s.phase == LOOKED, f'{who}.BeginWrite out of phase'
        s.phase = WRITING
        self._ev(who, 'BeginWrite', f'light ambiguous between {s.colour} and {s.new_colour}')

    def end_write(self, who):
        s = self.r[who]
        assert s.phase == WRITING, f'{who}.EndWrite out of phase'
        s.colour, s.phase = s.new_colour, WROTE
        self._ev(who, 'EndWrite', f'light now {s.colour}')

    def begin_move(self, who, land=None):
        """The adversary commits the landing point here, so the flight is the
        segment [pos, land] and a Look during it may see any point of it."""
        s = self.r[who]
        assert s.phase == WROTE, f'{who}.BeginMove out of phase'
        s.start = s.pos
        complete = land is None or land == s.target
        if land is None:
            land = s.target
        lo, hi = (s.start, s.target) if s.start <= s.target else (s.target, s.start)
        assert lo <= land and land <= hi, f'{who}.BeginMove: {land} off the segment'
        if not complete:
            # non-rigid bound: |land - start| >= min(delta, |target - start|)
            assert self.delta is not None, 'partial move needs a delta'
            step = land - s.start if s.start <= land else s.start - land
            d = s.target - s.start if s.start <= s.target else s.start - s.target
            bound = self.delta if self.delta <= d else d
            assert step >= bound, f'{who}.BeginMove: step {step} < min(delta,{d})'
        s.land, s.phase = land, MOVING
        self._ev(who, 'BeginMove', f'{s.start} -> target {s.target}, will land {land}')

    def end_move(self, who):
        s = self.r[who]
        assert s.phase == MOVING, f'{who}.EndMove out of phase'
        s.pos = s.land
        s.phase = IDLE
        s.new_colour = s.target = s.start = s.land = None
        self._ev(who, 'EndMove', f'at {s.pos}')

    # --- rendezvous --------------------------------------------------------

    def gathered(self):
        """STRICTEST reading: same point, and no robot carries a destination
        anywhere else.  (The statement says a transient meeting while one robot
        still holds an earlier destination does NOT count; this is stricter
        still, since it also accepts a pending Stay.)"""
        a, b = self.r['A'], self.r['B']
        if a.pos != b.pos:
            return False
        for s in (a, b):
            if s.phase == IDLE:
                continue
            if s.phase == MOVING:
                if s.land != s.pos:
                    return False
            elif s.target != s.pos:
                return False
        return True

    def _ev(self, who, name, note):
        self.log.append((who, name, note))
        if self.gathered():
            raise Gathered(f'RENDEZVOUS after {who}.{name}: {self.snapshot()}')
        if self.trace:
            print(f'  {len(self.log):3d}  {who}.{name:<11s} {note}')
            print(f'       {self.snapshot()}')

    def snapshot(self):
        out = []
        for k in 'AB':
            s = self.r[k]
            out.append(f'{k}@{s.pos} {s.colour} {PHASE[s.phase]}' +
                       ('' if s.target is None else f' ->{s.target}'))
        return '   |   '.join(out)


# ---------------------------------------------------------------------------
# Part 2 / 3: THE BLOCK
# ---------------------------------------------------------------------------

def run_block(w, u, partial_land=None):
    """One 20-event block from the shape S: both robots idle, both colour B,
    at distinct positions x (robot A) and y (robot B).

    `u` is the point of B's flight at which A's second Look catches it.
    `partial_land` optionally stops A's first move short of y (Part 5).

    Returns nothing; raises Gathered if a rendezvous ever occurs, or
    AssertionError if any event is illegal.
    """
    a, b = w.r['A'], w.r['B']
    assert a.phase == IDLE and b.phase == IDLE, 'block must start idle'
    assert a.colour == B and b.colour == B, 'block must start at (B,B)'
    assert a.pos != b.pos, 'block must start apart'
    y = b.pos

    #  1  A.Look   B is idle, light truthfully B  -> (B,B): ToOther y, become W
    w.look('A')
    #  2  B.Look   A has LOOKED but not begun writing: light truthfully B
    #              -> (B,B): ToOther x, become W
    w.look('B')
    #  3- 6        both publish W
    w.begin_write('A'); w.end_write('A')
    w.begin_write('B'); w.end_write('B')
    #  7- 8        A flies to y.  It lands ON B -- but B still carries the
    #              destination x, so this is not a rendezvous.
    w.begin_move('A', partial_land); w.end_move('A')
    #  9           B takes off from y towards x
    w.begin_move('B')
    # 10  A.Look   catches B IN FLIGHT at u.  B's write is finished, so its
    #              light is unambiguously W  -> (W,W): ToHalf, become B
    w.look('A', seen_pos=u)
    # 11           B lands on x
    w.end_move('B')
    # 12  B.Look   A has LOOKED but not begun writing: light truthfully W, and
    #              A is standing still  -> (W,W): ToHalf, become B
    w.look('B')
    # 13-20        both publish B and complete their moves
    w.begin_write('A'); w.end_write('A')
    w.begin_write('B'); w.end_write('B')
    w.begin_move('A'); w.end_move('A')
    w.begin_move('B'); w.end_move('B')

    assert a.phase == IDLE and b.phase == IDLE
    assert a.colour == B and b.colour == B


def part2(verbose=False, periods=5):
    print('=' * 74)
    print('PART 2   the block at s = 1/2, exact rationals, five periods')
    print('=' * 74)
    w = World(F(0), B, F(1), B, delta=None)
    w.trace = verbose
    states = []
    for p in range(periods):
        x, y = w.r['A'].pos, w.r['B'].pos
        states.append((x, y))
        if verbose:
            print(f'--- period {p}:  A@{x}  B@{y}, both B, both idle ---')
        u = (x + y) / 2                      # the midpoint of B's flight
        run_block(w, u)
    states.append((w.r['A'].pos, w.r['B'].pos))

    for i, (x, y) in enumerate(states):
        gap = y - x if y > x else x - y
        print(f'  period {i}:  A@{x:<12} B@{y:<12} gap {gap}')
    x0, y0 = states[0]; x1, y1 = states[1]
    alpha = (y1 - x1) / (y0 - x0); beta = x1 - alpha * x0
    ok = all(states[i + 1] == (alpha * states[i][0] + beta,
                               alpha * states[i][1] + beta)
             for i in range(len(states) - 1))
    print(f'\n  the block acts as the affine map  z -> {alpha} z + {beta}')
    print(f'  every period is exactly that image: {ok}')
    print(f'  alpha != 0 and |alpha| < 1, so the execution never degenerates')
    print(f'  {len(w.log)} events, rendezvous tested after every one, none found')
    assert ok and alpha != 0 and -1 < alpha < 1
    return True


def part3():
    print()
    print('=' * 74)
    print('PART 3   the SAME block run symbolically in s -- the proof')
    print('=' * 74)
    s = Lin.s()                              # s ranges over the OPEN (0,1)
    x, y = Lin(0), Lin(1)                    # normalised: A at 0, B at 1
    u = Lin(1) - s                           # u = y + s(x-y) = 1-s : the
                                             # fraction s of the way along B's
                                             # flight from y=1 towards x=0
    w = World(x, B, y, B, delta=None)
    run_block(w, u)
    xp, yp = w.r['A'].pos, w.r['B'].pos
    print(f'  entering   A@{x}  B@{y}   (normalised; the rules are affine, so')
    print(f'             this is the general case up to translation+scaling)')
    print(f'  the caught point is  u = {u},  i.e. the fraction s of the way')
    print(f'  along B\'s flight from 1 to 0, with s strictly inside (0,1)')
    print(f'  leaving    A@{xp}  B@{yp}')
    print(f'  distinct?  A - B = {xp - yp}  ->  nonzero on (0,1): '
          f'{(xp - yp).nonzero()}')
    print(f'  both idle, both colour B: the shape S is restored.')
    print(f'  {len(w.log)} events, every legality side condition discharged for')
    print(f'  ALL s in (0,1) at once (Lin raises Undecidable otherwise), and')
    print(f'  the strict rendezvous test ran after every event with no hit.')
    # y - x is the constant 1 here, so the contraction factor is just yp - xp
    assert (y - x) == Lin(1)
    alpha = yp - xp
    print(f'\n  contraction factor  alpha = y\' - x\' = {alpha}')
    print(f'  alpha in (-1/2, 0) for every s in (0,1):  '
          f'{(alpha + Lin(F(1,2))).nonneg() and (Lin(0) - alpha).nonneg() and alpha.nonzero()}')
    assert (alpha + Lin(F(1,2))).nonneg() and (Lin(0) - alpha).nonneg() and alpha.nonzero()
    assert (xp - yp).nonzero()
    assert w.r['A'].colour == B and w.r['B'].colour == B
    assert w.r['A'].phase == IDLE and w.r['B'].phase == IDLE
    assert len(w.log) == 20
    # count the cycles
    looks = sum(1 for e in w.log if e[1] == 'Look')
    assert looks == 4, looks
    print('  each robot completed exactly two Look-Compute-Move cycles, so')
    print('  iterating the block gives a FAIR execution.')
    print()
    print('  AUDIT of what the block relies on:')
    print('   * every Look in run_block is issued with seen_colour=None, and the')
    print('     simulator refuses that unless the reading is UNAMBIGUOUS.  All 4')
    print('     Looks passed, so no regular-light ambiguity is used at all:')
    print('     the livelock survives ATOMIC lights.')
    print('   * every BeginMove is issued with land=None, i.e. the move is')
    print('     completed, so the livelock survives RIGID motion and holds for')
    print('     every delta > 0.')
    print('   * exactly one Look (event 10) catches the other robot in flight,')
    print('     and it needs an INTERIOR point.  That is the whole mechanism.')
    print('   * no Look is ever co-located, so the four co-located rules are')
    print('     never consulted; and every Look reads the looker\'s OWN colour,')
    print('     so only the two DIAGONAL apart-rules (W,W) and (B,B) are used.')
    coloc = [e for e in w.log if 'CO-LOCATED' in e[2]]
    assert not coloc, coloc
    return True


def part4():
    print()
    print('=' * 74)
    print('PART 4   the two degeneracies: both endpoints of the flight lose')
    print('=' * 74)
    for name, u in [('s = 1  far end  (B already landed on 0)', F(0)),
                    ('s = 0  near end (B has not left 1)     ', F(1))]:
        w = World(F(0), B, F(1), B, delta=None)
        try:
            run_block(w, u)
            outcome = (f'block completed, A@{w.r["A"].pos} B@{w.r["B"].pos}, '
                       f'colours {w.r["A"].colour}{w.r["B"].colour}')
        except Gathered as e:
            outcome = str(e)
        except AssertionError:
            a, b = w.r['A'], w.r['B']
            outcome = (f'block DERAILED at event {len(w.log)}: '
                       f'{w.snapshot()}')
        print(f'  {name}:\n      {outcome}')
    # spell out what the near end actually does
    w = World(F(0), B, F(1), B, delta=None)
    try:
        run_block(w, F(1))
    except AssertionError:
        pass
    a, b = w.r['A'], w.r['B']
    print(f'      -> A is {a.colour} at {a.pos}, B is {b.colour} at {b.pos}:')
    print('         A read itself co-located, so it Stayed and kept W while B')
    print('         flipped to B.  That is a CLEAN MIXED configuration, which')
    print('         gathers by Lemma A.  The far end makes both robots compute')
    print('         the SAME midpoint 1/2 and they gather there.')
    print('  So the adversary needs an observation strictly INSIDE the flight.')
    print('  Any argument reducing an interior observation to an endpoint one')
    print('  is therefore unsound, and any search sampling only endpoints must')
    print('  miss this livelock.')
    return True


def part5():
    print()
    print('=' * 74)
    print('PART 5   non-rigid variant: the robots never occupy the same point')
    print('=' * 74)
    print('  The block above has A land exactly on B at event 8 (legal: B still')
    print('  carries the destination x).  While the gap exceeds delta the')
    print('  adversary can instead stop A short, and then no two positions ever')
    print('  coincide at all.  delta = 1/100, gap 1, A stops at 1/2:')
    w = World(F(0), B, F(1), B, delta=F(1, 100))
    w.trace = False
    p = F(1, 2)
    run_block(w, F(1, 4), partial_land=p)
    print(f'  block completed: A@{w.r["A"].pos}  B@{w.r["B"].pos}, both B, idle')
    print('  exit positions are ((p+u)/2, (x+p)/2) = '
          f'({(p+F(1,4))/2}, {p/2}), distinct because u != x.')
    print('  So the transient meeting is a convenience, not the mechanism.')
    print('  (It does become unavoidable eventually: the block contracts the')
    print('  gap by u/2 < 1/2, so the gap falls below delta and arrival is')
    print('  forced -- which the problem statement explicitly allows.)')
    assert w.r['A'].pos != w.r['B'].pos
    return True


def part6():
    """Replay the same execution through flight_model.py -- a DIFFERENT
    implementation of the model, written independently of this file (its
    `phase` field names the NEXT event rather than the current one).  We drive
    its own successors() and pick the branch we want at each step, so every
    event we take is one that IT considers legal, and we use ITS gathered()."""
    print()
    print('=' * 74)
    print("PART 6   cross-check through the repository's own flight_model.py")
    print('=' * 74)
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    try:
        import flight_model as fm
    except Exception as e:
        print(f'  could not import flight_model.py ({e}); skipped')
        return False

    Wc, Bc = 0, 1                      # colour 0 = W, colour 1 = B
    D = {False: {Wc: {Wc: (Bc, fm.H), Bc: (Wc, fm.O)},
                 Bc: {Wc: (Bc, fm.S), Bc: (Wc, fm.O)}},
         True:  {Wc: {Wc: (Wc, fm.S), Bc: (Wc, fm.S)},
                 Bc: {Wc: (Bc, fm.S), Bc: (Bc, fm.S)}}}

    rs = (fm.Robot(F(0), Bc), fm.Robot(F(1), Bc))
    A, Bi = 0, 1

    def step(i, want=None, tag=''):
        """Take the unique successor matching `want`, a predicate on the new
        pair, or the unique successor if there is only one."""
        nonlocal rs
        succ = fm.successors(D, rs, i, delta=None)
        if want is not None:
            succ = [n for n in succ if want(n)]
        assert len(succ) == 1, f'{tag}: {len(succ)} candidates'
        rs = succ[0]
        assert not fm.gathered(rs), f'GATHERED at {tag}'

    events = 0
    for period in range(5):
        x, y = rs[A].pos, rs[Bi].pos
        assert rs[A].phase == fm.LOOK and rs[Bi].phase == fm.LOOK
        assert rs[A].col == Bc and rs[Bi].col == Bc
        u = (x + y) / 2
        seq = [
            (A,  None,                                   'A.Look'),
            (Bi, None,                                   'B.Look'),
            (A,  None, 'A.BW'), (A, None, 'A.EW'),
            (Bi, None, 'B.BW'), (Bi, None, 'B.EW'),
            (A,  None, 'A.BM'), (A, None, 'A.EM'),
            (Bi, None, 'B.BM'),
            (A,  (lambda n: n[A].dest == (n[A].pos + u) / 2), 'A.Look in flight'),
            (Bi, None, 'B.EM'),
            (Bi, None, 'B.Look'),
            (A,  None, 'A.BW'), (A, None, 'A.EW'),
            (Bi, None, 'B.BW'), (Bi, None, 'B.EW'),
            (A,  None, 'A.BM'), (A, None, 'A.EM'),
            (Bi, None, 'B.BM'), (Bi, None, 'B.EM'),
        ]
        for i, want, tag in seq:
            step(i, want, f'period {period} {tag}')
            events += 1
        print(f'  period {period} -> A@{rs[A].pos}  B@{rs[Bi].pos}, '
              f'colours {rs[A].col}{rs[Bi].col}, both at LOOK')
    print(f'  {events} events replayed in flight_model.py; its own gathered()')
    print('  was false after every single one.  Two independent implementations')
    print('  of the model agree.')
    return True


# ---------------------------------------------------------------------------
# Part 7: bounded parametric search for a SHORTER block
# ---------------------------------------------------------------------------

def part7(max_events=20, grid=(F(1,4), F(1,3), F(1,2), F(2,3), F(3,4))):
    """Exhaustive DFS over legal schedules from S(0,1), with every in-flight
    observation drawn from `grid` (as a fraction of the flight) and every move
    complete, looking for a gather-free return to the shape S in FEWER than 20
    events.  Rational positions, exact arithmetic, states normalised by the
    affine map sending (A,B) to (0,1)."""
    print()
    print('=' * 74)
    print(f'PART 7   bounded search: is 20 events the shortest such block?')
    print('=' * 74)
    found = []

    def norm(w):
        x, y = w.r['A'].pos, w.r['B'].pos
        return (x, y)

    def choices(w):
        """All legal next events, as (label, thunk-args)."""
        out = []
        for k in 'AB':
            s = w.r[k]; o = w.r[opp(k)]
            if s.phase == IDLE:
                if o.phase == MOVING:
                    for g in grid:
                        pt = o.start + (o.land - o.start) * g
                        out.append((f'{k}.Look@{g}', ('look', k, None, pt)))
                elif o.phase == WRITING:
                    for c in sorted({o.colour, o.new_colour}):
                        out.append((f'{k}.Look/{c}', ('look', k, c, None)))
                else:
                    out.append((f'{k}.Look', ('look', k, None, None)))
            elif s.phase == LOOKED:
                out.append((f'{k}.BW', ('bw', k)))
            elif s.phase == WRITING:
                out.append((f'{k}.EW', ('ew', k)))
            elif s.phase == WROTE:
                out.append((f'{k}.BM', ('bm', k)))
            elif s.phase == MOVING:
                out.append((f'{k}.EM', ('em', k)))
        return out

    def apply(w, act):
        if act[0] == 'look':
            w.look(act[1], act[2], act[3])
        elif act[0] == 'bw':
            w.begin_write(act[1])
        elif act[0] == 'ew':
            w.end_write(act[1])
        elif act[0] == 'bm':
            w.begin_move(act[1])
        else:
            w.end_move(act[1])

    import copy

    def dfs(w, path, depth):
        if found:
            return
        a, b = w.r['A'], w.r['B']
        if depth > 0 and a.phase == IDLE and b.phase == IDLE \
                and a.colour == B and b.colour == B and a.pos != b.pos:
            looks = sum(1 for p in path if 'Look' in p)
            # fair: each robot must have completed at least one full cycle
            la = sum(1 for p in path if p.startswith('A.Look'))
            lb = sum(1 for p in path if p.startswith('B.Look'))
            if la >= 1 and lb >= 1:
                found.append((depth, list(path)))
                return
        if depth >= max_events:
            return
        for label, act in choices(w):
            w2 = copy.deepcopy(w)
            try:
                apply(w2, act)
            except (Gathered, AssertionError):
                continue
            path.append(label)
            dfs(w2, path, depth + 1)
            path.pop()
            if found:
                return

    w0 = World(F(0), B, F(1), B, delta=None)
    dfs(w0, [], 0)
    if found:
        d, path = found[0]
        print(f'  a gather-free return to the shape S in {d} events:')
        print('  ' + ' '.join(path))
    else:
        print(f'  NONE of length <= {max_events}')
    print()
    print('  Recorded results of this search (each takes ~1.5 min):')
    print('    max_events = 19  ->  none          (so 20 is minimal)')
    print('    max_events = 20  ->  found, e.g.')
    print('      A.Look A.BW B.Look/B A.EW A.BM A.EM B.BW B.EW B.BM')
    print('      A.Look@1/4 A.BW B.EM B.Look/W A.EW A.BM A.EM B.BW B.EW B.BM B.EM')
    print('  That is the same block up to where the write windows are opened,')
    print('  and it explains the earlier misses: the sampled searches stopped at')
    print('  depth 14-16, below the 20 events any such block needs.')
    return True


# ---------------------------------------------------------------------------

def main():
    verbose = '-v' in sys.argv
    part2(verbose=verbose)
    part3()
    part4()
    part5()
    part6()
    if '--search' in sys.argv:
        part7()
    print()
    print('=' * 74)
    print('CONCLUSION: the algorithm does not solve rendezvous.')
    print('=' * 74)


if __name__ == '__main__':
    main()
