"""An explicit, verified counter-example execution for the last two-colour
rule-set, in ASYNC with regular lights, non-rigid motion and arbitrary initial
colours.

    (W,W) -> ToHalf,  become B        (W,B) -> ToOther, keep W
    (B,W) -> Stay,    keep B          (B,B) -> ToOther, become W
    co-located -> anything            (never consulted: no Look is co-located)

The execution is an *eventually periodic schedule* driving a *non-periodic*
trajectory: the normalised configuration drifts monotonically towards a
degenerate limit without ever reaching it.  That is why every cycle search --
which looks for a configuration repeating up to translation and scaling --
came back empty.

This file is a from-scratch simulator of the five-event model.  Every adversary
choice is checked against the rules before it is applied, and `gathered` is
tested after every single event.  `blind_crosscheck.py` replays the same
execution through the repository's own `flight_model.py`.

--------------------------------------------------------------------------
Where the earlier argument went wrong
--------------------------------------------------------------------------

STRUCTURAL LEMMA (and it is true).  Say the configuration is *unclean* at an
instant when some robot lies between its BeginWrite and EndWrite with a colour
flip pending.  Suppose the execution is unclean at EVERY instant.  At the
instant of robot i's Look, robot i is between its previous EndMove and its own
BeginWrite, so robot i is not mid-write; hence robot 3-i must be.  Therefore:

  * every Look falls inside the other robot's write window, so every colour
    read is a free choice for the adversary -- the "total blindness" schedule;
  * a mid-write robot has not yet moved (the write precedes the move), so the
    observed robot is STATIONARY at its true position.  IN-FLIGHT OBSERVATION
    IS UNAVAILABLE under permanent uncleanness;
  * robot i's whole stretch from EndWrite to its next BeginWrite is connected
    and not-mid-write, so it lies inside a SINGLE window of robot 3-i: the two
    robots are never in flight at the same time, and each robot's Look sees the
    other exactly where it stood during that robot's own last move;
  * by Fact 1 every Look must read the looker's OWN colour, so both robots flip
    at every cycle and each runs W,B,W,B,...  A W robot does ToHalf, a B robot
    does ToOther; Stay is never used.

So the gap the README worried about -- "permanently unclean COMBINED WITH
in-flight observation" -- is vacuous: the two are mutually exclusive.  But the
blind regime that remains is not safe, and the algorithm dies there.

THE FIRST ERROR is in Lemma B.  "Both robots see W, compute the SAME midpoint,
so both arrive there and gather" ignores non-rigid motion: when the span
exceeds 2*delta, |midpoint - p| > delta and a robot may stop SHORT of the
midpoint.  In the execution below robot 1 stops at 1 while robot 2 goes all the
way to 2.  One partial move is the whole counter-example; with a full first
move the robots do meet at the midpoint.

THE SECOND ERROR is in the reading of the 436-state exhaustion.  That search is
seeded only at CLEAN IDLE pairs (both robots at Look, no pending destination),
and from those seeds the forced regime is indeed closed and finite.  It is NOT
closed from a sub-delta state carrying pending destinations that was entered
from above delta.  The execution below has hull length <= delta from its sixth
unit on, and the forced-regime exploration seeded at that state passes 200000
normalised states without terminating.

WHY EVERY SEARCH MISSED IT.  Writing a_k = q_k - p_k and b_k = q_{k-1} - p_k,
one period of the blind regime is the linear map M(a,b) = -(1/2)(a, a+b).  Its
matrix is -1/2 times a NON-DIAGONALISABLE unipotent, so the normalised state
a_k/b_k = 1/(n+3) drifts monotonically towards the degenerate direction and
never reaches it.  The execution is asymptotically self-similar but never
exactly self-similar, so no search for a configuration repeating up to
translation and scaling -- which is what every livelock search in this
repository looks for -- can ever find it.

Run:   python3 blind_counterexample.py
"""
from fractions import Fraction as F

WHITE, BLACK = 'W', 'B'
STAY, TOHALF, TOOTHER = 'Stay', 'ToHalf', 'ToOther'

# ---------------------------------------------------------------- the algorithm
def rule(mine, other, colocated):
    if colocated:
        return (mine, STAY)                       # never used here
    if mine == WHITE and other == WHITE:  return (BLACK, TOHALF)
    if mine == WHITE and other == BLACK:  return (WHITE, TOOTHER)
    if mine == BLACK and other == WHITE:  return (BLACK, STAY)
    return (WHITE, TOOTHER)                       # (B,B)


# ---------------------------------------------------------------- the model
class Robot:
    def __init__(self, pos, col):
        self.pos = pos            # current position (defined when not in flight)
        self.col = col            # currently published colour
        self.ncol = col           # colour fixed at the last Look
        self.dest = pos           # destination fixed at the last Look
        self.land = None          # landing point chosen at BeginMove
        self.state = 'idle'       # idle | looked | writing | written | flying
        self.pending = False      # a destination is fixed and not yet executed
        self.cycles = 0

    def eff_dest(self):
        return self.dest if self.pending else self.pos


class Sim:
    def __init__(self, p0, q0, c0, c1, delta):
        self.r = [Robot(p0, c0), Robot(q0, c1)]
        self.delta = delta
        self.log = []
        self.both_settled = 0
        self.check_gathered('start')

    # ---- the rendezvous predicate -------------------------------------------
    # A robot is SETTLED when it stands at a point with nothing pending: it has
    # finished its EndMove and has not yet Looked.  Rendezvous needs BOTH robots
    # settled at the same point, so it suffices -- and is much stronger -- to
    # check that the two robots are never settled at the same instant.
    def settled(self, r):
        return r.state == 'idle' and not r.pending

    def check_gathered(self, tag):
        a, b = self.r
        both = self.settled(a) and self.settled(b)
        if both:
            self.both_settled += 1
            if a.pos == b.pos:
                raise AssertionError('GATHERED after ' + tag)

    # ---- the five events -----------------------------------------------------
    def look(self, i, colour_choice, pos_choice=None):
        me, other = self.r[i], self.r[1 - i]
        assert me.state == 'idle', 'Look out of order'
        # --- which colours may this Look return?
        if other.state == 'writing' and other.ncol != other.col:
            legal_cols = {other.col, other.ncol}
        else:
            legal_cols = {other.col}
        assert colour_choice in legal_cols, (
            'illegal colour read %s, legal %s' % (colour_choice, legal_cols))
        # --- which positions may it return?
        if other.state == 'flying':
            lo, hi = sorted((other.pos, other.land))
            assert pos_choice is not None and lo <= pos_choice <= hi, \
                'illegal in-flight position read'
            seen = pos_choice
        else:
            assert pos_choice is None or pos_choice == other.pos
            seen = other.pos
        colocated = (seen == me.pos)
        assert not colocated, 'this execution never Looks while co-located'
        ncol, mv = rule(me.col, colour_choice, colocated)
        me.ncol = ncol
        me.dest = (me.pos if mv == STAY else
                   (me.pos + seen) / 2 if mv == TOHALF else seen)
        me.pending = True
        me.state = 'looked'
        self.log.append(('Look', i, me.col, colour_choice, seen, mv, me.dest))
        self.check_gathered('Look%d' % i)

    def begin_write(self, i):
        me = self.r[i]
        assert me.state == 'looked'
        me.state = 'writing'
        self.check_gathered('BW%d' % i)

    def end_write(self, i):
        me = self.r[i]
        assert me.state == 'writing'
        me.col = me.ncol
        me.state = 'written'
        self.check_gathered('EW%d' % i)

    def begin_move(self, i, landing):
        me = self.r[i]
        assert me.state == 'written'
        gap = me.dest - me.pos
        if gap == 0:
            assert landing == me.pos
        else:
            lo, hi = sorted((me.pos, me.dest))
            assert lo <= landing <= hi, 'landing outside [pos, dest]'
            step = abs(landing - me.pos)
            need = min(self.delta, abs(gap))
            assert step >= need, ('non-rigid violation: moved %s, needed %s'
                                  % (step, need))
        me.land = landing
        me.state = 'flying'
        self.check_gathered('BM%d' % i)

    def end_move(self, i):
        me = self.r[i]
        assert me.state == 'flying'
        me.pos = me.land
        me.land = None
        me.pending = False
        me.state = 'idle'
        me.cycles += 1
        self.check_gathered('EM%d' % i)


# ---------------------------------------------------------------- the schedule
#
# Write p_k, q_k for the two positions.  The schedule below realises exactly
# this recurrence (see the module docstring of the report):
#
#   robot 1's Look of step k sees (p_k, q_{k-1});  its move is p_k -> p_{k+1}
#   robot 2's Look of step k sees (p_k, q_k);      its move is q_k -> q_{k+1}
#
# with every Look falling inside the other robot's write window (so both
# robots flip at every cycle: robot 1 and robot 2 each run W,B,W,B,...), and
# with the moving robot always alone in flight.
#
# The repeating ten-event unit for step k -> k+1 is
#
#   L1_{k+1}, BW1_{k+1}, EW2_k, BM2_k, EM2_k, L2_{k+1}, BW2_{k+1},
#   EW1_{k+1}, BM1_{k+1}, EM1_{k+1}
#
# Every Look of robot 1 lands in (BW2_k, EW2_k); every Look of robot 2 lands in
# (BW1_{k+1}, EW1_{k+1}).

def run(steps=200, delta=F(1), p0=F(0), q0=F(4), verbose=8):
    sim = Sim(p0, q0, WHITE, WHITE, delta)
    R1, R2 = sim.r

    # ---- start-up: both robots are W and idle. ---------------------------
    # Robot 1 Looks first; robot 2 is idle, so this read is truthful -- and it
    # is a read of W by a W robot, so robot 1 flips.  That is the only thing
    # the start-up needs.
    sim.look(0, WHITE)                       # (W,W) -> ToHalf to 2, become B
    sim.begin_write(0)
    sim.look(1, WHITE)                       # inside robot 1's window: free
    sim.begin_write(1)
    sim.end_write(0)
    sim.begin_move(0, F(1))                  # partial: 0 -> 1 (target 2)
    sim.end_move(0)

    # ---- the periodic unit ------------------------------------------------
    # state entering the unit for k = 0:
    #   p_1 = 1 (robot 1 idle, B, no pending), q_0 = 4 (robot 2 writing W->B,
    #   pending dest 2)
    traj = []
    for k in range(steps):
        # L1_{k+1}: robot 2 is mid-write (flipping), so its colour is free;
        # it is stationary at q_k.  Robot 1 reads its OWN colour and flips.
        sim.look(0, R1.col)
        sim.begin_write(0)
        sim.end_write(1)
        sim.begin_move(1, R2.dest)           # robot 2 arrives exactly
        sim.end_move(1)
        # L2_{k+1}: robot 1 is mid-write (flipping); stationary at p_{k+1}.
        sim.look(1, R2.col)
        sim.begin_write(1)
        sim.end_write(0)
        sim.begin_move(0, R1.dest)           # robot 1 arrives exactly
        sim.end_move(0)
        traj.append((k + 1, R1.pos, R2.pos, R1.col, R2.col))

    return sim, traj


def closed_form_check(N=2000):
    """The trajectory in closed form, and the proof that it never degenerates.

    Put  a_k = q_k - p_k   (the pair robot 2 Looks at in step k)
         b_k = q_{k-1} - p_k (the pair robot 1 Looks at in step k).

    Step k is (B,B) for odd k and (W,W) for even k, and every move arrives, so

        (B,B):  p_{k+1} = q_{k-1},            q_{k+1} = p_k
                => a_{k+1} = -b_k,            b_{k+1} = a_k - b_k
        (W,W):  p_{k+1} = (p_k + q_{k-1})/2,  q_{k+1} = (q_k + p_k)/2
                => a_{k+1} = (a_k - b_k)/2,   b_{k+1} = a_k - b_k/2

    One period (B,B) then (W,W) is the single linear map

        M(a, b) = -(1/2) * (a, a + b)

    which is -1/2 times a unipotent shear, so M^n (a,b) = (-1/2)^n (a, n a + b).
    Starting from (a_1, b_1) = (1, 3):

        (a_{1+2n}, b_{1+2n}) = (-1/2)^n (1,        n + 3)
        (a_{2+2n}, b_{2+2n}) = (-1/2)^n (-(n + 3), -(n + 2))

    Every component is non-zero for every n >= 0, so NO Look is ever co-located
    -- and the two robots never occupy the same point at a Look.  The gap
    |a_k| ~ 2^{-k/2} tends to 0: the robots converge without ever gathering.

    Because the map is -1/2 times a *non-diagonalisable* matrix, the normalised
    configuration a_k/b_k = 1/(n+3) drifts monotonically and never repeats.
    That is exactly why every search for a cycle up to translation and scaling
    found nothing.
    """
    a, b = F(1), F(3)
    ok = True
    for n in range(N):
        pa, pb = F(-1, 2) ** n * F(1), F(-1, 2) ** n * F(n + 3)
        if (a, b) != (pa, pb):
            ok = False; print('closed form mismatch at n =', n); break
        if a == 0 or b == 0:
            ok = False; print('degenerate at n =', n); break
        a2, b2 = -b, a - b                      # (B,B)
        if a2 == 0 or b2 == 0:
            ok = False; print('degenerate half-step at n =', n); break
        if (a2, b2) != (F(-1, 2) ** n * F(-(n + 3)), F(-1, 2) ** n * F(-(n + 2))):
            ok = False; print('closed form mismatch (half) at n =', n); break
        a, b = (a2 - b2) / 2, a2 - b2 / 2       # (W,W)
    return ok


def compare_with_simulation(steps=60):
    """a_k, b_k read off the simulator must equal the closed form."""
    sim = Sim(F(0), F(4), WHITE, WHITE, F(1))
    R1, R2 = sim.r
    sim.look(0, WHITE); sim.begin_write(0); sim.look(1, WHITE)
    sim.begin_write(1); sim.end_write(0); sim.begin_move(0, F(1)); sim.end_move(0)
    bad = []
    for k in range(1, steps + 1):
        # robot 1 is at p_k, robot 2 still at q_{k-1}
        b = R2.pos - R1.pos                       # b_k = q_{k-1} - p_k
        sim.look(0, R1.col)                       # robot 1's Look of step k
        sim.begin_write(0); sim.end_write(1)
        sim.begin_move(1, R2.dest); sim.end_move(1)     # q_{k-1} -> q_k
        a = R2.pos - R1.pos                       # a_k = q_k - p_k
        n, odd = (k - 1) // 2, (k % 2 == 1)
        want = ((F(-1, 2) ** n, F(-1, 2) ** n * (n + 3)) if odd else
                (F(-1, 2) ** n * -(n + 3), F(-1, 2) ** n * -(n + 2)))
        if (a, b) != want:
            bad.append((k, (a, b), want))
        sim.look(1, R2.col)                       # robot 2's Look of step k
        sim.begin_write(1); sim.end_write(0)
        sim.begin_move(0, R1.dest); sim.end_move(0)     # p_k -> p_{k+1}
    return bad


def sweep():
    """the counter-example is not tuned: it works for any span > 2*delta and
    any first partial move that breaks a_0 = b_0."""
    out = []
    for delta in (F(1), F(1, 3), F(7, 5)):
        for span in (4 * delta, 3 * delta, 10 * delta, F(101, 10) * delta):
            half = span / 2
            for stop in (delta, half - delta, (half + delta) / 2):
                if not (delta <= stop <= half) or stop == half:
                    continue            # must be a *partial* move
                try:
                    sim = Sim(F(0), span, WHITE, WHITE, delta)
                    R1, R2 = sim.r
                    sim.look(0, WHITE); sim.begin_write(0); sim.look(1, WHITE)
                    sim.begin_write(1); sim.end_write(0)
                    sim.begin_move(0, stop); sim.end_move(0)
                    for _ in range(120):
                        sim.look(0, R1.col); sim.begin_write(0); sim.end_write(1)
                        sim.begin_move(1, R2.dest); sim.end_move(1)
                        sim.look(1, R2.col); sim.begin_write(1); sim.end_write(0)
                        sim.begin_move(0, R1.dest); sim.end_move(0)
                    out.append((delta, span, stop, 'survives 120 steps'))
                except AssertionError as e:
                    out.append((delta, span, stop, 'FAILS: %s' % e))
    return out


if __name__ == '__main__':
    sim, traj = run(steps=300)
    print('completed cycles: robot1 = %d, robot2 = %d' %
          (sim.r[0].cycles, sim.r[1].cycles))
    print('no GATHERED state was ever reached, and no Look was co-located.\n')
    print(' k        p_k              q_k          q_k - p_k')
    for k, p, q, c1, c2 in traj[:12]:
        print('%2d  %14s %14s %16s' % (k, p, q, q - p))
    print(' ...')
    for k, p, q, c1, c2 in traj[-3:]:
        print('%2d  %s %s  gap=%s' % (k, float(p), float(q), float(q - p)))
    print('\nboth robots settled simultaneously: %d times (only the initial '
          'configuration)' % sim.both_settled)

    print('\nclosed form, 2000 periods, exact:',
          'OK, never degenerate' if closed_form_check() else 'MISMATCH')
    bad = compare_with_simulation()
    print('simulator vs closed form, 60 steps:',
          'agree' if not bad else 'DISAGREE %s' % bad[:3])
    print('\nrobustness sweep (delta, span, first landing):')
    for d, s, st, r in sweep():
        print('   delta=%-6s span=%-8s stop=%-8s %s' % (d, s, st, r))
