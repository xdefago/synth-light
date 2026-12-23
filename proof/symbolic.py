"""Symbolic (parametric) model of the candidate two-colour algorithm.

Every adversary choice that ranges over a continuum -- where along its flight a
robot is caught by a Look, where a non-rigid move stops short -- becomes a fresh
rational VARIABLE constrained linearly.  Positions, destinations and landing
points are therefore affine expressions in those variables, and the question
"can this discrete path close into a cycle?" is an exact linear feasibility
problem (see ``exact_lp.py``).

The algorithm (W=0 the meeting colour, B=1):

    (W,W) -> ToHalf,  become B        (W,B) -> ToOther, keep W
    (B,W) -> Stay,    keep B          (B,B) -> ToOther, become W
    co-located        -> Stay, keep colour

Five events per cycle, in order:  Look, BeginWrite, EndWrite, BeginMove, EndMove.
``phase`` names the NEXT event the robot will execute.

    phase EW  <=>  the light is mid-write: a Look may read either colour
                   (and the robot is standing still -- it has not moved yet)
    phase EM  <=>  the robot is in flight: a Look sees it anywhere between its
                   take-off point and its landing point (colour unambiguous)

That is Fact 2, encoded structurally: EW and EM are different phases, so no
single Look can exploit both freedoms.
"""
from fractions import Fraction as F
import exact_lp as L

W, B = 0, 1
S, H, O = 0, 1, 2
PH_LOOK, PH_BW, PH_EW, PH_BM, PH_EM = 0, 1, 2, 3, 4
PHN = ('Look', 'BeginWrite', 'EndWrite', 'BeginMove', 'EndMove')

# D[my colour][observed colour] = (new colour, move)
D = {W: {W: (B, H), B: (W, O)},
     B: {W: (B, S), B: (W, O)}}
D_CO = {W: (W, S), B: (B, S)}

CANDIDATE = (D, D_CO)


def set_rules(d_apart, d_co):
    """swap in another rule-set (used for positive controls)"""
    global D, D_CO
    D, D_CO = d_apart, d_co

DELTA = F(1)


class R:
    """one robot: three affine expressions plus a small discrete state"""
    __slots__ = ('pos', 'dest', 'land', 'col', 'ncol', 'phase', 'fdir')

    def __init__(self, pos, col):
        self.pos = self.dest = self.land = pos
        self.col = self.ncol = col
        self.phase = PH_LOOK
        self.fdir = 0

    def copy(self):
        r = R.__new__(R)
        for s in R.__slots__:
            setattr(r, s, getattr(self, s))
        return r

    def dirty(self):
        """has a colour flip been decided but not yet published?"""
        return self.phase in (PH_BW, PH_EW) and self.ncol != self.col

    def key(self):
        return (self.col, self.ncol, self.phase,
                self.fdir if self.phase == PH_EM else 0)


def dkey(st):
    return st[0].key() + st[1].key()


def vec(st):
    """the continuous part of the state: six affine expressions"""
    return [st[0].pos, st[0].dest, st[0].land,
            st[1].pos, st[1].dest, st[1].land]


class Ctx:
    """the growing constraint store; `nv` counts the parameters introduced.

    A feasible WITNESS point is carried along.  When a branch adds constraints,
    the witness is first extended (each new parameter gets the value of the hint
    expression it was created with) and tested against the new constraints only:
    if it still works the branch is feasible and no LP is needed.  Only when the
    witness fails is the exact simplex called.  That is exact -- a witness is a
    genuine rational solution -- and it removes most of the LP calls."""

    def __init__(self):
        self.nv = 0
        self.cons = []          # list of (expr, op)
        self.neq = []           # deferred disequalities (expr != 0)
        self.hints = []         # one per parameter: how to guess its value
        self.wit = []           # a feasible point for self.cons, or None
        self.lp_calls = 0
        self.wit_hits = 0

    def newvar(self, hint=None):
        self.nv += 1
        self.hints.append(hint)
        return self.nv - 1

    def mark(self):
        return (len(self.cons), len(self.neq), self.nv)

    def reset(self, m):
        del self.cons[m[0]:]
        del self.neq[m[1]:]
        del self.hints[m[2]:]
        self.nv = m[2]
        if self.wit is not None:
            del self.wit[m[2]:]

    def check_or_solve(self, since):
        """is the store still feasible?  `since` = len(self.cons) before the
        branch added its constraints."""
        w = self.wit
        if w is not None:
            for j in range(len(w), self.nv):
                h = self.hints[j]
                w.append(F(0) if h is None else L.evaluate(h, w))
            if all(_holds(e, op, w) for e, op in self.cons[since:]):
                self.wit_hits += 1
                return True
        self.lp_calls += 1
        sol = L.feasible(self.cons, self.nv)
        if sol is None:
            return False            # keep the old witness: reset() truncates it
        self.wit = list(sol)
        return True

    def le(self, e):            # e <= 0
        self.cons.append((e, '<='))

    def lt(self, e):            # e <  0
        self.cons.append((e, '<'))

    def eq(self, e):            # e == 0
        self.cons.append((e, '=='))

    def ne(self, e):            # e != 0, deferred
        self.neq.append(e)

    def solve(self, extra=(), want_point=True):
        return L.feasible(list(self.cons) + list(extra), self.nv, want_point)


def _holds(e, op, w):
    v = L.evaluate(e, w)
    return v == 0 if op == '==' else (v <= 0 if op == '<=' else v < 0)


def _resolve_neq(ctx, extra):
    """solve ctx.cons + extra while honouring the deferred disequalities.

    Relaxed first; only the disequalities a candidate point actually violates
    are branched on, so the 2^k blow-up almost never happens."""
    sol = ctx.solve(extra)
    if sol is None:
        return None
    bad = [e for e in ctx.neq if L.evaluate(e, sol) == 0]
    if not bad:
        return sol
    # branch on the sign of each violated disequality
    import itertools
    for signs in itertools.product((1, -1), repeat=len(bad)):
        add = list(extra)
        for e, s in zip(bad, signs):
            add.append((L.scale(e, s), '<'))    # s*e < 0
        sol = ctx.solve(add)
        if sol is not None and all(L.evaluate(e, sol) != 0 for e in ctx.neq):
            return sol
    return None


# ------------------------------------------------------------------- events
def successors(st, i, ctx, forced_arrival=False, allow_colocated=False):
    """every way of advancing robot i by one event.

    Yields (new_state, label).  Constraints are pushed onto ctx by the caller
    pattern: each yield is produced with ctx already extended; the caller must
    call ctx.reset(mark) between alternatives.  To keep that manageable the
    function returns a list of thunks instead.
    """
    me, other = st[i], st[1 - i]
    out = []

    if me.phase == PH_LOOK:
        # --- what colours may this Look return?
        if other.phase == PH_EW and other.ncol != other.col:
            cols = (other.col, other.ncol)
        else:
            cols = (other.col,)
        # --- where may it find the other robot?
        inflight = (other.phase == PH_EM and other.fdir != 0)

        for seen in cols:
            for rel in (('co',) if allow_colocated else ()) + ('lt', 'gt'):
                def mk(seen=seen, rel=rel, inflight=inflight):
                    if inflight:
                        y = L.var(ctx.newvar(other.pos))   # guess: at take-off
                        d = other.fdir
                        ctx.le(L.scale(L.sub(y, other.pos), -d))     # d*(y-pos)>=0
                        ctx.le(L.scale(L.sub(other.land, y), -d))    # d*(land-y)>=0
                    else:
                        y = other.pos
                    diff = L.sub(y, me.pos)
                    if rel == 'co':
                        ctx.eq(diff)
                        ncol, mv = D_CO[me.col]
                    else:
                        ctx.lt(diff if rel == 'lt' else L.scale(diff, -1))
                        ncol, mv = D[me.col][seen]
                    n = (st[0].copy(), st[1].copy())
                    r = n[i]
                    r.ncol = ncol
                    r.dest = (r.pos if mv == S else
                              L.mid(r.pos, y) if mv == H else y)
                    r.land = r.pos
                    r.phase = PH_BW
                    return n
                out.append((mk, 'Look[%s,%s]' % ('WB'[seen], rel)))

    elif me.phase == PH_BW:
        def mk():
            n = (st[0].copy(), st[1].copy()); n[i].phase = PH_EW; return n
        out.append((mk, 'BeginWrite'))

    elif me.phase == PH_EW:
        def mk():
            n = (st[0].copy(), st[1].copy())
            n[i].col = n[i].ncol; n[i].phase = PH_BM
            return n
        out.append((mk, 'EndWrite'))

    elif me.phase == PH_BM:
        g = L.sub(me.dest, me.pos)
        if L.same(me.dest, me.pos):
            opts = [('zero', None)]
        elif forced_arrival:
            opts = [('zero', None), ('up', 'full'), ('dn', 'full')]
        else:
            opts = [('zero', None), ('up', 'full'), ('up', 'part'),
                    ('dn', 'full'), ('dn', 'part')]
        for dirn, kind in opts:
            def mk(dirn=dirn, kind=kind, g=g):
                n = (st[0].copy(), st[1].copy())
                r = n[i]
                if dirn == 'zero':
                    ctx.eq(g)
                    r.land = r.pos
                    r.fdir = 0
                else:
                    d = 1 if dirn == 'up' else -1
                    ctx.lt(L.scale(g, -d))                       # d*g > 0
                    if kind == 'full':
                        r.land = r.dest
                    else:
                        ctx.le(L.shift(L.scale(g, -d), DELTA))   # d*g >= DELTA
                        q = L.var(ctx.newvar(r.dest))      # guess: full arrival
                        # pos + d*DELTA  <=d=>  q  <=d=>  dest
                        ctx.le(L.scale(L.sub(q, L.shift(r.pos, d * DELTA)), -d))
                        ctx.le(L.scale(L.sub(r.dest, q), -d))
                        r.land = q
                    r.fdir = d
                r.dest = r.land
                r.phase = PH_EM
                return n
            out.append((mk, 'BeginMove[%s%s]' % (dirn, '' if kind is None else '-' + kind)))

    else:  # PH_EM
        def mk():
            n = (st[0].copy(), st[1].copy())
            r = n[i]
            r.pos = r.dest = r.land = r.land
            r.fdir = 0
            r.phase = PH_LOOK
            return n
        out.append((mk, 'EndMove'))

    return out


def initial(ctx, c0, c1):
    """both robots idle, robot 0 at 0, robot 1 at a free positive offset"""
    s = L.var(ctx.newvar())
    ctx.lt(L.scale(s, -1))              # s > 0   (reflection symmetry: WLOG)
    return (R(L.ex(0), c0), R(s, c1))


def closure_constraints(v_now, v_old):
    """state_now == state_old + translation, as five linear equalities"""
    return [(L.sub(L.sub(v_now[k], v_now[0]), L.sub(v_old[k], v_old[0])), '==')
            for k in range(1, 6)]
