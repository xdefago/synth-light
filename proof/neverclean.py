"""The never-clean regime, reduced to a compact model, and searched symbolically.

BACKGROUND.  Lemmas A and B apply as soon as the configuration is CLEAN (no
pending colour flip).  Lemma A -- a clean configuration with mixed colours
gathers -- is airtight.  So a counter-example must avoid clean configurations;
the extreme case, and the one the README singles out as the remaining gap, is an
execution that is NEVER clean.

THE STRUCTURE THEOREM (proved in the README section this file accompanies, and
re-checked by ``sym_search.py --mode unclean``):

  A robot Looks only at phase LOOK, where it has no pending flip.  So at every
  Look the OTHER robot must be the dirty one, i.e. sitting between its own Look
  and its EndWrite.  Hence

    (1) the observed robot is STATIONARY, at the position it held at its own
        Look -- in a never-clean execution no Look ever catches a robot in
        flight, so the continuum of in-flight sightings is simply unavailable;
    (2) moves are serialised: a moving robot is clean, so the other is dirty,
        so it is not moving;
    (3) the dirty robot may always be put inside its write window, so with two
        colours EVERY read is a free choice of the adversary.

Consequently a never-clean execution is an alternation of ACTIVITIES.  While
robot j is frozen and dirty at p_j, robot i repeats a MICRO-STEP

        move (towards the target fixed at its previous Look), then Look at p_j

and control passes to j only just after a micro-step whose Look FLIPPED i's
colour (that is what keeps i dirty while j is clean).  That is the whole model:
four positions/targets and two colours.

This file searches it exactly.  Each non-rigid landing point is a free rational
parameter; a livelock is a macro state that repeats up to translation (delta
fixes the scale).  Since the convex hull of positions and pending targets never
grows, a translation-closing cycle keeps the hull constant, so the robots are
never gathered on it -- and since at every instant the dirty robot has a pending
move to a point other than its own (its rule was ToHalf or ToOther from a
non-co-located Look), a never-clean execution never gathers at all.

    python3 neverclean.py [max micro-steps]      # above delta, partial moves
    python3 neverclean.py [max micro-steps] forced   # every move arrives
"""
import sys
from fractions import Fraction as F
import exact_lp as L
import symbolic as M

W, B = 0, 1
DELTA = F(1)


class St:
    """(active robot, frozen robot).  `col` of the active robot is its current
    published colour; `nxt` of the frozen one is the colour it will publish when
    it takes over."""
    __slots__ = ('pa', 'ta', 'ca', 'pf', 'tf', 'cf')

    def __init__(self, pa, ta, ca, pf, tf, cf):
        self.pa, self.ta, self.ca = pa, ta, ca
        self.pf, self.tf, self.cf = pf, tf, cf

    def key(self):
        return (self.ca, self.cf)

    def vec(self):
        return [self.pa, self.ta, self.pf, self.tf]


def move_branches(ctx, pos, tgt, forced):
    """every landing point of a move from `pos` towards `tgt`.

    Non-rigid: the robot ends anywhere on [pos,tgt] at distance >= min(delta,
    |tgt-pos|), so either it arrives, or it covers at least delta."""
    out = [('full', lambda: tgt)]
    if forced:
        return out
    for d, nm in ((1, 'up'), (-1, 'dn')):
        def mk(d=d, pos=pos, tgt=tgt):
            g = L.sub(tgt, pos)
            ctx.le(L.shift(L.scale(g, -d), DELTA))        # d*(tgt-pos) >= delta
            q = L.var(ctx.newvar(tgt))
            ctx.le(L.scale(L.sub(q, L.shift(pos, d * DELTA)), -d))
            ctx.le(L.scale(L.sub(tgt, q), -d))
            return q
        out.append(('part-' + nm, mk))
    return out


def flipped(ca, read):
    return (ca == W and read == W) or (ca == B and read == B)


def micro_steps(st, ctx, forced=False):
    """(thunk, flipped, label) for each way of taking one micro-step"""
    out = []
    for mlab, mk in move_branches(ctx, st.pa, st.ta, forced):
        for read in (W, B):
            def go(mk=mk, read=read):
                p = mk()
                ctx.ne(L.sub(p, st.pf))
                if st.ca == W:
                    t, c = (L.mid(p, st.pf), B) if read == W else (st.pf, W)
                else:
                    t, c = (st.pf, W) if read == B else (p, B)
                return St(p, t, c, st.pf, st.tf, st.cf)
            out.append((go, flipped(st.ca, read), '%s/read%s' % (mlab, 'WB'[read])))
    return out


def switch(st):
    """hand control to the frozen robot (legal only after a flipping Look)"""
    return St(st.pf, st.tf, st.cf, st.pa, st.ta, st.ca)


class Hunt:
    def __init__(self, maxsteps, forced=False):
        self.maxsteps = maxsteps
        self.forced = forced
        self.nodes = 0
        self.tries = 0

    def run(self):
        self.ctx = M.Ctx()
        c = self.ctx
        # a completely general macro state, up to translation (fix pa = 0)
        pa = L.ex(0)
        ta = L.var(c.newvar())
        pf = L.var(c.newvar())
        tf = L.var(c.newvar())
        for ca in (W, B):
            for cf in (W, B):
                st = St(pa, ta, ca, pf, tf, cf)
                self.path = [(st.key(), st.vec(), 0)]
                self.labels = []
                m = c.mark()
                r = self.dfs(st, 0, 0)
                if r:
                    return r
                c.reset(m)
        return None

    def dfs(self, st, depth, switches):
        self.nodes += 1
        if depth >= self.maxsteps:
            return None
        for go, flip, lab in micro_steps(st, self.ctx, self.forced):
            m = self.ctx.mark()
            nxt = go()
            if not self.ctx.check_or_solve(m[0]):
                self.ctx.reset(m)
                continue
            for do_switch in ((False, True) if flip else (False,)):
                s2 = switch(nxt) if do_switch else nxt
                self.labels.append(lab + ('/SWITCH' if do_switch else ''))
                self.path.append((s2.key(), s2.vec(), switches + do_switch))
                hit = self.close(len(self.path) - 1)
                if hit:
                    return hit
                r = self.dfs(s2, depth + 1, switches + do_switch)
                if r:
                    return r
                self.path.pop()
                self.labels.pop()
            self.ctx.reset(m)
        return None

    def close(self, now):
        kn, vn, swn = self.path[now]
        for p in range(now):
            kp, vp, swp = self.path[p]
            # >=1 switch: control passes, so both robots stay active for ever
            # (an odd number of switches means the two robots exchange roles
            # each time round, which is still a fair infinite execution)
            if kp != kn or swn - swp < 1:
                continue
            self.tries += 1
            extra = [(L.sub(L.sub(vn[k], vn[0]), L.sub(vp[k], vp[0])), '==')
                     for k in range(1, 4)]
            sol = M._resolve_neq(self.ctx, extra)
            if sol is None:
                continue
            if max(L.evaluate(e, sol) for e in vp) == min(L.evaluate(e, sol) for e in vp):
                continue                       # degenerate hull: everything is one point
            return dict(start=p, end=now, sol=sol, labels=list(self.labels),
                        states=[(k, [L.evaluate(e, sol) for e in v])
                                for k, v, _ in self.path])
        return None


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    forced = len(sys.argv) > 2 and sys.argv[2] == 'forced'
    print('never-clean regime, exact symbolic hunt: up to %d micro-steps, '
          'forced arrival=%s' % (n, forced))
    h = Hunt(n, forced)
    r = h.run()
    print('  %d nodes, %d exact LPs, %d closure attempts' %
          (h.nodes, h.ctx.lp_calls, h.tries))
    if r is None:
        print('  => no never-clean livelock of this length')
    else:
        print('  *** CYCLE *** micro-steps %d..%d' % (r['start'], r['end']))
        for i, lab in enumerate(r['labels']):
            print('     %2d %s' % (i + 1, lab))
        for k, v in r['states']:
            print('     colours %s  state %s' % (k, [str(x) for x in v]))


if __name__ == '__main__':
    main()
