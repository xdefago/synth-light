"""Symbolic livelock hunt for the last two-colour rule-set.

Depth-first over DISCRETE choices (who moves next, which colour a Look reads,
whether a move stops short, whether the observer is co-located).  Every
CONTINUOUS choice -- where along its flight a robot is seen, where a partial
move stops -- is a free rational parameter.  Positions stay affine in those
parameters, so a prefix is realisable iff a linear system is feasible, which
``exact_lp`` decides exactly.

A livelock is a discrete state that repeats with the continuous state repeating
up to a TRANSLATION (``delta`` fixes the scale, so no other affine map is
available above delta), with both robots activated in between.  Because the
convex hull of {positions, pending destinations} never grows, a translation-
closing cycle has a constant hull; so if the hull is non-degenerate at the
repeat point the robots are never gathered anywhere on the cycle.

Usage:

    python3 sym_search.py <maxdepth> [mode]

    mode = any            no restriction
           unclean        keep the configuration permanently unclean
                          (at least one pending colour flip at all times)
           nocleanmixed   never reach a clean configuration with mixed colours
                          (the hypothesis of Lemma A, which is airtight)
"""
import sys
from fractions import Fraction as F
import exact_lp as L
import symbolic as M


class Search:
    def __init__(self, maxdepth, mode='any', forced=False, allow_co=False,
                 affine=False, verbose=False, report=None):
        self.maxdepth = maxdepth
        self.mode = mode
        self.forced = forced
        self.allow_co = allow_co
        self.affine = affine
        self.verbose = verbose
        self.nodes = 0
        self.closure_tries = 0
        self.report = report

    def ok_mode(self, st):
        d0, d1 = st[0].dirty(), st[1].dirty()
        if self.mode == 'unclean':
            return d0 or d1
        if self.mode == 'nocleanmixed':
            return (d0 or d1) or st[0].col == st[1].col
        return True

    def run(self, c0, c1):
        self.ctx = M.Ctx()
        st = M.initial(self.ctx, c0, c1)
        self.path = [(M.dkey(st), M.vec(st))]
        self.labels = []
        self.actors = []
        self.seen = {M.dkey(st): [0]}
        return self.dfs(st, 0)

    def dfs(self, st, depth):
        self.nodes += 1
        if depth >= self.maxdepth:
            return None
        for i in (0, 1):
            for mk, lbl in M.successors(st, i, self.ctx,
                                        forced_arrival=self.forced,
                                        allow_colocated=self.allow_co):
                m = self.ctx.mark()
                nxt = mk()
                if not self.ok_mode(nxt):
                    self.ctx.reset(m)
                    continue
                if not self.ctx.check_or_solve(m[0]):
                    self.ctx.reset(m)
                    continue
                self.labels.append((i, lbl))
                self.actors.append(i)
                k = M.dkey(nxt)
                v = M.vec(nxt)
                self.path.append((k, v))
                hit = self.try_close(k, v, len(self.path) - 1)
                if hit is not None:
                    return hit
                self.seen.setdefault(k, []).append(len(self.path) - 1)
                r = self.dfs(nxt, depth + 1)
                if r is not None:
                    return r
                self.seen[k].pop()
                self.path.pop()
                self.labels.pop()
                self.actors.pop()
                self.ctx.reset(m)
        return None

    # ---- affine recurrence -------------------------------------------------
    # A state in which BOTH robots are idle (phase Look, nothing pending) is
    # determined, up to the affine maps of the line, by the pair of colours
    # alone: its continuous part is (p0,p0,p0,p1,p1,p1).  So ANY return to an
    # idle state with the same colours is a recurrence up to translation AND
    # scaling, provided the two robots are not on the same point.  Every rule
    # is affine, so replaying the schedule under that map runs for ever.
    #
    # Translation-only closure cannot see these: a cycle that CONTRACTS is
    # invisible to it.  That is not a rounding detail -- the counter-example
    # for this algorithm contracts by -1/4 per period and uses no partial move
    # at all, so `delta` never binds and the dynamics is scale-free.

    def idle(self, k):
        return k[2] == M.PH_LOOK and k[6] == M.PH_LOOK

    def gather_free(self, sol):
        """replay the whole path at the solution point and look for rendezvous"""
        for kk, vv in self.path:
            p0 = L.evaluate(vv[0], sol)
            p1 = L.evaluate(vv[3], sol)
            if p0 != p1:
                continue
            pend = []
            for r, base in ((0, 0), (1, 3)):
                ph = kk[4 * r + 2]
                if ph == M.PH_LOOK:
                    pend.append(p0)
                elif ph == M.PH_EM:
                    pend.append(L.evaluate(vv[base + 2], sol))
                else:
                    pend.append(L.evaluate(vv[base + 1], sol))
            if pend[0] == p0 and pend[1] == p0:
                return False
        return True

    def try_affine(self, k, v, now):
        if not self.idle(k):
            return None
        for p in self.seen.get(k, ()):
            if len(set(self.actors[p:now])) < 2:
                continue
            # SOUNDNESS: repeating the period means replaying it under an affine
            # map of ratio |k| < 1, and every constraint must survive that.  The
            # order constraints do (they are homogeneous, and a negative ratio
            # just mirrors the line, which the rules are equivariant under), but
            # the non-rigid bound |land-pos| >= delta does NOT: delta does not
            # scale.  So a cycle is only repeatable if no move is stopped short.
            if any('part' in lab for _, lab in self.labels[p:now]):
                continue
            self.closure_tries += 1
            for sgn in (1, -1):
                gap = L.scale(L.sub(v[3], v[0]), sgn)
                sol = M._resolve_neq(self.ctx, [(gap, '<')])
                if sol is None:
                    continue
                if not self.gather_free(sol):
                    continue
                return dict(start=p, end=now, sol=sol, affine=True,
                            labels=list(self.labels), extra=[])
        return None

    def try_close(self, k, v, now):
        if self.affine:
            r = self.try_affine(k, v, now)
            if r is not None:
                return r
        for p in self.seen.get(k, ()):
            acts = set(self.actors[p:now])
            if len(acts) < 2:
                continue
            self.closure_tries += 1
            extra = M.closure_constraints(v, self.path[p][1])
            sol = M._resolve_neq(self.ctx, extra)
            if sol is None:
                continue
            vp = self.path[p][1]
            vals = [L.evaluate(e, sol) for e in vp]
            if max(vals) == min(vals):
                sol = self.nondegenerate(extra, vp)
                if sol is None:
                    continue
            return dict(start=p, end=now, sol=sol,
                        labels=list(self.labels), extra=extra)
        return None

    def nondegenerate(self, extra, vp):
        """retry demanding a non-degenerate hull at the repeat point"""
        for a in range(6):
            for b in range(6):
                if a == b:
                    continue
                sol = M._resolve_neq(self.ctx, list(extra) +
                                     [(L.sub(vp[b], vp[a]), '<')])
                if sol is not None:
                    return sol
        return None


def main():
    maxdepth = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    mode = sys.argv[2] if len(sys.argv) > 2 else 'any'
    forced = 'forced' in sys.argv[3:]
    allow_co = 'co' in sys.argv[3:]
    affine = 'affine' in sys.argv[3:]
    print('symbolic livelock hunt: depth %d, mode=%s, forced_arrival=%s, '
          'colocated Looks=%s, affine closure=%s'
          % (maxdepth, mode, forced, allow_co, affine))
    found = False
    for c0 in (M.W, M.B):
        for c1 in (M.W, M.B):
            s = Search(maxdepth, mode, forced, allow_co, affine)
            r = s.run(c0, c1)
            tag = 'WB'[c0] + 'WB'[c1]
            if r is None:
                print('  start (%s): none   [%d nodes, %d exact LPs, %d closure attempts]'
                      % (tag, s.nodes, s.ctx.lp_calls, s.closure_tries))
            else:
                found = True
                print('  start (%s): *** CYCLE *** events %d..%d'
                      % (tag, r['start'], r['end']))
                for n, (i, lbl) in enumerate(r['labels']):
                    mark = '>' if r['start'] <= n + 1 <= r['end'] else ' '
                    print('    %s %2d  R%d %s' % (mark, n + 1, i, lbl))
                print('    solution:', [str(x) for x in r['sol']])
    print('=> LIVELOCK FOUND' if found else '=> nothing at this depth')


if __name__ == '__main__':
    main()
