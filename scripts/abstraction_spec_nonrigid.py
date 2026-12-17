"""The honest NON-RIGID abstraction: FAR/NEAR reinstated as the delta threshold
(FAR: d > delta, NEAR: 0 < d <= delta), BeginMove nondeterministic exactly as
Def 2.5's BM allows, EndMove exact w.r.t. the landing point."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from simulate_abstraction import (SAME, NEAR, FAR, P_LOOK, P_BCOMP, P_ECOMP,
                                  P_BMOVE, P_EMOVE, M_STAY, M_HALF, M_OTHER,
                                  M_MISS)
from abstraction_spec import AbsSpec


class AbsFar(AbsSpec):
    def init_states(self, a):
        return [self.enc(pos, self.mk(P_LOOK, ca, ca, M_STAY),
                         self.mk(P_LOOK, cb, cb, M_STAY))
                for pos in (SAME, NEAR, FAR)
                for ca in range(self.n) for cb in range(self.n)]

    @staticmethod
    def bm_far(pos, p):
        if pos == SAME or p == M_STAY:
            return [p]
        if pos == NEAR:                       # d <= delta: every move completes
            return [M_OTHER, M_HALF, M_MISS] if p == M_MISS else [p]
        if p == M_HALF:                       # dest is the midpoint
            return [M_HALF, M_MISS]
        return [M_OTHER, M_HALF, M_MISS]

    @staticmethod
    def npos_far(pos, p):
        if p == M_OTHER:
            return [SAME]
        if pos == NEAR and p == M_HALF:
            return [NEAR]                     # d/2 <= delta
        return [NEAR, FAR]

    def succs(self, a, s):
        pos, ra, rb = self.dec(s)
        if pos == SAME and (ra % 4) != M_MISS and (rb % 4) != M_MISS:
            return []
        out = []
        for actor in (0, 1):
            me, ot = (ra, rb) if actor == 0 else (rb, ra)
            lab = 1 if actor == 0 else 2

            def push(me2, ot2, npos):
                out.append((self.enc(npos, me2, ot2) if actor == 0
                            else self.enc(npos, ot2, me2), lab))
            ph, mycol, myncol, mypend = self.un(me)
            oph, oc, on, opend = self.un(ot)
            if ph == P_LOOK:
                in_flight = oph == P_EMOVE and opend != M_STAY
                other_writing = oph == P_ECOMP
                if not other_writing or self.light == 'atomic':
                    seen = [oc]
                elif self.light == 'regular':
                    seen = [oc] if on == oc else [oc, on]
                else:
                    seen = list(range(self.n))
                for c in seen:
                    if not in_flight:
                        spc = pos == SAME
                        nc, mv = a.get(spc, mycol, c)
                        p = M_STAY if (spc or mv == M_STAY) else mv
                        push(self.mk(P_BCOMP, mycol, nc, p), ot, pos)
                        continue
                    if pos == SAME or opend != M_HALF:
                        nc, mv = a.get(True, mycol, c)
                        push(self.mk(P_BCOMP, mycol, nc, M_STAY), ot, pos)
                    nc, mv = a.get(False, mycol, c)
                    if mv == M_STAY:
                        qs = [M_STAY]
                    elif mv == M_OTHER:
                        qs = [M_OTHER, M_HALF, M_MISS]
                    else:
                        qs = ([M_OTHER, M_HALF, M_MISS] if opend == M_MISS
                              else [M_HALF, M_MISS])
                    for q in qs:
                        push(self.mk(P_BCOMP, mycol, nc, q), ot, pos)
            elif ph == P_BCOMP:
                push(self.mk(P_ECOMP, mycol, myncol, mypend), ot, pos)
            elif ph == P_ECOMP:
                push(self.mk(P_BMOVE, myncol, myncol, mypend), ot, pos)
            elif ph == P_BMOVE:
                for q in self.bm_far(pos, mypend):
                    push(self.mk(P_EMOVE, mycol, myncol, q), ot, pos)
            else:
                if mypend == M_STAY:
                    push(self.mk(P_LOOK, mycol, myncol, M_STAY), ot, pos)
                else:
                    _, ops = self.em_spec(NEAR if pos != SAME else SAME,
                                          mypend, opend)
                    for npos in self.npos_far(pos, mypend):
                        for nop in ops:
                            push(self.mk(P_LOOK, mycol, myncol, M_STAY),
                                 ot - (ot % 4) + nop, npos)
        return out
