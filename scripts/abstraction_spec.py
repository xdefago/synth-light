"""Candidate CORRECTED abstraction, as a subclass of the validated port in
scripts/simulate_abstraction.py.

Vocabulary unchanged: position class SAME/APART (FAR dropped), pending in
{STAY,HALF,OTHER,MISS}.  What changes is which transitions each event offers.

Variants (flags in `variant`):
  spec        the specification, with the provable exclusions kept
  specgen     the same with every exclusion dropped (maximally generous)
  nonrigid    BeginMove becomes nondeterministic (Def 2.5's BM)
"""
import sys, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simulate_abstraction import (Abs, Algo, R, SAME, NEAR, FAR, P_LOOK, P_BCOMP,
                                  P_ECOMP, P_BMOVE, P_EMOVE, M_STAY, M_HALF,
                                  M_OTHER, M_MISS, tables_of_code,
                                  readable_colours, readable_positions, pending,
                                  exact_gathered, compat, compat_set, L, BW, EW,
                                  BM, EM, STAY, TOHALF, TOOTHER)


class AbsSpec(Abs):
    # ---- normalisation: at SAME, STAY/HALF/OTHER all mean "target = the
    # ---- common point", so they are one abstract value.
    def enc(self, pos, ra, rb):
        if pos == SAME:
            ra = ra if (ra % 4) == M_MISS else ra - (ra % 4)
            rb = rb if (rb % 4) == M_MISS else rb - (rb % 4)
        return (pos * self.rmul + ra) * self.rmul + rb

    def init_states(self, a):
        # concrete initial states have pos_0 != pos_1; SAME is kept because
        # regular-lights.tex makes the initial position class arbitrary.
        return [self.enc(pos, self.mk(P_LOOK, ca, ca, M_STAY),
                         self.mk(P_LOOK, cb, cb, M_STAY))
                for pos in (SAME, NEAR)
                for ca in range(self.n) for cb in range(self.n)]

    # ---- EndMove ---------------------------------------------------------
    @staticmethod
    def em_spec(pos, p, op):
        """(npos, [possible new pendings of the other robot]).  p != STAY."""
        if pos == SAME:                      # normalised => p == MISS
            return NEAR, ([M_STAY] if op == M_STAY else [M_OTHER, M_HALF, M_MISS])
        if p == M_OTHER:
            return SAME, ([M_STAY] if op == M_STAY else [M_MISS])
        if p == M_HALF:
            return NEAR, {M_STAY: [M_STAY], M_HALF: [M_OTHER],
                          M_OTHER: [M_MISS], M_MISS: [M_HALF, M_MISS]}[op]
        return NEAR, {M_STAY: [M_STAY], M_HALF: [M_MISS],
                      M_OTHER: [M_HALF, M_MISS],
                      M_MISS: [M_OTHER, M_HALF, M_MISS]}[op]

    # ---- BeginMove (non-rigid only) --------------------------------------
    @staticmethod
    def bm_spec(pos, p):
        if pos == SAME or p == M_STAY:
            return [p]
        if p == M_HALF:
            return [M_HALF, M_MISS]
        return [M_OTHER, M_HALF, M_MISS]

    def succs(self, a, s):
        gen = 'specgen' in self.variant
        pos, ra, rb = self.dec(s)
        if pos == SAME and (ra % 4) != M_MISS and (rb % 4) != M_MISS:
            return []                                   # GATHERED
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
                    # (a) the Look observes the other AT its own position
                    if gen or pos == SAME or opend != M_HALF:
                        nc, mv = a.get(True, mycol, c)
                        push(self.mk(P_BCOMP, mycol, nc, M_STAY), ot, pos)
                    # (b) the Look observes it elsewhere
                    nc, mv = a.get(False, mycol, c)
                    if mv == M_STAY:
                        qs = [M_STAY]
                    elif mv == M_OTHER:
                        qs = [M_OTHER, M_HALF, M_MISS]
                    else:                       # ToHalf
                        qs = ([M_OTHER, M_HALF, M_MISS] if (gen or opend == M_MISS)
                              else [M_HALF, M_MISS])
                    for q in qs:
                        push(self.mk(P_BCOMP, mycol, nc, q), ot, pos)
            elif ph == P_BCOMP:
                push(self.mk(P_ECOMP, mycol, myncol, mypend), ot, pos)
            elif ph == P_ECOMP:
                push(self.mk(P_BMOVE, myncol, myncol, mypend), ot, pos)
            elif ph == P_BMOVE:
                qs = (self.bm_spec(pos, mypend) if 'nonrigid' in self.variant
                      else [mypend])
                for q in qs:
                    push(self.mk(P_EMOVE, mycol, myncol, q), ot, pos)
            else:
                if mypend == M_STAY:
                    push(self.mk(P_LOOK, mycol, myncol, M_STAY), ot, pos)
                else:
                    npos, ops = self.em_spec(pos, mypend, opend)
                    for nop in ops:
                        push(self.mk(P_LOOK, mycol, myncol, M_STAY),
                             ot - (ot % 4) + nop, npos)
        return out

    def max_succ_seen(self, a):
        pass
