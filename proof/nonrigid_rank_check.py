"""The ranking conjecture as a checker, and the cheapest test of it.

Conjecture (A): in the honest NON-RIGID abstraction (FAR reinstated as d>delta,
BeginMove nondeterministic, EndMove exact), an accepting cycle may not contain a
short-landing FAR -> FAR step.

Implemented as: carry one bit per robot, set at BeginMove when the adversary
commits to a landing short of the destination, read and cleared at EndMove; the
EndMove edge is DELETED when that bit is set and the position class is FAR both
before and after.  Then look for an accepting SCC in what is left.  Deleting
edges can only turn a fail into a PASS, so every PASS this produces that the
baseline did not is caused by the conjecture and by nothing else.

The test: two colours.  Every two-colour algorithm is refuted by an exhibited
execution (paper/two-colour-impossibility.tex, Theorem 1 + Lemma 3.3), so any
PASS here is a false certificate and the conjecture is wrong.

Budget: single-threaded, no search, one graph per algorithm.
"""
import sys, os, time, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'scripts'))

from simulate_abstraction import (SAME, NEAR, FAR, P_LOOK, P_BCOMP, P_ECOMP,
                                  P_BMOVE, P_EMOVE, M_STAY, M_HALF, M_OTHER,
                                  M_MISS)
from abstraction_spec_nonrigid import AbsFar

MOVES = [M_STAY, M_HALF, M_OTHER]


class Algo2:
    """apart[me][ot] and same[me][ot] -> (new colour, move)"""
    def __init__(self, apart, same, n):
        self.apart, self.same, self.n = apart, same, n

    def get(self, sp, me, ot):
        return (self.same if sp else self.apart)[me][ot]


class AbsRank(AbsFar):
    """AbsFar.succs, verbatim, with the short-landing bit threaded through and
    the forbidden EndMove edges reported so the caller can delete them."""

    @staticmethod
    def short_possible(pos, p):
        """can the concrete BeginMove land strictly short of its destination?
        short requires |dest-pos| > delta, so: never for STAY; at FAR for any
        real destination; at NEAR/SAME only for MISS, whose destination the
        abstraction does not locate."""
        if p == M_STAY:
            return False
        return pos == FAR or p == M_MISS

    def succs2(self, a, st):
        s, sh = st                       # sh = (shortA, shortB)
        pos, ra, rb = self.dec(s)
        if pos == SAME and (ra % 4) != M_MISS and (rb % 4) != M_MISS:
            return []
        out = []
        for actor in (0, 1):
            me, ot = (ra, rb) if actor == 0 else (rb, ra)
            lab = 1 if actor == 0 else 2

            def push(me2, ot2, npos, sh2=sh, bad=False):
                s2 = (self.enc(npos, me2, ot2) if actor == 0
                      else self.enc(npos, ot2, me2))
                out.append(((s2, sh2), lab, bad))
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
                # the full landing: land = dest, class unchanged, bit clear
                clear = (sh[0], 0) if actor else (0, sh[1])
                push(self.mk(P_EMOVE, mycol, myncol, mypend), ot, pos, clear)
                # the short landings: bit set
                if self.short_possible(pos, mypend):
                    setb = (sh[0], 1) if actor else (1, sh[1])
                    for q in self.bm_far(pos, mypend):
                        push(self.mk(P_EMOVE, mycol, myncol, q), ot, pos, setb)
            else:
                was_short = sh[actor]
                clear = (sh[0], 0) if actor else (0, sh[1])
                if mypend == M_STAY:
                    push(self.mk(P_LOOK, mycol, myncol, M_STAY), ot, pos, clear)
                else:
                    _, ops = self.em_spec(NEAR if pos != SAME else SAME,
                                          mypend, opend)
                    for npos in self.npos_far(pos, mypend):
                        bad = bool(was_short) and pos == FAR and npos == FAR
                        for nop in ops:
                            push(self.mk(P_LOOK, mycol, myncol, M_STAY),
                                 ot - (ot % 4) + nop, npos, clear, bad)
        return out

    def init2(self, a):
        return [(s, (0, 0)) for s in self.init_states(a)]

    def check2(self, a, rank):
        """PASS iff no accepting SCC.  rank=True deletes the forbidden edges."""
        order, seen, queue = [], {}, []
        for s in self.init2(a):
            if s not in seen:
                seen[s] = len(order); order.append(s); queue.append(s)
        edges, qi = [], 0
        while qi < len(queue):
            s = queue[qi]; qi += 1
            si = seen[s]
            while len(edges) <= si:
                edges.append([])
            for w, lab, bad in self.succs2(a, s):
                if rank and bad:
                    continue
                if w not in seen:
                    seen[w] = len(order); order.append(w); queue.append(w)
                edges[si].append((seen[w], lab))
        while len(edges) < len(order):
            edges.append([])
        n = len(order)
        index = [-1] * n; low = [0] * n; onstk = [False] * n; comp = [-1] * n
        stack = []; nxt = [0]; ncomp = [0]
        for s0 in range(n):
            if index[s0] != -1:
                continue
            frames = [[s0, 0]]
            index[s0] = low[s0] = nxt[0]; nxt[0] += 1
            stack.append(s0); onstk[s0] = True
            while frames:
                v, i = frames[-1]
                if i < len(edges[v]):
                    w = edges[v][i][0]; frames[-1][1] += 1
                    if index[w] == -1:
                        index[w] = low[w] = nxt[0]; nxt[0] += 1
                        stack.append(w); onstk[w] = True
                        frames.append([w, 0])
                    elif onstk[w] and index[w] < low[v]:
                        low[v] = index[w]
                else:
                    frames.pop()
                    if frames and low[v] < low[frames[-1][0]]:
                        low[frames[-1][0]] = low[v]
                    if low[v] == index[v]:
                        cid = ncomp[0]; ncomp[0] += 1
                        members = []
                        while True:
                            w = stack.pop(); onstk[w] = False
                            comp[w] = cid; members.append(w)
                            if w == v:
                                break
                        ea = eb = bad = False
                        for m in members:
                            bad |= self.dec(order[m][0])[0] != SAME
                            for w, lab in edges[m]:
                                if comp[w] == cid:
                                    ea |= bool(lab & 1); eb |= bool(lab & 2)
                        if ea and eb and bad:
                            return False, len(order)
        return True, len(order)


def tables(bits, n):
    """bits: tuple of (colour, move) indexed [me*n+ot]"""
    return [[bits[me * n + ot] for ot in range(n)] for me in range(n)]


def sweep(n, light, limit=None, colo_sets=None, verbose=True):
    ab = AbsRank(n, light=light, variant='nonrigid')
    cells = [(c, m) for c in range(n) for m in MOVES]
    allsets = list(itertools.product(cells, repeat=n * n))
    if colo_sets is None:
        colo_sets = [allsets[0]]
    apart_sets = allsets if limit is None else allsets[:limit]
    res = {'pass_rank': [], 'pass_base': [], 'n': 0, 'states': 0}
    for ap in apart_sets:
        for co in colo_sets:
            a = Algo2(tables(ap, n), tables(co, n), n)
            pr, ns = ab.check2(a, rank=True)
            res['n'] += 1; res['states'] = max(res['states'], ns)
            if pr:
                pb, _ = ab.check2(a, rank=False)
                res['pass_rank'].append((ap, co))
                if pb:
                    res['pass_base'].append((ap, co))
    return res


def seven():
    """The seven three-colour class-L solutions under the three relations."""
    from abstraction_spec import AbsSpec
    from simulate_abstraction import Algo
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, '..', 'results',
                        'yes-3col-regular-L-canonical.txt')
    ab = AbsRank(3, light='regular', variant='nonrigid')
    rig = AbsSpec(3, light='regular', variant='spec')
    print(f'{"algorithm":<56} {"rigid":>6} {"nonrigid":>9} {"ranking":>8}')
    rows = []
    for code in open(path).read().split():
        a = Algo(code, 3)
        r = rig.check(a)
        h, _ = ab.check2(a, rank=False)
        k, _ = ab.check2(a, rank=True)
        rows.append((r, h, k))
        print(f'{code:<56} {str(r):>6} {str(h):>9} {str(k):>8}')
    print(f'\ncertified: rigid {sum(r for r,_,_ in rows)}/7   '
          f'honest non-rigid {sum(h for _,h,_ in rows)}/7   '
          f'ranking condition {sum(k for _,_,k in rows)}/7')


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'seven':
        seven(); sys.exit()
    n = 2
    light = sys.argv[1] if len(sys.argv) > 1 else 'regular'
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    ncolo = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    cells = [(c, m) for c in range(n) for m in MOVES]
    allsets = list(itertools.product(cells, repeat=n * n))
    step = max(1, len(allsets) // ncolo)
    colo = allsets[::step][:ncolo]
    t0 = time.time()
    r = sweep(n, light, limit=lim, colo_sets=colo)
    dt = time.time() - t0
    print(f'light={light}  algorithms checked {r["n"]}  '
          f'max abstract states {r["states"]}  {dt:.2f}s  '
          f'({1000*dt/max(1,r["n"]):.1f} ms each)')
    print(f'PASS under the ranking condition : {len(r["pass_rank"])}')
    print(f'PASS under the honest non-rigid  : {len(r["pass_base"])}')
    for ap, co in r['pass_rank'][:10]:
        print('   apart', ap, ' colo', co)
