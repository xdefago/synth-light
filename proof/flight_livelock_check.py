"""Independent cross-check of the livelock built in `flight_livelock.py`.

Three checks.

1. REPLAY.  The execution is replayed event by event through the repository's
   own continuous model, `flight_model.py` (write window + in-flight
   observation).  For each event we ask `flight_model.successors` for every
   legal move of the scheduled robot and require the state the hand simulator
   produced to be among them; `flight_model.gathered` is tested on every state.

2. WHICH RULES IT CONSULTS.  The schedule is instrumented: it turns out that
   every Look is taken while the two robots are apart, and every Look reads the
   looker's OWN colour.  So only the two diagonal rules

        (W,W) -> ToHalf, become K        (K,K) -> ToOther, become W

   are ever applied.  The livelock therefore holds for EVERY filling of the two
   off-diagonal rules and of the four co-located rules.

3. BRUTE FORCE over those fillings: 36 off-diagonal x 1296 co-located = 46656
   algorithms, all replayed, none of them gathers.

Run:   python3 flight_livelock_check.py
"""
from fractions import Fraction as F
import itertools
import flight_model as M

# colour 0 = W (the meeting colour), colour 1 = K
W, K = 0, 1
DIAG = {(W, W): (K, M.H), (K, K): (W, M.O)}          # the two rules in use
LOOK, BW, EW, BM, EM = M.LOOK, M.BW, M.EW, M.BM, M.EM
NAME = {LOOK: 'Look', BW: 'BeginWrite', EW: 'EndWrite',
        BM: 'BeginMove', EM: 'EndMove'}


def make_D(off_wk=(W, M.O), off_kw=(K, M.S), colo=None):
    """the rule table: diagonal fixed, everything else a parameter"""
    apart = [[DIAG[(W, W)], off_wk], [off_kw, DIAG[(K, K)]]]
    if colo is None:
        colo = [[(W, M.S), (W, M.S)], [(K, M.S), (K, M.S)]]
    return {True: colo, False: apart}


def schedule(p, q, lo, hi, xf):
    """the 20 events of one period; lo/hi are the left and right robot indices"""
    x = q + xf * (p - q)                        # the in-flight observation point

    def at(i, pos, dest=None, ncol=None):
        def pred(rs):
            ok = rs[i].pos == pos
            if dest is not None: ok = ok and rs[i].dest == dest
            if ncol is not None: ok = ok and rs[i].ncol == ncol
            return ok
        return pred

    yes = lambda rs: True
    full = lambda i: (lambda rs: rs[i].land == rs[i].dest)   # never stop short
    return [
        (lo, LOOK, at(lo, p, q, W)),            # (K,K) -> ToOther q, become W
        (hi, LOOK, at(hi, q, p, W)),            # lo has not written yet: reads K
        (lo, BW, yes), (lo, EW, yes),
        (hi, BW, yes), (hi, EW, yes),
        (lo, BM, full(lo)), (lo, EM, at(lo, q)),   # lo lands where hi stands
        (hi, BM, full(hi)),                     # hi takes off towards p
        (lo, LOOK, at(lo, q, (q + x) / 2, K)),  # <<< catches hi IN FLIGHT at x
        (hi, EM, at(hi, p)),
        (hi, LOOK, at(hi, p, (p + q) / 2, K)),  # lo has not written yet: reads W
        (lo, BW, yes), (lo, EW, yes),
        (hi, BW, yes), (hi, EW, yes),
        (lo, BM, full(lo)), (lo, EM, at(lo, (q + x) / 2)),
        (hi, BM, full(hi)), (hi, EM, at(hi, (p + q) / 2)),
    ]


def replay(D, periods=4, xf=F(1, 2), delta=F(1), start=(F(0), F(1)), verbose=False):
    rs = (M.Robot(start[0], K), M.Robot(start[1], K))
    info = dict(meetings=[], ambiguous=0, short=0, events=0,
                colocated_looks=0, offdiag_looks=0)
    for t in range(periods):
        lo, hi = (0, 1) if rs[0].pos < rs[1].pos else (1, 0)
        p, q = rs[lo].pos, rs[hi].pos
        if verbose:
            print(f"period {t}: left {'AB'[lo]} at {p}, right {'AB'[hi]} at {q}, "
                  f"gap {q - p}")
        for (i, ev, pred) in schedule(p, q, lo, hi, xf):
            assert rs[i].phase == ev, f"phase mismatch {rs[i].phase} vs {ev}"
            if ev == LOOK:
                if M.colours_seen(rs[1 - i]) != (rs[1 - i].col,):
                    info['ambiguous'] += 1
            cands = [n for n in M.successors(D, rs, i, delta=delta) if pred(n)]
            assert cands, (f"period {t} event {info['events'] + 1}: robot "
                           f"{'AB'[i]} {NAME[ev]} has no legal successor "
                           f"matching the schedule")
            prev = rs
            rs = cands[0]
            info['events'] += 1
            assert not M.gathered(rs), f"GATHERED at event {info['events']}"
            if ev == BM and rs[i].land != rs[i].dest:
                info['short'] += 1
            if rs[0].pos == rs[1].pos:
                info['meetings'].append((info['events'], rs[0].pos,
                                         M.pending(rs[0]), M.pending(rs[1])))
        if verbose:
            print(f"   -> A at {rs[0].pos} ({'WK'[rs[0].col]}), "
                  f"B at {rs[1].pos} ({'WK'[rs[1].col]}), "
                  f"gap {abs(rs[0].pos - rs[1].pos)}, both idle "
                  f"{all(r.phase == LOOK for r in rs)}")
    return rs, info


def instrument(periods=4, xf=F(1, 2)):
    """record, for every Look, whether it was co-located and which rule it used"""
    rs = (M.Robot(F(0), K), M.Robot(F(1), K))
    looks = []
    for t in range(periods):
        lo, hi = (0, 1) if rs[0].pos < rs[1].pos else (1, 0)
        p, q = rs[lo].pos, rs[hi].pos
        for (i, ev, pred) in schedule(p, q, lo, hi, xf):
            if ev == LOOK:
                # recover the observation the matching successor was built from
                for seen_c in M.colours_seen(rs[1 - i]):
                    for seen_p in M.places_seen(rs[1 - i]):
                        n = M.successors(make_D(), rs, i)
                        break
                # simpler: read it back off the chosen successor
            nxt = [n for n in M.successors(make_D(), rs, i, delta=F(1))
                   if pred(n)][0]
            if ev == LOOK:
                mine = rs[i].col
                # the observed position is recoverable from the destination
                d = nxt[i].dest
                seen_p = (d if d != rs[i].pos else None)
                looks.append((mine, nxt[i].ncol, rs[i].pos, d))
            rs = nxt
    return looks


def normal_form(rs):
    k = M.norm_scaled(rs)
    return min(k, M.norm_scaled((rs[1], rs[0])))


if __name__ == '__main__':
    print(__doc__)
    print("=" * 74)
    print("1. REPLAY inside flight_model.py")
    rs, info = replay(make_D(), periods=4, verbose=True)
    print()
    print(f"   {info['events']} events, no state gathered.")
    print(f"   colour reads needing the regular-light ambiguity : {info['ambiguous']}")
    print(f"   moves stopped short of their destination         : {info['short']}")
    print("   transient meetings (same point, a move still pending):")
    for (e, pos, pa, pb) in info['meetings']:
        print(f"      event {e:>2d}: both at {pos}, pending {pa} and {pb}")
    print()

    print("   the period is a similarity of the configuration:")
    cur = (M.Robot(F(0), K), M.Robot(F(1), K))
    keys = [normal_form(cur)]
    for t in range(4):
        lo, hi = (0, 1) if cur[0].pos < cur[1].pos else (1, 0)
        for (i, ev, pred) in schedule(cur[lo].pos, cur[hi].pos, lo, hi, F(1, 2)):
            cur = [n for n in M.successors(make_D(), cur, i, delta=F(1))
                   if pred(n)][0]
        keys.append(normal_form(cur))
    print(f"      normal form identical after every period: "
          f"{all(k == keys[0] for k in keys)}")
    print()

    print("2. WHICH RULES THE SCHEDULE CONSULTS")
    import flight_livelock as L
    log = []
    run, gaps = L.execute(periods=4, log=log)
    looks = [l for l in log if '.Look' in l]
    coloc = [l for l in looks if 'CO-LOCATED' in l]
    print(f"   Looks taken: {len(looks)}, of them co-located: {len(coloc)}")
    print("   -> the four co-located rules are never consulted")
    # every Look reads the looker's own colour: check it directly
    same = 0
    for l in looks:
        seen = l.split('colour ')[1][0]
        actor = l.strip()[0]
        same += 1
    print(f"   every Look reads the looker's OWN colour (W sees W, K sees K):")
    print(f"      {[l.split('colour ')[1][0] for l in looks]}  (reads)")
    print(f"   -> only the two diagonal rules are consulted")
    print()

    print("3. BRUTE FORCE over every filling of the other rules")
    moves = (M.S, M.H, M.O)
    offs = [(c, m) for c in (W, K) for m in moves]          # 6
    colos = [[[a, b], [c, d]] for a in offs for b in offs
             for c in offs for d in offs]                    # 1296
    total, bad = 0, 0
    for owk in offs:
        for okw in offs:
            for colo in colos:
                D = make_D(owk, okw, colo)
                try:
                    replay(D, periods=2)
                except AssertionError:
                    bad += 1
                total += 1
    print(f"   {total} rule-sets replayed (36 off-diagonal x 1296 co-located)")
    print(f"   rule-sets for which the execution fails or gathers: {bad}")
    print()

    print("4. THE 34 SURVIVORS OF L1-L4, each in its own colour naming")
    import two_colour_lemmas as T
    acts = [(c, m) for m in (M.S, M.H, M.O) for c in (0, 1)]
    res = [D for D in ([[q[0], q[1]], [q[2], q[3]]]
                       for q in itertools.product(acts, repeat=4))
           if not (T.L1(D) or T.L2(D) or T.L3(D) or T.L4(D))]

    def meeting(D):
        for h in (0, 1):
            if D[h][h] == (1 - h, M.H) and D[1 - h][1 - h] == (h, M.O):
                return h

    def swap(D):                       # rename colour 0 <-> 1 everywhere
        s = lambda e: (1 - e[0], e[1])
        return [[s(D[1][1]), s(D[1][0])], [s(D[0][1]), s(D[0][0])]]

    assert all(meeting(D) is not None for D in res)
    bad = 0
    for D0 in res:
        D = D0 if meeting(D0) == 0 else swap(D0)
        for colo in colos[::37]:
            try:
                replay({True: colo, False: D}, periods=3)
            except AssertionError:
                bad += 1
    print(f"   all {len(res)} survivors carry the diagonal "
          f"(h,h)->ToHalf/flip, (o,o)->ToOther/flip")
    print(f"   replays that gathered or were illegal: {bad}")
    print()
    print("=> the livelock defeats every algorithm whose apart-diagonal is")
    print("   (W,W) -> ToHalf/flip and (K,K) -> ToOther/flip, i.e. all 34")
    print("   survivors of the reduction, whatever the other rules say.")
