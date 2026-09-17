"""Replay the counter-example through the repository's OWN model
(`flight_model.py`, the one `flight_search.py` searches) and confirm that

  * every event of the schedule is a legal transition of `flight_model`;
  * `flight_model.gathered` is false after every single event;
  * the configuration recurs exactly, up to an affine map of the line.

`flight_model.places_seen` only samples the flight segment, so the sample tuple
is set, event by event, to the exact point the schedule needs -- which is a
point of the segment, hence a legal observation in the real model.

Run:  python3 counterexample_crosscheck.py
"""
from fractions import Fraction as F
import flight_model as M
import counterexample as C

# flight_model's colour encoding: 0 = W, 1 = B  (check: D[0][0] = ToHalf -> 1)
LAST = [[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]]
COLO = [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]
D = {True: COLO, False: LAST}
ENC = {'W': 0, 'B': 1}

PH = {'LOOK': M.LOOK, 'BW': M.BW, 'EW': M.EW, 'BM': M.BM, 'EM': M.EM}


def replay(trace, start_pos, start_col):
    rs = (M.Robot(start_pos[0], ENC[start_col[0]]),
          M.Robot(start_pos[1], ENC[start_col[1]]))
    names = {'A': 0, 'B': 1}
    for (name, ev, seen_col, seen_pos, _, _) in trace:
        i = names[name]
        me, you = rs[i], rs[1 - i]
        assert me.phase == PH[ev], (name, ev, me.phase)
        if ev == 'LOOK':
            # the observation must be legal in flight_model's own terms
            assert ENC[seen_col] in M.colours_seen(you), \
                f"illegal colour {seen_col} for the other robot"
            if you.phase == M.EM and you.land != you.pos:
                lam = (seen_pos - you.pos) / (you.land - you.pos)
                assert 0 <= lam <= 1, f"observation outside the flight: lam={lam}"
                M.FLIGHT_SAMPLES = (lam,)
            else:
                assert seen_pos == you.pos, "the other robot is not in flight"
                M.FLIGHT_SAMPLES = (F(0),)
        succ = M.successors(D, rs, i)
        # pick the successor that matches; for a Look the observation pins it down
        want = None
        for n in succ:
            if ev != 'LOOK':
                want = n
                break
            if n[i].dest == expected_dest(me, seen_col, seen_pos) and \
               n[i].ncol == ENC[{'W': 'B', 'B': 'W'}[seen_col]]:
                want = n
                break
        assert want is not None, f"no matching successor for {name}.{ev}"
        assert not M.gathered(want), f"flight_model says GATHERED after {name}.{ev}"
        rs = want
    return rs


def expected_dest(me, seen_col, seen_pos):
    if seen_col == 'B':
        return seen_pos
    return (me.pos + seen_pos) / 2 if me.col == ENC['W'] else me.pos


def snapshot(rs):
    return tuple((r.col, r.phase, r.ncol, r.pos, r.dest, r.land) for r in rs)


def affine_image(s, alpha, beta):
    return tuple((c, p, n, alpha * x + beta, alpha * d + beta, alpha * l + beta)
                 for (c, p, n, x, d, l) in s)


if __name__ == '__main__':
    C.TRACE.clear()
    rs = (C.Robot(F(0), C.B, 'A'), C.Robot(F(1), C.B, 'B'))
    C.prefix(rs)
    C.round_body(rs, F(1, 2), F(1, 4))         # priming round
    marks = [len(C.TRACE)]
    prev = C.shape(rs)
    for _ in range(4):
        u, v, m, alpha = C.fixed_point_uv(prev)
        C.round_body(rs, u, v)
        prev = C.shape(rs)
        marks.append(len(C.TRACE))

    final = replay(C.TRACE, (F(0), F(1)), ('B', 'B'))
    print(f"replayed {len(C.TRACE)} events through flight_model.py: "
          f"every one a legal transition, never gathered")

    # now re-replay, stopping at each period boundary, and compare snapshots
    snaps = []
    for k in marks:
        snaps.append(snapshot(replay(C.TRACE[:k], (F(0), F(1)), ('B', 'B'))))
    ok = True
    for a, b in zip(snaps, snaps[1:]):
        alpha, beta = F(-1, 4), None
        # recover beta from robot 0's position
        beta = b[0][3] - alpha * a[0][3]
        same = (b == affine_image(a, alpha, beta))
        print(f"   period boundary: image under z -> {alpha}*z + {beta} : "
              + ("exact match" if same else "MISMATCH"))
        ok &= same
    print("\n=> the whole configuration (colours, phases, positions, destinations)")
    print("   recurs exactly under an affine map of the line, so the execution")
    print("   is infinite and gather-free." if ok else "   MISMATCH")
