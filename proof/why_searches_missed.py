#!/usr/bin/env python3
"""Why the earlier "livelock searches found nothing" found nothing.

`above_delta.py` searches, above delta, with partial moves and regular lights,
over spans 2..10 and all four starting colour pairs, and reports "none".  Its
docstring states the ground: "delta fixes the scale, so a livelock needs a cycle
that repeats *exactly* (up to translation)".  That ground is false, and the
counter-example was inside its own search space all along.

This script replays Theorem 2 of HAND_PROOF.md -- delta = 1, span = 4, a (W,W)
start, one partial move landing at exactly pos + delta -- as a path through
`regular_model.py`, which is the model `above_delta.py` itself explores, and
checks that EVERY transition it needs is offered there.  Theorem 2's execution
is therefore a legal infinite run inside that search space; it was invisible
only because no state of it ever repeats (the gap decays like 2^-k/2).

Moral: a bounded search that looks for exact state repetition cannot see a
livelock that converges.  Any "nothing found" in this project should say what
shape of witness it was able to see.

Run:  python3 proof/why_searches_missed.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import regular_model as M                                        # noqa: E402

# the rule-set under test, in regular_model's D[colocated][me][seen] layout
D = [[[(1, M.H), (0, M.O)], [(1, M.S), (0, M.O)]],
     [[(0, M.S), (0, M.S)], [(1, M.S), (1, M.S)]]]

DELTA, SPAN, FIRST_LAND = F(1), F(4), F(1)
UNITS = 40


class NotOffered(Exception):
    pass


def main():
    rs = [(M.Robot(F(0), 0), M.Robot(SPAN, 0))]         # both W, idle

    def step(i, want, label):
        for nxt in M.successors(D, rs[0], i, delta=DELTA):
            if want(nxt):
                rs[0] = nxt
                return
        raise NotOffered(label)

    # ---- start-up: the single partial move
    step(0, lambda n: n[0].phase == M.BW and n[0].dest == SPAN / 2,
         'r1.Look, truthful W -> ToHalf')
    step(0, lambda n: n[0].phase == M.EW, 'r1.BeginWrite')
    step(1, lambda n: n[1].phase == M.BW and n[1].dest == SPAN / 2,
         'r2.Look, r1 mid-write, adversary shows W')
    step(1, lambda n: n[1].phase == M.EW, 'r2.BeginWrite')
    step(0, lambda n: n[0].phase == M.MOVE, 'r1.EndWrite')
    step(0, lambda n: n[0].pos == FIRST_LAND, 'r1.Move, PARTIAL, lands at delta')

    # ---- the repeating unit
    for unit in range(UNITS):
        step(0, lambda n: n[0].phase == M.BW and n[0].ncol != n[0].col,
             'r1.Look, shown its OWN colour')
        step(0, lambda n: n[0].phase == M.EW, 'r1.BeginWrite')
        step(1, lambda n: n[1].phase == M.MOVE, 'r2.EndWrite')
        step(1, lambda n: n[1].phase == M.LOOK and n[1].pos == n[1].dest,
             'r2.Move, complete')
        step(1, lambda n: n[1].phase == M.BW and n[1].ncol != n[1].col,
             'r2.Look, shown its OWN colour')
        step(1, lambda n: n[1].phase == M.EW, 'r2.BeginWrite')
        step(0, lambda n: n[0].phase == M.MOVE, 'r1.EndWrite')
        step(0, lambda n: n[0].pos == n[0].dest, 'r1.Move, complete')
        if M.gathered(rs[0]):
            print('GATHERED at unit %d -- the replay disagrees with Theorem 2' % unit)
            return 1

    print('Theorem 2 replayed inside regular_model.py -- the model above_delta.py'
          ' searches:')
    print('  %d units, every transition offered, never gathered' % UNITS)
    print('  final positions %s and %s (distinct)'
          % (rs[0][0].pos, rs[0][1].pos))
    print('  delta = %s, span = %s, first landing = pos + delta = %s'
          % (DELTA, SPAN, FIRST_LAND))
    print('  span 4 and the (W,W) start are both in above_delta.py\'s own sweep.')
    print()
    print('So the execution was inside the search space and was reported as'
          ' "none",')
    print('because above_delta.py looks only for a state that repeats exactly up'
          ' to')
    print('translation, and no state of this execution ever repeats.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
