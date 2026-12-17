#!/usr/bin/env python3
"""The flight game with more fractions than 0, 1/2 and 1.

`flight_game.py` and `flight_cert.py` settle the three moves: from a flight that is not
doomed the adversary reaches another one. This script asks the same question when the
same-colour moves are fractions of a larger finite set, such as 0, 1/3, 1/2, 1. It plays
the same game, with one kind of entry that keeps and one that flips for each new fraction,
and covers every real start by regions of parameters with a proof tree on each, checked
by the checker of `flight_cert.py`. Nothing here is in Lean.

Three things change with more fractions.

  * The hypothesis that each side has only entries that flip, or has no trap, is needed in
    every family of starts, not only when the flight lands on a trap. It holds near 0 for
    an algorithm that has a trap. The four cases are played one by one.
  * Both robots idle at an entry that flips with a new fraction is not a goal: the flight
    that starts there may be doomed. It is a goal at an entry that keeps, or that flips and
    reaches.
  * The adversary must be allowed to read a robot in flight at the coordinates where an
    entry is known to keep. With the three moves these are among its read points already;
    with the fraction 1/3 they are not, and without them the designer holds (option
    --no-keep-reads).

Run:  python3 proof/flight_fractions.py 1/3          # 0, 1/3, 1/2, 1: a minute on 8 cores
      python3 proof/flight_fractions.py 1/4          # 5 minutes
      python3 proof/flight_fractions.py 1/3 --concrete   # sixteen starts, no symbolic form
      python3 proof/flight_fractions.py 1/3 --concrete --no-keep-reads

Results. Every real start is covered, in the four cases for the two sides, for the fraction
sets 0, 1/3, 1/2, 1 (314 regions, 16 612 nodes), 0, 1/4, 1/2, 1 (344 regions, 22 037 nodes),
0, 1/2, 2/3, 1 (348 regions, 27 292 nodes) and 0, 1/2, 3/4, 1 (302 regions, 15 309 nodes).
With --concrete the adversary wins the 816 games also for 1/5 and for the pairs 1/4,3/4;
1/3,2/3; 1/3,1/4; their covers take much longer and were not completed. Without the extra
read points, 9 of the 816 games with 1/3 are held by the designer.
"""
import argparse
import multiprocessing as mp
import sys
import threading
import time
from fractions import Fraction as F

import flight_game as fg
import flight_cert as fc
from flight_game import W, B, KH, KO, FS, FH, FO, H, Region, U1, U2, vec

ONE = F(1)
FIND = fc.find_tree
POS = (('FLIP', W, (F(0), None, False, False)), ('FLIP', B, (F(0), None, False, False)))
NEG = (('FLIP', W, (None, F(0), False, False)), ('FLIP', B, (None, F(0), False, False)))


def families(plus):
    """(name, facts(C), entries given to the search(C), regions, uses C); `plus`: the side of
    the landing coordinate has only entries that flip (AF) or has no trap (NT)"""
    keeps = tuple(k for k in fg.ALL if not fg.FLIPS[k])
    flips = tuple(k for k in fg.ALL if fg.FLIPS[k])
    short = tuple(k for k in flips if fg.LAM[k] not in (0, 1))      # flips, moves, falls short
    bad = [('ent', W, ONE, FS), ('ent', B, ONE, FH)]
    half = [('ent', W, H, FO), ('ent', B, H, FO)]
    ibad = {(W, ONE): FS, (B, ONE): FH}
    itrap = {**ibad, (W, H): FO, (B, H): FO}

    def nots(col, y, allowed):
        return [('not', col, y, k) for k in fg.ALL if k not in allowed]

    out = [
        ('lands on a keep or on FO', lambda C: nots(W, ONE, fg.GOOD),
         lambda C: {(W, ONE): fg.GOOD}, fg.one, False),
        ('lands on a flip that falls short', lambda C: nots(W, ONE, short),
         lambda C: {(W, ONE): short}, fg.one, False),
        ('lands on FS, B not FH',
         lambda C: [('ent', W, ONE, FS), ('not', B, ONE, FH), ('not', B, ONE, FS)],
         lambda C: {(W, ONE): FS, (B, ONE): tuple(k for k in fg.ALL if k not in (FS, FH))},
         fg.one, False),
        ('bad pair, W not FO at 1/2', lambda C: bad + [('not', W, H, FO)],
         lambda C: {**ibad, (W, H): tuple(k for k in fg.ALL if k != FO)}, fg.one, False),
        ('bad pair, B not FO at 1/2', lambda C: bad + [('ent', W, H, FO), ('not', B, H, FO)],
         lambda C: {**ibad, (W, H): FO, (B, H): tuple(k for k in fg.ALL if k != FO)},
         fg.one, False),
    ]
    if plus == 'NT':
        for k in (W, B):
            out.append((f'bad pair, {"WB"[k]} keeps at c in (0, 1/2)',
                        lambda C, k=k: bad + half + nots(k, C, keeps),
                        lambda C, k=k: {**itrap, (k, C): keeps}, fg.two_strip, True))
    else:
        def given(C):
            init = dict(itrap)
            if (W, C) not in init:
                init[(W, C)] = tuple(k for k in fg.ALL if k != FS)
            return init
        out.append(('trap, W not FS at c on the path',
                    lambda C: bad + half + [('not', W, C, FS)], given, fg.two_path, True))
    return out


def side_facts(plus, minus):
    out = []
    if plus == 'AF':
        out += [('pos', W), ('pos', B)]
    if minus == 'AF':
        out += [('neg', W), ('neg', B)]
    return out


def setup(extra, plus, minus, keep_reads):
    fg.configure(extra)
    fg.NOTRAP = (plus == 'NT', minus == 'NT')
    fg.KEEPREADS = keep_reads
    fams = families(plus)
    cons = (POS if plus == 'AF' else ()) + (NEG if minus == 'AF' else ())
    sf = side_facts(plus, minus)
    fc.facts_of = lambda j, S, C: sf + fams[j][1](C)
    fc.game_of = lambda j, S, C: (S, fams[j][2](C), cons, (C,) if fams[j][4] else ())
    return fams


def job(args):
    extra, plus, minus, j, keep_reads, maxD = args
    sys.setrecursionlimit(200000)
    threading.stack_size(512 * 1024 * 1024)
    out = []

    def work():
        fams = setup(extra, plus, minus, keep_reads)
        name, _, _, regions, _ = fams[j]
        fc.find_tree = lambda s, init, cons, special: FIND(s, init, cons, special, maxD=maxD)
        cv = fc.Cover(j)
        t0 = time.time()
        err = ''
        try:
            for reg in regions():
                cv.cover(reg)
        except fc.Fail as e:
            err = str(e)[:150]
        out.append((plus, minus, name, cv.leaves, cv.cuts, cv.nodes, cv.looks, cv.biggest,
                    time.time() - t0, err))
    th = threading.Thread(target=work)
    th.start()
    th.join()
    return out[0]


def concrete(extra, keep_reads, maxD):
    ss = ['0', '-1', '-1/2', '-3', '-1/4', '1/4', '1/2', '5/8', '3/4', '7/8', '5/4', '3/2', '2',
          '3', '4', '5']
    for plus in ('AF', 'NT'):
        for minus in ('AF', 'NT'):
            fams = setup(extra, plus, minus, keep_reads)
            won = held = deep = 0
            t0 = time.time()
            for s in ss:
                s = F(s)
                for j, (name, _, _, _, uses) in enumerate(fams):
                    if not uses:
                        cs = [F(0)]
                    elif plus == 'NT':
                        cs = [F(c) for c in ('1/4', '3/8', '1/8', '1/3', '7/16')]
                    else:
                        cs = sorted({c for c in (s, (s + 1) / 2, (3 * s + 1) / 4, (s + 3) / 4, H,
                                                 F(1, 4), F(2), -H, F(-1), s / 2, F(3, 2), F(3, 4),
                                                 F(5, 2), F(3), F(4), F(4, 3))
                                     if c != 0 and c != 1 and min(s, 1) <= c <= max(s, 1)})
                    for c in cs:
                        res = fg.play(*fc.game_of(j, s, c), maxD=maxD)
                        if res[0] == 'adversary':
                            won += 1
                            deep = max(deep, res[1])
                        else:
                            held += 1
                            print(f'   ({plus},{minus}) s={s} c={c} {name}: {res[0]}')
            print(f'sides ({plus},{minus}): {won} games won by the adversary (at most {deep} '
                  f'Looks), {held} not won  [{time.time() - t0:.0f}s]', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('fractions', help='the fractions added to 0, 1/2 and 1, e.g. 1/3 or 1/4,3/4')
    ap.add_argument('--maxD', type=int, default=10)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--concrete', action='store_true')
    ap.add_argument('--no-keep-reads', action='store_true')
    a = ap.parse_args()
    extra = [F(x) for x in a.fractions.split(',')]
    keep = not a.no_keep_reads
    print(f'fractions 0, 1/2, 1 and {", ".join(str(x) for x in extra)}')
    if a.concrete:
        concrete(extra, keep, a.maxD)
        return
    jobs = []
    for plus in ('AF', 'NT'):
        fg.configure(extra)
        nf = len(families(plus))
        for minus in ('AF', 'NT'):
            jobs += [(extra, plus, minus, j, keep, a.maxD) for j in range(nf)]
    tot = [0, 0, 0, 0]
    bad = 0
    t0 = time.time()
    with mp.Pool(a.procs) as pool:
        for plus, minus, name, leaves, cuts, nodes, looks, big, dt, err in pool.imap(job, jobs):
            print(f'({plus},{minus}) {name:36} regions {leaves:>4}  cuts {cuts:>4}  nodes {nodes:>6}  '
                  f'Looks {looks:>6}  biggest {big:>4}  [{dt:.0f}s]' + (f'  FAILED: {err}' if err else ''),
                  flush=True)
            tot[0] += leaves; tot[1] += cuts; tot[2] += nodes; tot[3] += looks
            bad += bool(err)
    print(f'all: {tot[0]} regions, {tot[1]} cuts, {tot[2]} nodes, {tot[3]} Looks; '
          f'{bad} families not covered  [{time.time() - t0:.0f}s]')


if __name__ == '__main__':
    main()
