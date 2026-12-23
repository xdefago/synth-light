#!/usr/bin/env python3
"""Different units: the "lock", a dead end where one robot stays and the other reaches.

With mirror frames and different units (`unit_ratio_census.py`) the two robots read the table at
different coordinates, and a both-idle configuration can be lost in a way that a common unit
excludes. Let both robots be idle with colour k, on one side; one of them, the STAYER, measures
the distance as y and the other, the REACHER, as y' (y multiplied or divided by the ratio).
There is a LOCK if

  (1) the entry (k, y) flips and stays,
  (2) the entry (k, y') flips and reaches,
  (3) the entry (not k, y) flips and reaches,
  (4) the colour (not k) flips at every coordinate t*y with 0 < t < 1.

Why a lock is dead for an adversary that lets robots read only their own colour. Both first
Looks are forced, since otherwise the robots end with different colours: the stayer flips in
place and the reacher heads for it. The stayer, now of colour (not k), must leave before the
reacher lands. If it reads the reacher in flight, it flips back to k by (4), while the reacher
has colour (not k): the colours differ for good. If it reads the reacher at its place, it uses
the entry (not k, y), and by (3) the two robots swap places, again with different colours.

When (3) or (4) fails the stayer escapes: if (not k, y) halves and flips, it halves through the
reacher's write window and takes a second cycle; if some entry of (not k) below y keeps and
moves, it reads the reacher in flight there.

This script checks that rule against the output of `unit_ratio_census.py`, for band tables and
dyadic ratios: among the starts where one robot's entry stays and flips while the other's
reaches and flips, a start with a lock must be dead, and a start without one must not be.

Run:  python3 proof/lock_check.py results/unit-ratio-census-*.jsonl
"""
import collections
import json
import math
import sys

VERDICT = {'D': 'dead', 'L': 'live', '?': 'undecided'}


def parse(text):
    """(colour, band, side) -> (move, next colour), from the text of `own_colour_search.show`"""
    t = {}
    for tok in text.split():
        k, v = tok.split(':')
        t[(k[0], int(k[2:-1]), k[-1])] = (v[0], v[1])
    return t


def check(path):
    rows = [json.loads(line) for line in open(path)]
    m = 1 + max(b for _, b, _ in parse(rows[0]['table']))
    nsp = 2 * m                                   # spans per colour; two sides each
    ratios = [r for r in rows[0]['res'] if r != '1']
    tab, why = collections.Counter(), collections.Counter()
    for x in rows:
        t = parse(x['table'])
        for r in ratios:
            shift = math.log2(float(r))
            if shift != int(shift):
                sys.exit(f'{path}: ratio {r} is not a power of 2')
            for i, verdict in enumerate(x['res'][r][0]):
                c = 'WB'[i // (2 * nsp)]
                side = '+-'[i % 2]
                b0 = ((i % (2 * nsp)) // 2) // 2          # the band robot 0 reads
                b1 = (b0 - int(shift)) % m                # the band robot 1 reads
                oc = 'B' if c == 'W' else 'W'
                e = [t[(c, b0, side)], t[(c, b1, side)]]
                if any(nc != oc for _, nc in e) or sorted(mv for mv, _ in e) != ['O', 'S']:
                    continue                              # not a stay/reach start
                b_stay = b0 if e[0][0] == 'S' else b1
                other = t[(oc, b_stay, side)]
                c3 = other == ('O', c)
                c4 = all(t[(oc, b, side)][1] == c for b in range(m))
                tab[('lock' if c3 and c4 else 'no lock', verdict)] += 1
                if not (c3 and c4):
                    kind = ('the other colour halves and flips at the stayer' if other == ('H', c)
                            else 'the other colour keeps and moves at the stayer' if other[1] == oc
                            else 'the other colour keeps in some band')
                    why[(kind, verdict)] += 1
    print(f"{path}: {len(rows)} tables, m={m}, ratios {ratios}")
    for key in (('lock', 'D'), ('lock', 'L'), ('lock', '?'),
                ('no lock', 'D'), ('no lock', 'L'), ('no lock', '?')):
        print(f"   {key[0]:8s} {VERDICT[key[1]]:10s} {tab[key]:6d}")
    for (kind, verdict), n in sorted(why.items()):
        print(f"      no lock because {kind}: {verdict} {n}")
    return tab[('lock', 'L')] + tab[('no lock', 'D')]


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    bad = sum(check(p) for p in sys.argv[1:])
    print('the rule holds on every decided start' if bad == 0 else f'{bad} starts contradict the rule')
    sys.exit(1 if bad else 0)
