"""Expand `fast_check ... search` SOLUTION lines to their full colour-permutation
orbits.

`fast_check search` enumerates one representative per colour-permutation class,
so its SOLUTION list is the set of certified algorithms *up to renaming the
colours*.  The disjointness test that matters -- "the dual checker must never
answer NO to an algorithm `fast_check` certifies" -- has to be run on the whole
orbit, since the dual checker is not symmetry-reduced when driven by `list`.

A colour permutation p acts on an algorithm by

    A'(s, me, ot) = ( p(c), m )   where (c, m) = A(s, p^-1(me), p^-1(ot)),

which is exactly the action `Algo::is_canonical` compares against in both
`src/bin/fast_check.rs` and `src/bin/lasso_check.rs`.

Usage:   python3 scripts/expand_orbit.py <n_colours> <L|full> < solutions.txt
         (reads `SOLUTION <code>` lines on stdin, writes code strings on stdout)
"""
import itertools
import sys


def parse(code, n, class_l):
    """code -> {(sp, me, ot): (colour, move)} with sp True for the co-located rules"""
    gs, acts = code.split('__')
    gs, acts = gs.split('_'), acts.split('_')
    tbl = {}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        sp = True if class_l else (g[2] == 's')
        tbl[(sp, me, ot)] = (int(a[1]), a[0])
    return tbl


def emit(tbl, n, class_l):
    gs, acts = [], []
    blocks = [(True, '')] if class_l else [(True, 's'), (False, 'd')]
    for sp, sfx in blocks:
        for me in range(n):
            for ot in range(n):
                gs.append(f"{me}{ot}{sfx}")
                c, m = tbl[(sp, me, ot)]
                acts.append(f"{m}{c}")
    return "_".join(gs) + "__" + "_".join(acts)


def permute(tbl, p, n, class_l):
    pinv = [0] * n
    for k, v in enumerate(p):
        pinv[v] = k
    out = {}
    blocks = [True] if class_l else [True, False]
    for sp in blocks:
        for me in range(n):
            for ot in range(n):
                c, m = tbl[(sp, pinv[me], pinv[ot])]
                out[(sp, me, ot)] = (p[c], m)
    return out


def main():
    n = int(sys.argv[1])
    class_l = sys.argv[2] == 'L'
    seen = []
    known = set()
    for line in sys.stdin:
        if not line.startswith('SOLUTION'):
            continue
        code = line.split()[1]
        tbl = parse(code, n, class_l)
        for p in itertools.permutations(range(n)):
            c = emit(permute(tbl, list(p), n, class_l), n, class_l)
            if c not in known:
                known.add(c)
                seen.append(c)
    for c in seen:
        print(c)
    print(f"{len(seen)} algorithms in the orbits", file=sys.stderr)


if __name__ == '__main__':
    main()
