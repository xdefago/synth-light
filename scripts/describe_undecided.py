#!/usr/bin/env python3
"""Decode class-L algorithm codes and describe the shape of a set of them.

A class-L rule is keyed by (my colour, other's colour) only -- the robot cannot
see whether it is co-located with the other.  The action is (move, new colour)
with move in S = stay, H = go to the midpoint, O = go to the other's position.

This is descriptive only: it proves nothing.  It exists to answer "what is in
the undecided set", which is where an undiscovered algorithm would have to live.
"""
import sys
from collections import Counter, defaultdict

def parse(code):
    gs, acts = code.split("__")
    gs = gs.split("_"); acts = acts.split("_")
    n = int(round(len(gs) ** 0.5))
    rule = {}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        rule[(me, ot)] = (a[0], int(a[1]))
    return n, rule

def perms(n):
    from itertools import permutations
    return list(permutations(range(n)))

def relabel(rule, p, n):
    return {(p[me], p[ot]): (mv, p[nc]) for (me, ot), (mv, nc) in rule.items()}

def canon(rule, n):
    best = None
    for p in perms(n):
        r = relabel(rule, p, n)
        key = tuple(r[(i, j)] for i in range(n) for j in range(n))
        if best is None or key < best:
            best = key
    return best

def fmt(rule, n):
    rows = []
    for me in range(n):
        rows.append(" ".join("%s%d" % rule[(me, ot)] for ot in range(n)))
    return " | ".join(rows)

def features(rule, n):
    f = {}
    moves = [rule[(i, j)][0] for i in range(n) for j in range(n)]
    f["nS"], f["nH"], f["nO"] = moves.count("S"), moves.count("H"), moves.count("O")
    # colours actually written anywhere
    f["cols_written"] = tuple(sorted({rule[(i, j)][1] for i in range(n) for j in range(n)}))
    # diagonal = what a robot does when both lights agree
    f["diag"] = tuple("%s%d" % rule[(i, i)] for i in range(n))
    # does it ever move when the two lights agree?
    f["diag_moves"] = tuple(rule[(i, i)][0] for i in range(n))
    # colour-change graph: me -> new colour, ignoring the other's colour
    f["selfmap_det"] = all(len({rule[(i, j)][1] for j in range(n)}) == 1 for i in range(n))
    # is the rule symmetric in its two arguments?
    f["sym"] = all(rule[(i, j)] == rule[(j, i)] for i in range(n) for j in range(n))
    # colours never written = dead colours (reachable only from the initial config)
    f["dead_cols"] = tuple(c for c in range(n) if c not in f["cols_written"])
    return f

def main():
    codes = [l.strip() for l in sys.stdin if l.strip() and not l.startswith("#")]
    if not codes:
        print("no codes"); return
    n, _ = parse(codes[0])
    rules = [parse(c)[1] for c in codes]
    print("codes: %d   colours: %d" % (len(codes), n))

    print("\n-- rule table, rows = my colour, cols = other's colour --")
    for c, r in zip(codes, rules):
        print("  %s    %s" % (fmt(r, n), c))

    print("\n-- move multiset (S stay / H half / O other) --")
    cnt = Counter((f["nS"], f["nH"], f["nO"]) for f in map(lambda r: features(r, n), rules))
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]):
        print("  S=%d H=%d O=%d : %d" % (k[0], k[1], k[2], v))

    print("\n-- per-cell agreement (how many of the %d share each rule) --" % len(codes))
    for me in range(n):
        for ot in range(n):
            c = Counter("%s%d" % r[(me, ot)] for r in rules)
            tot = sum(c.values())
            items = " ".join("%s:%d" % (k, v) for k, v in c.most_common())
            star = "  <= FIXED" if len(c) == 1 else ""
            print("  (me=%d,oth=%d)  %s%s" % (me, ot, items, star))

    print("\n-- diagonal (both lights equal) --")
    cnt = Counter(features(r, n)["diag"] for r in rules)
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]):
        print("  %s : %d" % (" ".join(k), v))

    print("\n-- other features --")
    for key in ("cols_written", "dead_cols", "sym", "selfmap_det", "diag_moves"):
        cnt = Counter(features(r, n)[key] for r in rules)
        print("  %-13s %s" % (key, "  ".join("%s:%d" % (k, v) for k, v in sorted(cnt.items(), key=lambda kv: -kv[1])[:8])))

    print("\n-- colour-permutation orbits within this set --")
    orb = defaultdict(list)
    for c, r in zip(codes, rules):
        orb[canon(r, n)].append(c)
    print("  %d distinct orbits among %d codes" % (len(orb), len(codes)))
    sizes = Counter(len(v) for v in orb.values())
    print("  orbit sizes inside the set: %s" % dict(sizes))

    print("\n-- Hamming distance between codes (number of differing rules) --")
    d = Counter()
    for i in range(len(rules)):
        for j in range(i + 1, len(rules)):
            d[sum(1 for k in rules[i] if rules[i][k] != rules[j][k])] += 1
    print("  %s" % dict(sorted(d.items())))

main()
