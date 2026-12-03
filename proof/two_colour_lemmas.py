"""Coverage test for candidate impossibility lemmas, two colours.

Each lemma is a family of adversary strategies that is provably realisable in the
continuous Euclidean model (the proofs are written out separately).  Here we only
measure how many of the 6^8 = 1,679,616 distance-aware two-colour algorithms each
one defeats, and what is left over.

Algorithm representation: A[s][me][ot] = (new_colour, move)
    s  : 0 = co-located, 1 = apart
    mv : 0 = Stay, 1 = ToHalf, 2 = ToOther
"""
import itertools, sys

S, H, O = 0, 1, 2

# ---------------------------------------------------------------- lemma L1
def L1(D):
    """Symmetric synchronous livelock.

    Both robots start at colour c, a distance d <= delta apart, and are activated
    in lockstep.  They stay symmetric for ever: on Stay nothing moves, on ToOther
    they swap (each destination is within delta, so each is reached), and only
    ToHalf gathers them (both reach the midpoint).  So the adversary wins iff the
    orbit of c under g(c) = colour adopted on (c,c) never meets a ToHalf.
    """
    for c0 in (0, 1):
        c, seen = c0, set()
        while c not in seen:
            if D[c][c][1] == H:
                break
            seen.add(c)
            c = D[c][c][0]
        else:
            return True          # cycled without ever meeting a ToHalf
    return False

# ---------------------------------------------------------------- lemma L2
def L2(D):
    """Centralised livelock with no ToOther.

    Robots alternate complete, atomic LCM cycles, so every Look is truthful.  A
    lone robot that Stays or goes ToHalf never lands on the other, so the two are
    never co-located and d stays positive.  The adversary wins iff the colour
    dynamics has a cycle that activates both robots and never calls ToOther.
    """
    nodes = [(a, b) for a in (0, 1) for b in (0, 1)]
    edges = {n: [] for n in nodes}
    for (c1, c2) in nodes:
        if D[c1][c2][1] != O:
            edges[(c1, c2)].append(((D[c1][c2][0], c2), 1))
        if D[c2][c1][1] != O:
            edges[(c1, c2)].append(((c1, D[c2][c1][0]), 2))
    # any non-trivial SCC carrying both labels gives a fair, gather-free cycle
    for start in nodes:
        seen, stack = {start}, [start]
        while stack:                       # reachable set from start
            u = stack.pop()
            for v, _ in edges[u]:
                if v not in seen:
                    seen.add(v); stack.append(v)
        if start not in seen:
            continue
        # restrict to the states that can also come back to start
        back = set()
        for n in seen:
            s2, st2 = {n}, [n]
            while st2:
                u = st2.pop()
                for v, _ in edges[u]:
                    if v not in s2:
                        s2.add(v); st2.append(v)
            if start in s2:
                back.add(n)
        labels = {lab for u in back for v, lab in edges[u] if v in back}
        if {1, 2} <= labels:
            return True
    return False

# ---------------------------------------------------------------- lemma L3
def L3(D):
    """Total blindness (needs regular lights).

    With two colours a light being written from c to 1-c may be read as either
    value, i.e. it carries no information at all.  The adversary can therefore
    schedule every Look of each robot inside the other's write window, provided
    each write flips the colour.  Then both observations are its to choose, and
    it wins as long as it can always pick one that flips the colour without
    calling ToOther.
    """
    def good(c):
        return [x for x in (0, 1) if D[c][x][0] == 1 - c and D[c][x][1] != O]
    return bool(good(0)) and bool(good(1))

# ---------------------------------------------------------------- enumeration
def main():
    acts = [(c, m) for m in (S, H, O) for c in (0, 1)]        # 6 actions
    counts = {'L1': 0, 'L2': 0, 'L3': 0, 'any': 0, 'none': 0}
    residue = []
    total = 0
    # only the four "apart" rules matter to these lemmas; the four "co-located"
    # rules are free, so enumerate the 6^4 apart-parts and weight by 6^4
    for quad in itertools.product(acts, repeat=4):
        D = [[quad[0], quad[1]], [quad[2], quad[3]]]          # D[me][ot]
        total += 1
        a, b, c = L1(D), L2(D), L3(D)
        counts['L1'] += a; counts['L2'] += b; counts['L3'] += c
        if a or b or c:
            counts['any'] += 1
        else:
            counts['none'] += 1
            residue.append(D)
    print(f"apart-rule combinations: {total}")
    for k in ('L1', 'L2', 'L3', 'any', 'none'):
        print(f"  {k:5s}: {counts[k]:6d}  ({100*counts[k]/total:5.1f}%)")
    print(f"\nfull algorithms covered: {counts['any']*1296} of {total*1296}")
    print(f"residue (apart-parts):  {len(residue)}")
    for D in residue[:12]:
        print("   ", D)
    return residue

if __name__ == '__main__':
    main()

# ---------------------------------------------------------------- lemma L4
def L4(D):
    """Permanent disagreement.

    If both off-diagonal rules retain the colour, start the robots at opposite
    colours: every Look is truthful and reports the other colour, so the colours
    never change and each robot repeats one fixed move for ever.  Two robots that
    both move can be scheduled so that each one's Move happens after the other
    has moved, which makes every ToOther aim at a position the target has already
    left; ToHalf never lands on the other robot.  The only escape is one robot
    standing still while the other walks onto it.
    """
    if not (D[0][1][0] == 0 and D[1][0][0] == 1):
        return False
    m01, m10 = D[0][1][1], D[1][0][1]
    return not ({m01, m10} == {S, O})

def main2():
    acts = [(c, m) for m in (S, H, O) for c in (0, 1)]
    res = []
    for quad in itertools.product(acts, repeat=4):
        D = [[quad[0], quad[1]], [quad[2], quad[3]]]
        if not (L1(D) or L2(D) or L3(D) or L4(D)):
            res.append(D)
    MV = {0: 'S', 1: 'H', 2: 'O'}
    f = lambda t: f"{MV[t[1]]}{t[0]}"
    print(f"residue after L1-L4: {len(res)} apart-rule sets")
    print("      (0,0)   (0,1)   (1,0)   (1,1)")
    for i, D in enumerate(res):
        print(f"{i:3d}   {f(D[0][0]):5s}   {f(D[0][1]):5s}   {f(D[1][0]):5s}   {f(D[1][1]):5s}")
    return res
