"""Simulate the total-blindness schedule in the *continuous* model.

Event order, repeating (R1 = robot A, R2 = robot B):

    R2.Look  R2.BC   R1.EC R1.BM R1.EM   R1.Look  R1.BC   R2.EC R2.BM R2.EM

Both Looks fall inside the other robot's write window, so with two colours (a
write that flips the colour can be read either way) the adversary chooses both
observations.  Both Moves are stale: the other robot has moved since the Look.

Positions are real numbers; delta = 1.  A robot commanded to t from p ends at t
if |t-p| <= delta, otherwise the adversary may stop it anywhere at distance >=
delta along the way (we try both the minimum move and the full move).
"""
import itertools

S, H, O = 0, 1, 2
DELTA = 1.0


def move_to(p, t, mode):
    """where a robot at p ends when commanded to t"""
    if abs(t - p) <= DELTA:
        return t                       # forced to arrive
    step = DELTA if mode == 'min' else abs(t - p)
    return p + step * (1 if t > p else -1)


def target(kind, me, other):
    if kind == S:
        return me
    if kind == H:
        return (me + other) / 2.0
    return other


def run(D, c1, c2, mode, rounds=400, a=0.0, b=17.3):
    """returns (min distance seen, co-located?)"""
    # adversary's observation policy: show a robot its own colour, which for the
    # residual family always flips and always moves
    def act(c, x):
        return D[c][x]

    # bootstrap: give each robot a pending action computed from the start
    x1, x2 = c1, c2
    (n1, m1) = act(c1, x1)
    (n2, m2) = act(c2, x2)
    t1 = target(m1, a, b)
    t2 = target(m2, b, a)
    mind = abs(a - b)
    for _ in range(rounds):
        # E1: R2 Look (adversarial), computes its next action from current a,b
        x2 = c2
        n2_next, m2_next = act(c2, x2)
        t2_next = target(m2_next, b, a)
        # E3-E5: R1 finishes its write and executes its (stale) move
        c1 = n1
        a = move_to(a, t1, mode)
        mind = min(mind, abs(a - b))
        if abs(a - b) < 1e-12:
            return mind, True
        # E6: R1 Look (adversarial), computes its next action from current a,b
        x1 = c1
        n1, m1 = act(c1, x1)
        t1 = target(m1, a, b)
        # E8-E10: R2 finishes its write and executes the move decided at E1
        c2 = n2_next
        b = move_to(b, t2_next, mode)
        mind = min(mind, abs(a - b))
        if abs(a - b) < 1e-12:
            return mind, True
        n2, m2, t2 = n2_next, m2_next, t2_next
    return mind, False


def residue():
    import two_colour_lemmas as lemmas
    acts = [(c, m) for m in (S, H, O) for c in (0, 1)]
    out = []
    for quad in itertools.product(acts, repeat=4):
        D = [[quad[0], quad[1]], [quad[2], quad[3]]]
        if not (lemmas.L1(D) or lemmas.L2(D) or lemmas.L3(D) or lemmas.L4(D)):
            out.append(D)
    return out


if __name__ == '__main__':
    MV = {0: 'S', 1: 'H', 2: 'O'}
    f = lambda t: f"{MV[t[1]]}{t[0]}"
    res = residue()
    print(f"{len(res)} residual rule sets; blind-schedule simulation\n")
    print("      (0,0) (0,1) (1,0) (1,1)   start   mode   min distance   gathers?")
    bad = 0
    for i, D in enumerate(res):
        worst = None
        for c1, c2 in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            for mode in ('min', 'full'):
                mind, gath = run(D, c1, c2, mode)
                if worst is None or (gath, -mind) > (worst[0], -worst[1]):
                    worst = (gath, mind, c1, c2, mode)
        gath, mind, c1, c2, mode = worst
        if gath:
            bad += 1
        print(f"{i:3d}   {f(D[0][0]):4s}  {f(D[0][1]):4s}  {f(D[1][0]):4s}  {f(D[1][1]):4s}"
              f"   ({c1},{c2})  {mode:4s}   {mind:12.3e}   {'YES' if gath else 'no'}")
    print(f"\nrule sets where the blind schedule gathers: {bad} of {len(res)}")
