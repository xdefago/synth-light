"""Exact rational LP feasibility, used by the symbolic livelock hunt.

A constraint is a pair ``(expr, op)`` where ``expr`` is a linear expression --
a dict mapping a variable index to its rational coefficient, with the key
``CONST`` holding the constant term -- and ``op`` is one of ``'<='``, ``'=='``
or ``'<'`` (strict).  The constraint means ``expr OP 0``.

``feasible(cons, nvar)`` returns a rational solution point or ``None``.  All
arithmetic is exact (``fractions.Fraction``); strict inequalities are honoured
strictly, via one extra variable ``eps`` maximised in a second phase.

Two-phase simplex, Bland's rule, so it always terminates.
"""
from fractions import Fraction as F

CONST = -1


# ---------------------------------------------------------------- expressions
def ex(c=0):
    return {CONST: F(c)}


def var(i):
    return {i: F(1), CONST: F(0)}


def add(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, F(0)) + v
    return {k: v for k, v in r.items() if v != 0 or k == CONST}


def sub(a, b):
    return add(a, scale(b, -1))


def scale(a, s):
    s = F(s)
    return {k: v * s for k, v in a.items()}


def mid(a, b):
    return scale(add(a, b), F(1, 2))


def shift(a, c):
    r = dict(a)
    r[CONST] = r.get(CONST, F(0)) + F(c)
    return r


def same(a, b):
    """syntactic equality of two expressions"""
    d = sub(a, b)
    return all(v == 0 for v in d.values())


def evaluate(e, sol):
    t = e.get(CONST, F(0))
    for k, v in e.items():
        if k != CONST:
            t += v * sol[k]
    return t


# ------------------------------------------------------------------- simplex
def _pivot(T, basis, cost, r, c, nc):
    row = T[r]
    p = row[c]
    if p != 1:
        inv = F(1) / p
        T[r] = row = [x * inv for x in row]
    for i, other in enumerate(T):
        if i != r and other[c] != 0:
            f = other[c]
            T[i] = [a - f * b for a, b in zip(other, row)]
    if cost[c] != 0:
        f = cost[c]
        for j in range(nc + 1):
            cost[j] -= f * row[j]
    basis[r] = c


def _run(T, basis, cost, nc, allowed):
    """minimise; Bland's rule.  `allowed` is a boolean list of enterable cols."""
    while True:
        pc = -1
        for j in range(nc):
            if allowed[j] and cost[j] < 0:
                pc = j
                break
        if pc < 0:
            return 'optimal'
        pr = -1
        best = None
        for i in range(len(T)):
            if T[i][pc] > 0:
                ratio = T[i][nc] / T[i][pc]
                if best is None or ratio < best or (ratio == best and basis[i] < basis[pr]):
                    best, pr = ratio, i
        if pr < 0:
            return 'unbounded'
        _pivot(T, basis, cost, pr, pc, nc)


def feasible(cons, nvar, want_point=True):
    """Is the constraint system satisfiable over the rationals?

    Returns a list of ``nvar`` Fractions, or ``None``.
    """
    strict = [i for i, (_, op) in enumerate(cons) if op == '<']
    # z layout: x_j = z[2j] - z[2j+1]; z[2*nvar] = eps >= 0
    N = 2 * nvar + 1
    EPS = 2 * nvar

    rows = []      # (coeff list over z, rhs, is_equality)
    seen = set()
    ded = []
    for e, op in cons:
        k = (tuple(sorted((a, b) for a, b in e.items() if b != 0 or a == CONST)), op)
        if k in seen:
            continue
        seen.add(k)
        ded.append((e, op))
    cons = ded
    strict = [i for i, (_, op) in enumerate(cons) if op == '<']
    for e, op in cons:
        co = [F(0)] * N
        for k, v in e.items():
            if k == CONST:
                continue
            co[2 * k] += v
            co[2 * k + 1] -= v
        rhs = -e.get(CONST, F(0))
        if op == '<':
            co[EPS] += F(1)
        rows.append((co, rhs, op == '=='))
    if strict:
        co = [F(0)] * N
        co[EPS] = F(1)
        rows.append((co, F(1), False))          # eps <= 1

    # slacks
    nslack = sum(1 for _, _, eq in rows if not eq)
    NC = N + nslack
    T = []
    si = 0
    for co, rhs, eq in rows:
        r = co + [F(0)] * nslack
        if not eq:
            r[N + si] = F(1)
            si += 1
        r.append(rhs)
        T.append(r)

    # make rhs >= 0
    for i, r in enumerate(T):
        if r[NC] < 0:
            T[i] = [-x for x in r]

    # artificials only where no slack can already serve as a basic variable
    need = []
    basis = [None] * len(T)
    si = 0
    for i, (co, rhs, eq) in enumerate(rows):
        if eq:
            need.append(i)
        else:
            col = N + si
            si += 1
            if T[i][col] == 1:          # row was not negated: slack is basic
                basis[i] = col
            else:
                need.append(i)
    nart = len(need)
    NCA = NC + nart
    for i, r in enumerate(T):
        rhs = r.pop()
        r.extend([F(0)] * nart)
        r.append(rhs)
    for a, i in enumerate(need):
        T[i][NC + a] = F(1)
        basis[i] = NC + a

    cost = [F(0)] * (NCA + 1)
    for j in range(NC, NCA):
        cost[j] = F(1)
    for i in range(len(T)):
        f = cost[basis[i]]
        if f != 0:
            for j in range(NCA + 1):
                cost[j] -= f * T[i][j]

    allowed = [True] * NCA
    _run(T, basis, cost, NCA, allowed)
    if -cost[NCA] != 0:                     # objective value = -cost[last]
        return None

    # drive artificials out of the basis where possible, then forbid them
    for i in range(len(T)):
        if basis[i] >= NC:
            for j in range(NC):
                if T[i][j] != 0:
                    _pivot(T, basis, cost, i, j, NCA)
                    break
    for j in range(NC, NCA):
        allowed[j] = False

    if strict:
        cost2 = [F(0)] * (NCA + 1)
        cost2[EPS] = F(-1)                  # maximise eps
        for i in range(len(T)):
            f = cost2[basis[i]]
            if f != 0:
                for j in range(NCA + 1):
                    cost2[j] -= f * T[i][j]
        st = _run(T, basis, cost2, NCA, allowed)
        val = -cost2[NCA]                   # = -(max eps) since we minimise -eps
        if st == 'optimal' and -val <= 0:
            return None

    if not want_point:
        return True
    z = [F(0)] * NCA
    for i in range(len(T)):
        if basis[i] < NCA:
            z[basis[i]] = T[i][NCA]
    return [z[2 * j] - z[2 * j + 1] for j in range(nvar)]


def check(cons, sol):
    """sanity: does `sol` really satisfy `cons`?"""
    for e, op in cons:
        v = evaluate(e, sol)
        if op == '==' and v != 0:
            return False
        if op == '<=' and v > 0:
            return False
        if op == '<' and v >= 0:
            return False
        if op == '!=' and v == 0:
            return False
    return True


if __name__ == '__main__':
    # x0 >= 0, x1 >= 0, x0 + x1 <= 1, x0 > 0
    c = [({0: F(-1), CONST: F(0)}, '<='),
         ({1: F(-1), CONST: F(0)}, '<='),
         ({0: F(1), 1: F(1), CONST: F(-1)}, '<='),
         ({0: F(-1), CONST: F(0)}, '<')]
    s = feasible(c, 2)
    print('sat', s, check(c, s))
    c2 = c + [({0: F(1), CONST: F(-2)}, '<='), ({0: F(-1), CONST: F(2)}, '<=')]
    print('should be None:', feasible(c2, 2))
    c3 = [({0: F(1), CONST: F(0)}, '<='), ({0: F(-1), CONST: F(0)}, '<='),
          ({0: F(-1), CONST: F(0)}, '<')]
    print('should be None:', feasible(c3, 1))
