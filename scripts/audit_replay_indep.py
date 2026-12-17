"""Independent replay of a lasso_check certificate against proof/flight_model.py.

flight_model.py is the committed, unmodified spec (Section 2 of
paper/two-colour-impossibility.tex).  Nothing here imports anything written by
the agent under audit: the algorithm table is parsed from the code string, the
event legality is decided by flight_model's own successors()/colours_seen()/
places_seen()/gathered(), and the loop closure is checked by solving for an
affine map by hand.

Reads a JSON array (or single object) of certificates on stdin.
"""
import json, os, sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'proof'))
import flight_model as FM

KIND = {'L': FM.LOOK, 'BW': FM.BW, 'EW': FM.EW, 'BM': FM.BM, 'EM': FM.EM}
MV = {'S': FM.S, 'H': FM.H, 'O': FM.O}


def parse_code(code, n):
    """code -> D with D[same][me][other] = (ncol, move); same in {True, False}"""
    gs, acts = code.split('__')
    gs, acts = gs.split('_'), acts.split('_')
    assert len(gs) == len(acts), 'guard/action count mismatch'
    class_l = len(gs[0]) == 2
    D = {True: [[None] * n for _ in range(n)], False: [[None] * n for _ in range(n)]}
    for g, a in zip(gs, acts):
        me, ot = int(g[0]), int(g[1])
        assert 0 <= me < n and 0 <= ot < n
        mv, nc = MV[a[0]], int(a[1])
        assert 0 <= nc < n
        if class_l:
            D[True][me][ot] = D[False][me][ot] = (nc, mv)
        else:
            sp = g[2] == 's'
            D[sp][me][ot] = (nc, mv)
    for sp in (True, False):
        for me in range(n):
            for ot in range(n):
                assert D[sp][me][ot] is not None, f'rule ({sp},{me},{ot}) missing'
    return D


def check_tables(D, cert, n):
    """the certificate's own apart/same tables must agree with the code string"""
    for key, sp in (('apart', False), ('same', True)):
        t = cert.get(key)
        if t is None:
            continue
        for me in range(n):
            for ot in range(n):
                nc, mv = t[me][ot]
                assert (nc, mv) == D[sp][me][ot], \
                    f'{key}[{me}][{ot}] = {(nc, mv)} but code says {D[sp][me][ot]}'


def snap(rs):
    return (tuple(r.key() for r in rs),
            [rs[0].pos, rs[0].dest, rs[0].land, rs[1].pos, rs[1].dest, rs[1].land])


def step(D, rs, ev, n):
    """apply one event; returns the new pair.  Raises on any illegality."""
    i = ev['r']
    assert i in (0, 1), 'bad robot index'
    me = rs[i]
    want = KIND[ev['k']]
    assert me.phase == want, \
        f"event {ev['k']} but robot {i} is due {['L','BW','EW','BM','EM'][me.phase]}"
    succ = FM.successors(D, rs, i)          # flight_model decides what is legal
    if want == FM.LOOK:
        cols = FM.colours_seen(rs[1 - i])
        places = FM.places_seen(rs[1 - i])
        c = ev['c']
        p = F(ev['p'][0], ev['p'][1])
        assert c in cols, f'Look claims colour {c}, model allows {cols}'
        assert p in places, f'Look claims position {p}, model allows {places}'
        k = cols.index(c) * len(places) + places.index(p)   # same nesting as successors()
        assert len(succ) == len(cols) * len(places)
        return succ[k]
    assert len(succ) == 1, f'{len(succ)} successors for a non-Look event'
    return succ[0]


def affine_image(u, w):
    """is w = alpha*u + beta pointwise with alpha != 0?  returns alpha or None"""
    # find two coordinates of u that differ
    j = next((j for j in range(1, len(u)) if u[j] != u[0]), None)
    if j is None:
        return None                      # degenerate source configuration
    if w[j] == w[0]:
        return None                      # alpha would be 0
    alpha = (w[j] - w[0]) / (u[j] - u[0])
    if alpha == 0:
        return None
    beta = w[0] - alpha * u[0]
    for a, b in zip(u, w):
        if alpha * a + beta != b:
            return None
    return alpha


def replay(cert):
    n = cert['n']
    code = cert['code']
    D = parse_code(code, n)
    check_tables(D, cert, n)
    (p0, d0, c0), (p1, d1, c1) = cert['init']
    rs = (FM.Robot(F(p0, d0), c0), FM.Robot(F(p1, d1), c1))
    assert not FM.gathered(rs), 'initial configuration is already gathered'
    assert rs[0].pos != rs[1].pos, 'robots start co-located'
    for ev in cert['prefix']:
        rs = step(D, rs, ev, n)
        assert not FM.gathered(rs), 'prefix passes through a gathered configuration'
    start = snap(rs)
    ems = [0, 0]
    colocated_looks = 0
    for ev in cert['loop']:
        if ev['k'] == 'L' and F(ev['p'][0], ev['p'][1]) == rs[ev['r']].pos:
            colocated_looks += 1
        if ev['k'] == 'EM':
            ems[ev['r']] += 1
        rs = step(D, rs, ev, n)
        assert not FM.gathered(rs), 'loop passes through a gathered configuration'
    end = snap(rs)
    assert start[0] == end[0], f'discrete part differs: {start[0]} vs {end[0]}'
    alpha = affine_image(start[1], end[1])
    assert alpha is not None, f'loop end is not an affine image: {start[1]} -> {end[1]}'
    assert ems[0] >= 1 and ems[1] >= 1, f'loop EndMove counts {ems}'
    return {'code': code, 'n': n, 'prefix': len(cert['prefix']), 'loop': len(cert['loop']),
            'alpha': str(alpha), 'ems': ems, 'colocated_looks': colocated_looks}


def main():
    data = json.load(sys.stdin)
    if isinstance(data, dict):
        data = [data]
    ok = bad = 0
    for cert in data:
        if 'error' in cert:
            print('NO-CERTIFICATE', cert.get('code'))
            bad += 1
            continue
        try:
            r = replay(cert)
            ok += 1
            if ok <= 5 or len(data) <= 20:
                print('OK  ', r)
        except AssertionError as e:
            bad += 1
            print('FAIL', cert['code'], '::', e)
    print(f'--- replayed {ok} clean, {bad} failed, out of {len(data)}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
