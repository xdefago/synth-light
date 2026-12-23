"""Independent replay of noflight_lasso.txt, written from Definitions 1-9 of
paper/two-colour-impossibility.tex; it imports nothing from the search.

The file gives a start configuration and the adversary's choices: which robot
performs its next event, the colour a Look reads, and where a move lands.  The
replay recomputes every configuration and checks:

  * the start: both robots idle at distinct points, no write pending;
  * every Look reads a colour in Col(o) (regular lights), finds the other
    robot at o.pos only (Pos(o) = {o.pos}: no reading in flight), and is never
    taken at co-location, so the co-location rule is never consulted;
  * every landing point lies on the path and satisfies the non-rigid bound
    |land - pos| >= min(delta, |dest - pos|), with delta the shortest partial
    move of the file; partial moves occur only before the loop;
  * no configuration reached is gathered;
  * the loop takes its first configuration to its last by a map x -> a x + b
    with a > 0, every discrete field equal, and both robots complete a move
    (EM) inside it.

Repeated for ever, the loop is a fair execution that never reaches rendezvous,
for every co-location rule and every delta up to the one printed.

  python3 noflight_verify.py [noflight_lasso.txt]
"""
from fractions import Fraction
import sys

IDLE, LOOKED, WRITING, WRITTEN, FLYING = range(5)   # after EM, Look, BW, EW, BM
W, B = 0, 1
MOVE = {'Stay': Fraction(0), 'ToHalf': Fraction(1, 2), 'ToOther': Fraction(1)}
APART = {(W, W): ('ToOther', B), (W, B): ('Stay', W),
         (B, W): ('ToOther', B), (B, B): ('ToHalf', W)}


class Robot:
    def __init__(self, pos, col):
        self.pos, self.col, self.phase = pos, col, IDLE
        self.ncol, self.dest, self.land = col, pos, pos

    def fields(self):
        return (self.pos, self.col, self.phase, self.ncol, self.dest, self.land)

    def readable_colours(self):
        return {self.col, self.ncol} if self.phase == WRITING else {self.col}

    def settled_at(self, p):
        if self.phase == IDLE:
            return self.pos == p
        if self.phase == FLYING:
            return self.land == p
        return self.dest == p


def gathered(r):
    return r[0].pos == r[1].pos and r[0].settled_at(r[0].pos) and r[1].settled_at(r[0].pos)


def main(path):
    lines = [ln.split() for ln in open(path) if ln.strip() and not ln.startswith('#')]
    assert lines[0][0] == 'start' and lines[1][0] == 'prefix'
    p0, c0, p1, c1 = lines[0][1:]
    r = [Robot(Fraction(p0), 'WB'.index(c0)), Robot(Fraction(p1), 'WB'.index(c1))]
    assert r[0].pos != r[1].pos
    plen = int(lines[1][1])
    events = lines[2:]
    # delta: the shortest partial move
    partial = []
    sim = [Robot(r[0].pos, r[0].col), Robot(r[1].pos, r[1].col)]
    snapshots = []
    new_reads = 0
    for k, ev in enumerate(events):
        if k == plen:
            snapshots.append([x.fields() for x in sim])
        i, kind = int(ev[0]), ev[1]
        me, o = sim[i], sim[1 - i]
        if kind == 'look':
            assert me.phase == IDLE, f"event {k}: not idle"
            g = 'WB'.index(ev[2])
            assert g in o.readable_colours(), f"event {k}: colour not readable"
            if g != o.col:
                new_reads += 1
            q = o.pos                         # Pos(o) = {o.pos}
            assert q != me.pos, f"event {k}: Look at co-location"
            move, ncol = APART[(me.col, g)]
            me.ncol, me.dest, me.phase = ncol, me.pos + MOVE[move] * (q - me.pos), LOOKED
        elif kind == 'bw':
            assert me.phase == LOOKED, f"event {k}"
            me.phase = WRITING
        elif kind == 'ew':
            assert me.phase == WRITING, f"event {k}"
            me.col, me.phase = me.ncol, WRITTEN
        elif kind == 'bm':
            assert me.phase == WRITTEN, f"event {k}"
            land = Fraction(ev[2])
            lo, hi = sorted((me.pos, me.dest))
            assert lo <= land <= hi, f"event {k}: off the path"
            if land != me.dest:
                assert k < plen, f"event {k}: partial move inside the loop"
                partial.append((k, abs(land - me.pos)))
            me.land, me.phase = land, FLYING
        elif kind == 'em':
            assert me.phase == FLYING, f"event {k}"
            me.pos, me.phase = me.land, IDLE
        else:
            raise ValueError(kind)
        assert not gathered(sim), f"event {k}: gathered"
    delta = min(d for _, d in partial) if partial else None
    # the non-rigid bound for every move, with that delta (replayed again)
    sim = [Robot(r[0].pos, r[0].col), Robot(r[1].pos, r[1].col)]
    for k, ev in enumerate(events):
        i, kind = int(ev[0]), ev[1]
        me, o = sim[i], sim[1 - i]
        if kind == 'look':
            g = 'WB'.index(ev[2])
            move, ncol = APART[(me.col, g)]
            me.ncol, me.dest, me.phase = ncol, me.pos + MOVE[move] * (o.pos - me.pos), LOOKED
        elif kind == 'bw':
            me.phase = WRITING
        elif kind == 'ew':
            me.col, me.phase = me.ncol, WRITTEN
        elif kind == 'bm':
            land = Fraction(ev[2])
            if delta is not None:
                assert abs(land - me.pos) >= min(delta, abs(me.dest - me.pos)), f"event {k}"
            else:
                assert land == me.dest
            me.land, me.phase = land, FLYING
        else:
            me.pos, me.phase = me.land, IDLE
    start, end = snapshots[0], [x.fields() for x in sim]
    ps = [x for f in start for x in (f[0], f[4], f[5])]
    pe = [x for f in end for x in (f[0], f[4], f[5])]
    j = next(j for j in range(6) if ps[j] != ps[0])
    a = (pe[j] - pe[0]) / (ps[j] - ps[0])
    b = pe[0] - a * ps[0]
    assert a > 0 and all(y == a * x + b for x, y in zip(ps, pe)), "not a similarity"
    assert all(start[t][f] == end[t][f] for t in (0, 1) for f in (1, 2, 3)), "fields differ"
    ems = {int(ev[0]) for ev in events[plen:] if ev[1] == 'em'}
    assert ems == {0, 1}, "a robot completes no move in the loop"
    print(f"start: robot 0 at {p0} ({c0}), robot 1 at {p1} ({c1}), both idle")
    print(f"{len(partial)} partial move(s): " +
          ", ".join(f"event {k + 1}, length {d}" for k, d in partial))
    print(f"prefix {plen} events, loop {len(events) - plen} events, all moves of the loop rigid")
    print(f"the loop maps its first configuration to its last by x -> {a} x + {b}")
    print(f"no Look in flight, none at co-location; {new_reads} Looks read the new colour "
          f"inside a write window")
    print(f"OK: a fair execution that never reaches rendezvous, for every delta <= {delta} "
          f"and every co-location rule")


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'noflight_lasso.txt')
