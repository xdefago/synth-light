"""Cross-check the reduced never-clean model of `neverclean.py` against the full
event-level model of `flight_model.py`.

Every micro-step of the reduced model is expanded into its five scheduler events
and replayed in `flight_model`, which knows nothing about the reduction:

    non-final micro-step of the active robot i
        BeginMove_i, EndMove_i, Look_i, BeginWrite_i, EndWrite_i
    final micro-step of an activity (its Look flips, so i must stay dirty)
        BeginMove_i, EndMove_i, Look_i, BeginWrite_i, then EndWrite_j
        -- which publishes j's flip and hands it control.

The replay asserts, at every single event, that

  * the configuration is UNCLEAN (some robot has a pending colour flip),
  * the robots are not gathered,
  * no Look finds the other robot in flight (the structure theorem),
  * the colour the reduced model wanted to read really is readable,
  * the positions agree with the reduced model.

Run:  python3 neverclean_check.py [trials]
"""
import random
import sys
from fractions import Fraction as F
import flight_model as FM
import neverclean as NC

LAST = [[(1, FM.H), (0, FM.O)], [(1, FM.S), (0, FM.O)]]
COLO = [[(0, FM.S), (0, FM.S)], [(1, FM.S), (1, FM.S)]]
D = {True: COLO, False: LAST}
LOOK, BW, EW, BM, EM = 0, 1, 2, 3, 4


def dirty(r):
    return r.phase in (BW, EW) and r.ncol != r.col


def advance(rs, i, want=None, pick=0, delta=None):
    outs = FM.successors(D, rs, i, delta=delta)
    if rs[i].phase == LOOK:
        j = 1 - i
        assert len(FM.places_seen(rs[j])) == 1, 'a Look caught a robot in flight'
        cs = FM.colours_seen(rs[j])
        assert want in cs, 'colour %s not readable (only %s)' % (want, cs)
        nxt = outs[list(cs).index(want)]
    else:
        nxt = outs[pick % len(outs)]
    assert not FM.gathered(nxt), 'gathered'
    assert dirty(nxt[0]) or dirty(nxt[1]), 'configuration became CLEAN'
    return nxt


def trial(rng, steps=14, delta=F(1)):
    """random walk driven at the EVENT level; the reduced model must track it"""
    pa, pf = F(0), F(rng.randint(2, 9))
    # a dirty robot's pending target always differs from its own position: its
    # rule was ToHalf or ToOther, taken at a Look that was not co-located
    ta = F(rng.choice([x for x in range(-4, 13) if x != pa]))
    tf = F(rng.choice([x for x in range(-4, 13) if x != pf]))
    ca, cf = rng.randint(0, 1), rng.randint(0, 1)
    st = NC.St(pa, ta, ca, pf, tf, cf)

    r0 = FM.Robot(pa, ca); r0.phase = BM; r0.dest = ta; r0.ncol = ca
    r1 = FM.Robot(pf, 1 - cf); r1.phase = EW; r1.ncol = cf; r1.dest = tf
    rs = (r0, r1)
    act = 0
    assert dirty(rs[1])

    for _ in range(steps):
        rs = advance(rs, act, pick=rng.randint(0, 5), delta=delta)   # BeginMove
        rs = advance(rs, act, delta=delta)                           # EndMove
        p = rs[act].pos
        if p == st.pf:
            return 'co-located Look'
        read = rng.randint(0, 1)
        rs = advance(rs, act, want=read, delta=delta)                # Look
        rs = advance(rs, act, delta=delta)                           # BeginWrite

        # the reduced model applies the same micro-step
        if st.ca == NC.W:
            t, c = (F(p + st.pf, 1) / 2, NC.B) if read == NC.W else (st.pf, NC.W)
        else:
            t, c = (st.pf, NC.W) if read == NC.B else (p, NC.B)
        nst = NC.St(p, t, c, st.pf, st.tf, st.cf)
        flip = NC.flipped(st.ca, read)
        assert (rs[act].ncol != rs[act].col) == flip
        assert rs[act].dest == t, (rs[act].dest, t)

        do_switch = flip and rng.random() < 0.45
        if do_switch:
            rs = advance(rs, 1 - act, delta=delta)                   # frozen publishes
            st = NC.switch(nst)
            act = 1 - act
        else:
            rs = advance(rs, act, delta=delta)                       # EndWrite
            st = nst
        assert rs[act].pos == st.pa and rs[1 - act].pos == st.pf
        assert rs[act].dest == st.ta
        assert rs[act].col == st.ca, (rs[act].col, st.ca)
        assert rs[1 - act].ncol == st.cf
        assert rs[1 - act].dest == st.tf
    return None


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(20260917)
    ok = skipped = 0
    for _ in range(n):
        try:
            r = trial(rng)
        except AssertionError as e:
            print('MISMATCH:', e)
            return 1
        if r:
            skipped += 1
        else:
            ok += 1
    print('%d random never-clean walks replayed event by event in flight_model: '
          'all agree' % ok)
    print('%d walks hit a co-located Look and were skipped (the reduced model '
          'forbids them)' % skipped)
    print('no clean configuration, no gathering and no in-flight Look ever occurred')
    return 0


if __name__ == '__main__':
    sys.exit(main())
