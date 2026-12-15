#!/usr/bin/env python3
"""Generate lean/RegularLights/LatticeCycles.lean (period 3) and
lean/RegularLights/LatticeCycles4.lean (period 4): the dyadic-lattice adversary
for the periodic patterns that the quantized search leaves after Theorems 27-31,
four patterns of period 3 (three bands) and 36 of period 4 (four bands).

A pattern of period p gives, for each residue r of n mod p, the same-colour entry
of each colour at the distances d / 2^(pk + r): every entry flips, and moves by
Stay, ToHalf or ToOther. In every pattern, both robots idle with a suitable colour
k at distance x come back, after one round, to both idle with colour k at a
distance x / 2^(pm), m >= 1, so the invariant is that form at the distances
d / 2^(pk). The round is found by a breadth-first search over the orders of events
(Looks only at distances x / 2^j, own colour, rigid moves, no gathering, both
robots completing a move), and written to Lean with the emitter of lattice_gen.py;
Lean checks it event by event. The 36 patterns of period 4 are the images at the
powers of 2 of the 882 four-band classes that the other theorems leave (see
quantized_search.py --m 4 --all).

Run:  python3 proof/lattice_cycles.py                       # writes LatticeCycles.lean
      python3 proof/lattice_cycles.py --period 4            # writes LatticeCycles4.lean
      python3 proof/lattice_cycles.py [--period 4] --check  # replays each round 20 times
"""
import collections
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions_check import idle, LOOK, EM
from lattice_check import succ, log2exact, S, H, O
import lattice_gen as lg

PER = int(sys.argv[sys.argv.index('--period') + 1]) if '--period' in sys.argv else 3
assert PER in (3, 4)
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'RegularLights',
                   'LatticeCycles.lean' if PER == 3 else 'LatticeCycles4.lean')
MV = {'S': S, 'H': H, 'O': O}
# the patterns, as octave tables (band = floor(log2 x) mod PER): colour W, colour B
PATTERNS3 = [
    ('SHH', 'HOS'),
    ('SHO', 'HOH'),
    ('SHH', 'HSO'),
    ('SOH', 'HHO'),
]
# up to swapping the colours and shifting the bands
PATTERNS4 = [
    ('SSHH', 'HHSO'), ('SSHH', 'HHOS'), ('SSHO', 'HHSH'), ('SSHO', 'HHOH'),
    ('SSOH', 'HHHS'), ('SSOH', 'HHHO'), ('SHSH', 'HSHO'), ('SHSO', 'HSHH'),
    ('SHSO', 'HOHH'), ('SHHH', 'HSHO'), ('SHHH', 'HSOH'), ('SHHH', 'HSOO'),
    ('SHHH', 'HHSO'), ('SHHH', 'HHOS'), ('SHHH', 'HOSH'), ('SHHH', 'HOSO'),
    ('SHHH', 'HOHS'), ('SHHH', 'HOOS'), ('SHHO', 'HSOH'), ('SHHO', 'HHHH'),
    ('SHHO', 'HHOH'), ('SHHO', 'HOSH'), ('SHHO', 'HOHH'), ('SHHO', 'HOOH'),
    ('SHOH', 'HSHO'), ('SHOH', 'HHHO'), ('SHOH', 'HOHH'), ('SHOH', 'HOHO'),
    ('SHOO', 'HOHH'), ('SOHH', 'HHSO'), ('SOHH', 'HHHH'), ('SOHH', 'HHHO'),
    ('SOHH', 'HHOH'), ('SOHH', 'HHOO'), ('SOHO', 'HHOH'), ('SOOH', 'HHHO'),
]
PATTERNS = PATTERNS3 if PER == 3 else PATTERNS4
DEPTH = 9 if PER == 3 else 10
RND = 'roundP' if PER == 3 else 'roundQ'   # distinct names: both files are imported


def table(rows, b0, k):
    """entries at the scales 0, -1, ..., -DEPTH of a start at band b0, with the
    colours renamed so that the start colour k is colour 0"""
    T = {}
    for j in range(DEPTH + 1):
        band = (b0 - j) % PER
        for c in (0, 1):
            mv = MV[rows[c][band]]
            cc = c if k == 0 else 1 - c
            T[(cc, -j)] = (1 - cc, mv)
    return T


def find_round(T):
    JS = list(range(-DEPTH, 1))
    start = ((idle(F(0), 0), idle(F(1), 0)), 0)
    prev = {start: None}
    dq = collections.deque([start])
    while dq and len(prev) < 2000000:
        node = dq.popleft()
        st, fl = node
        for i in (0, 1):
            for ns, lab in succ(T, st, i, JS):
                nf = fl | ((1 << i) if st[i][2] == EM else 0)
                nx = (ns, nf)
                if nx in prev:
                    continue
                prev[nx] = (node, lab)
                a, b = ns
                if nf == 3 and a[2] == LOOK and b[2] == LOOK and a[1] == b[1] == 0:
                    j = log2exact(abs(a[0] - b[0]))
                    if j is not None and j < 0 and j % PER == 0:
                        path = []
                        cur = nx
                        while prev[cur] is not None:
                            pn, lb = prev[cur]
                            path.append((pn[0], lb))
                            cur = pn
                        return path[::-1], ns
                dq.append(nx)
    return None


def row_hyp(T, r):
    """the hypothesis of the theorem for the residue r"""
    x = f"d / 2 ^ ({PER} * k)" if r == 0 else f"d / 2 ^ ({PER} * k + {r})"
    _, mk = T[(0, -r)]
    _, mh = T[(1, -r)]
    return (f"(h{r} : ∀ k : ℕ, ncU A κ ({x}) = !κ ∧ lamU A κ ({x}) = {lg.LAMS[mk]} ∧\n"
            f"      ncU A (!κ) ({x}) = κ ∧ lamU A (!κ) ({x}) = {lg.LAMS[mh]})")


HEADER = '''import RegularLights.LatticeHalve

/-!
# Fixed units: the dyadic lattice, four periodic patterns

**Generated by `proof/lattice_cycles.py`; do not edit by hand.**

At the distances `d / 2 ^ n`, every same-colour entry flips and stays, heads for
the midpoint or heads for the other robot, following a pattern of period 3 in
`n`. For each of the four patterns below, the algorithm fails with a common known
unit (`no_rendezvous_of_lattice_period3_*`). These are the patterns that the
powers of 2 give to the quantized tables with three bands that no other theorem
refutes; at `x = 2 ^ k` the step `2 ^ ⌊log₂ x⌋` reaches and its half halves.

The adversary is that of `Lattice.lean`: both robots idle with a colour `κ` at a
distance `x = d / 2 ^ (3 * k)` (`LatIdle3`), and one round that brings them back
to that form at distance `x / 8`. The round was found by a breadth-first search
over the orders of events in which every Look is at a distance `x / 2 ^ j`, and
it is checked here event by event.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-- Both robots idle with colour `κ`, at a distance `d / 2 ^ (3 * k)`. -/
def LatIdle3 (κ : Colour) (d : ℝ) (c : Config) : Prop :=
  ∃ (a b : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ) (k : ℕ), |b - a| = d / 2 ^ (3 * k) ∧
    c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

lemma lat3_step {κ : Colour} {d a b : ℝ} {n0 n1 : Colour} {d0 l0 d1 l1 : ℝ} {k : ℕ}
    (hx : |b - a| = d / 2 ^ (3 * k)) {l : Seg} {t0 t1 : ℝ} {m : ℕ}
    (h : SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l =
        cfg2 0 ⟨pt a b t0, κ, .look, κ, pt a b t0, pt a b t0⟩
          ⟨pt a b t1, κ, .look, κ, pt a b t1, pt a b t1⟩ ∧
      (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧ ∀ r : Fin 2, (r, Event.em) ∈ l)
    (hj : |t1 - t0| = 1 / 2 ^ (3 * m)) (r : Fin 2) :
    ∃ l', SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l' ∧
      LatIdle3 κ d (segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l') ∧
      (r, Event.em) ∈ l' ∧ ∀ x ∈ l', UnitFrame (fun _ => 1) x := by
  obtain ⟨ok, hend, fr, mem⟩ := h
  refine ⟨l, ok, ?_, mem r, fr⟩
  rw [hend]
  refine ⟨_, _, κ, κ, _, _, _, _, k + m, ?_, rfl⟩
  rw [dist_pt hx t1 t0 _ hj, mul_add, pow_add]
  ring

'''


DOC4 = '''/-!
# Fixed units: the dyadic lattice, 36 periodic patterns of period 4

**Generated by `proof/lattice_cycles.py --period 4`; do not edit by hand.**

At the distances `d / 2 ^ n`, every same-colour entry flips and stays, heads for
the midpoint or heads for the other robot, following a pattern of period 4 in
`n`. For each of the 36 patterns below, the algorithm fails with a common known
unit (`no_rendezvous_of_lattice_period4_*`). These are the patterns, up to
swapping the colours and shifting the bands, that the powers of 2 give to the
quantized tables with four bands that no other theorem refutes; at `x = 2 ^ k`
the step `2 ^ ⌊log₂ x⌋` reaches and its half halves.

The adversary is that of `LatticeCycles.lean` with period 4: both robots idle
with a colour `κ` at a distance `x = d / 2 ^ (4 * k)` (`LatIdle4`), and one round
that brings them back to that form at distance `x / 16` or `x / 256`. The rounds
were found by a breadth-first search over the orders of events in which every
Look is at a distance `x / 2 ^ j`, and they are checked here event by event.
-/'''


def header():
    if PER == 3:
        return HEADER
    i, j = HEADER.index('/-!'), HEADER.index('-/\n') + 2
    h = HEADER[:i] + DOC4 + HEADER[j:]
    for a, b in (('LatIdle3', 'LatIdle4'), ('lat3_step', 'lat4_step'), ('(3 * k)', '(4 * k)'),
                 ('(3 * m)', '(4 * m)')):
        h = h.replace(a, b)
    # the longest rounds (110 events) need a deeper recursion in simp
    return h.replace('set_option linter.unusedVariables false\n',
                     'set_option linter.unusedVariables false\nset_option maxRecDepth 8000\n')

def theorem_lean(tag, T, name, args, ends, desc):
    t0, t1, j = ends          # the round ends at distance x / 2^j, j = PER m
    m = j // PER
    P = PER
    maxs = max(-jj for _, jj in args)
    hs = ', '.join(f"`h{r}`" for r in range(1, P))
    L = []
    L.append(f"/-- **The dyadic lattice, pattern {desc}.** At the distances `d / 2 ^ ({P} * k + r)`,")
    L.append("every same-colour entry flips, with the moves given by the hypotheses `h0`,")
    L.append(f"{hs}. Then the algorithm does not solve rendezvous with a common known")
    L.append("unit. Nothing is assumed at other distances. -/")
    L.append(f"theorem no_rendezvous_of_lattice_period{P}_{tag} {{κ : Colour}} {{d : ℝ}} (hd : 0 < d)")
    for r in range(P):
        L.append(f"    {row_hyp(T, r)}" + (" :" if r == P - 1 else ""))
    L.append("    ¬ SolvesRendezvousUnitOne δ A := by")
    L.append(f"  refine not_unitOne_of_steps (LatIdle{P} κ d) (startAt κ d) (initial_startAt κ hd)")
    L.append("    ⟨0, d, κ, κ, 0, 0, d, d, 0, by simp [abs_of_pos hd], rfl⟩ ?_")
    L.append("  rintro c ⟨a, b, n0, n1, d0, l0, d1, l1, k, hx, rfl⟩ r")
    L.append(f"  have hx0 : 0 < d / 2 ^ ({P} * k) := by positivity")
    L.append("  have hab : a ≠ b := by")
    L.append("    intro h; rw [h, sub_self, abs_zero] at hx; linarith")
    for s in range(maxs + 1):
        x = f"d / 2 ^ ({P} * k)" if s == 0 else f"d / 2 ^ ({P} * k) / {2 ** s}"
        q, r = divmod(s, P)
        kk = "k" if q == 0 else f"(k + {q})"
        tgt = f"d / 2 ^ ({P} * {kk})" if r == 0 else f"d / 2 ^ ({P} * {kk} + {r})"
        _, mk = T[(0, -s)]
        _, mh = T[(1, -s)]
        stmt = (f"ncU A κ ({x}) = !κ ∧ lamU A κ ({x}) = {lg.LAMS[mk]} ∧\n"
                f"      ncU A (!κ) ({x}) = κ ∧ lamU A (!κ) ({x}) = {lg.LAMS[mh]}")
        if s == 0:
            L.append(f"  have E0 : {stmt} := h0 k")
        else:
            L.append(f"  have E{s} : {stmt} := by")
            L.append(f"    rw [show {x} = {tgt} by ring]")
            L.append(f"    exact h{r} {kk}")
    a = []
    for c, jj in args:
        s = -jj
        a += ([f"E{s}.1", f"E{s}.2.1"] if c == 0 else [f"E{s}.2.2.1", f"E{s}.2.2.2"])
    if {F(t0), F(t1)} & {F(0), F(1)}:
        # an end point is a or b: the round lemma states it so, lat_step wants pt a b t
        L.append(f"  exact lat{P}_step (δ := δ) (A := A) hx (t0 := {lg.num(t0)}) (t1 := {lg.num(t1)})"
                 f" (m := {m})")
        L.append(f"    (by simpa only [pt_zero, pt_one] using ({name}_ok κ n0 n1 a b d0 l0 d1 l1 _ hab hx")
        L.append(f"      {' '.join(a)})) (by norm_num) r")
    else:
        L.append(f"  exact lat{P}_step (δ := δ) (A := A) hx (m := {m}) ({name}_ok κ n0 n1 a b d0 l0 d1 l1 _ hab hx")
        L.append(f"    {' '.join(a)}) (by norm_num) r")
    L.append("")
    return '\n'.join(L)


def main():
    parts, thms = [], []
    for idx, rows in enumerate(PATTERNS):
        found = None
        for b0 in range(PER):
            for k in (0, 1):
                T = table(rows, b0, k)
                res = find_round(T)
                if res is not None:
                    found = (b0, k, T, res)
                    break
            if found:
                break
        if found is None:
            raise RuntimeError(f'no round for pattern {rows}')
        b0, k, T, (path, end) = found
        # the pattern as rows r = 0, ..., PER - 1 of the colours k and !k
        desc_k = ''.join(lg.MV[T[(0, -r)][1]] for r in range(PER))
        desc_h = ''.join(lg.MV[T[(1, -r)][1]] for r in range(PER))
        tag = f"{desc_k}_{desc_h}"
        desc = f"`κ`: {desc_k}, `!κ`: {desc_h}"
        name = f"{RND}{idx}"
        doc = (f"/-- The round of the pattern {desc} (rows `r = {", ".join(map(str, range(PER)))}`): from both idle "
               f"with colour `κ` at `x` to both idle with `κ` at a distance `x / 2 ^ ({PER} * m)`. -/")
        text, name, args, ends = lg.round_lean(idx, (), path, end, T, name=name, doc=doc)
        parts.append(text)
        thms.append(theorem_lean(tag, T, name, args, ends, desc))
        print(f"  pattern W {rows[0]}, B {rows[1]}: start band {b0}, colour {'WB'[k]};"
              f" round of {len(path)} events to distance x/{2 ** ends[2]}; theorem {tag}")
    src = header() + '\n'.join(parts) + '\n' + '\n'.join(thms) + '\nend\n\nend RegularLights\n'
    open(OUT, 'w').write(src)
    print(f"wrote {os.path.normpath(OUT)}")


def check(rounds=20, seed=1):
    """replay each pattern's round, in the event model of fractions_check.py, on the
    periodic table, from a random starting distance d, `rounds` times in a row"""
    import random
    from fractions_check import look, step
    from lattice_check import scale
    rng = random.Random(seed)
    for rows in PATTERNS:
        for b0 in range(PER):
            for k in (0, 1):
                T = table(rows, b0, k)
                res = find_round(T)
                if res is not None:
                    break
            if res is not None:
                break
        path, end = res
        d = F(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))

        def Tab(c, x):
            n = scale(x, d)
            assert n is not None, 'Look off the lattice'
            nc, mv = T[(c, -(n % PER))]
            return False, {S: F(0), H: F(1, 2), O: F(1)}[mv]
        st = (idle(F(0), 0), idle(d, 0))
        for _ in range(rounds):
            a, b = st[0][0], st[1][0]
            assert scale(abs(b - a), d) % PER == 0
            done = set()
            for _, lab in path:
                if lab[0] == 'L':
                    st = look(Tab, st, lab[1], a + (b - a) * lab[2])
                else:
                    if st[lab[1]][2] == EM:
                        done.add(lab[1])
                    st = step(st, lab[1])
            assert done == {0, 1}
            r0, r1 = st
            assert r0[2] == LOOK and r1[2] == LOOK and r0[1] == 0 and r1[1] == 0
            assert (r0[0], r1[0]) == (a + (b - a) * end[0][0], a + (b - a) * end[1][0])
        print(f"  pattern W {rows[0]}, B {rows[1]}: {rounds} rounds replayed, all checks passed")


if __name__ == '__main__':
    if '--check' in sys.argv:
        check()
    else:
        main()
