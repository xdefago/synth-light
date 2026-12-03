#!/usr/bin/env python3
"""Generate lean/RegularLights/LatticeHalve.lean: the dyadic-lattice adversary when
colour k may also halve.

Family: at every distance d / 2^n, colour !k (on reading its own colour) flips and
halves; colour k flips and stays, halves or reaches, and never halves at two
consecutive distances d / 2^n, d / 2^(n+1).

The adversary keeps both robots idle with colour k at a distance x = d / 2^n
(`LatIdle`, Lattice.lean). A decision tree on k's entries at x, x/2, x/4, ...
picks a ROUND that brings them back to that form. Each node fixes k's entries on
its first scales; a breadth-first search over the orders of events (Looks only at
distances x / 2^j, own colour, rigid moves, no gathering, both robots completing a
move) looks for a round that reads no other entry of k; if none, the node splits
on the next scale. Every round found is written as a Lean segment with a lemma
that checks it event by event, and the tree becomes the case analysis of
`no_rendezvous_of_lattice_halve`. Lean checks everything; this script only finds
the rounds.

Run:  python3 proof/lattice_gen.py            # writes the Lean file, prints the tree
"""
import collections
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions_check import idle, LOOK, BW, EW, BM, EM
from lattice_check import succ, log2exact, S, H, O

K = 0
DEPTH = 10
JS = list(range(-DEPTH, 1))
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'RegularLights',
                   'LatticeHalve.lean')


def table(prefix):
    T = {(1 - K, j): (K, H) for j in JS}
    for i, mv in enumerate(prefix):
        T[(K, -i)] = (1 - K, mv)
    return T


def allowed(prefix):
    return (S, O) if prefix and prefix[-1] == H else (S, H, O)


def find_round(T):
    start = ((idle(F(0), K), idle(F(1), K)), 0)
    prev = {start: None}
    dq = collections.deque([start])
    while dq:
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
                if (nf == 3 and a[2] == LOOK and b[2] == LOOK and a[1] == b[1] == K
                        and log2exact(abs(a[0] - b[0])) is not None):
                    path = []
                    cur = nx
                    while prev[cur] is not None:
                        pn, lb = prev[cur]
                        path.append((pn[0], lb))
                        cur = pn
                    return path[::-1], ns
                dq.append(nx)
    return None


def build(prefix, leaves):
    if prefix:
        res = find_round(table(prefix))
        if res is not None:
            leaves.append((prefix, res[0], res[1]))
            return ('leaf', len(leaves) - 1)
    if len(prefix) >= 8:
        raise RuntimeError(f'no round below {prefix}')
    return ('node', {mv: build(prefix + (mv,), leaves) for mv in allowed(prefix)})


# ------------------------------------------------------------------ Lean text
def num(t):
    t = F(t)
    return f"{t.numerator}" if t.denominator == 1 else f"({t.numerator} / {t.denominator})"


def P(t):
    t = F(t)
    if t == 0:
        return 'a'
    if t == 1:
        return 'b'
    return f"pt a b {num(t)}"


def col(c):
    return 'κ' if c == K else '(!κ)'


def dist(j):
    return 'x' if j == 0 else f"(x / {2 ** (-j)})"


LAMS = {S: '0', H: '1 / 2', O: '1'}
FOLD = {F(0): '0', F(1, 2): '(1 / 2)', F(1): '1'}
MV = 'SHO'


def events(path):
    """Lean events, and the Looks with (looker colour, scale, move, seen t, own t, in-flight)"""
    evs, looks = [], []
    for st, lab in path:
        kind, i = lab[0], lab[1]
        me, ot = st[i], st[1 - i]
        if kind == 'L':
            p = lab[2]
            j = log2exact(abs(p - me[0]))
            infl = ot[2] == EM and p != ot[0]
            looks.append((me[1], j, p, me[0], infl, (ot[0], ot[5])))
            evs.append(f"({i}, unitLook {col(me[1])} ({P(p)}) ({P(me[0])}))")
        else:
            ph = me[2]
            if ph == BW:
                evs.append(f"({i}, .bw)")
            elif ph == EW:
                evs.append(f"({i}, .ew)")
            elif ph == BM:
                evs.append(f"({i}, .bm ({P(me[4])}))")
            else:
                evs.append(f"({i}, .em)")
    return evs, looks


def round_lean(idx, prefix, path, end, T, name=None, doc=None):
    name = name or f"roundH{idx}"
    evs, looks = events(path)
    # positions used
    pts = sorted({F(0), F(1)} | {st[r][c] for st, _ in path for r in (0, 1) for c in (0, 4, 5)}
                 | {lk[2] for lk in looks} | {end[0][0], end[1][0]})
    used = sorted({(c, j) for c, j, *_ in looks}, key=lambda t: (t[0] != K, -t[1]))
    hyps, args = [], []
    for c, j in used:
        nc, mv = T[(c, j)]
        tag = ('k' if c == K else 'h') + str(-j)
        hyps.append(f"(h{tag}n : ncU A {col(c)} {dist(j)} = {col(nc)}) "
                    f"(h{tag}l : lamU A {col(c)} {dist(j)} = {LAMS[mv]})")
        args.append((c, j))
    t0, t1 = end[0][0], end[1][0]
    L = []
    L.append(doc or f"/-- Round {idx}: `κ` {', '.join(f'{MV[m]} at x/{2 ** i}' if i else f'{MV[m]} at x' for i, m in enumerate(prefix))}. -/")
    L.append(f"def {name} (κ : Colour) (a b : ℝ) : Seg :=")
    body = ',\n   '.join(', '.join(evs[i:i + 4]) for i in range(0, len(evs), 4))
    L.append(f"  [{body}]")
    L.append("")
    L.append(f"lemma {name}_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 x : ℝ) (hab : a ≠ b)")
    L.append(f"    (hx : |b - a| = x)")
    for h in hyps:
        L.append(f"    {h}")
    L.append(f"    :")
    cfg = "(cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)"
    L.append(f"    SegOK δ A {cfg} ({name} κ a b) ∧")
    L.append(f"      segEnd A {cfg} ({name} κ a b) =")
    L.append(f"        cfg2 0 ⟨{P(t0)}, κ, .look, κ, {P(t0)}, {P(t0)}⟩")
    L.append(f"          ⟨{P(t1)}, κ, .look, κ, {P(t1)}, {P(t1)}⟩ ∧")
    L.append(f"      (∀ e ∈ {name} κ a b, UnitFrame (fun _ => 1) e) ∧")
    L.append(f"      ∀ r : Fin 2, (r, Event.em) ∈ {name} κ a b := by")
    L.append("  have hba : b ≠ a := hab.symm")
    simp = ['segsimp', name, 'hab', 'hba', 'hx']
    frames = ['hab', 'hba']
    # distances
    seen = {}
    for c, j, p, q, infl, fl in looks:
        if (p, q) in seen:
            continue
        nm = f"e{len(seen)}"
        seen[(p, q)] = nm
        cval = abs(p - q)
        L.append(f"  have {nm} : |{P(p)} - {P(q)}| = {dist(j)} := by")
        L.append(f"    have h := dist_pt hx {num(p)} {num(q)} {num(cval)} (by norm_num)")
        L.append(f"    (try simp only [pt_zero, pt_one] at h)")
        L.append(f"    exact h.trans (by ring)")
        simp.append(nm)
    for c, j in args:
        tag = ('k' if c == K else 'h') + str(-j)
        simp += [f"h{tag}n", f"h{tag}l"]
    # destinations
    folds = {}
    for c, j, p, q, infl, fl in looks:
        lam = {S: F(0), H: F(1, 2), O: F(1)}[T[(c, j)][1]]
        d = q + (p - q) * lam
        key = (p, q, lam)
        if key in folds:
            continue
        nm = f"f{len(folds)}"
        folds[key] = nm
        eqn = f"{P(q)} + ({P(p)} - {P(q)}) * {FOLD[lam]} = {P(d)}"
        tac = "unfold pt; ring" if 'pt ' in eqn else "ring"
        L.append(f"  have {nm} : {eqn} := by {tac}")
        simp.append(nm)
    # distinct points
    for x_ in range(len(pts)):
        for y_ in range(x_ + 1, len(pts)):
            s, t = pts[x_], pts[y_]
            nm = f"n{x_}_{y_}"
            if s == 0 and t == 1:
                L.append(f"  have {nm} : a ≠ b := hab")
            elif s == 0:
                L.append(f"  have {nm} : {P(t)} ≠ a := pt_ne_left hab (by norm_num)")
            elif t == 1:
                L.append(f"  have {nm} : {P(s)} ≠ b := pt_ne_right hab (by norm_num)")
            else:
                L.append(f"  have {nm} : {P(s)} ≠ {P(t)} := pt_ne hab (by norm_num)")
            simp += [nm, f"{nm}.symm"]
            frames += [nm, f"{nm}.symm"]
    # flights read in flight
    nb = 0
    for c, j, p, q, infl, (o0, ol) in looks:
        if not infl:
            continue
        nm = f"b{nb}"
        nb += 1
        L.append(f"  have {nm} : min ({P(o0)}) ({P(ol)}) ≤ {P(p)} ∧ {P(p)} ≤ max ({P(o0)}) ({P(ol)}) := by")
        L.append(f"    have h := pt_between a b (r := {num(o0)}) (s := {num(ol)}) (t := {num(p)})"
                 f" (by norm_num) (by norm_num)")
        L.append(f"    (try simp only [pt_zero, pt_one] at h)")
        L.append(f"    exact h")
        simp += [f"{nm}.1", f"{nm}.2"]
    simp.append('Bool.not_not')
    L.append(f"  refine ⟨?_, ?_, ?_, fun r => by fin_cases r <;> simp [{name}]⟩")
    L.append(f"  · simp only [{', '.join(simp)}]")
    L.append(f"  · simp only [{', '.join(simp)}]")
    L.append(f"  · simp only [{name}, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,")
    L.append(f"      implies_true, unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true,")
    L.append(f"      unitFrame_unitLook_iff, ne_eq, not_false_eq_true, {', '.join(frames)}]")
    L.append("")
    jend = log2exact(abs(t1 - t0))
    return '\n'.join(L), name, args, (t0, t1, -jend)


def tree_lean(tree, leaves, info, depth=0, prev=None, ind='  '):
    out = []
    kind, x = tree
    if kind == 'leaf':
        name, args, (t0, t1, j) = info[x]
        prefix = leaves[x][0]
        a = []
        for c, jj in args:
            i = -jj
            if c == K:
                a += [f"K{i}.1", f"k{i}"]
            else:
                a += [f"H{i}.1", f"H{i}.2"]
        out.append(f"{ind}exact lat_step (δ := δ) (A := A) hx (j := {j}) ({name}_ok κ n0 n1 a b d0 l0 d1 l1 _ hab hx")
        out.append(f"{ind}  {' '.join(a)}) (by norm_num) r")
        return out
    out.append(f"{ind}rcases K{depth}.2 with k{depth} | k{depth} | k{depth}")
    for mv in (S, H, O):
        if mv in x:
            sub = tree_lean(x[mv], leaves, info, depth + 1, mv, ind + '  ')
            out.append(f"{ind}· " + sub[0].lstrip())
            out += sub[1:]
        else:
            out.append(f"{ind}· exact absurd k{depth} (HH{depth - 1} k{depth - 1})")
    return out


HEADER = '''import RegularLights.Lattice

/-!
# Fixed units: the dyadic lattice, when `κ` may also halve

**Generated by `proof/lattice_gen.py`; do not edit by hand.**

`Lattice.lean` refutes the algorithms that, at every distance `d / 2 ^ n`, flip
and halve in colour `!κ` and flip and stay or reach in colour `κ`. Here colour
`κ` may also halve, as long as it never halves at two consecutive distances
`d / 2 ^ n` and `d / 2 ^ (n + 1)` (`no_rendezvous_of_lattice_halve`).

The adversary is that of `Lattice.lean`: both robots idle with colour `κ` at a
distance `x = d / 2 ^ n` (`LatIdle`), and a round that brings them back to that
form. The rounds were found by a breadth-first search over the orders of events
in which every Look is at a distance `x / 2 ^ j`; a decision tree on the entries
of `κ` at `x`, `x / 2`, `x / 4`, `x / 8` chooses among them. Each round is
checked here event by event, with the positions `pt a b t = a + (b - a) * t`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-- A round from the lattice form to the lattice form. -/
lemma lat_step {κ : Colour} {d a b : ℝ} {n0 n1 : Colour} {d0 l0 d1 l1 : ℝ} {n : ℕ}
    (hx : |b - a| = d / 2 ^ n) {l : Seg} {t0 t1 : ℝ} {j : ℕ}
    (h : SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l =
        cfg2 0 ⟨pt a b t0, κ, .look, κ, pt a b t0, pt a b t0⟩
          ⟨pt a b t1, κ, .look, κ, pt a b t1, pt a b t1⟩ ∧
      (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧ ∀ r : Fin 2, (r, Event.em) ∈ l)
    (hj : |t1 - t0| = 1 / 2 ^ j) (r : Fin 2) :
    ∃ l', SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l' ∧
      LatIdle κ d (segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l') ∧
      (r, Event.em) ∈ l' ∧ ∀ x ∈ l', UnitFrame (fun _ => 1) x := by
  obtain ⟨ok, hend, fr, mem⟩ := h
  refine ⟨l, ok, ?_, mem r, fr⟩
  rw [hend]
  refine ⟨_, _, κ, κ, _, _, _, _, n + j, ?_, rfl⟩
  rw [dist_pt hx t1 t0 _ hj, pow_add]
  ring

'''


def theorem_lean(tree, leaves, info):
    kdepth = max(len(p) for p, _, _ in leaves)
    hdepth = max(-jj for _, args, _ in info for c, jj in args if c != K)
    L = []
    L.append('''/-- **The dyadic lattice, with halving.** Suppose that, at every distance
`d / 2 ^ n`, a robot of colour `!κ` that reads its own colour flips and heads for
the midpoint, and a robot of colour `κ` flips and stays, heads for the midpoint
or heads for the other robot, never heading for the midpoint at two consecutive
distances `d / 2 ^ n` and `d / 2 ^ (n + 1)`. Then the algorithm does not solve
rendezvous with a common known unit. Nothing is assumed at other distances. -/
theorem no_rendezvous_of_lattice_halve {κ : Colour} {d : ℝ} (hd : 0 < d)
    (hH : ∀ n : ℕ, ncU A (!κ) (d / 2 ^ n) = κ ∧ lamU A (!κ) (d / 2 ^ n) = 1 / 2)
    (hK : ∀ n : ℕ, ncU A κ (d / 2 ^ n) = !κ ∧ (lamU A κ (d / 2 ^ n) = 0 ∨
      lamU A κ (d / 2 ^ n) = 1 / 2 ∨ lamU A κ (d / 2 ^ n) = 1))
    (hHH : ∀ n : ℕ, lamU A κ (d / 2 ^ n) = 1 / 2 → lamU A κ (d / 2 ^ (n + 1)) ≠ 1 / 2) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (LatIdle κ d) (startAt κ d) (initial_startAt κ hd)
    ⟨0, d, κ, κ, 0, 0, d, d, 0, by simp [abs_of_pos hd], rfl⟩ ?_
  rintro c ⟨a, b, n0, n1, d0, l0, d1, l1, n, hx, rfl⟩ r
  have hx0 : 0 < d / 2 ^ n := by positivity
  have hab : a ≠ b := by
    intro h; rw [h, sub_self, abs_zero] at hx; linarith''')
    xs = lambda i: 'd / 2 ^ n' if i == 0 else f'd / 2 ^ n / {2 ** i}'
    for i in range(1, max(kdepth, hdepth) + 2):
        L.append(f"  have c{i} : d / 2 ^ n / {2 ** i} = d / 2 ^ (n + {i}) := by rw [pow_add]; ring")
    for i in range(kdepth):
        eq = f" := by rw [c{i}]; exact hK (n + {i})" if i else " := hK n"
        L.append(f"  have K{i} : ncU A κ ({xs(i)}) = !κ ∧ (lamU A κ ({xs(i)}) = 0 ∨")
        L.append(f"      lamU A κ ({xs(i)}) = 1 / 2 ∨ lamU A κ ({xs(i)}) = 1){eq}")
    for i in range(kdepth - 1):
        if i == 0:
            pr = "by rw [c1]; exact hHH n"
        else:
            pr = f"by rw [c{i}, c{i + 1}]; exact hHH (n + {i})"
        L.append(f"  have HH{i} : lamU A κ ({xs(i)}) = 1 / 2 → lamU A κ ({xs(i + 1)}) ≠ 1 / 2 :=")
        L.append(f"    {pr}")
    for i in range(hdepth + 1):
        eq = f" := by rw [c{i}]; exact hH (n + {i})" if i else " := hH n"
        L.append(f"  have H{i} : ncU A (!κ) ({xs(i)}) = κ ∧ lamU A (!κ) ({xs(i)}) = 1 / 2{eq}")
    L += tree_lean(tree, leaves, info)
    L.append('''
/-- The theorem of `Lattice.lean` is the case where `κ` never halves. -/
example {κ : Colour} {d : ℝ} (hd : 0 < d)
    (hH : ∀ n : ℕ, ncU A (!κ) (d / 2 ^ n) = κ ∧ lamU A (!κ) (d / 2 ^ n) = 1 / 2)
    (hK : ∀ n : ℕ, ncU A κ (d / 2 ^ n) = !κ ∧
      (lamU A κ (d / 2 ^ n) = 0 ∨ lamU A κ (d / 2 ^ n) = 1)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_lattice_halve hd hH (fun n => ⟨(hK n).1, ?_⟩) (fun n h => ?_)
  · rcases (hK n).2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases (hK n).2 with h' | h' <;> rw [h'] at h <;> norm_num at h

/-- **Quantized steps on the lattice, with halving.** At `x = 1 / 2 ^ n` the step
`2 ^ ⌊log₂ x⌋` has length `x` and its half `x / 2`. If at every such distance a
robot of colour `!κ` flips and heads for the midpoint or moves by `x / 2`, and a
robot of colour `κ` flips and stays, heads for the midpoint, moves by `x / 2`,
heads for the other robot or moves by `x`, never halving (by either move) at two
consecutive such distances, the algorithm fails. -/
theorem no_rendezvous_of_lattice_halve_quantized {κ : Colour}
    (hH : ∀ n : ℕ, ncU A (!κ) (1 / 2 ^ n) = κ ∧ (lamU A (!κ) (1 / 2 ^ n) = 1 / 2 ∨
      1 / 2 ^ n * lamU A (!κ) (1 / 2 ^ n) = 1 / 2 ^ n / 2))
    (hK : ∀ n : ℕ, ncU A κ (1 / 2 ^ n) = !κ ∧ (lamU A κ (1 / 2 ^ n) = 0 ∨
      lamU A κ (1 / 2 ^ n) = 1 / 2 ∨ 1 / 2 ^ n * lamU A κ (1 / 2 ^ n) = 1 / 2 ^ n / 2 ∨
      lamU A κ (1 / 2 ^ n) = 1 ∨ 1 / 2 ^ n * lamU A κ (1 / 2 ^ n) = 1 / 2 ^ n))
    (hHH : ∀ n : ℕ, lamU A κ (1 / 2 ^ n) = 1 / 2 → lamU A κ (1 / 2 ^ (n + 1)) ≠ 1 / 2) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have hx : ∀ n : ℕ, (1 / 2 ^ n : ℝ) ≠ 0 := fun n => by positivity
  have half : ∀ n : ℕ, ∀ l : ℝ, 1 / 2 ^ n * l = 1 / 2 ^ n / 2 → l = 1 / 2 := fun n l h =>
    mul_left_cancel₀ (hx n) (h.trans (by ring))
  have one : ∀ n : ℕ, ∀ l : ℝ, 1 / 2 ^ n * l = 1 / 2 ^ n → l = 1 := fun n l h =>
    mul_left_cancel₀ (hx n) (h.trans (mul_one _).symm)
  refine no_rendezvous_of_lattice_halve (d := 1) one_pos (fun n => ⟨(hH n).1, ?_⟩)
    (fun n => ⟨(hK n).1, ?_⟩) hHH
  · rcases (hH n).2 with h | h
    · exact h
    · exact half n _ h
  · rcases (hK n).2 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl (half n _ h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (one n _ h))

end

end RegularLights
''')
    return '\n'.join(L)


def main():
    leaves = []
    tree = build((), leaves)
    parts, info = [], []
    for idx, (prefix, path, end) in enumerate(leaves):
        text, name, args, ends = round_lean(idx, prefix, path, end, table(prefix))
        parts.append(text)
        info.append((name, args, ends))
        print(f"  round {idx}: k = {''.join(MV[m] for m in prefix):5s} {len(path)} events,"
              f" ends at distance x/{2 ** ends[2]}")
    src = HEADER + '\n'.join(parts) + '\n' + theorem_lean(tree, leaves, info)
    open(OUT, 'w').write(src)
    print(f"{len(leaves)} rounds; wrote {os.path.normpath(OUT)}")


if __name__ == '__main__':
    main()
