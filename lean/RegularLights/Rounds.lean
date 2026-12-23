import RegularLights.SoloRuns

/-!
# A unit for each robot: the round lemma

Each robot keeps one unit for the whole execution, as in `FixedUnit.lean`, and here the
two units `u 0` and `u 1` are **any** positive reals: robot `i` reads the distance `d` as
`d / u i`. With a common unit this gives case 2 of Theorem `thm:zones` of the paper
(`no_rendezvous_of_flip_zone_reach`) and the second half of its Corollary `cor:zones`
(`no_rendezvous_of_flip_no_reach`). The statements for two different units are not in the
paper (2026-12-23).

**The round lemma** (`round_or_locked`). Let both robots be idle with one colour `c`, at
different points. The adversary lets a robot complete a move and comes back to such a
state:

* a robot whose entry keeps the colour completes a cycle alone (`keep_go`);
* if both entries flip and head for different points, both robots Look and move
  (`flip_go`);
* if both head for one point `m`, where one of them may stand, both Look, one waits in
  its write window, and the other one goes to `m` and runs on alone, reading its own
  colour in the window. As soon as it has the new colour away from `m`, the frozen robot
  completes its move. If, with the old colour, it heads exactly for the frozen robot, it
  Looks, the frozen robot completes its move, and it completes its own (`closing_go`,
  from `Wary.closing`). This needs that the robot at `m` does not head exactly for the
  place of the other one;
* if it does, but the new colour keeps itself at some shorter distance, the robot at `m`
  reads the other one in flight at that distance, keeps its colour and steps off `m`,
  and the other one lands (`flight_go`).

The only exception is a **locked meeting** (`Locked A u c d`): both robots flip and head
for one point where neither stands, and each of them, at that point with the new colour,
heads exactly for the place that the other one left, and flips at every shorter distance
that it can read. With one unit this is a locked halving (`locked_one_iff`): `c` flips and
halves at `d`, while `!c` flips up to `d / 2` and reaches at `d / 2`, the top of a flip
zone (`FlipZone`, `Zones.lean`).

The lemma uses three properties of the algorithm (`Wary A`), which every solution with a
common known unit has (`wary_of_solves`): keep-runs end, without an entry that keeps and
reaches; at each distance some colour neither stays nor reaches; no endless solo run comes
back to its start.

`round_step` is the lemma for a prescribed robot: as long as no locked meeting can be
reached (`NoLock`), the adversary lets that robot complete a move. It follows the
keep-run of the other robot, which ends.

## Consequences

* `no_rendezvous_units_of_noLock`: a wary algorithm fails with the units `u` if, from both
  robots idle with one colour at some distance, no locked meeting can be reached.
* `exists_locked_of_solves`: so, if it solves rendezvous with the units `u`, a locked
  meeting can be reached from every such start.
* `exists_locked_of_fixedUnit`, `no_fixedUnit_of_no_locked`: an algorithm that solves
  rendezvous with fixed units has a locked meeting for every pair of units.
* `exists_halve_reach_of_unitOne`, `no_rendezvous_of_no_halve_reach`: with a common known
  unit, a solution has a distance `d` where a colour flips and halves while the other
  colour flips up to `d / 2` and reaches there. This strengthens
  `no_rendezvous_of_no_halve_flip`.
* `no_rendezvous_of_flip_zone_reach`: so an algorithm in which no colour reaches at the
  top of a zone where it always flips fails with a common known unit. This is case 2 of
  Theorem `thm:zones` in the paper. Its earlier form, `no_rendezvous_of_flip_zones`
  (`Zones.lean`), has a second hypothesis, on the other colour flipping in place there.
* `no_rendezvous_of_flip_no_reach`: in particular an algorithm in which no entry that
  flips reaches fails with a common known unit (Corollary `cor:zones` in the paper).

The passages `GoU` and the steps `su_look`, `su_move`, `su_cyc` are those of
`AnyMovesBase.lean` (`Go`, `st_look`, ...) with a unit for each robot; `soloRunU_go` plays
a solo run whose offsets are counted in the unit of the robot that runs.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {u : Fin 2 → ℝ}

/-! ## Units, passages and Looks -/

/-- `A` solves rendezvous when robot `i` keeps the unit `u i`: every fair execution
from an initial configuration in which robot `i` always Looks in a frame of unit `u i`
reaches a gathered configuration. -/
def SolvesRendezvousUnits (δ : ℝ) (A : Algorithm) (u : Fin 2 → ℝ) : Prop :=
  ∀ E : Execution δ A, (∀ n, UnitFrame u (E.rob n, E.ev n)) → Initial (E.cfg 0) → E.Fair →
    ∃ n, Gathered (E.cfg n)

lemma SolvesRendezvousFixedUnit.units (h : SolvesRendezvousFixedUnit δ A) (hu : ∀ i, 0 < u i) :
    SolvesRendezvousUnits δ A u :=
  fun E hE h0 hf => h u hu E hE h0 hf

lemma solvesRendezvousUnits_one :
    SolvesRendezvousUnits δ A (fun _ => 1) ↔ SolvesRendezvousUnitOne δ A := Iff.rfl

/-- From every configuration of `I` the adversary reaches `J`, by Looks in which robot
`i` uses the unit `u i`, never gathered, and every robot of `E` completes a move on the
way. With `u = fun _ => 1` this is `Go`. -/
def GoU (δ : ℝ) (A : Algorithm) (u : Fin 2 → ℝ) (E : Fin 2 → Prop) (I J : Config → Prop) : Prop :=
  ∀ cf, I cf → ∃ l : Seg, SegOK δ A cf l ∧ J (segEnd A cf l) ∧ (∀ r, E r → (r, Event.em) ∈ l) ∧
    ∀ x ∈ l, UnitFrame u x

lemma GoU.trans {E E' : Fin 2 → Prop} {I J K : Config → Prop} (h : GoU δ A u E I J)
    (h' : GoU δ A u E' J K) : GoU δ A u (fun r => E r ∨ E' r) I K := by
  intro cf hI
  obtain ⟨l, ok, hJ, em, fr⟩ := h cf hI
  obtain ⟨l', ok', hK, em', fr'⟩ := h' _ hJ
  refine ⟨l ++ l', (SegOK_append _ _ _).2 ⟨ok, ok'⟩, by rw [segEnd_append]; exact hK, ?_, ?_⟩
  · rintro r (hr | hr)
    · exact List.mem_append_left _ (em r hr)
    · exact List.mem_append_right _ (em' r hr)
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    exacts [fr x h, fr' x h]

lemma GoU.mono {E E' : Fin 2 → Prop} {I J : Config → Prop} (h : GoU δ A u E I J)
    (hE : ∀ r, E' r → E r) : GoU δ A u E' I J := by
  intro cf hI
  obtain ⟨l, ok, hJ, em, fr⟩ := h cf hI
  exact ⟨l, ok, hJ, fun r hr => em r (hE r hr), fr⟩

lemma GoU.refl (I : Config → Prop) : GoU δ A u (fun _ => False) I I :=
  fun _ hI => ⟨[], trivial, hI, fun _ h => h.elim, by simp⟩

lemma GoU.imp {E : Fin 2 → Prop} {I J J' : Config → Prop} (h : GoU δ A u E I J)
    (hJ : ∀ cf, J cf → J' cf) : GoU δ A u E I J' := by
  intro cf hI
  obtain ⟨l, ok, hl, em, fr⟩ := h cf hI
  exact ⟨l, ok, hJ _ hl, em, fr⟩

/-- The Look, with unit `v`, of a robot standing at `q`: it reads colour `γ` and
position `p`, in the frame where it stands at `0` and the other robot stands at
`|p - q| / v`. -/
def unitLookU (v : ℝ) (γ : Colour) (p q : ℝ) : Event := .look γ p (v * ((p - q) / |p - q|)) q

lemma after_unitLookU {v : ℝ} (hv : v ≠ 0) (q : ℝ) (κ : Colour) (ph : Phase) (n : Colour)
    (d l : ℝ) (γ : Colour) (p : ℝ) (h : p ≠ q) :
    (Robot.mk q κ ph n d l).after A (unitLookU v γ p q) =
      ⟨q, κ, .bw, (ruleU A κ γ (|p - q| / v)).1,
        q + (p - q) * (ruleU A κ γ (|p - q| / v)).2, l⟩ := by
  have hs : p - q ≠ 0 := sub_ne_zero.mpr h
  have ha : |p - q| ≠ 0 := abs_ne_zero.mpr hs
  have h1 : (p - q) / (v * ((p - q) / |p - q|)) = |p - q| / v := by
    field_simp
  simp only [Robot.after, unitLookU, sub_self, zero_div, h1, ruleU]
  congr 1
  field_simp
  ring

lemma enabled_unitLookU {v : ℝ} (hv : v ≠ 0) (c : Config) (i : Fin 2) (γ : Colour) (p q : ℝ) :
    Enabled δ c i (unitLookU v γ p q) ↔
      (c i).phase = .look ∧ ReadableCol (c (other i)) γ ∧ ReadablePos (c (other i)) p ∧
        p - q ≠ 0 := by
  have h : v * ((p - q) / |p - q|) ≠ 0 ↔ p - q ≠ 0 := by
    rw [ne_eq, mul_eq_zero, div_eq_zero_iff, abs_eq_zero, or_self]
    simp [hv]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl h))

lemma unitFrame_unitLookU (i : Fin 2) (hu : 0 < u i) (γ : Colour) (p q : ℝ) (h : p ≠ q) :
    UnitFrame u (i, unitLookU (u i) γ p q) := by
  have hs : p - q ≠ 0 := sub_ne_zero.mpr h
  show abs (u i * ((p - q) / |p - q|)) = u i
  rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr hs), mul_one, abs_of_pos hu]

/-! ## Steps

The steps of `AnyMovesBase.lean`, for a robot that reads distances in its own unit. -/

/-- Destination of a robot of colour `c` and unit `v` at `x` that reads `c` at `p`. -/
def dstU (A : Algorithm) (v : ℝ) (c : Colour) (x p : ℝ) : ℝ :=
  x + (p - x) * lamU A c (|p - x| / v)

/-- A Look and the begin of the write. -/
lemma su_look (i : Fin 2) (hu : 0 < u i) {x : ℝ} {c n : Colour} {Q : RS} {p d : ℝ}
    (hr : Q.reads c p) (hp : p ≠ x) (hf : Q.free x) (hn : ncU A c (|p - x| / u i) = n)
    (hd : dstU A (u i) c x p = d) :
    GoU δ A u (fun _ => False) (Cf i (.idle x c) Q) (Cf i (.win x c n d) Q) := by
  subst hn hd
  rintro cf ⟨⟨h1, h2, h3⟩, hQ⟩
  obtain ⟨rc, rp⟩ := reads_col hQ hr
  have haft : (cf i).after A (unitLookU (u i) c p x) =
      ⟨x, c, .bw, ncU A c (|p - x| / u i), dstU A (u i) c x p, (cf i).land⟩ := by
    have : cf i = ⟨x, c, (cf i).phase, (cf i).ncol, (cf i).dest, (cf i).land⟩ := by
      rw [← h1, ← h2]
    rw [this, after_unitLookU hu.ne' _ _ _ _ _ _ _ _ hp]; rfl
  have e1 : exec A cf i (unitLookU (u i) c p x) i =
      ⟨x, c, .bw, ncU A c (|p - x| / u i), dstU A (u i) c x p, (cf i).land⟩ := by
    rw [exec_self, haft]
  have e2 : exec A (exec A cf i (unitLookU (u i) c p x)) i .bw i =
      ⟨x, c, .ew, ncU A c (|p - x| / u i), dstU A (u i) c x p, (cf i).land⟩ := by
    rw [exec_self, e1]; rfl
  refine ⟨[(i, unitLookU (u i) c p x), (i, .bw)], ⟨?_, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_⟩,
    fun _ h => h.elim, ?_⟩
  · rw [enabled_unitLookU hu.ne']; exact ⟨h3, rc, rp, sub_ne_zero.2 hp⟩
  · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other]; exact hQ) ?_
    rw [e1]; exact hf
  · show (exec A cf i (unitLookU (u i) c p x) i).phase = .bw
    rw [e1]
  · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other, exec_other]; exact hQ) ?_
    rw [e2]; exact hf
  · show RS.holds _ (exec A (exec A cf i (unitLookU (u i) c p x)) i .bw i)
    rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · show RS.holds _ (exec A (exec A cf i (unitLookU (u i) c p x)) i .bw (other i))
    rw [exec_other, exec_other]; exact hQ
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      unitFrame_bw, and_true]
    exact unitFrame_unitLookU _ hu _ _ _ hp

/-- The end of the write, and the take-off. -/
lemma su_off (i : Fin 2) {a : ℝ} {f g : Colour} {D : ℝ} {Q : RS} (hf : Q.free a ∨ D ≠ a) :
    GoU δ A u (fun _ => False) (Cf i (.win a f g D) Q) (Cf i (.fly a g D) Q) := by
  rintro cf ⟨⟨h1, h2, h3, h4, h5⟩, hQ⟩
  have e1 : exec A cf i .ew i = ⟨a, g, .bm, g, D, (cf i).land⟩ := by
    rw [exec_self]
    have : cf i = ⟨a, (cf i).col, (cf i).phase, g, D, (cf i).land⟩ := by rw [← h1, ← h4, ← h5]
    rw [this]; rfl
  have e2 : exec A (exec A cf i .ew) i (.bm D) i = ⟨a, g, .em, g, D, D⟩ := by
    rw [exec_self, e1]; rfl
  refine ⟨[(i, .ew), (i, .bm D)], ⟨h3, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_⟩, fun _ h => h.elim, by simp⟩
  · rcases hf with hf | hf
    · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other]; exact hQ) ?_
      rw [e1]; exact hf
    · rw [gathered_iff i, e1]
      rintro ⟨-, h, -⟩
      exact hf h
  · rw [enabled_bm, e1]
    exact ⟨rfl, min_le_right _ _, le_max_right _ _, min_le_right _ _⟩
  · rcases hf with hf | hf
    · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other, exec_other]; exact hQ) ?_
      rw [e2]; exact hf
    · rw [gathered_iff i, e2]
      rintro ⟨-, h, -⟩
      exact hf h
  · show RS.holds _ (exec A (exec A cf i .ew) i (.bm D) i)
    rw [e2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · show RS.holds _ (exec A (exec A cf i .ew) i (.bm D) (other i))
    rw [exec_other, exec_other]; exact hQ

/-- The landing. -/
lemma su_land (i : Fin 2) {a : ℝ} {g : Colour} {D : ℝ} {Q : RS} (hf : Q.free D) :
    GoU δ A u (fun r => r = i) (Cf i (.fly a g D) Q) (Cf i (.idle D g) Q) := by
  rintro cf ⟨⟨h1, h2, h3, h4⟩, hQ⟩
  have e1 : exec A cf i .em i = ⟨D, g, .look, (cf i).ncol, (cf i).dest, D⟩ := by
    rw [exec_self]
    have : cf i = ⟨(cf i).pos, g, (cf i).phase, (cf i).ncol, (cf i).dest, D⟩ := by rw [← h2, ← h4]
    rw [this]; rfl
  refine ⟨[(i, .em)], ⟨h3, ?_, trivial⟩, ⟨?_, ?_⟩, ?_, by simp⟩
  · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other]; exact hQ) ?_
    rw [e1]; exact hf
  · show RS.holds _ (exec A cf i .em i)
    rw [e1]; exact ⟨rfl, rfl, rfl⟩
  · show RS.holds _ (exec A cf i .em (other i))
    rw [exec_other]; exact hQ
  · rintro r rfl; simp

/-- The end of the write, the take-off and the landing. -/
lemma su_move (i : Fin 2) {a : ℝ} {f g : Colour} {D : ℝ} {Q : RS} (hf : Q.free a ∨ D ≠ a)
    (hf' : Q.free D) :
    GoU δ A u (fun r => r = i) (Cf i (.win a f g D) Q) (Cf i (.idle D g) Q) :=
  ((su_off i hf).trans (su_land i hf')).mono fun _ h => Or.inr h

/-- A whole cycle. -/
lemma su_cyc (i : Fin 2) (hu : 0 < u i) {x : ℝ} {c n : Colour} {Q : RS} {p d : ℝ}
    (hr : Q.reads c p) (hp : p ≠ x) (hf : Q.free x) (hf' : Q.free d)
    (hn : ncU A c (|p - x| / u i) = n) (hd : dstU A (u i) c x p = d) :
    GoU δ A u (fun r => r = i) (Cf i (.idle x c) Q) (Cf i (.idle d n) Q) :=
  ((su_look i hu hr hp hf hn hd).trans (su_move i (Or.inl hf) hf')).mono fun _ h => Or.inr h

/-! The same steps by the other robot. -/

lemma su_look' (i : Fin 2) (hu : 0 < u (other i)) {x : ℝ} {c n : Colour} {P : RS} {p d : ℝ}
    (hr : P.reads c p) (hp : p ≠ x) (hf : P.free x) (hn : ncU A c (|p - x| / u (other i)) = n)
    (hd : dstU A (u (other i)) c x p = d) :
    GoU δ A u (fun _ => False) (Cf i P (.idle x c)) (Cf i P (.win x c n d)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact su_look (other i) hu hr hp hf hn hd

lemma su_off' (i : Fin 2) {a : ℝ} {f g : Colour} {D : ℝ} {P : RS} (hf : P.free a ∨ D ≠ a) :
    GoU δ A u (fun _ => False) (Cf i P (.win a f g D)) (Cf i P (.fly a g D)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact su_off (other i) hf

lemma su_land' (i : Fin 2) {a : ℝ} {g : Colour} {D : ℝ} {P : RS} (hf : P.free D) :
    GoU δ A u (fun r => r = other i) (Cf i P (.fly a g D)) (Cf i P (.idle D g)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact su_land (other i) hf

lemma su_move' (i : Fin 2) {a : ℝ} {f g : Colour} {D : ℝ} {P : RS} (hf : P.free a ∨ D ≠ a)
    (hf' : P.free D) :
    GoU δ A u (fun r => r = other i) (Cf i P (.win a f g D)) (Cf i P (.idle D g)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact su_move (other i) hf hf'

lemma su_cyc' (i : Fin 2) (hu : 0 < u (other i)) {x : ℝ} {c n : Colour} {P : RS} {p d : ℝ}
    (hr : P.reads c p) (hp : p ≠ x) (hf : P.free x) (hf' : P.free d)
    (hn : ncU A c (|p - x| / u (other i)) = n) (hd : dstU A (u (other i)) c x p = d) :
    GoU δ A u (fun r => r = other i) (Cf i P (.idle x c)) (Cf i P (.idle d n)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact su_cyc (other i) hu hr hp hf hf' hn hd

/-! ## What every solution with a common unit satisfies -/

/-- What the round lemma uses of an algorithm. Every solution with a common unit has
these three properties (`wary_of_solves`). -/
structure Wary (A : Algorithm) : Prop where
  /-- Keep-runs end, and they contain no entry that keeps the colour and reaches. -/
  reach : ∀ c x, 0 < x → Reach A c x
  /-- At each distance some colour neither stays nor reaches. -/
  part : ∀ x, 0 < x → ∃ κ, lamU A κ x ≠ 0 ∧ lamU A κ x ≠ 1
  /-- No endless solo run comes back to its start. -/
  noReturn : ∀ p : ℝ × Colour, SoloEndless A p → ∀ n, 1 ≤ n → soloRun A p n ≠ p

lemma wary_of_solves (h : SolvesRendezvousUnitOne δ A) : Wary A := by
  have hR : ∀ c x, 0 < x → Reach A c x := by
    intro c x hx
    have hH : Halts A c x := by
      by_contra hn
      exact no_rendezvous_of_endless_simple_run hx hn h
    exact hH.reach
  refine ⟨hR, fun x hx => ?_, fun p hE n hn hret => ?_⟩
  · by_contra hn
    push_neg at hn
    refine no_rendezvous_of_stay_or_reach_at hx (fun κ => ?_) h
    by_cases h0 : lamU A κ x = 0
    · exact Or.inl h0
    · exact Or.inr (hn κ h0)
  · obtain ⟨κ, s, hs⟩ := repeat_of_return hR hE hn hret
    exact no_rendezvous_of_repeat hE hs h

/-- An entry that keeps the colour neither stays nor reaches. -/
lemma Wary.keep_ne (hA : Wary A) {c : Colour} {x : ℝ} (hx : 0 < x) (hk : ncU A c x = c) :
    lamU A c x ≠ 0 ∧ lamU A c x ≠ 1 := by
  have hR := hA.reach c x hx
  refine ⟨hR.lam_ne_zero hk, ?_⟩
  cases hR with
  | flip _ hf => exact absurd hk hf
  | keep _ _ h1 _ => exact h1

/-- Where a colour stays or reaches, the other one does neither. -/
lemma Wary.other (hA : Wary A) {c : Colour} {x : ℝ} (hx : 0 < x)
    (h : lamU A c x = 0 ∨ lamU A c x = 1) : lamU A (!c) x ≠ 0 ∧ lamU A (!c) x ≠ 1 := by
  obtain ⟨κ, h0, h1⟩ := hA.part x hx
  rcases Bool.eq_or_eq_not κ c with rfl | rfl
  · exact (h.elim h0 h1).elim
  · exact ⟨h0, h1⟩

/-! ## The closing run -/

/-- A run that comes back to its start without reaching the frozen robot never reaches
it. -/
lemma soloEndless_of_return {p : ℝ × Colour} {n : ℕ} (hn : 1 ≤ n) (h : soloRun A p n = p)
    (h0 : ∀ k, k ≤ n → (soloRun A p k).1 ≠ 0) : SoloEndless A p := by
  intro k
  have hk := soloRun_periodic h (k / n) (k % n)
  rw [Nat.mod_add_div] at hk
  rw [hk]
  exact h0 _ (Nat.mod_lt k (by omega)).le

/-- **The closing run.** A robot with colour `!c` stands next to a robot frozen in its
window, at an offset where `!c` does not reach. Running alone, it comes with colour `!c`
to another offset, or with colour `c` to an entry that flips and reaches; and it does not
reach the frozen robot before. -/
lemma Wary.closing (hA : Wary A) (c : Colour) (p : ℝ × Colour) (hp0 : p.1 ≠ 0)
    (hp2 : p.2 = !c) (h1 : lamU A (!c) |p.1| ≠ 1) :
    ∃ n, (∀ k, k ≤ n → (soloRun A p k).1 ≠ 0) ∧
      (((soloRun A p n).2 = !c ∧ (soloRun A p n).1 ≠ p.1) ∨
        ((soloRun A p n).2 = c ∧ ncU A c |(soloRun A p n).1| = !c ∧
          lamU A c |(soloRun A p n).1| = 1)) := by
  -- one step of the run, from colour `κ`
  have hstep : ∀ m κ, (soloRun A p m).2 = κ → soloRun A p (m + 1) =
      ((soloRun A p m).1 - (soloRun A p m).1 * lamU A κ |(soloRun A p m).1|,
        ncU A κ |(soloRun A p m).1|) := by
    intro m κ hκ
    rw [soloRun_succ]
    unfold soloStep len
    rw [hκ]
  have hmul : ∀ {o lam : ℝ}, o ≠ 0 → lam ≠ 1 → o - o * lam ≠ 0 := by
    intro o lam ho hl h
    have h3 : o * (1 - lam) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact ho h
    · exact hl (by linarith)
  -- along the keep-run of `c`
  have key : ∀ x, Reach A c x → ∀ m, (soloRun A p m).2 = c → |(soloRun A p m).1| = x →
      (∀ k, k ≤ m → (soloRun A p k).1 ≠ 0) →
      ∃ n, (∀ k, k ≤ n → (soloRun A p k).1 ≠ 0) ∧
        (((soloRun A p n).2 = !c ∧ (soloRun A p n).1 ≠ p.1) ∨
          ((soloRun A p n).2 = c ∧ ncU A c |(soloRun A p n).1| = !c ∧
            lamU A c |(soloRun A p n).1| = 1)) := by
    intro x hx
    induction hx with
    | flip x hf =>
      intro m hc hx h0
      have hfl : ncU A c |(soloRun A p m).1| = !c := by rw [hx]; exact bool_eq_not_of_ne hf
      by_cases hl : lamU A c |(soloRun A p m).1| = 1
      · exact ⟨m, h0, Or.inr ⟨hc, hfl, hl⟩⟩
      · have hs := hstep m c hc
        rw [hfl] at hs
        have hne := hmul (h0 m le_rfl) hl
        have h0' : ∀ k, k ≤ m + 1 → (soloRun A p k).1 ≠ 0 := by
          intro k hk
          rcases Nat.lt_or_ge k (m + 1) with h | h
          · exact h0 k (by omega)
          · have hkm : k = m + 1 := by omega
            rw [hkm, hs]; exact hne
        by_cases hb : (soloRun A p m).1 - (soloRun A p m).1 * lamU A c |(soloRun A p m).1| = p.1
        · exfalso
          have hret : soloRun A p (m + 1) = p := by rw [hs, hb, ← hp2]
          exact hA.noReturn p (soloEndless_of_return (by omega) hret h0') (m + 1) (by omega) hret
        · exact ⟨m + 1, h0', Or.inl ⟨by rw [hs], by rw [hs]; exact hb⟩⟩
    | keep x hk hl _ ih =>
      intro m hc hx h0
      have hs := hstep m c hc
      rw [hx, hk] at hs
      have hne : (soloRun A p m).1 - (soloRun A p m).1 * lamU A c x ≠ 0 := hmul (h0 m le_rfl) hl
      refine ih (m + 1) (by rw [hs]) ?_ ?_
      · rw [hs]
        show |(soloRun A p m).1 - (soloRun A p m).1 * lamU A c x| = |1 - lamU A c x| * x
        rw [show (soloRun A p m).1 - (soloRun A p m).1 * lamU A c x =
          (1 - lamU A c x) * (soloRun A p m).1 by ring, abs_mul, hx]
      · intro k hk'
        rcases Nat.lt_or_ge k (m + 1) with h | h
        · exact h0 k (by omega)
        · have hkm : k = m + 1 := by omega
          rw [hkm, hs]; exact hne
  -- the first step
  have hs : soloRun A p 1 = (p.1 - p.1 * lamU A (!c) |p.1|, ncU A (!c) |p.1|) := hstep 0 (!c) hp2
  have hne : p.1 - p.1 * lamU A (!c) |p.1| ≠ 0 := hmul hp0 h1
  have h0 : ∀ k, k ≤ 1 → (soloRun A p k).1 ≠ 0 := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · exact hp0
    · rw [hs]; exact hne
  by_cases hk : ncU A (!c) |p.1| = !c
  · have hl0 := (hA.keep_ne (abs_pos.2 hp0) hk).1
    refine ⟨1, h0, Or.inl ⟨by rw [hs]; exact hk, ?_⟩⟩
    rw [hs]
    intro h
    have h3 : p.1 * lamU A (!c) |p.1| = 0 := by
      have h' : p.1 - p.1 * lamU A (!c) |p.1| = p.1 := h
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hp0 h
    · exact hl0 h
  · have hc : ncU A (!c) |p.1| = c := by
      have h' := bool_eq_not_of_ne hk
      rwa [Bool.not_not] at h'
    exact key _ (hA.reach c _ (abs_pos.2 hne)) 1 (by rw [hs]; exact hc) (by rw [hs]) h0

/-- The reading of a robot of unit `v` at offset `v * o` from the robot that it reads. -/
lemma read_off {v σ t o : ℝ} (hv : 0 < v) (hσ : σ = 1 ∨ σ = -1) :
    |t - (t + σ * (v * o))| / v = |o| := by
  have hv' := hv.ne'
  rw [sig_abs hσ, abs_mul, abs_of_pos hv]
  field_simp

/-- A robot runs next to the frozen one, reading the distances in its own unit: the
offsets of its solo run are counted in that unit. -/
lemma soloRunU_go (i : Fin 2) (hu : 0 < u i) {Q : RS} {t σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hr : ∀ κ, Q.reads κ t) (hf : ∀ x, x ≠ t → Q.free x) (p : ℝ × Colour) :
    ∀ n, (∀ k, k ≤ n → (soloRun A p k).1 ≠ 0) →
    GoU δ A u (fun _ => False) (Cf i (.idle (t + σ * (u i * p.1)) p.2) Q)
      (Cf i (.idle (t + σ * (u i * (soloRun A p n).1)) (soloRun A p n).2) Q) := by
  intro n
  induction n with
  | zero => exact fun _ => GoU.refl _
  | succ n ih =>
    intro h
    have h1 := h n (by omega)
    have h2 := h (n + 1) le_rfl
    have e1 : t + σ * (u i * (soloRun A p n).1) ≠ t := sig_ne_self hσ (mul_ne_zero hu.ne' h1)
    have e2 : t + σ * (u i * (soloRun A p (n + 1)).1) ≠ t :=
      sig_ne_self hσ (mul_ne_zero hu.ne' h2)
    refine ((ih fun k hk => h k (by omega)).trans (E' := fun _ => False)
      ((su_cyc i hu (Q := Q) (p := t) (hr _) e1.symm (hf _ e1) (hf _ e2) ?_ ?_).mono
        fun _ h => h.elim)).mono fun _ h => h.elim
    · rw [read_off hu hσ, soloRun_succ]; rfl
    · rw [soloRun_succ]
      unfold dstU soloStep len
      rw [read_off hu hσ]
      ring

/-! ## The passages -/

/-- Both robots are idle with one colour, at different points. -/
def Idle2 (cf : Config) : Prop :=
  ∃ (c : Colour) (x y : ℝ), x ≠ y ∧ Cf 0 (.idle x c) (.idle y c) cf

lemma Idle2.of_cf {i : Fin 2} {c : Colour} {x y : ℝ} {cf : Config} (hxy : x ≠ y)
    (h : Cf i (.idle x c) (.idle y c) cf) : Idle2 cf := by
  rcases eq_or_other 0 i with rfl | rfl
  · exact ⟨c, x, y, hxy, h⟩
  · rw [Cf_swap, other_other] at h
    exact ⟨c, y, x, hxy.symm, h⟩

/-- A robot whose entry keeps the colour completes a cycle alone, and does not land on
the other one. -/
lemma keep_go (hA : Wary A) (hu : ∀ i, 0 < u i) (i : Fin 2) {c : Colour} {x y : ℝ}
    (hxy : x ≠ y) (hk : ncU A c (|y - x| / u i) = c) :
    GoU δ A u (fun r => r = i) (Cf i (.idle x c) (.idle y c))
      (Cf i (.idle (dstU A (u i) c x y) c) (.idle y c)) ∧ dstU A (u i) c x y ≠ y := by
  have hd : 0 < |y - x| / u i := div_pos (abs_pos.2 (sub_ne_zero.2 hxy.symm)) (hu i)
  have h1 := (hA.keep_ne hd hk).2
  have hne : dstU A (u i) c x y ≠ y := by
    unfold dstU
    intro h
    have h3 : (y - x) * (lamU A c (|y - x| / u i) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hxy (by linarith)
    · exact h1 (by linarith)
  exact ⟨su_cyc i (hu i) (Q := .idle y c) (p := y) ⟨rfl, rfl⟩ hxy.symm hxy hne hk rfl, hne⟩

/-- Both entries flip and head for different points: both robots Look, and move. -/
lemma flip_go (hu : ∀ i, 0 < u i) (i : Fin 2) {c : Colour} {x y dx dy : ℝ} (hxy : x ≠ y)
    (hfi : ncU A c (|y - x| / u i) = !c) (hdi : dstU A (u i) c x y = dx)
    (hfo : ncU A c (|x - y| / u (other i)) = !c) (hdo : dstU A (u (other i)) c y x = dy)
    (hne : dx ≠ dy) :
    GoU δ A u (fun _ => True) (Cf i (.idle x c) (.idle y c)) Idle2 := by
  have g1 : GoU δ A u (fun _ => False) (Cf i (.idle x c) (.idle y c))
      (Cf i (.win x c (!c) dx) (.idle y c)) :=
    su_look i (hu i) (Q := .idle y c) (p := y) ⟨rfl, rfl⟩ hxy.symm hxy hfi hdi
  have g2 : GoU δ A u (fun _ => False) (Cf i (.win x c (!c) dx) (.idle y c))
      (Cf i (.win x c (!c) dx) (.win y c (!c) dy)) :=
    su_look' i (hu _) (P := .win x c (!c) dx) (p := x) ⟨Or.inl rfl, rfl⟩ hxy
      (Or.inl hxy.symm) hfo hdo
  have hfree : dx ≠ y ∨ dy ≠ y := by
    by_cases h : dx = y
    · exact Or.inr fun h' => hne (h.trans h'.symm)
    · exact Or.inl h
  have g3 : GoU δ A u (fun r => r = i) (Cf i (.win x c (!c) dx) (.win y c (!c) dy))
      (Cf i (.idle dx (!c)) (.win y c (!c) dy)) :=
    su_move i (Q := .win y c (!c) dy) (Or.inl (Or.inl hxy)) hfree
  have g4 : GoU δ A u (fun r => r = other i) (Cf i (.idle dx (!c)) (.win y c (!c) dy))
      (Cf i (.idle dx (!c)) (.idle dy (!c))) :=
    su_move' i (P := .idle dx (!c)) (hfree.imp Ne.symm id) hne.symm
  refine ((g1.trans (g2.trans (g3.trans g4))).mono (E' := fun _ => True) fun r _ => ?_).imp
    fun cf h => Idle2.of_cf hne h
  rcases eq_or_other i r with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The closing passage.** Both robots are idle with colour `c`; both entries flip and
head for one point `m`, which is not the place `y` of the other robot; and robot `i`,
once at `m` with the new colour, does not head exactly for `y`. Then both robots complete
a move and are idle again with the new colour, at different points: the other robot
waits in its write window while robot `i` goes to `m` and runs on alone, and it completes
its move as soon as robot `i` has the new colour away from `m`; if robot `i`, with the
old colour, heads exactly for it, robot `i` Looks, the other robot completes its move,
and robot `i` completes its own. -/
lemma closing_go (hA : Wary A) (hu : ∀ i, 0 < u i) (i : Fin 2) {c : Colour} {x y m : ℝ}
    (hxy : x ≠ y) (hmy : m ≠ y)
    (hfi : ncU A c (|y - x| / u i) = !c) (hdi : dstU A (u i) c x y = m)
    (hfo : ncU A c (|x - y| / u (other i)) = !c) (hdo : dstU A (u (other i)) c y x = m)
    (hcr : lamU A (!c) (|y - m| / u i) ≠ 1) :
    GoU δ A u (fun _ => True) (Cf i (.idle x c) (.idle y c)) Idle2 := by
  have hv := hu i
  have hv' := hv.ne'
  have g1 : GoU δ A u (fun _ => False) (Cf i (.idle x c) (.idle y c))
      (Cf i (.idle x c) (.win y c (!c) m)) :=
    su_look' i (hu _) (P := .idle x c) (p := x) ⟨rfl, rfl⟩ hxy (Ne.symm hxy) hfo hdo
  have g2 : GoU δ A u (fun r => r = i) (Cf i (.idle x c) (.win y c (!c) m))
      (Cf i (.idle m (!c)) (.win y c (!c) m)) :=
    su_cyc i hv (Q := .win y c (!c) m) (p := y) ⟨Or.inl rfl, rfl⟩ hxy.symm (Or.inl hxy)
      (Or.inl hmy) hfi hdi
  obtain ⟨σ, hσ, hm, -⟩ := exists_sig y m
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = |y - m| / u i := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos (abs_pos.2 (sub_ne_zero.2 hmy.symm)) hv
  have hmβ : y + σ * (u i * β) = m := by
    have e : u i * β = |y - m| := by rw [hβ]; field_simp
    rw [e]; exact hm.symm
  rw [← hβ] at hcr
  obtain ⟨n, h0, hcase⟩ := hA.closing c (β, !c) hβ0.ne' rfl
    (by show lamU A (!c) |β| ≠ 1; rwa [abs_of_pos hβ0])
  have hrun : GoU δ A u (fun _ => False) (Cf i (.idle (y + σ * (u i * β)) (!c)) (.win y c (!c) m))
      (Cf i (.idle (y + σ * (u i * (soloRun A (β, !c) n).1)) (soloRun A (β, !c) n).2)
        (.win y c (!c) m)) :=
    soloRunU_go (δ := δ) (A := A) (u := u) i hv (Q := .win y c (!c) m) (t := y) hσ
      (fun κ => ⟨Bool.eq_or_eq_not κ c, rfl⟩) (fun _ h => Or.inl h) (β, !c) n h0
  rw [hmβ] at hrun
  have ho0 : (soloRun A (β, !c) n).1 ≠ 0 := h0 n le_rfl
  have hqy : y + σ * (u i * (soloRun A (β, !c) n).1) ≠ y :=
    sig_ne_self hσ (mul_ne_zero hv' ho0)
  rcases hcase with ⟨hcol, hoff⟩ | ⟨hcol, hfl, hl⟩
  · -- robot `i` has the new colour away from `m`: the other robot completes its move
    have hqm : y + σ * (u i * β) ≠ y + σ * (u i * (soloRun A (β, !c) n).1) :=
      sig_ne hσ fun h => hoff (mul_left_cancel₀ hv' h).symm
    rw [hmβ] at hqm
    rw [hcol] at hrun
    have g3 : GoU δ A u (fun r => r = other i)
        (Cf i (.idle (y + σ * (u i * (soloRun A (β, !c) n).1)) (!c)) (.win y c (!c) m))
        (Cf i (.idle (y + σ * (u i * (soloRun A (β, !c) n).1)) (!c)) (.idle m (!c))) :=
      su_move' i (P := .idle (y + σ * (u i * (soloRun A (β, !c) n).1)) (!c)) (Or.inr hmy) hqm
    refine ((g1.trans (g2.trans (hrun.trans g3))).mono (E' := fun _ => True) fun r _ => ?_).imp
      fun cf h => Idle2.of_cf hqm.symm h
    rcases eq_or_other i r with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · -- robot `i`, with the old colour, heads exactly for the other robot
    have hrd : |y - (y + σ * (u i * (soloRun A (β, !c) n).1))| / u i =
        |(soloRun A (β, !c) n).1| := read_off hv hσ
    rw [hcol] at hrun
    have g3 : GoU δ A u (fun _ => False)
        (Cf i (.idle (y + σ * (u i * (soloRun A (β, !c) n).1)) c) (.win y c (!c) m))
        (Cf i (.win (y + σ * (u i * (soloRun A (β, !c) n).1)) c (!c) y) (.win y c (!c) m)) :=
      su_look i hv (Q := .win y c (!c) m) (p := y) ⟨Or.inl rfl, rfl⟩ hqy.symm (Or.inl hqy)
        (by rw [hrd]; exact hfl) (by unfold dstU; rw [hrd, hl]; ring)
    have g4 : GoU δ A u (fun r => r = other i)
        (Cf i (.win (y + σ * (u i * (soloRun A (β, !c) n).1)) c (!c) y) (.win y c (!c) m))
        (Cf i (.win (y + σ * (u i * (soloRun A (β, !c) n).1)) c (!c) y) (.idle m (!c))) :=
      su_move' i (P := .win (y + σ * (u i * (soloRun A (β, !c) n).1)) c (!c) y) (Or.inr hmy)
        (Or.inr hqy.symm)
    have g5 : GoU δ A u (fun r => r = i)
        (Cf i (.win (y + σ * (u i * (soloRun A (β, !c) n).1)) c (!c) y) (.idle m (!c)))
        (Cf i (.idle y (!c)) (.idle m (!c))) :=
      su_move i (Q := .idle m (!c)) (Or.inr hqy.symm) hmy.symm
    refine ((g1.trans (g2.trans (hrun.trans (g3.trans (g4.trans g5))))).mono
      (E' := fun _ => True) fun r _ => ?_).imp fun cf h => Idle2.of_cf hmy.symm h
    rcases eq_or_other i r with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- **The flight passage.** Both robots are idle with colour `c`, and both entries flip
and head for one point `m`, which is not the place `y` of the other robot. Robot `i` goes
to `m` first. If the new colour keeps itself at some distance `t` shorter than the way of
the other robot, robot `i` reads that robot in flight at distance `t`, keeps its colour and
steps off `m`; the other robot lands, and both are idle with the new colour, at different
points. -/
lemma flight_go (hA : Wary A) (hu : ∀ i, 0 < u i) (i : Fin 2) {c : Colour} {x y m t : ℝ}
    (hxy : x ≠ y) (hmy : m ≠ y)
    (hfi : ncU A c (|y - x| / u i) = !c) (hdi : dstU A (u i) c x y = m)
    (hfo : ncU A c (|x - y| / u (other i)) = !c) (hdo : dstU A (u (other i)) c y x = m)
    (ht0 : 0 < t) (ht : t < |y - m|) (hk : ncU A (!c) (t / u i) = !c) :
    GoU δ A u (fun _ => True) (Cf i (.idle x c) (.idle y c)) Idle2 := by
  have hv := hu i
  have hym : 0 < |y - m| := abs_pos.2 (sub_ne_zero.2 hmy.symm)
  -- the point of the flight at distance `t` from `m`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t / |y - m| := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos ht0 hym
  have hs1 : s < 1 := by rw [hs]; exact (div_lt_one hym).2 ht
  have hym' := hym.ne'
  have hst : s * |y - m| = t := by rw [hs]; field_simp
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = m + s * (y - m) := ⟨_, rfl⟩
  have hpm : |p - m| = t := by
    rw [hp, show m + s * (y - m) - m = s * (y - m) by ring, abs_mul, abs_of_pos hs0, hst]
  have hpne : p ≠ m := by
    intro h
    rw [h, sub_self, abs_zero] at hpm
    exact ht0.ne hpm
  have hbetween : min y m ≤ p ∧ p ≤ max y m := by
    rcases le_total y m with h | h
    · have h1 : 0 ≤ s * (m - y) := mul_nonneg hs0.le (sub_nonneg.2 h)
      have h2 : 0 ≤ (1 - s) * (m - y) := mul_nonneg (by linarith) (sub_nonneg.2 h)
      rw [min_eq_left h, max_eq_right h, hp]
      constructor <;> nlinarith
    · have h1 : 0 ≤ s * (y - m) := mul_nonneg hs0.le (sub_nonneg.2 h)
      have h2 : 0 ≤ (1 - s) * (y - m) := mul_nonneg (by linarith) (sub_nonneg.2 h)
      rw [min_eq_right h, max_eq_left h, hp]
      constructor <;> nlinarith
  -- where robot `i` heads on reading the flight there
  have hl := hA.keep_ne (div_pos ht0 hv) hk
  have hD : dstU A (u i) (!c) m p ≠ m := by
    unfold dstU
    intro h
    have h3 : (p - m) * lamU A (!c) (|p - m| / u i) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hpne (by linarith)
    · rw [hpm] at h; exact hl.1 h
  have g1 : GoU δ A u (fun _ => False) (Cf i (.idle x c) (.idle y c))
      (Cf i (.idle x c) (.win y c (!c) m)) :=
    su_look' i (hu _) (P := .idle x c) (p := x) ⟨rfl, rfl⟩ hxy (Ne.symm hxy) hfo hdo
  have g2 : GoU δ A u (fun r => r = i) (Cf i (.idle x c) (.win y c (!c) m))
      (Cf i (.idle m (!c)) (.win y c (!c) m)) :=
    su_cyc i hv (Q := .win y c (!c) m) (p := y) ⟨Or.inl rfl, rfl⟩ hxy.symm (Or.inl hxy)
      (Or.inl hmy) hfi hdi
  have g3 : GoU δ A u (fun _ => False) (Cf i (.idle m (!c)) (.win y c (!c) m))
      (Cf i (.idle m (!c)) (.fly y (!c) m)) :=
    su_off' i (P := .idle m (!c)) (Or.inr hmy)
  have g4 : GoU δ A u (fun _ => False) (Cf i (.idle m (!c)) (.fly y (!c) m))
      (Cf i (.win m (!c) (!c) (dstU A (u i) (!c) m p)) (.fly y (!c) m)) :=
    su_look i hv (Q := .fly y (!c) m) (p := p) ⟨rfl, hbetween⟩ hpne (Or.inl hmy)
      (by rw [hpm]; exact hk) rfl
  have g5 : GoU δ A u (fun r => r = other i)
      (Cf i (.win m (!c) (!c) (dstU A (u i) (!c) m p)) (.fly y (!c) m))
      (Cf i (.win m (!c) (!c) (dstU A (u i) (!c) m p)) (.idle m (!c))) :=
    su_land' i (P := .win m (!c) (!c) (dstU A (u i) (!c) m p)) (Or.inr hD)
  have g6 : GoU δ A u (fun r => r = i)
      (Cf i (.win m (!c) (!c) (dstU A (u i) (!c) m p)) (.idle m (!c)))
      (Cf i (.idle (dstU A (u i) (!c) m p) (!c)) (.idle m (!c))) :=
    su_move i (Q := .idle m (!c)) (Or.inr hD) hD
  refine ((g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g6))))).mono
    (E' := fun _ => True) fun r _ => ?_).imp fun cf h => Idle2.of_cf hD h
  rcases eq_or_other i r with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-! ## Locked meetings -/

/-- A locked meeting at distance `d`, seen from robot `i`: with colour `c`, both robots
change colour and head for one point, where neither of them stands; each of them, standing
at that point with the new colour, heads exactly for the place that the other one left;
and the new colour flips at every shorter distance that this robot can read. Robot `i`
reads the distance `d` as `d / u i`. -/
def LockedAt (A : Algorithm) (u : Fin 2 → ℝ) (i : Fin 2) (c : Colour) (d : ℝ) : Prop :=
  ncU A c (d / u i) = !c ∧ ncU A c (d / u (other i)) = !c ∧
    lamU A c (d / u i) + lamU A c (d / u (other i)) = 1 ∧
    lamU A c (d / u i) ≠ 0 ∧ lamU A c (d / u i) ≠ 1 ∧
    lamU A (!c) (|lamU A c (d / u (other i))| * d / u i) = 1 ∧
    lamU A (!c) (|lamU A c (d / u i)| * d / u (other i)) = 1 ∧
    (∀ r, 0 < r → r < |lamU A c (d / u (other i))| * d / u i → ncU A (!c) r = c) ∧
    (∀ r, 0 < r → r < |lamU A c (d / u i)| * d / u (other i) → ncU A (!c) r = c)

/-- A locked meeting at distance `d`, for the colour `c` and the units `u`. -/
def Locked (A : Algorithm) (u : Fin 2 → ℝ) (c : Colour) (d : ℝ) : Prop := LockedAt A u 0 c d

lemma LockedAt.swap {i : Fin 2} {c : Colour} {d : ℝ} (h : LockedAt A u i c d) :
    LockedAt A u (other i) c d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [other_other]; exact h1
  · rw [other_other]; linarith
  · intro h; exact h5 (by linarith)
  · intro h; exact h4 (by linarith)
  · rw [other_other]; exact h7
  · rw [other_other]; exact h6
  · rw [other_other]; exact h9
  · rw [other_other]; exact h8

lemma lockedAt_iff (i : Fin 2) {c : Colour} {d : ℝ} : LockedAt A u i c d ↔ Locked A u c d := by
  rcases eq_or_other 0 i with rfl | rfl
  · exact Iff.rfl
  · refine ⟨fun h => ?_, fun h => LockedAt.swap h⟩
    have h' := h.swap
    rw [other_other] at h'
    exact h'

/-- With one unit, a locked meeting is a locked halving: the colour `c` flips and halves
at `d`, and the other colour reaches at `d / 2` and flips at every shorter distance. -/
lemma locked_one_iff {c : Colour} {d : ℝ} :
    Locked A (fun _ => 1) c d ↔
      ncU A c d = !c ∧ lamU A c d = 1 / 2 ∧ lamU A (!c) (d / 2) = 1 ∧
        ∀ r, 0 < r → r < d / 2 → ncU A (!c) r = c := by
  have e : |(1 / 2 : ℝ)| * d = d / 2 := by
    rw [abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]; ring
  unfold Locked LockedAt
  simp only [div_one]
  constructor
  · rintro ⟨h1, -, h3, -, -, h6, -, h8, -⟩
    have hl : lamU A c d = 1 / 2 := by linarith
    rw [hl, e] at h6 h8
    exact ⟨h1, hl, h6, h8⟩
  · rintro ⟨h1, hl, h6, h8⟩
    refine ⟨h1, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hl]; norm_num
    · rw [hl]; norm_num
    · rw [hl]; norm_num
    · rw [hl, e]; exact h6
    · rw [hl, e]; exact h6
    · rw [hl, e]; exact h8
    · rw [hl, e]; exact h8

/-- Both entries flip: both robots complete a move and are idle again with one colour, at
different points, unless the meeting is locked. -/
lemma flips_go (hA : Wary A) (hu : ∀ i, 0 < u i) (i : Fin 2) {c : Colour} {x y : ℝ}
    (hxy : x ≠ y) (hfi : ncU A c (|y - x| / u i) = !c)
    (hfo : ncU A c (|y - x| / u (other i)) = !c) (hL : ¬ LockedAt A u i c |y - x|) :
    GoU δ A u (fun _ => True) (Cf i (.idle x c) (.idle y c)) Idle2 := by
  have hv := hu i
  have hd : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hxy.symm)
  have hxy' : |x - y| = |y - x| := abs_sub_comm x y
  have hfo' : ncU A c (|x - y| / u (other i)) = !c := by rw [hxy']; exact hfo
  have hdx : dstU A (u i) c x y = x + (y - x) * lamU A c (|y - x| / u i) := rfl
  have hdy : dstU A (u (other i)) c y x = y + (x - y) * lamU A c (|y - x| / u (other i)) := by
    unfold dstU; rw [hxy']
  -- names for the two fractions
  obtain ⟨li, hli⟩ : ∃ li : ℝ, lamU A c (|y - x| / u i) = li := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lamU A c (|y - x| / u (other i)) = lo := ⟨_, rfl⟩
  rw [hli] at hdx
  rw [hlo] at hdy
  have hLock : li + lo = 1 → li ≠ 0 → li ≠ 1 → lamU A (!c) (|lo| * |y - x| / u i) = 1 →
      lamU A (!c) (|li| * |y - x| / u (other i)) = 1 →
      (∀ r, 0 < r → r < |lo| * |y - x| / u i → ncU A (!c) r = c) →
      (∀ r, 0 < r → r < |li| * |y - x| / u (other i) → ncU A (!c) r = c) → False := by
    intro h3 h4 h5 h6 h7 h8 h9
    refine hL ⟨hfi, hfo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hli, hlo]; exact h3
    · rw [hli]; exact h4
    · rw [hli]; exact h5
    · rw [hlo]; exact h6
    · rw [hli]; exact h7
    · rw [hlo]; exact h8
    · rw [hli]; exact h9
  by_cases hne : x + (y - x) * li = y + (x - y) * lo
  · have hsum : li + lo = 1 := by
      have h3 : (y - x) * (li + lo - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd (by linarith) hxy
      · linarith
    by_cases hmy : x + (y - x) * li = y
    · -- robot `i` reaches the other one, which flips in place: the other one runs
      have hl1 : li = 1 := by
        have h3 : (y - x) * (li - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact absurd (by linarith) hxy
        · linarith
      have hl0 : lo = 0 := by linarith
      have hcr : lamU A (!c) (|y - x| / u (other i)) ≠ 1 :=
        (hA.other (div_pos hd (hu _)) (Or.inl (hlo.trans hl0))).2
      rw [Cf_swap i]
      refine closing_go hA hu (other i) (m := y + (x - y) * lo) hxy.symm ?_ hfo' hdy
        (by rw [other_other]; exact hfi) (by rw [other_other, hdx]; exact hne) ?_
      · rw [hl0, mul_zero, add_zero]; exact hxy.symm
      · rw [hl0, mul_zero, add_zero, hxy']; exact hcr
    · by_cases hmx : x + (y - x) * li = x
      · -- robot `i` flips in place and the other one reaches it: robot `i` runs
        have hl0 : li = 0 := by
          have h3 : (y - x) * li = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h | h
          · exact absurd (by linarith) hxy
          · exact h
        have hcr : lamU A (!c) (|y - x| / u i) ≠ 1 :=
          (hA.other (div_pos hd (hu _)) (Or.inl (hli.trans hl0))).2
        refine closing_go hA hu i (m := x + (y - x) * li) hxy hmy hfi hdx hfo'
          (hdy.trans hne.symm) ?_
        rw [hl0, mul_zero, add_zero]; exact hcr
      · -- a meeting away from both places
        have hl0 : li ≠ 0 := fun h => hmx (by rw [h]; ring)
        have hl1 : li ≠ 1 := fun h => hmy (by rw [h]; ring)
        have ei : y - (x + (y - x) * li) = lo * (y - x) := by
          have hlo' : lo = 1 - li := by linarith
          rw [hlo']; ring
        have eo : x - (x + (y - x) * li) = -(li * (y - x)) := by ring
        by_cases hc1 : lamU A (!c) (|lo| * |y - x| / u i) = 1
        · by_cases hc2 : lamU A (!c) (|li| * |y - x| / u (other i)) = 1
          · by_cases hz1 : ∀ r, 0 < r → r < |lo| * |y - x| / u i → ncU A (!c) r = c
            · by_cases hz2 : ∀ r, 0 < r → r < |li| * |y - x| / u (other i) → ncU A (!c) r = c
              · exact (hLock hsum hl0 hl1 hc1 hc2 hz1 hz2).elim
              · -- the new colour keeps below the cross distance of the other robot, which
                -- goes to `m` first and reads robot `i` in flight
                push_neg at hz2
                obtain ⟨r, hr0, hr, hrk⟩ := hz2
                have hvo := hu (other i)
                rw [Cf_swap i]
                refine flight_go hA hu (other i) (m := y + (x - y) * lo) (t := r * u (other i))
                  hxy.symm ?_ hfo' hdy (by rw [other_other]; exact hfi)
                  (by rw [other_other, hdx]; exact hne) (mul_pos hr0 hvo) ?_ ?_
                · rw [← hne]; exact hmx
                · rw [← hne, eo, abs_neg, abs_mul]
                  exact (lt_div_iff₀ hvo).1 hr
                · rw [mul_div_assoc, div_self hvo.ne', mul_one]
                  exact bool_eq_not_of_ne hrk
            · -- the same for robot `i`
              push_neg at hz1
              obtain ⟨r, hr0, hr, hrk⟩ := hz1
              refine flight_go hA hu i (m := x + (y - x) * li) (t := r * u i) hxy hmy hfi hdx
                hfo' (hdy.trans hne.symm) (mul_pos hr0 hv) ?_ ?_
              · rw [ei, abs_mul]
                exact (lt_div_iff₀ hv).1 hr
              · rw [mul_div_assoc, div_self hv.ne', mul_one]
                exact bool_eq_not_of_ne hrk
          · -- the other robot runs
            rw [Cf_swap i]
            refine closing_go hA hu (other i) (m := y + (x - y) * lo) hxy.symm ?_ hfo' hdy
              (by rw [other_other]; exact hfi) (by rw [other_other, hdx]; exact hne) ?_
            · rw [← hne]; exact hmx
            · rw [← hne, eo, abs_neg, abs_mul]
              exact hc2
        · -- robot `i` runs
          refine closing_go hA hu i (m := x + (y - x) * li) hxy hmy hfi hdx hfo'
            (hdy.trans hne.symm) ?_
          rw [ei, abs_mul]
          exact hc1
  · exact flip_go hu i hxy hfi hdx hfo' hdy hne

/-! ## The round lemma -/

/-- **The round lemma.** Let the robots have any units, and let both be idle with one
colour, at different points. Unless this is a locked meeting, the adversary lets a robot
complete a move and comes back to such a state. -/
theorem round_or_locked (hA : Wary A) (hu : ∀ i, 0 < u i) {c : Colour} {x y : ℝ} (hxy : x ≠ y) :
    Locked A u c |y - x| ∨
      ∃ r : Fin 2, GoU δ A u (fun r' => r' = r) (Cf 0 (.idle x c) (.idle y c)) Idle2 := by
  by_cases hL : Locked A u c |y - x|
  · exact Or.inl hL
  right
  by_cases hk0 : ncU A c (|y - x| / u 0) = c
  · obtain ⟨g, hne⟩ := keep_go (δ := δ) hA hu 0 hxy hk0
    exact ⟨0, g.imp fun cf h => Idle2.of_cf hne h⟩
  by_cases hk1 : ncU A c (|y - x| / u (other 0)) = c
  · have hk1' : ncU A c (|x - y| / u (other 0)) = c := by rw [abs_sub_comm]; exact hk1
    obtain ⟨g, hne⟩ := keep_go (δ := δ) hA hu (other 0) hxy.symm hk1'
    refine ⟨other 0, ?_⟩
    rw [Cf_swap 0]
    exact g.imp fun cf h => Idle2.of_cf hne h
  · exact ⟨0, (flips_go (δ := δ) hA hu 0 hxy (bool_eq_not_of_ne hk0) (bool_eq_not_of_ne hk1)
      hL).mono fun _ _ => trivial⟩

/-- No locked meeting can be reached from `cf` by Looks with the units `u`. -/
def NoLock (δ : ℝ) (A : Algorithm) (u : Fin 2 → ℝ) (cf : Config) : Prop :=
  ∀ l : Seg, SegOK δ A cf l → (∀ e ∈ l, UnitFrame u e) → ∀ (c : Colour) (x y : ℝ), x ≠ y →
    Cf 0 (.idle x c) (.idle y c) (segEnd A cf l) → ¬ Locked A u c |y - x|

lemma NoLock.seg {cf : Config} (h : NoLock δ A u cf) {l : Seg} (ok : SegOK δ A cf l)
    (fr : ∀ e ∈ l, UnitFrame u e) : NoLock δ A u (segEnd A cf l) := by
  intro l' ok' fr' c x y hxy hcf
  refine h (l ++ l') ((SegOK_append _ _ _).2 ⟨ok, ok'⟩) (fun e he => ?_) c x y hxy
    (by rw [segEnd_append]; exact hcf)
  rcases List.mem_append.1 he with h | h
  exacts [fr e h, fr' e h]

lemma NoLock.here {cf : Config} (h : NoLock δ A u cf) (i : Fin 2) {c : Colour} {x y : ℝ}
    (hxy : x ≠ y) (hcf : Cf i (.idle x c) (.idle y c) cf) : ¬ LockedAt A u i c |y - x| := by
  rcases eq_or_other 0 i with rfl | rfl
  · exact h [] trivial (by simp) c x y hxy hcf
  · intro hL
    rw [Cf_swap, other_other] at hcf
    have h2 := hL.swap
    rw [other_other, abs_sub_comm] at h2
    exact h [] trivial (by simp) c y x hxy.symm hcf h2

/-- **The round lemma, for a prescribed robot.** From both robots idle with one colour,
at different points, the adversary lets the robot `r` complete a move and comes back to
such a state, as long as no locked meeting shows up. The proof follows the keep-run of
the other robot: as long as its entry keeps the colour while that of `r` flips, it moves
alone. -/
lemma round_step (hA : Wary A) (hu : ∀ i, 0 < u i) (r : Fin 2) (c : Colour) :
    ∀ z, Reach A c z → ∀ (x y : ℝ), x ≠ y → |y - x| / u (other r) = z → ∀ cf,
      Cf r (.idle x c) (.idle y c) cf → NoLock δ A u cf →
      ∃ l : Seg, SegOK δ A cf l ∧ Idle2 (segEnd A cf l) ∧ (r, Event.em) ∈ l ∧
        ∀ e ∈ l, UnitFrame u e := by
  -- robot `r` keeps: it moves alone
  have hkeep : ∀ (x y : ℝ), x ≠ y → ncU A c (|y - x| / u r) = c → ∀ cf,
      Cf r (.idle x c) (.idle y c) cf →
      ∃ l : Seg, SegOK δ A cf l ∧ Idle2 (segEnd A cf l) ∧ (r, Event.em) ∈ l ∧
        ∀ e ∈ l, UnitFrame u e := by
    intro x y hxy hk cf hcf
    obtain ⟨g, hne⟩ := keep_go (δ := δ) hA hu r hxy hk
    obtain ⟨l, ok, hl, em, fr⟩ := g cf hcf
    exact ⟨l, ok, Idle2.of_cf hne hl, em r rfl, fr⟩
  intro z hz
  induction hz with
  | flip z hf =>
    intro x y hxy hzd cf hcf hN
    by_cases hk : ncU A c (|y - x| / u r) = c
    · exact hkeep x y hxy hk cf hcf
    · have hfo : ncU A c (|y - x| / u (other r)) = !c := by
        rw [hzd]; exact bool_eq_not_of_ne hf
      obtain ⟨l, ok, hl, em, fr⟩ :=
        flips_go (δ := δ) hA hu r hxy (bool_eq_not_of_ne hk) hfo (hN.here r hxy hcf) cf hcf
      exact ⟨l, ok, hl, em r trivial, fr⟩
  | keep z hk _ _ ih =>
    intro x y hxy hzd cf hcf hN
    by_cases hkr : ncU A c (|y - x| / u r) = c
    · exact hkeep x y hxy hkr cf hcf
    · -- the other robot keeps: it completes a cycle alone, and we go on
      have hz' : |x - y| / u (other r) = z := by rw [abs_sub_comm]; exact hzd
      have hko : ncU A c (|x - y| / u (other r)) = c := by rw [hz']; exact hk
      obtain ⟨g, hne⟩ := keep_go (δ := δ) hA hu (other r) hxy.symm hko
      rw [Cf_swap r] at hcf
      obtain ⟨l1, ok1, hl1, -, fr1⟩ := g cf hcf
      rw [Cf_swap (other r), other_other] at hl1
      obtain ⟨l2, ok2, hl2, em2, fr2⟩ := ih x (dstU A (u (other r)) c y x) hne.symm (by
        unfold dstU
        rw [hz', show y + (x - y) * lamU A c z - x = (1 - lamU A c z) * (y - x) by ring, abs_mul,
          mul_div_assoc, hzd]) _ hl1 (hN.seg ok1 fr1)
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact hl2,
        List.mem_append_right _ em2, fun e he => ?_⟩
      rcases List.mem_append.1 he with h | h
      exacts [fr1 e h, fr2 e h]

/-! ## Consequences -/

/-- Passages from an invariant, by Looks with the units `u`, that let any prescribed
robot complete a move, refute the algorithm for these units. -/
lemma not_units_of_steps (I : Config → Prop) (c₀ : Config) (h₀ : Initial c₀) (hI : I c₀)
    (hstep : ∀ c, I c → ∀ r : Fin 2, ∃ l : Seg, SegOK δ A c l ∧ I (segEnd A c l) ∧
      (r, Event.em) ∈ l ∧ ∀ x ∈ l, UnitFrame u x) :
    ¬ SolvesRendezvousUnits δ A u := by
  intro hsolve
  have hround : ∀ c, I c → ∃ l, Round δ A I c l ∧ ∀ x ∈ l, UnitFrame u x := by
    intro c hc
    obtain ⟨l0, ok0, i0, m0, f0⟩ := hstep c hc 0
    obtain ⟨l1, ok1, i1, m1, f1⟩ := hstep _ i0 1
    refine ⟨l0 ++ l1, ⟨(SegOK_append _ _ _).2 ⟨ok0, ok1⟩, ?_, List.mem_append_left _ m0,
      List.mem_append_right _ m1⟩, ?_⟩
    · rw [segEnd_append]; exact i1
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact f0 x h
      · exact f1 x h
  obtain ⟨E, h0, hfair, hng, hP⟩ :=
    exists_execution_of_rounds I (UnitFrame u) c₀ [] (not_gathered_of_initial h₀)
      trivial (fun _ h => absurd h (List.not_mem_nil)) hI hround
  obtain ⟨n, hn⟩ := hsolve E hP (by rw [h0]; exact h₀) hfair
  exact hng n hn

/-- **No locked meeting within reach.** If, from both robots idle with one colour, the
adversary cannot reach a locked meeting, the algorithm fails with these units. -/
theorem no_rendezvous_units_of_noLock (hA : Wary A) (hu : ∀ i, 0 < u i) {c : Colour} {x : ℝ}
    (hx : 0 < x) (hN : NoLock δ A u (startAt c x)) : ¬ SolvesRendezvousUnits δ A u := by
  refine not_units_of_steps (fun cf => Idle2 cf ∧ NoLock δ A u cf) (startAt c x)
    (initial_startAt c hx) ⟨⟨c, 0, x, hx.ne, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, hN⟩ ?_
  rintro cf ⟨⟨c', a, b, hab, hcf⟩, hN'⟩ r
  rcases eq_or_other 0 r with rfl | rfl
  · have hd : 0 < |b - a| / u (other 0) :=
      div_pos (abs_pos.2 (sub_ne_zero.2 hab.symm)) (hu _)
    obtain ⟨l, ok, hl, em, fr⟩ :=
      round_step (δ := δ) hA hu 0 c' _ (hA.reach c' _ hd) a b hab rfl cf hcf hN'
    exact ⟨l, ok, ⟨hl, hN'.seg ok fr⟩, em, fr⟩
  · rw [Cf_swap] at hcf
    have hd : 0 < |a - b| / u (other (other 0)) :=
      div_pos (abs_pos.2 (sub_ne_zero.2 hab)) (hu _)
    obtain ⟨l, ok, hl, em, fr⟩ :=
      round_step (δ := δ) hA hu (other 0) c' _ (hA.reach c' _ hd) b a hab.symm rfl cf hcf hN'
    exact ⟨l, ok, ⟨hl, hN'.seg ok fr⟩, em, fr⟩

/-- **A locked meeting is within reach.** If a wary algorithm solves rendezvous with the
units `u`, then from both robots idle with one colour, at any distance, the adversary
reaches a locked meeting. -/
theorem exists_locked_of_solves (hA : Wary A) (hu : ∀ i, 0 < u i)
    (h : SolvesRendezvousUnits δ A u) (c : Colour) {x : ℝ} (hx : 0 < x) :
    ∃ l : Seg, SegOK δ A (startAt c x) l ∧ (∀ e ∈ l, UnitFrame u e) ∧
      ∃ (c' : Colour) (a b : ℝ), a ≠ b ∧
        Cf 0 (.idle a c') (.idle b c') (segEnd A (startAt c x) l) ∧ Locked A u c' |b - a| := by
  by_contra hn
  exact no_rendezvous_units_of_noLock hA hu hx
    (fun l ok fr c' a b hab hcf hL => hn ⟨l, ok, fr, c', a, b, hab, hcf, hL⟩) h

/-- **Fixed units need a locked meeting for every pair of units.** -/
theorem exists_locked_of_fixedUnit (h : SolvesRendezvousFixedUnit δ A) (hu : ∀ i, 0 < u i) :
    ∃ (c : Colour) (d : ℝ), 0 < d ∧ Locked A u c d := by
  obtain ⟨l, -, -, c, a, b, hab, -, hL⟩ :=
    exists_locked_of_solves (wary_of_solves h.unitOne) hu (h.units hu) false one_pos
  exact ⟨c, |b - a|, abs_pos.2 (sub_ne_zero.2 hab.symm), hL⟩

/-- An algorithm without a locked meeting for some units fails with fixed units. -/
theorem no_fixedUnit_of_no_locked (hu : ∀ i, 0 < u i)
    (h : ∀ c d, 0 < d → ¬ Locked A u c d) : ¬ SolvesRendezvousFixedUnit δ A := by
  intro hsolve
  obtain ⟨c, d, hd, hL⟩ := exists_locked_of_fixedUnit hsolve hu
  exact h c d hd hL

/-- **A common unit needs a locked halving.** If `A` solves rendezvous with a common known
unit, then at some distance `d` a colour `c` flips and halves, while the other colour flips
up to `d / 2` and reaches at `d / 2`. -/
theorem exists_halve_reach_of_unitOne (h : SolvesRendezvousUnitOne δ A) :
    ∃ (c : Colour) (d : ℝ), 0 < d ∧ ncU A c d = !c ∧ lamU A c d = 1 / 2 ∧
      FlipZone A (!c) (d / 2) ∧ lamU A (!c) (d / 2) = 1 := by
  have hA := wary_of_solves h
  obtain ⟨l, -, -, c, a, b, hab, -, hL⟩ :=
    exists_locked_of_solves (u := fun _ => 1) hA (fun _ => one_pos) h false one_pos
  have hd : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
  obtain ⟨h1, h2, h3, h4⟩ := locked_one_iff.1 hL
  refine ⟨c, |b - a|, hd, h1, h2, fun r hr0 hr hk => ?_, h3⟩
  rcases lt_or_eq_of_le hr with hlt | rfl
  · have h5 := h4 r hr0 hlt
    rw [hk] at h5
    exact bool_not_ne c h5
  · exact (hA.keep_ne hr0 hk).2 h3

/-- **No locked halving.** If no colour flips and halves at a distance `d` while the other
colour flips up to `d / 2` and reaches there, the algorithm fails, even with a common known
unit. This strengthens `no_rendezvous_of_no_halve_flip`. -/
theorem no_rendezvous_of_no_halve_reach
    (h : ∀ c d, 0 < d → ncU A c d = !c → lamU A c d = 1 / 2 → FlipZone A (!c) (d / 2) →
      lamU A (!c) (d / 2) ≠ 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  obtain ⟨c, d, hd, h1, h2, h3, h4⟩ := exists_halve_reach_of_unitOne hsolve
  exact h c d hd h1 h2 h3 h4

/-- **Flip zones, without the second condition.** If no colour reaches at the top of a
zone where it always flips, the algorithm fails, even with a common known unit. This is
`no_rendezvous_of_flip_zones` without its hypothesis on the other colour. -/
theorem no_rendezvous_of_flip_zone_reach
    (h : ∀ κ x, 0 < x → FlipZone A κ x → lamU A κ x ≠ 1) : ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_no_halve_reach fun c _ hd _ _ hz => h (!c) _ (half_pos hd) hz

/-- **Flips that do not reach.** If no entry that changes the colour sends the robot to
the other robot's position, the algorithm fails, even with a common known unit. This
strengthens `no_rendezvous_of_flip_partway`. -/
theorem no_rendezvous_of_flip_no_reach
    (h : ∀ κ x, 0 < x → ncU A κ x ≠ κ → lamU A κ x ≠ 1) : ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_flip_zone_reach fun κ x hx hZ => h κ x hx (hZ x hx le_rfl)

end

end RegularLights
