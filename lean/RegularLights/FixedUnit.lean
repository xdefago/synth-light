import RegularLights.Strategies

/-!
# Fixed units

In `Model.lean` the adversary picks a robot's frame `z ↦ s * z + t` afresh at
every Look, scale included. Here each robot keeps **one unit** for the whole
execution: robot `i` Looks only in frames with `|s| = u i`. The orientation
(the sign of `s`) and the origin `t` are still chosen at every Look. The units
`u 0`, `u 1` are arbitrary positive reals, unknown to the algorithm.

A robot can then measure distances in its own unit, and an algorithm can make
its behaviour depend on them. `SolvesRendezvousFixedUnit` asks for less than
`SolvesRendezvous` (it quantifies over fewer executions), so an impossibility
in this model is stronger.

To refute an algorithm, the adversary may give both robots the unit `1`. That
is `SolvesRendezvousUnitOne`: both robots measure distances in one common unit
that the algorithm knows, so it can use absolute distances. An impossibility
there implies one with fixed units. A Look with unit `1` can still place the
looker at `0` and the other robot on the positive side, at the true distance
`x`. The algorithm then acts like a table indexed by colours **and distance**:
`ncU A κ x` and `lamU A κ x`, the analogues of `nc` and `lam`.

## What is proved

`no_rendezvous_of_no_halve_flip`: if no same-colour entry, at any distance,
both heads for the midpoint and flips the colour, the algorithm fails, even with
a common known unit. The adversary is adaptive: from both robots idle with one
colour, it runs a synchronous round when the current entry does not head for the
midpoint, and otherwise lets one robot complete a cycle alone (the colour is then
kept).

This covers every algorithm whose robots never change colour on reading their
own colour, in particular every algorithm without lights.

`Zones.lean`, `Uniform.lean`, `Chains.lean` and `Relay.lean` go further, up to
every algorithm whose same-colour moves are `Stay`, `ToHalf` or `ToOther`
(`no_rendezvous_threeMoves`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## The model -/

/-- Robot `i` Looks in a frame of unit `u i` (any orientation, any origin). -/
def UnitFrame (u : Fin 2 → ℝ) : Fin 2 × Event → Prop
  | (i, .look _ _ s _) => |s| = u i
  | _ => True

/-- `A` solves rendezvous when every robot keeps a fixed unit: every fair
execution from an initial configuration in which robot `i` always Looks in a
frame of unit `u i` reaches a gathered configuration, for all units `u`. -/
def SolvesRendezvousFixedUnit (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ u : Fin 2 → ℝ, (∀ i, 0 < u i) → ∀ E : Execution δ A,
    (∀ n, UnitFrame u (E.rob n, E.ev n)) → Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

/-- `A` solves rendezvous when both robots measure distances in the same, known
unit: every fair execution from an initial configuration in which every Look
uses a frame of unit `1` reaches a gathered configuration. -/
def SolvesRendezvousUnitOne (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ E : Execution δ A, (∀ n, UnitFrame (fun _ => 1) (E.rob n, E.ev n)) →
    Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

/-- Fixing the units only removes executions. -/
lemma SolvesRendezvous.fixedUnit (h : SolvesRendezvous δ A) : SolvesRendezvousFixedUnit δ A :=
  fun _ _ E _ h0 hf => h E h0 hf

/-- A common known unit is a special case of fixed units. -/
lemma SolvesRendezvousFixedUnit.unitOne (h : SolvesRendezvousFixedUnit δ A) :
    SolvesRendezvousUnitOne δ A :=
  fun E hE h0 hf => h (fun _ => 1) (fun _ => one_pos) E hE h0 hf

/-! ## Looks with unit `1` -/

/-- The unit-`1` Look of a robot standing at `q`: it reads colour `γ` and
position `p`, in the frame where it stands at `0` and the other robot stands at
`|p - q|`. -/
def unitLook (γ : Colour) (p q : ℝ) : Event := .look γ p ((p - q) / |p - q|) q

/-- The table entry used after a unit-`1` Look at distance `x`: the next colour,
and the fraction of the way towards the other robot. -/
def ruleU (A : Algorithm) (κ γ : Colour) (x : ℝ) : Colour × ℝ :=
  ((A κ γ 0 x).1, (A κ γ 0 x).2 / x)

/-- The colour a robot of colour `κ` adopts on reading `κ` at distance `x`. -/
def ncU (A : Algorithm) (κ : Colour) (x : ℝ) : Colour := (ruleU A κ κ x).1

/-- The fraction of the way to the other robot that a robot of colour `κ`
heads for on reading `κ` at distance `x`. -/
def lamU (A : Algorithm) (κ : Colour) (x : ℝ) : ℝ := (ruleU A κ κ x).2

lemma ruleU_self (κ : Colour) (x : ℝ) : ruleU A κ κ x = (ncU A κ x, lamU A κ x) := rfl

lemma after_unitLook (q : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l : ℝ)
    (γ : Colour) (p : ℝ) (h : p ≠ q) :
    (Robot.mk q κ ph n d l).after A (unitLook γ p q) =
      ⟨q, κ, .bw, (ruleU A κ γ |p - q|).1, q + (p - q) * (ruleU A κ γ |p - q|).2, l⟩ := by
  have hs : p - q ≠ 0 := sub_ne_zero.mpr h
  have ha : |p - q| ≠ 0 := abs_ne_zero.mpr hs
  have h1 : (p - q) / ((p - q) / |p - q|) = |p - q| := by
    field_simp
  simp only [Robot.after, unitLook, sub_self, zero_div, h1, ruleU]
  congr 1
  ring

lemma enabled_unitLook (c : Config) (i : Fin 2) (γ : Colour) (p q : ℝ) :
    Enabled δ c i (unitLook γ p q) ↔
      (c i).phase = .look ∧ ReadableCol (c (other i)) γ ∧ ReadablePos (c (other i)) p ∧
        p - q ≠ 0 := by
  have h : (p - q) / |p - q| ≠ 0 ↔ p - q ≠ 0 := by
    rw [ne_eq, div_eq_zero_iff, abs_eq_zero, or_self]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl h))

attribute [segsimp] after_unitLook enabled_unitLook ruleU_self

lemma unitFrame_unitLook (i : Fin 2) (γ : Colour) (p q : ℝ) (h : p ≠ q) :
    UnitFrame (fun _ => 1) (i, unitLook γ p q) := by
  have hs : p - q ≠ 0 := sub_ne_zero.mpr h
  show abs ((p - q) / |p - q|) = 1
  rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hs)]

@[simp] lemma unitFrame_bw (u : Fin 2 → ℝ) (i : Fin 2) : UnitFrame u (i, .bw) := trivial
@[simp] lemma unitFrame_ew (u : Fin 2 → ℝ) (i : Fin 2) : UnitFrame u (i, .ew) := trivial
@[simp] lemma unitFrame_bm (u : Fin 2 → ℝ) (i : Fin 2) (ℓ : ℝ) : UnitFrame u (i, .bm ℓ) := trivial
@[simp] lemma unitFrame_em (u : Fin 2 → ℝ) (i : Fin 2) : UnitFrame u (i, .em) := trivial

/-! ## Two kinds of steps from both robots idle

Robot `0` stands at `a`, robot `1` at `b`, both idle with colour `κ`. Both read
the true distance `|b - a|` and their own colour. -/

/-- Synchronous step: both Look at once, then both move. -/
def syncU (A : Algorithm) (κ : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook κ b a), (1, unitLook κ a b), (0, .bw), (0, .ew),
   (0, .bm (a + (b - a) * lamU A κ |b - a|)), (0, .em), (1, .bw), (1, .ew),
   (1, .bm (b + (a - b) * lamU A κ |b - a|)), (1, .em)]

/-- Robot `0` completes a cycle alone. -/
def soloU0 (A : Algorithm) (κ : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook κ b a), (0, .bw), (0, .ew), (0, .bm (a + (b - a) * lamU A κ |b - a|)), (0, .em)]

/-- Robot `1` completes a cycle alone. -/
def soloU1 (A : Algorithm) (κ : Colour) (a b : ℝ) : Seg :=
  [(1, unitLook κ a b), (1, .bw), (1, .ew), (1, .bm (b + (a - b) * lamU A κ |b - a|)), (1, .em)]

lemma syncU_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hl : lamU A κ |b - a| ≠ 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (syncU A κ a b) ∧
    segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (syncU A κ a b) =
      cfg2 0 ⟨a + (b - a) * lamU A κ |b - a|, ncU A κ |b - a|, .look, ncU A κ |b - a|,
          a + (b - a) * lamU A κ |b - a|, a + (b - a) * lamU A κ |b - a|⟩
        ⟨b + (a - b) * lamU A κ |b - a|, ncU A κ |b - a|, .look, ncU A κ |b - a|,
          b + (a - b) * lamU A κ |b - a|, b + (a - b) * lamU A κ |b - a|⟩ := by
  have hba : b ≠ a := hab.symm
  have hx : |a - b| = |b - a| := abs_sub_comm a b
  set ℓ := lamU A κ |b - a| with hℓ
  have h1 : ¬(a + (b - a) * ℓ = b ∧ b + (a - b) * ℓ = a + (b - a) * ℓ) := by
    rintro ⟨h1, h2⟩
    have h3 : (b - a) * (ℓ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hab (by linarith)
    · have : ℓ = 1 := by linarith
      rw [this] at h2
      exact hab (by linarith)
  have h2 := fsync_sep hab hl
  simp only [segsimp, syncU, hab, hba, h1, h2, hx, ← hℓ]

lemma soloU0_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hl : lamU A κ |b - a| ≠ 1) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (soloU0 A κ a b) ∧
    segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (soloU0 A κ a b) =
      cfg2 0 ⟨a + (b - a) * lamU A κ |b - a|, ncU A κ |b - a|, .look, ncU A κ |b - a|,
          a + (b - a) * lamU A κ |b - a|, a + (b - a) * lamU A κ |b - a|⟩
        ⟨b, κ, .look, n1, d1, l1⟩ := by
  have hba : b ≠ a := hab.symm
  have h1 : a + (b - a) * lamU A κ |b - a| ≠ b := by
    intro h
    have h3 : (b - a) * (lamU A κ |b - a| - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hab (by linarith)
    · exact hl (by linarith)
  simp only [segsimp, soloU0, hab, hba, h1]

lemma soloU1_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hl : lamU A κ |b - a| ≠ 1) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (soloU1 A κ a b) ∧
    segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (soloU1 A κ a b) =
      cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩
        ⟨b + (a - b) * lamU A κ |b - a|, ncU A κ |b - a|, .look, ncU A κ |b - a|,
          b + (a - b) * lamU A κ |b - a|, b + (a - b) * lamU A κ |b - a|⟩ := by
  have hx : |a - b| = |b - a| := abs_sub_comm a b
  have h1 : a ≠ b + (a - b) * lamU A κ |b - a| := by
    intro h
    have h3 : (a - b) * (lamU A κ |b - a| - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hab (by linarith)
    · exact hl (by linarith)
  simp only [segsimp, soloU1, hab, h1, hx]

lemma frames_syncU (κ : Colour) (a b : ℝ) (hab : a ≠ b) :
    ∀ x ∈ syncU A κ a b, UnitFrame (fun _ => 1) x := by
  simp only [syncU, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact ⟨unitFrame_unitLook _ _ _ _ hab.symm, unitFrame_unitLook _ _ _ _ hab⟩

lemma frames_soloU0 (κ : Colour) (a b : ℝ) (hab : a ≠ b) :
    ∀ x ∈ soloU0 A κ a b, UnitFrame (fun _ => 1) x := by
  simp only [soloU0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ hab.symm

lemma frames_soloU1 (κ : Colour) (a b : ℝ) (hab : a ≠ b) :
    ∀ x ∈ soloU1 A κ a b, UnitFrame (fun _ => 1) x := by
  simp only [soloU1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ hab

/-! ## The adaptive adversary -/

/-- The second half of a round, from robot `0` at `a` and robot `1` at `b`: a
synchronous step if the entry does not head for the midpoint, else a cycle of
robot `1` alone. It contains an `EndMove` by robot `1`. -/
lemma second_half (hH : ∀ κ x, 0 < x → lamU A κ x = 1 / 2 → ncU A κ x = κ)
    (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b) :
    ∃ l : Seg, SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l ∧
      BothIdle (fun _ => True)
        (segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l) ∧
      (1, Event.em) ∈ l ∧ (∀ x ∈ l, UnitFrame (fun _ => 1) x) ∧
      ((0, Event.em) ∉ l → l = soloU1 A κ a b) := by
  have hx : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  by_cases hl : lamU A κ |b - a| = 1 / 2
  · have hn := hH κ _ hx hl
    have hl1 : lamU A κ |b - a| ≠ 1 := by rw [hl]; norm_num
    obtain ⟨ok, hend⟩ := soloU1_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl1
    refine ⟨soloU1 A κ a b, ok, ?_, by simp [soloU1], frames_soloU1 κ a b hab, fun _ => rfl⟩
    rw [hend, hn]
    refine ⟨_, _, κ, _, _, _, _, _, _, trivial, fun h => ?_, rfl⟩
    have h3 : (a - b) * (lamU A κ |b - a| - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hab (by linarith)
    · exact hl1 (by linarith)
  · obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    refine ⟨syncU A κ a b, ok, ?_, by simp [syncU], frames_syncU κ a b hab,
      fun h => absurd (by simp [syncU]) h⟩
    rw [hend]
    exact ⟨_, _, _, _, _, _, _, _, _, trivial, fsync_sep hab hl, rfl⟩

/-- A whole round from both robots idle with one colour. -/
lemma round_noHalveFlip (hH : ∀ κ x, 0 < x → lamU A κ x = 1 / 2 → ncU A κ x = κ)
    (c : Config) (hc : BothIdle (fun _ => True) c) :
    ∃ l, Round δ A (BothIdle (fun _ => True)) c l ∧ ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨a, b, κ, n0, n1, d0, l0, d1, l1, -, hab, rfl⟩ := hc
  have hx : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  by_cases hl : lamU A κ |b - a| = 1 / 2
  · -- robot `0` halves alone, keeping its colour; then the second half
    have hn := hH κ _ hx hl
    have hl1 : lamU A κ |b - a| ≠ 1 := by rw [hl]; norm_num
    obtain ⟨ok1, end1⟩ := soloU0_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl1
    rw [hn] at end1
    have hab' : a + (b - a) * lamU A κ |b - a| ≠ b := by
      intro h
      have h3 : (b - a) * (lamU A κ |b - a| - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hab (by linarith)
      · exact hl1 (by linarith)
    obtain ⟨l2, ok2, idle2, m2, fr2, -⟩ := second_half (δ := δ) hH κ κ n1 _ b _ _ d1 l1 hab'
    refine ⟨soloU0 A κ a b ++ l2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact idle2
    · exact List.mem_append_left _ (by simp [soloU0])
    · exact List.mem_append_right _ m2
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact frames_soloU0 κ a b hab x h
      · exact fr2 x h
  · obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    refine ⟨syncU A κ a b, ⟨ok, ?_, by simp [syncU], by simp [syncU]⟩, frames_syncU κ a b hab⟩
    rw [hend]
    exact ⟨_, _, _, _, _, _, _, _, _, trivial, fsync_sep hab hl, rfl⟩

/-- **No halve-and-flip entry.** If no robot, on reading its own colour at any
distance, both heads for the midpoint and changes colour, then the algorithm
does not solve rendezvous, even when both robots measure distances in one common
unit that the algorithm knows. -/
theorem no_rendezvous_of_no_halve_flip
    (hH : ∀ κ x, 0 < x → lamU A κ x = 1 / 2 → ncU A κ x = κ) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  obtain ⟨E, h0, hfair, hng, hP⟩ :=
    exists_execution_of_rounds (BothIdle (fun _ => True)) (UnitFrame (fun _ => 1))
      (start false) [] (not_gathered_of_initial (initial_start false)) trivial
      (fun _ h => absurd h (List.not_mem_nil)) (bothIdle_start trivial)
      (round_noHalveFlip (δ := δ) hH)
  obtain ⟨n, hn⟩ := hsolve E hP (by rw [h0]; exact initial_start false) hfair
  exact hng n hn

/-- The same with fixed, possibly different, units. -/
theorem no_rendezvous_fixed_unit_of_no_halve_flip
    (hH : ∀ κ x, 0 < x → lamU A κ x = 1 / 2 → ncU A κ x = κ) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_no_halve_flip hH h.unitOne

/-- Without lights (or with lights a robot never changes on reading its own
colour), rendezvous is impossible even with a common known unit. -/
theorem no_rendezvous_of_keeps_colour (hk : ∀ κ x, 0 < x → ncU A κ x = κ) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_no_halve_flip fun κ x hx _ => hk κ x hx

end

end RegularLights
