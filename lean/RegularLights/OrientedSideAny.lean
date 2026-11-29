import RegularLights.OrientedSide

/-!
# Fixed frames: rules that read the side but not the distance, with any fractions

`OrientedSide.lean` settles the rules that read the side and use the three
moves. This file removes the hypothesis on the moves: on reading its own colour
a robot keeps or flips its colour and moves any fraction `λ` of the way to the
other robot, below `0`, between `0` and `1` or beyond `1`, and that choice
depends on its colour and on the side only.

An entry is of one of eight kinds, by the position of `λ` with respect to `0`,
`1 / 2` and `1` (`Zone`). The proof is a finite case analysis over the `8 ^ 4`
tables of kinds. For each of them, either a set of (colour, side) pairs is
closed under macro-steps (`no_mirror_of_closed`), or the relay on one side
applies (`no_mirror_of_stay_halve_side`). The macro-steps are `solo`, `sync`
and `window`, and three flight runs in which every Look at the flight heads
for a midpoint (`fly_takeoff`, `fly_half`, `fly_twice`).

Main result: `no_mirror_of_side_only`. With `OrientedOnly.lean` it gives
`no_oriented`: no algorithm solves rendezvous when each robot keeps its
orientation and the adversary chooses the unit at every Look.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Kinds of entries, and tables -/

/-- The eight kinds of entries: keep (`K`) or flip (`F`) the colour, and where the
fraction `λ` lies. `Ks`: `λ < 1`; `Kx`: `1 ≤ λ`; `Fn`: `λ < 0`; `F0`: `λ = 0`;
`Fp`: `0 < λ < 1 / 2`; `FH`: `λ = 1 / 2`; `Fq`: `1 / 2 < λ < 1`; `Fx`: `1 ≤ λ`. -/
inductive Zone
  | Ks | Kx | Fn | F0 | Fp | FH | Fq | Fx

/-- The entry `(κ, y)` of `A` is of kind `z`. -/
def InZone (A : Algorithm) (κ : Colour) (y : ℝ) : Zone → Prop
  | .Ks => ncU A κ y = κ ∧ lamU A κ y < 1
  | .Kx => ncU A κ y = κ ∧ 1 ≤ lamU A κ y
  | .Fn => ncU A κ y = (!κ) ∧ lamU A κ y < 0
  | .F0 => ncU A κ y = (!κ) ∧ lamU A κ y = 0
  | .Fp => ncU A κ y = (!κ) ∧ 0 < lamU A κ y ∧ lamU A κ y < 1 / 2
  | .FH => ncU A κ y = (!κ) ∧ lamU A κ y = 1 / 2
  | .Fq => ncU A κ y = (!κ) ∧ 1 / 2 < lamU A κ y ∧ lamU A κ y < 1
  | .Fx => ncU A κ y = (!κ) ∧ 1 ≤ lamU A κ y

/-- `A` follows the table `T`: the entry `(κ, y)` is of kind `T κ (side of y)`. -/
def ZAgrees (A : Algorithm) (T : Bool → Bool → Zone) : Prop :=
  ∀ κ y, y ≠ 0 → InZone A κ y (T κ (sd y))

lemma ZAgrees.at {T : Bool → Bool → Zone} (hA : ZAgrees A T) {κ s : Bool} {y : ℝ} {z : Zone}
    (hy : y ≠ 0) (hs : sd y = s) (hz : T κ s = z) : InZone A κ y z := by
  have h := hA κ y hy
  rwa [hs, hz] at h

/-! ## Macro-steps

Each lemma gives a macro-step from `[κ, y]` to a coordinate `c * y`, with the
sign of `c`: positive when the robots stay on the same side, negative when
they change sides. -/

/-- One robot completes a cycle, keeping its colour and stopping short of the
other. -/
lemma zs_solo {κ : Colour} {y : ℝ} (hn : ncU A κ y = κ) (hl : lamU A κ y < 1) :
    ∃ c : ℝ, 0 < c ∧ MStep A κ y κ (c * y) :=
  ⟨1 - lamU A κ y, sub_pos.2 hl, MStep.solo κ y hn hl.ne⟩

/-- Both robots Look at once, with a fraction below `1 / 2`. -/
lemma zs_sync_lt {κ ν : Colour} {y : ℝ} (hn : ncU A κ y = ν) (hl : lamU A κ y < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ MStep A κ y ν (c * y) := by
  have := MStep.sync κ y hl.ne
  rw [hn] at this
  exact ⟨1 - 2 * lamU A κ y, by linarith, this⟩

/-- Both robots Look at once, with a fraction above `1 / 2`. -/
lemma zs_sync_gt {κ ν : Colour} {y : ℝ} (hn : ncU A κ y = ν) (hl : 1 / 2 < lamU A κ y) :
    ∃ c : ℝ, c < 0 ∧ MStep A κ y ν (c * y) := by
  have := MStep.sync κ y hl.ne'
  rw [hn] at this
  exact ⟨1 - 2 * lamU A κ y, by linarith, this⟩

/-- Both head for the midpoint. The first to land flips inside the other's
write window, moving a fraction between `0` and `1` of the way; it Looks
again and heads for the new midpoint. -/
lemma zs_window {κ : Colour} {y : ℝ} (hn : ncU A κ y = !κ) (hl : lamU A κ y = 1 / 2)
    (hn1 : ncU A (!κ) (y / 2) = κ) (h1 : 0 < lamU A (!κ) (y / 2))
    (h1' : lamU A (!κ) (y / 2) < 1)
    (hn2 : ncU A κ ((1 - lamU A (!κ) (y / 2)) * (y / 2)) = !κ)
    (hl2 : lamU A κ ((1 - lamU A (!κ) (y / 2)) * (y / 2)) = 1 / 2) :
    ∃ c : ℝ, c < 0 ∧ MStep A κ y (!κ) (c * y) := by
  have := MStep.window κ y hn hl hn1 h1'.ne hn2 (by rw [hl2]; linarith)
  rw [hl2] at this
  refine ⟨-((lamU A (!κ) (y / 2) + (1 - lamU A (!κ) (y / 2)) * (1 / 2)) / 2), by linarith, ?_⟩
  convert this using 1
  ring

/-- **A Look at the take-off.** Both robots Look, with a fraction `λ < 0`: they
move away from each other. One completes its move and the other takes off.
The first sees it where its flight begins, the second lands and sees the first
before its write, and both entries flip and head for the midpoint. -/
lemma fly_takeoff {κ ν : Colour} {y : ℝ} (hy : y ≠ 0) (hn : ncU A κ y = ν)
    (hl : lamU A κ y < 0)
    (h1 : ncU A ν ((1 - lamU A κ y) * y) = !ν) (h1' : lamU A ν ((1 - lamU A κ y) * y) = 1 / 2)
    (h2 : ncU A ν ((1 - 2 * lamU A κ y) * y) = !ν)
    (h2' : lamU A ν ((1 - 2 * lamU A κ y) * y) = 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ MStep A κ y (!ν) (c * y) := by
  have hs0 : (1 - lamU A κ y) * y ≠ 0 := mul_ne_zero (by linarith) hy
  have ht0 : (1 - 2 * lamU A κ y) * y ≠ 0 := mul_ne_zero (by linarith) hy
  have hc0 : -(lamU A κ y / 2) * y ≠ 0 := mul_ne_zero (by linarith) hy
  refine ⟨-(lamU A κ y / 2), by linarith, MStep.flySync κ y hl.ne ?_⟩
  rw [hn]
  refine FRun.flipA ν _ _ ((1 - lamU A κ y) * y) hs0 (min_le_left _ _) (le_max_left _ _) h1
    ht0 h2 (by rw [h2']; norm_num) ?_
  rw [h1', h2']
  have e : (1 - 1 / 2 : ℝ) * ((1 - 2 * lamU A κ y) * y) - 1 / 2 * ((1 - lamU A κ y) * y) =
      -(lamU A κ y / 2) * y := by ring
  rw [e]
  exact FRun.land (!ν) _ _ hc0

/-- **A Look at half the landing.** Both robots Look, with a fraction
`λ > 1 / 2`: the flight ends on the other side, at the coordinate
`t = (1 - 2 * λ) * y`. The idle robot sees the other at `t / 2`, the other
lands and sees the first before its write, and both entries flip and head for
the midpoint. -/
lemma fly_half {κ ν : Colour} {y : ℝ} (hy : y ≠ 0) (hn : ncU A κ y = ν)
    (hl : 1 / 2 < lamU A κ y)
    (h1 : ncU A ν ((1 - 2 * lamU A κ y) / 2 * y) = !ν)
    (h1' : lamU A ν ((1 - 2 * lamU A κ y) / 2 * y) = 1 / 2)
    (h2 : ncU A ν ((1 - 2 * lamU A κ y) * y) = !ν)
    (h2' : lamU A ν ((1 - 2 * lamU A κ y) * y) = 1 / 2) :
    ∃ c : ℝ, c < 0 ∧ MStep A κ y (!ν) (c * y) := by
  have hc : (1 - 2 * lamU A κ y) / 2 * y ≠ 0 := mul_ne_zero (by linarith) hy
  have ht0 : (1 - 2 * lamU A κ y) * y ≠ 0 := mul_ne_zero (by linarith) hy
  have hc0 : (1 - 2 * lamU A κ y) / 4 * y ≠ 0 := mul_ne_zero (by linarith) hy
  refine ⟨(1 - 2 * lamU A κ y) / 4, by linarith, MStep.flySync κ y (by linarith) ?_⟩
  rw [hn]
  have hmin : min ((1 - lamU A κ y) * y) ((1 - 2 * lamU A κ y) * y) ≤
      (1 - 2 * lamU A κ y) / 2 * y := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact min_le_iff.2 (Or.inl (by nlinarith))
    · exact min_le_iff.2 (Or.inr (by nlinarith))
  have hmax : (1 - 2 * lamU A κ y) / 2 * y ≤
      max ((1 - lamU A κ y) * y) ((1 - 2 * lamU A κ y) * y) := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact le_max_iff.2 (Or.inr (by nlinarith))
    · exact le_max_iff.2 (Or.inl (by nlinarith))
  refine FRun.flipA ν _ _ ((1 - 2 * lamU A κ y) / 2 * y) hc hmin hmax h1 ht0 h2
    (by rw [h2']; norm_num) ?_
  rw [h1', h2']
  have e : (1 - 1 / 2 : ℝ) * ((1 - 2 * lamU A κ y) * y) -
      1 / 2 * ((1 - 2 * lamU A κ y) / 2 * y) = (1 - 2 * lamU A κ y) / 4 * y := by ring
  rw [e]
  exact FRun.land (!ν) _ _ hc0

/-- **Two Looks at two flights.** Both robots Look, with a fraction
`0 < l < 1 / 2`, and the flight stays on the same side. At the first Look the
flight ends beyond the idle robot's place after the move; at the second Look
the new flight is seen at half its landing coordinate. All four entries flip
and head for the midpoint. -/
lemma fly_twice {κ ν : Colour} {y l : ℝ} (hy : y ≠ 0) (hn : ncU A κ y = ν)
    (hl : lamU A κ y = l) (hl0 : 0 < l) (hl1 : l < 1 / 2)
    (h1 : ncU A ν ((1 - 2 * l) * (1 + l) * y) = !ν)
    (h1' : lamU A ν ((1 - 2 * l) * (1 + l) * y) = 1 / 2)
    (h2 : ncU A ν ((1 - 2 * l) * y) = !ν) (h2' : lamU A ν ((1 - 2 * l) * y) = 1 / 2)
    (h3 : ncU A (!ν) (-((1 - 2 * l) * l / 4) * y) = ν)
    (h3' : lamU A (!ν) (-((1 - 2 * l) * l / 4) * y) = 1 / 2)
    (h4 : ncU A (!ν) (-((1 - 2 * l) * l / 2) * y) = ν)
    (h4' : lamU A (!ν) (-((1 - 2 * l) * l / 2) * y) = 1 / 2) :
    ∃ c : ℝ, c < 0 ∧ MStep A κ y ν (c * y) := by
  have k1 : 0 < (1 - 2 * l) * l := mul_pos (by linarith) hl0
  have k2 : 0 < (1 - 2 * l) * (1 + l) := mul_pos (by linarith) (by linarith)
  have k3 : 0 < (1 - 2 * l) * (2 - l) := mul_pos (by linarith) (by linarith)
  have hc1 : (1 - 2 * l) * (1 + l) * y ≠ 0 := mul_ne_zero k2.ne' hy
  have ht1 : (1 - 2 * l) * y ≠ 0 := mul_ne_zero (by linarith) hy
  have hc2 : -((1 - 2 * l) * l / 4) * y ≠ 0 := mul_ne_zero (by linarith) hy
  have ht2 : -((1 - 2 * l) * l / 2) * y ≠ 0 := mul_ne_zero (by linarith) hy
  have ht3 : -((1 - 2 * l) * l / 8) * y ≠ 0 := mul_ne_zero (by linarith) hy
  refine ⟨-((1 - 2 * l) * l / 8), by linarith, MStep.flySync κ y (by rw [hl]; exact hl0.ne') ?_⟩
  rw [hn, hl]
  -- the first Look, at the coordinate `(1 - 2 l) (1 + l) y`
  have a1 : (1 - 2 * l) * (1 + l) * y - (1 - 2 * l) * y = (1 - 2 * l) * l * y := by ring
  have a2 : (1 - l) * y - (1 - 2 * l) * (1 + l) * y = 2 * l ^ 2 * y := by ring
  have hmin : min ((1 - l) * y) ((1 - 2 * l) * y) ≤ (1 - 2 * l) * (1 + l) * y := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact min_le_iff.2 (Or.inl (by nlinarith [mul_nonneg (sq_nonneg l) (neg_nonneg.2 h.le)]))
    · exact min_le_iff.2 (Or.inr (by nlinarith [mul_pos k1 h]))
  have hmax : (1 - 2 * l) * (1 + l) * y ≤ max ((1 - l) * y) ((1 - 2 * l) * y) := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact le_max_iff.2 (Or.inr (by nlinarith [mul_pos k1 (neg_pos.2 h)]))
    · exact le_max_iff.2 (Or.inl (by nlinarith [mul_nonneg (sq_nonneg l) h.le]))
  refine FRun.flipA ν _ _ ((1 - 2 * l) * (1 + l) * y) hc1 hmin hmax h1 ht1 h2
    (by rw [h2']; norm_num) ?_
  rw [h1', h2']
  have e1 : (1 - 2 * l) * y - 1 / 2 * ((1 - 2 * l) * (1 + l) * y) =
      (1 - 2 * l) * (1 - l) / 2 * y := by ring
  have e2 : (1 - 1 / 2 : ℝ) * ((1 - 2 * l) * y) - 1 / 2 * ((1 - 2 * l) * (1 + l) * y) =
      -((1 - 2 * l) * l / 2) * y := by ring
  rw [e1, e2]
  -- the second Look, at half the landing coordinate
  have b1 : -((1 - 2 * l) * l / 4) * y - -((1 - 2 * l) * l / 2) * y =
      (1 - 2 * l) * l / 4 * y := by ring
  have b2 : (1 - 2 * l) * (1 - l) / 2 * y - -((1 - 2 * l) * l / 4) * y =
      (1 - 2 * l) * (2 - l) / 4 * y := by ring
  have hmin' : min ((1 - 2 * l) * (1 - l) / 2 * y) (-((1 - 2 * l) * l / 2) * y) ≤
      -((1 - 2 * l) * l / 4) * y := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact min_le_iff.2 (Or.inl (by nlinarith [mul_pos k3 (neg_pos.2 h)]))
    · exact min_le_iff.2 (Or.inr (by nlinarith [mul_pos k1 h]))
  have hmax' : -((1 - 2 * l) * l / 4) * y ≤
      max ((1 - 2 * l) * (1 - l) / 2 * y) (-((1 - 2 * l) * l / 2) * y) := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact le_max_iff.2 (Or.inr (by nlinarith [mul_pos k1 (neg_pos.2 h)]))
    · exact le_max_iff.2 (Or.inl (by nlinarith [mul_pos k3 h]))
  refine FRun.flipA (!ν) _ _ (-((1 - 2 * l) * l / 4) * y) hc2 hmin' hmax'
    (by rw [Bool.not_not]; exact h3) ht2 (by rw [Bool.not_not]; exact h4)
    (by rw [h4']; norm_num) ?_
  rw [h3', h4', Bool.not_not]
  have e3 : (1 - 1 / 2 : ℝ) * (-((1 - 2 * l) * l / 2) * y) -
      1 / 2 * (-((1 - 2 * l) * l / 4) * y) = -((1 - 2 * l) * l / 8) * y := by ring
  rw [e3]
  exact FRun.land ν _ _ ht3

/-! ## The abstract graph

Its nodes are the pairs (colour, side). `zedge T κ s κ' s'` says that, for an
algorithm that follows the table `T`, a macro-step leads from both robots idle
with colour `κ` on side `s` to both robots idle with colour `κ'` on side `s'`. -/

namespace Zone

def isFH : Zone → Bool
  | FH => true
  | _ => false

def isF0 : Zone → Bool
  | F0 => true
  | _ => false

/-- A flip with a fraction in `(0, 1 / 2]`. -/
def isLow : Zone → Bool
  | Fp => true
  | FH => true
  | _ => false

/-- A flip with a fraction strictly between `0` and `1`. -/
def isMid : Zone → Bool
  | Fp => true
  | FH => true
  | Fq => true
  | _ => false

lemma isFH_iff {z : Zone} : z.isFH = true ↔ z = FH := by cases z <;> simp [isFH]

lemma isF0_iff {z : Zone} : z.isF0 = true ↔ z = F0 := by cases z <;> simp [isF0]

end Zone

def zedge (T : Bool → Bool → Zone) (κ s κ' s' : Bool) : Bool :=
  match T κ s with
  | .Ks => (κ' == κ) && (s' == s)
  | .Kx => (s' == !s) && ((κ' == κ) || ((κ' == !κ) && (T κ (!s)).isFH))
  | .Fn => (s' == s) && ((κ' == !κ) || ((κ' == κ) && (T (!κ) s).isFH))
  | .F0 => (κ' == !κ) && (s' == s)
  | .Fp => (κ' == !κ) && ((s' == s) || ((s' == !s) && ((T (!κ) s).isFH && (T κ (!s)).isFH)))
  | .FH => (κ' == !κ) && (s' == !s) && (T (!κ) s).isLow
  | .Fq => (s' == !s) && ((κ' == !κ) || ((κ' == κ) && (T (!κ) (!s)).isFH))
  | .Fx => (s' == !s) && ((κ' == !κ) || ((κ' == κ) && (T (!κ) (!s)).isFH))

lemma zedge_sound {T : Bool → Bool → Zone} (hA : ZAgrees A T) {κ s κ' s' : Bool}
    (h : zedge T κ s κ' s' = true) {y : ℝ} (hy : y ≠ 0) (hs : sd y = s) :
    ∃ y', y' ≠ 0 ∧ sd y' = s' ∧ MStep A κ y κ' y' := by
  have pos : ∀ c : ℝ, 0 < c → c * y ≠ 0 ∧ sd (c * y) = s := fun c hc =>
    ⟨mul_ne_zero hc.ne' hy, by rw [← hs]; exact sd_pos_mul hc⟩
  have neg : ∀ c : ℝ, c < 0 → c * y ≠ 0 ∧ sd (c * y) = !s := fun c hc =>
    ⟨mul_ne_zero hc.ne hy, by rw [← hs]; exact sd_neg_mul hc hy⟩
  have same : ∀ {ν : Colour}, (∃ c : ℝ, 0 < c ∧ MStep A κ y ν (c * y)) →
      ∃ y', y' ≠ 0 ∧ sd y' = s ∧ MStep A κ y ν y' := fun ⟨c, hc, hm⟩ =>
    ⟨c * y, (pos c hc).1, (pos c hc).2, hm⟩
  have cross : ∀ {ν : Colour}, (∃ c : ℝ, c < 0 ∧ MStep A κ y ν (c * y)) →
      ∃ y', y' ≠ 0 ∧ sd y' = (!s) ∧ MStep A κ y ν y' := fun ⟨c, hc, hm⟩ =>
    ⟨c * y, (neg c hc).1, (neg c hc).2, hm⟩
  unfold zedge at h
  cases hT : T κ s with
  | Ks =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hκ, hs'⟩ := h
    rw [hκ, hs']
    obtain ⟨hn, hl⟩ := hA.at hy hs hT
    exact same (zs_solo hn hl)
  | Kx =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Zone.isFH_iff] at h
    obtain ⟨hn, hl⟩ := hA.at hy hs hT
    obtain ⟨hs', hκ | ⟨hκ, hF⟩⟩ := h
    · rw [hκ, hs']
      exact cross (zs_sync_gt hn (by linarith))
    · rw [hκ, hs']
      have c1 : (1 - 2 * lamU A κ y) / 2 < 0 := by linarith
      have c2 : 1 - 2 * lamU A κ y < 0 := by linarith
      obtain ⟨a1, a1'⟩ := hA.at (neg _ c1).1 (neg _ c1).2 hF
      obtain ⟨a2, a2'⟩ := hA.at (neg _ c2).1 (neg _ c2).2 hF
      exact cross (fly_half hy hn (by linarith) a1 a1' a2 a2')
  | Fn =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Zone.isFH_iff] at h
    obtain ⟨hn, hl⟩ := hA.at hy hs hT
    obtain ⟨hs', hκ | ⟨hκ, hF⟩⟩ := h
    · rw [hκ, hs']
      exact same (zs_sync_lt hn (by linarith))
    · rw [hκ, hs']
      have c1 : 0 < 1 - lamU A κ y := by linarith
      have c2 : 0 < 1 - 2 * lamU A κ y := by linarith
      obtain ⟨a1, a1'⟩ := hA.at (pos _ c1).1 (pos _ c1).2 hF
      obtain ⟨a2, a2'⟩ := hA.at (pos _ c2).1 (pos _ c2).2 hF
      have := fly_takeoff hy hn hl a1 a1' a2 a2'
      rw [Bool.not_not] at this
      exact same this
  | F0 =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hκ, hs'⟩ := h
    rw [hκ, hs']
    obtain ⟨hn, hl⟩ := hA.at hy hs hT
    exact same (zs_sync_lt hn (by rw [hl]; norm_num))
  | Fp =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Zone.isFH_iff] at h
    obtain ⟨hn, hl0, hl1⟩ := hA.at hy hs hT
    obtain ⟨hκ, hs' | ⟨hs', hF, hF'⟩⟩ := h
    · rw [hκ, hs']
      exact same (zs_sync_lt hn hl1)
    · rw [hκ, hs']
      have k1 : 0 < (1 - 2 * lamU A κ y) * lamU A κ y := mul_pos (by linarith) hl0
      have c1 : 0 < (1 - 2 * lamU A κ y) * (1 + lamU A κ y) :=
        mul_pos (by linarith) (by linarith)
      have c2 : 0 < 1 - 2 * lamU A κ y := by linarith
      have c3 : -((1 - 2 * lamU A κ y) * lamU A κ y / 4) < 0 := by linarith
      have c4 : -((1 - 2 * lamU A κ y) * lamU A κ y / 2) < 0 := by linarith
      obtain ⟨a1, a1'⟩ := hA.at (pos _ c1).1 (pos _ c1).2 hF
      obtain ⟨a2, a2'⟩ := hA.at (pos _ c2).1 (pos _ c2).2 hF
      obtain ⟨a3, a3'⟩ := hA.at (neg _ c3).1 (neg _ c3).2 hF'
      obtain ⟨a4, a4'⟩ := hA.at (neg _ c4).1 (neg _ c4).2 hF'
      exact cross (fly_twice hy hn rfl hl0 hl1 a1 a1' a2 a2'
        (by rw [Bool.not_not]; exact a3) (by rw [Bool.not_not]; exact a3')
        (by rw [Bool.not_not]; exact a4) (by rw [Bool.not_not]; exact a4'))
  | FH =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hκ, hs'⟩, hlow⟩ := h
    rw [hκ, hs']
    obtain ⟨hn, hl⟩ := hA.at hy hs hT
    have n2 : y / 2 ≠ 0 := div_ne_zero hy (by norm_num)
    have s2 : sd (y / 2) = s := by
      rw [← hs, show y / 2 = 1 / 2 * y by ring]; exact sd_pos_mul (by norm_num)
    -- the entry of the other colour at `y / 2` flips, with a fraction in `(0, 1 / 2]`
    have hp : ncU A (!κ) (y / 2) = κ ∧ 0 < lamU A (!κ) (y / 2) ∧
        lamU A (!κ) (y / 2) ≤ 1 / 2 := by
      cases hT' : T (!κ) s with
      | Fp =>
        obtain ⟨b1, b2, b3⟩ := hA.at n2 s2 hT'
        exact ⟨by rw [b1, Bool.not_not], b2, b3.le⟩
      | FH =>
        obtain ⟨b1, b2⟩ := hA.at n2 s2 hT'
        exact ⟨by rw [b1, Bool.not_not], by rw [b2]; norm_num, b2.le⟩
      | Ks => rw [hT'] at hlow; exact absurd hlow (by simp [Zone.isLow])
      | Kx => rw [hT'] at hlow; exact absurd hlow (by simp [Zone.isLow])
      | Fn => rw [hT'] at hlow; exact absurd hlow (by simp [Zone.isLow])
      | F0 => rw [hT'] at hlow; exact absurd hlow (by simp [Zone.isLow])
      | Fq => rw [hT'] at hlow; exact absurd hlow (by simp [Zone.isLow])
      | Fx => rw [hT'] at hlow; exact absurd hlow (by simp [Zone.isLow])
    obtain ⟨hn1, h1, h1'⟩ := hp
    have c1 : 0 < (1 - lamU A (!κ) (y / 2)) / 2 := by linarith
    have e : (1 - lamU A (!κ) (y / 2)) * (y / 2) = (1 - lamU A (!κ) (y / 2)) / 2 * y := by ring
    obtain ⟨a1, a1'⟩ := hA.at (pos _ c1).1 (pos _ c1).2 hT
    rw [← e] at a1 a1'
    exact cross (zs_window hn hl hn1 h1 (by linarith) a1 a1')
  | Fq =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Zone.isFH_iff] at h
    obtain ⟨hn, hl, -⟩ := hA.at hy hs hT
    obtain ⟨hs', hκ | ⟨hκ, hF⟩⟩ := h
    · rw [hκ, hs']
      exact cross (zs_sync_gt hn hl)
    · rw [hκ, hs']
      have c1 : (1 - 2 * lamU A κ y) / 2 < 0 := by linarith
      have c2 : 1 - 2 * lamU A κ y < 0 := by linarith
      obtain ⟨a1, a1'⟩ := hA.at (neg _ c1).1 (neg _ c1).2 hF
      obtain ⟨a2, a2'⟩ := hA.at (neg _ c2).1 (neg _ c2).2 hF
      have := fly_half hy hn hl a1 a1' a2 a2'
      rw [Bool.not_not] at this
      exact cross this
  | Fx =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Zone.isFH_iff] at h
    obtain ⟨hn, hl⟩ := hA.at hy hs hT
    obtain ⟨hs', hκ | ⟨hκ, hF⟩⟩ := h
    · rw [hκ, hs']
      exact cross (zs_sync_gt hn (by linarith))
    · rw [hκ, hs']
      have c1 : (1 - 2 * lamU A κ y) / 2 < 0 := by linarith
      have c2 : 1 - 2 * lamU A κ y < 0 := by linarith
      obtain ⟨a1, a1'⟩ := hA.at (neg _ c1).1 (neg _ c1).2 hF
      obtain ⟨a2, a2'⟩ := hA.at (neg _ c2).1 (neg _ c2).2 hF
      have := fly_half hy hn (by linarith) a1 a1' a2 a2'
      rw [Bool.not_not] at this
      exact cross this

/-! ## Every table is covered -/

/-- The set `g` of nodes is closed: every node of `g` has an edge into `g`. -/
def zclosedB (T : Bool → Bool → Zone) (g : Bool → Bool → Bool) : Bool :=
  nodes.all fun n => !g n.1 n.2 || nodes.any fun n' => g n'.1 n'.2 && zedge T n.1 n.2 n'.1 n'.2

lemma zclosedB_sound {T : Bool → Bool → Zone} {g : Bool → Bool → Bool}
    (h : zclosedB T g = true) (κ s : Bool) (hg : g κ s = true) :
    ∃ κ' s', g κ' s' = true ∧ zedge T κ s κ' s' = true := by
  have h1 := List.all_eq_true.1 h (κ, s) (mem_nodes _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | ⟨n', -, h2, h3⟩
  · rw [hg] at h1; exact absurd h1 (by simp)
  · exact ⟨n'.1, n'.2, h2, h3⟩

/-- On one side, one colour flips and stays and the other flips and moves part
of the way. -/
def zrelayB (T : Bool → Bool → Zone) : Bool :=
  nodes.any fun n => (T n.1 n.2).isF0 && (T (!n.1) n.2).isMid

/-- Some non-empty set of nodes is closed, or the relay on one side applies. -/
def zcoveredB (T : Bool → Bool → Zone) : Bool :=
  (masks.any fun m => (m.1 || m.2.1 || m.2.2.1 || m.2.2.2) &&
    zclosedB T (mk4 m.1 m.2.1 m.2.2.1 m.2.2.2)) || zrelayB T

/-- The table with the given entries for white and black, on the positive and
negative sides. -/
def ztb4 (wp wm bp bm : Zone) : Bool → Bool → Zone := fun κ s =>
  match κ, s with
  | false, true => wp
  | false, false => wm
  | true, true => bp
  | true, false => bm

set_option maxHeartbeats 1600000 in
-- 4096 evaluations of `zcoveredB`: more than the default limit allows
/-- **The case analysis.** All `8 ^ 4` tables are covered. -/
theorem zcover (wp wm bp bm : Zone) : zcoveredB (ztb4 wp wm bp bm) = true := by
  cases wp <;> cases wm <;> cases bp <;> cases bm <;> rfl

/-! ## The theorems -/

/-- An algorithm that follows a table of kinds indexed by colour and side does
not solve rendezvous with fixed frames. -/
theorem no_mirror_of_ztable (T : Bool → Bool → Zone) (hA : ZAgrees A T) :
    ¬ SolvesRendezvousMirror δ A := by
  have hT : T = ztb4 (T false true) (T false false) (T true true) (T true false) := by
    funext κ s
    cases κ <;> cases s <;> rfl
  have hc := zcover (T false true) (T false false) (T true true) (T true false)
  rw [← hT, zcoveredB, Bool.or_eq_true] at hc
  rcases hc with h | h
  · -- a closed set of nodes
    obtain ⟨m, -, hm⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at hm
    obtain ⟨hne, hcl⟩ := hm
    obtain ⟨a, b, c, d⟩ := m
    have hex : ∃ κ s, mk4 a b c d κ s = true := by
      cases a
      · cases b
        · cases c
          · cases d
            · simp at hne
            · exact ⟨true, true, rfl⟩
          · exact ⟨true, false, rfl⟩
        · exact ⟨false, true, rfl⟩
      · exact ⟨false, false, rfl⟩
    refine no_mirror_of_closed (fun κ y => y ≠ 0 ∧ mk4 a b c d κ (sd y) = true) ?_ ?_
    · obtain ⟨κ, s, hg⟩ := hex
      have e1 : sd (1 : ℝ) = true := by norm_num [sd]
      have e2 : sd (-1 : ℝ) = false := by norm_num [sd]
      cases s
      · exact ⟨κ, -1, by norm_num, by norm_num, by rw [e2]; exact hg⟩
      · exact ⟨κ, 1, by norm_num, by norm_num, by rw [e1]; exact hg⟩
    · rintro κ y hy ⟨-, hg⟩
      obtain ⟨κ', s', hg', he⟩ := zclosedB_sound hcl κ (sd y) hg
      obtain ⟨y', hy', hs', hstep⟩ := zedge_sound hA he hy rfl
      exact ⟨κ', y', ⟨hy', by rw [hs']; exact hg'⟩, hstep⟩
  · -- the relay on one side
    obtain ⟨⟨o, s⟩, -, hn⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Zone.isF0_iff] at hn
    obtain ⟨h0, hM⟩ := hn
    have hside : ∀ y : ℝ, 0 < (if s then (1 : ℝ) else -1) * y → y ≠ 0 ∧ sd y = s := by
      intro y hpos
      cases s
      · have hy : y < 0 := by simpa using hpos
        exact ⟨hy.ne, by simp [sd, not_lt.2 hy.le]⟩
      · have hy : 0 < y := by simpa using hpos
        exact ⟨hy.ne', by simp [sd, hy]⟩
    refine no_mirror_of_stay_halve_side (σ := if s then 1 else -1) (ε := 1)
      (by cases s <;> simp) one_pos o ?_ ?_
    · intro y hpos _
      obtain ⟨hy, hs⟩ := hside y hpos
      exact hA.at hy hs h0
    · intro y hpos _
      obtain ⟨hy, hs⟩ := hside y hpos
      cases hT' : T (!o) s with
      | Fp =>
        obtain ⟨b1, b2, b3⟩ := hA.at hy hs hT'
        exact ⟨by rw [b1, Bool.not_not], b2, by linarith⟩
      | FH =>
        obtain ⟨b1, b2⟩ := hA.at hy hs hT'
        exact ⟨by rw [b1, Bool.not_not], by rw [b2]; norm_num, by rw [b2]; norm_num⟩
      | Fq =>
        obtain ⟨b1, b2, b3⟩ := hA.at hy hs hT'
        exact ⟨by rw [b1, Bool.not_not], by linarith, b3⟩
      | Ks => rw [hT'] at hM; exact absurd hM (by simp [Zone.isMid])
      | Kx => rw [hT'] at hM; exact absurd hM (by simp [Zone.isMid])
      | Fn => rw [hT'] at hM; exact absurd hM (by simp [Zone.isMid])
      | F0 => rw [hT'] at hM; exact absurd hM (by simp [Zone.isMid])
      | Fx => rw [hT'] at hM; exact absurd hM (by simp [Zone.isMid])

/-- The kind of an entry. -/
def zoneOf (keep : Prop) [Decidable keep] (l : ℝ) : Zone :=
  if keep then (if l < 1 then .Ks else .Kx)
  else if l < 0 then .Fn else if l = 0 then .F0 else if l < 1 / 2 then .Fp
  else if l = 1 / 2 then .FH else if l < 1 then .Fq else .Fx

/-- Every entry is of one of the eight kinds. -/
lemma inZone_zoneOf (κ : Colour) (y : ℝ) :
    InZone A κ y (zoneOf (ncU A κ y = κ) (lamU A κ y)) := by
  unfold zoneOf
  by_cases hk : ncU A κ y = κ
  · rw [if_pos hk]
    by_cases h1 : lamU A κ y < 1
    · rw [if_pos h1]; exact ⟨hk, h1⟩
    · rw [if_neg h1]; exact ⟨hk, not_lt.1 h1⟩
  · have hk' : ncU A κ y = !κ := bool_eq_not_of_ne hk
    rw [if_neg hk]
    split_ifs with h1 h2 h3 h4 h5
    · exact ⟨hk', h1⟩
    · exact ⟨hk', h2⟩
    · exact ⟨hk', lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2), h3⟩
    · exact ⟨hk', h4⟩
    · exact ⟨hk', lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h4), h5⟩
    · exact ⟨hk', not_lt.1 h5⟩

lemma inZone_congr {κ : Colour} {y y' : ℝ} {z : Zone} (hn : ncU A κ y = ncU A κ y')
    (hl : lamU A κ y = lamU A κ y') (h : InZone A κ y' z) : InZone A κ y z := by
  cases z <;> simpa [InZone, hn, hl] using h

/-- **Fixed frames, rules that read the side only.** Suppose that, on reading
its own colour, a robot chooses its next colour and its move from its colour
and from the side on which it sees the other robot, not from the distance.
Then the algorithm does not solve rendezvous, even when each robot keeps its
unit and its orientation. Nothing is assumed about the moves: the fraction of
the way to the other robot is any real number. -/
theorem no_mirror_of_side_only (hside : SideOnly A) : ¬ SolvesRendezvousMirror δ A := by
  refine no_mirror_of_ztable
    (fun κ s => zoneOf (ncU A κ (if s then 1 else -1) = κ) (lamU A κ (if s then 1 else -1))) ?_
  intro κ y hy
  have hpos : 0 < y * (if sd y then (1 : ℝ) else -1) := by
    by_cases h : 0 < y
    · simp [sd, h]
    · have h' : y < 0 := lt_of_le_of_ne (not_lt.1 h) hy
      simp [sd, h, h']
  obtain ⟨hn, hl⟩ := hside κ y _ hpos
  exact inZone_congr hn hl (inZone_zoneOf κ _)

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_side_only (hside : SideOnly A) : ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_side_only hside hs.mirror

end

end RegularLights
