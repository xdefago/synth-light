import RegularLights.OrientedSideAny

/-!
# Fixed orientation, free units

Between the model of `Model.lean` (the adversary chooses the whole frame at
every Look) and fixed frames (`Oriented.lean`: each robot keeps its unit and its
orientation) lies the model in which each robot keeps its **orientation** only.
The adversary still chooses the unit, and the origin, at every Look
(`SolvesRendezvousOriented`).

In that model distances carry no information, and every algorithm acts like a
table with four same-colour entries: one per colour and per side on which the
robot sees the other. So the case analysis of `OrientedSideAny.lean` settles
every algorithm: `no_oriented`. Its special case for the three moves (stay,
midpoint, other robot), `no_oriented_threeMoves`, came first, from
`OrientedSide.lean`.

The reduction goes through `scaleFree A`, the algorithm that rescales what it
sees so that the other robot stands at distance `1` and then applies `A`. A Look
of `scaleFree A` in a frame of scale `±1` computes what `A` computes in a frame
with the same orientation and the distance as unit (`after_rescale`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## The model -/

/-- Robot `i` Looks in frames with the orientation of `o i`: the scale of the
frame has the sign of `o i`. The unit and the origin are free. -/
def SameSign (o : Fin 2 → ℝ) : Fin 2 × Event → Prop
  | (i, .look _ _ s _) => 0 < o i * s
  | _ => True

/-- `A` solves rendezvous when every robot keeps its orientation: every fair
execution from an initial configuration in which robot `i` always Looks in a
frame with the orientation of `o i` reaches a gathered configuration, for all
orientations. -/
def SolvesRendezvousOriented (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ o : Fin 2 → ℝ, (∀ i, o i ≠ 0) → ∀ E : Execution δ A,
    (∀ n, SameSign o (E.rob n, E.ev n)) → Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

/-- Fixing the orientations only removes executions. -/
lemma SolvesRendezvous.oriented (h : SolvesRendezvous δ A) : SolvesRendezvousOriented δ A :=
  fun _ _ E _ h0 hf => h E h0 hf

lemma sameSign_of_fixedFrame {o : Fin 2 → ℝ} (ho : ∀ i, o i ≠ 0) {x : Fin 2 × Event}
    (h : FixedFrame o x) : SameSign o x := by
  obtain ⟨i, e⟩ := x
  cases e with
  | look γ p s t =>
    have hs : s = o i := h
    show 0 < o i * s
    rw [hs]
    exact mul_self_pos.mpr (ho i)
  | _ => trivial

/-- Fixing the units as well only removes executions. -/
lemma SolvesRendezvousOriented.fixedFrame (h : SolvesRendezvousOriented δ A) :
    SolvesRendezvousFixedFrame δ A :=
  fun o ho E hE h0 hf => h o ho E (fun n => sameSign_of_fixedFrame ho (hE n)) h0 hf

/-! ## The scale-free version of an algorithm -/

/-- `A` made blind to distances: it rescales its snapshot so that the other
robot stands at distance `1`, applies `A`, and scales the move back. When it
sees the other robot where it stands, it acts as `A`. -/
def scaleFree (A : Algorithm) : Algorithm := fun κ γ x y =>
  if y = x then A κ γ x y
  else ((A κ γ 0 ((y - x) / |y - x|)).1, x + |y - x| * (A κ γ 0 ((y - x) / |y - x|)).2)

lemma ruleU_scaleFree (κ γ : Colour) {y : ℝ} (hy : y ≠ 0) :
    ruleU (scaleFree A) κ γ y = ruleU A κ γ (y / |y|) := by
  have habs : |y| ≠ 0 := abs_ne_zero.mpr hy
  simp only [ruleU, scaleFree, sub_zero, zero_add, if_neg hy]
  congr 1
  field_simp

lemma div_abs_self {y : ℝ} (hy : y ≠ 0) : y / |y| = if 0 < y then 1 else -1 := by
  by_cases h : 0 < y
  · rw [if_pos h, abs_of_pos h, div_self hy]
  · have h' : y < 0 := lt_of_le_of_ne (not_lt.1 h) hy
    rw [if_neg h, abs_of_neg h', div_neg, div_self hy]

/-- The entries of `scaleFree A` depend on the side only. -/
lemma sideOnly_scaleFree : SideOnly (scaleFree A) := by
  intro κ y y' h
  have hy : y ≠ 0 := left_ne_zero_of_mul h.ne'
  have hy' : y' ≠ 0 := right_ne_zero_of_mul h.ne'
  have e : y / |y| = y' / |y'| := by
    rw [div_abs_self hy, div_abs_self hy']
    by_cases h1 : 0 < y
    · have h2 : 0 < y' := (mul_pos_iff_of_pos_left h1).1 h
      rw [if_pos h1, if_pos h2]
    · have h1' : y < 0 := lt_of_le_of_ne (not_lt.1 h1) hy
      have h2 : ¬ 0 < y' := fun h2 => by nlinarith
      rw [if_neg h1, if_neg h2]
  unfold ncU lamU
  rw [ruleU_scaleFree κ κ hy, ruleU_scaleFree κ κ hy', e]
  exact ⟨rfl, rfl⟩

/-! ## From `scaleFree A` with mirror frames to `A` with fixed orientations -/

/-- The Look of `A` that matches a Look of `scaleFree A`: same snapshot and
orientation, the origin at the robot, and as unit the distance at which the
robot sees the other. -/
def rescale (r : Robot) : Event → Event
  | .look γ p s t => if p = r.pos then .look γ p s t else .look γ p (s * |p - r.pos|) r.pos
  | e => e

lemma after_rescale (r : Robot) (i : Fin 2) (e : Event) (h : FixedFrame sg (i, e)) :
    r.after A (rescale r e) = r.after (scaleFree A) e := by
  cases e with
  | look γ p s t =>
    have hs : s = sg i := h
    have hs0 : s ≠ 0 := hs ▸ sg_ne_zero i
    have habs : |s| = 1 := hs ▸ abs_sg i
    by_cases hp : p = r.pos
    · simp only [rescale, Robot.after, scaleFree, hp, if_true]
    · have hd : ¬ (p - t) / s = (r.pos - t) / s := by
        intro h
        apply hp
        field_simp at h
        linarith
      have hpp : |p - r.pos| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hp)
      have e1 : (p - t) / s - (r.pos - t) / s = (p - r.pos) / s := by
        field_simp
        ring
      have e2 : |(p - r.pos) / s| = |p - r.pos| := by rw [abs_div, habs, div_one]
      have e3 : (p - r.pos) / s / |p - r.pos| = (p - r.pos) / (s * |p - r.pos|) := by
        field_simp
      simp only [rescale, if_neg hp, Robot.after, scaleFree, if_neg hd, sub_self, zero_div, e1,
        e2, e3]
      congr 1
      field_simp
      ring
  | _ => rfl

lemma enabled_rescale (c : Config) (i : Fin 2) (e : Event) (h : Enabled δ c i e) :
    Enabled δ c i (rescale (c i) e) := by
  cases e with
  | look γ p s t =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hp : p = (c i).pos
    · simp only [rescale, if_pos hp]
      exact ⟨h1, h2, h3, h4⟩
    · simp only [rescale, if_neg hp]
      exact ⟨h1, h2, h3, mul_ne_zero h4 (abs_ne_zero.mpr (sub_ne_zero.mpr hp))⟩
  | _ => exact h

/-- If `A` solves rendezvous with fixed orientations, its scale-free version
solves it with mirror-image frames of unit `1`. -/
lemma SolvesRendezvousOriented.scaleFree (h : SolvesRendezvousOriented δ A) :
    SolvesRendezvousMirror δ (scaleFree A) := by
  intro E hE h0 hf
  let E' : Execution δ A :=
    { cfg := E.cfg
      rob := E.rob
      ev := fun n => rescale (E.cfg n (E.rob n)) (E.ev n)
      step := fun n => by
        obtain ⟨hen, hex⟩ := E.step n
        refine ⟨enabled_rescale _ _ _ hen, ?_⟩
        rw [hex]
        unfold exec
        rw [after_rescale _ _ _ (hE n)] }
  refine h sg sg_ne_zero E' (fun n => ?_) h0 ?_
  · show SameSign sg (E.rob n, rescale (E.cfg n (E.rob n)) (E.ev n))
    have hF := hE n
    cases hev : E.ev n with
    | look γ p s t =>
      rw [hev] at hF
      have hs : s = sg (E.rob n) := hF
      by_cases hp : p = (E.cfg n (E.rob n)).pos
      · simp only [rescale, if_pos hp, SameSign]
        rw [hs]
        exact mul_self_pos.mpr (sg_ne_zero _)
      · simp only [rescale, if_neg hp, SameSign]
        rw [hs, ← mul_assoc, sg_mul_sg, one_mul]
        exact abs_pos.mpr (sub_ne_zero.mpr hp)
    | _ => trivial
  · intro i N
    obtain ⟨n, hn, hr, he⟩ := hf i N
    refine ⟨n, hn, hr, ?_⟩
    show rescale _ (E.ev n) = .em
    rw [he]
    rfl

/-! ## The theorems -/

/-- **Fixed orientation.** Let each robot keep its orientation, the adversary
choosing the unit at every Look. Then no algorithm with two colours solves
rendezvous. Nothing is assumed about the algorithm. -/
theorem no_oriented : ¬ SolvesRendezvousOriented δ A :=
  fun h => no_mirror_of_side_only sideOnly_scaleFree h.scaleFree

/-- **Three moves with fixed orientation.** Let each robot keep its orientation,
the adversary choosing the unit at every Look. Suppose that, when a robot reads
its own colour and sees the other robot at distance `1` in its frame, on either
side, it stays, heads for the midpoint or heads for the other robot. Then the
algorithm does not solve rendezvous. The choice among the three moves and the
next colour may depend on the colour and on the side in any way. -/
theorem no_oriented_threeMoves
    (hL : ∀ κ, (lamU A κ 1 = 0 ∨ lamU A κ 1 = 1 / 2 ∨ lamU A κ 1 = 1) ∧
      (lamU A κ (-1) = 0 ∨ lamU A κ (-1) = 1 / 2 ∨ lamU A κ (-1) = 1)) :
    ¬ SolvesRendezvousOriented δ A := by
  intro h
  refine no_mirror_of_side_only_threeMoves sideOnly_scaleFree ?_ h.scaleFree
  intro κ y hy
  unfold lamU
  rw [ruleU_scaleFree κ κ hy, div_abs_self hy]
  by_cases hp : 0 < y
  · rw [if_pos hp]
    exact (hL κ).1
  · rw [if_neg hp]
    exact (hL κ).2

end

end RegularLights
