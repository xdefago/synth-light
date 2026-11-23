import RegularLights.Main
import RegularLights.OrientedOnly

/-!
# Viglietta's class `ℒ`, whatever the frames

In Viglietta's class `ℒ` a robot uses its lights only. Its next colour, and the
fraction `λ` of the way it moves towards the other robot, are functions of two
colours: its own and the one it reads. It does not use the distance, and cannot
even tell whether the two robots stand together.

Such an algorithm does not read its frame: what a Look makes the robot do is
the same in every frame (`FrameFree`). So it makes no difference whether the
adversary chooses the frame at every Look, as in `Model.lean`, or each robot
keeps its unit, its orientation, or both. The main theorem
`no_two_colour_algorithm` therefore gives the impossibility for class `ℒ` in
every one of these models at once (`no_mirror_of_frameFree`, `no_classL_mirror`
and their corollaries).

The files `FixedUnit.lean` to `OrientedOnly.lean` are about algorithms *outside*
class `ℒ`: those that do read the distance, or the side on which they see the
other robot. Where their names say `threeMoves`, the robot uses the three moves
of the known algorithms of class `ℒ` (stay, midpoint, other robot), but may
choose among them by reading more than the lights.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Algorithms that do not read their frame -/

/-- `A` does not read its frame: what a Look makes a robot do, its next colour
and its destination as a point of the line, is the same in every frame. -/
def FrameFree (A : Algorithm) : Prop :=
  ∀ (r : Robot) (γ : Colour) (p s t s' t' : ℝ), s ≠ 0 → s' ≠ 0 →
    r.after A (.look γ p s t) = r.after A (.look γ p s' t')

/-- The Look with the same snapshot, in the frame of scale `σ` and origin `0`. -/
def reframe (σ : ℝ) : Event → Event
  | .look γ p _ _ => .look γ p σ 0
  | e => e

lemma after_reframe (hA : FrameFree A) {σ : ℝ} (hσ : σ ≠ 0) (c : Config) (i : Fin 2)
    (e : Event) (h : Enabled δ c i e) : (c i).after A (reframe σ e) = (c i).after A e := by
  cases e with
  | look γ p s t =>
    obtain ⟨-, -, -, hs⟩ := h
    exact hA _ γ p σ 0 s t hσ hs
  | _ => rfl

lemma enabled_reframe {σ : ℝ} (hσ : σ ≠ 0) (c : Config) (i : Fin 2) (e : Event)
    (h : Enabled δ c i e) : Enabled δ c i (reframe σ e) := by
  cases e with
  | look γ p s t =>
    obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3, hσ⟩
  | _ => exact h

/-- For an algorithm that does not read its frame, every execution is also an
execution with mirror-image frames of unit `1`. So solving rendezvous with such
frames is solving rendezvous. -/
lemma SolvesRendezvousMirror.of_frameFree (hA : FrameFree A)
    (h : SolvesRendezvousMirror δ A) : SolvesRendezvous δ A := by
  intro E h0 hf
  let E' : Execution δ A :=
    { cfg := E.cfg
      rob := E.rob
      ev := fun n => reframe (sg (E.rob n)) (E.ev n)
      step := fun n => by
        obtain ⟨hen, hex⟩ := E.step n
        refine ⟨enabled_reframe (sg_ne_zero _) _ _ _ hen, ?_⟩
        rw [hex]
        unfold exec
        rw [after_reframe hA (sg_ne_zero _) _ _ _ hen] }
  refine h E' (fun n => ?_) h0 ?_
  · show FixedFrame sg (E.rob n, reframe (sg (E.rob n)) (E.ev n))
    cases E.ev n <;> first | rfl | trivial
  · intro i N
    obtain ⟨n, hn, hr, he⟩ := hf i N
    refine ⟨n, hn, hr, ?_⟩
    show reframe _ (E.ev n) = .em
    rw [he]
    rfl

/-- **Algorithms that do not read their frame.** Such an algorithm does not
solve rendezvous with mirror-image frames of unit `1`. This is the weakest
requirement of the development, so it does not solve rendezvous with fixed
frames, fixed units, a common known unit or a fixed orientation either. -/
theorem no_mirror_of_frameFree (hA : FrameFree A) : ¬ SolvesRendezvousMirror δ A :=
  fun h => no_two_colour_algorithm δ A (h.of_frameFree hA)

theorem no_fixedFrame_of_frameFree (hA : FrameFree A) : ¬ SolvesRendezvousFixedFrame δ A :=
  fun h => no_mirror_of_frameFree hA h.mirror

theorem no_unitOne_of_frameFree (hA : FrameFree A) : ¬ SolvesRendezvousUnitOne δ A :=
  fun h => no_mirror_of_frameFree hA h.mirror

theorem no_fixedUnit_of_frameFree (hA : FrameFree A) : ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_unitOne_of_frameFree hA h.unitOne

theorem no_oriented_of_frameFree (hA : FrameFree A) : ¬ SolvesRendezvousOriented δ A :=
  fun h => no_fixedFrame_of_frameFree hA h.fixedFrame

/-! ## Class `ℒ` -/

/-- **Viglietta's class `ℒ`.** The algorithm given by a rule `R` on lights: a
robot of colour `κ` that reads the colour `γ` adopts the colour `(R κ γ).1` and
heads for the point `(1 - λ) * own + λ * other`, with `λ = (R κ γ).2`. -/
def classL (R : Colour → Colour → Colour × ℝ) : Algorithm :=
  fun κ γ x y => ((R κ γ).1, (1 - (R κ γ).2) * x + (R κ γ).2 * y)

lemma frameFree_classL (R : Colour → Colour → Colour × ℝ) : FrameFree (classL R) := by
  intro r γ p s t s' t' hs hs'
  simp only [Robot.after, classL]
  congr 1
  field_simp
  ring

/-- A rule table that can also tell whether the two robots stand together:
apart, it acts as the rule `R`; together, it stays and adopts the colour
`T κ γ`. These are the rule-table algorithms of the first version of the note,
with arbitrary fractions. -/
def ruleTable (R : Colour → Colour → Colour × ℝ) (T : Colour → Colour → Colour) : Algorithm :=
  fun κ γ x y =>
    if y = x then (T κ γ, x) else ((R κ γ).1, (1 - (R κ γ).2) * x + (R κ γ).2 * y)

lemma frameFree_ruleTable (R : Colour → Colour → Colour × ℝ) (T : Colour → Colour → Colour) :
    FrameFree (ruleTable R T) := by
  intro r γ p s t s' t' hs hs'
  have key : ∀ σ τ : ℝ, σ ≠ 0 → ((p - τ) / σ = (r.pos - τ) / σ ↔ p = r.pos) := by
    intro σ τ hσ
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]
  by_cases hp : p = r.pos
  · have h1 := (key s t hs).2 hp
    have h2 := (key s' t' hs').2 hp
    simp only [Robot.after, ruleTable, if_pos h1, if_pos h2]
    congr 1
    field_simp
    ring
  · have h1 : ¬ (p - t) / s = (r.pos - t) / s := fun h => hp ((key s t hs).1 h)
    have h2 : ¬ (p - t') / s' = (r.pos - t') / s' := fun h => hp ((key s' t' hs').1 h)
    simp only [Robot.after, ruleTable, if_neg h1, if_neg h2]
    congr 1
    field_simp
    ring

/-- **Class `ℒ`, whatever the frames.** No two-colour algorithm of Viglietta's
class `ℒ` solves rendezvous with regular lights, even when each robot keeps its
unit and its orientation and both robots share a known unit. -/
theorem no_classL_mirror (R : Colour → Colour → Colour × ℝ) :
    ¬ SolvesRendezvousMirror δ (classL R) :=
  no_mirror_of_frameFree (frameFree_classL R)

theorem no_classL_fixedFrame (R : Colour → Colour → Colour × ℝ) :
    ¬ SolvesRendezvousFixedFrame δ (classL R) :=
  no_fixedFrame_of_frameFree (frameFree_classL R)

theorem no_classL_unitOne (R : Colour → Colour → Colour × ℝ) :
    ¬ SolvesRendezvousUnitOne δ (classL R) :=
  no_unitOne_of_frameFree (frameFree_classL R)

theorem no_classL_fixedUnit (R : Colour → Colour → Colour × ℝ) :
    ¬ SolvesRendezvousFixedUnit δ (classL R) :=
  no_fixedUnit_of_frameFree (frameFree_classL R)

theorem no_classL_oriented (R : Colour → Colour → Colour × ℝ) :
    ¬ SolvesRendezvousOriented δ (classL R) :=
  no_oriented_of_frameFree (frameFree_classL R)

/-- The same for the rule tables that can tell whether the robots stand
together. -/
theorem no_ruleTable_mirror (R : Colour → Colour → Colour × ℝ) (T : Colour → Colour → Colour) :
    ¬ SolvesRendezvousMirror δ (ruleTable R T) :=
  no_mirror_of_frameFree (frameFree_ruleTable R T)

end

end RegularLights
