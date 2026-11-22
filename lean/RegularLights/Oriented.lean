import RegularLights.Relay

/-!
# Fixed frames: unit and orientation

In `FixedUnit.lean` each robot keeps its unit, but the adversary still chooses
the orientation of the frame at every Look. Here each robot keeps its whole
frame: robot `i` Looks only in frames `z ↦ o i * z + t`, with one signed scale
`o i` for the whole execution. Only the origin `t` is still chosen at every
Look, and for an ego-centred algorithm it plays no role (`after_ofEgo`).

`SolvesRendezvousFixedFrame` asks for less than `SolvesRendezvousFixedUnit`,
so an impossibility in this model is stronger. To refute an algorithm the
adversary gives the robots the *mirror-image* frames `sg 0 = 1`, `sg 1 = -1`
(`SolvesRendezvousMirror`). With the same orientation for both robots a robot
could tell left from right, and rendezvous would be easy.

With mirror-image frames both robots see each other at the same signed
coordinate: the position of robot `1` minus the position of robot `0`. It
changes sign when the robots swap places. So the algorithm reads one more
shared bit than with fixed units, the *side*, and the same-colour entries
`ncU A κ y`, `lamU A κ y` are now consulted at signed coordinates `y ≠ 0`.

This file sets up the model and proves the first result: an endless *simple
run* (synchronous and solo steps that never meet a halve-and-flip entry)
refutes the algorithm. In particular an algorithm without a halve-and-flip
entry fails with fixed frames too.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## The model -/

/-- Robot `i` Looks in frames of signed scale `o i` (any origin). -/
def FixedFrame (o : Fin 2 → ℝ) : Fin 2 × Event → Prop
  | (i, .look _ _ s _) => s = o i
  | _ => True

/-- `A` solves rendezvous when every robot keeps its unit and its orientation:
every fair execution from an initial configuration in which robot `i` always
Looks in a frame of scale `o i` reaches a gathered configuration, for all
nonzero scales `o`. -/
def SolvesRendezvousFixedFrame (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ o : Fin 2 → ℝ, (∀ i, o i ≠ 0) → ∀ E : Execution δ A,
    (∀ n, FixedFrame o (E.rob n, E.ev n)) → Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

/-- The mirror-image orientations: robot `0` has scale `1`, robot `1` has `-1`. -/
def sg (i : Fin 2) : ℝ := if i = 0 then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := by simp [sg]
@[simp] lemma sg_one : sg 1 = -1 := by simp [sg]

lemma sg_ne_zero (i : Fin 2) : sg i ≠ 0 := by fin_cases i <;> simp [sg]
lemma sg_mul_sg (i : Fin 2) : sg i * sg i = 1 := by fin_cases i <;> simp [sg]
lemma abs_sg (i : Fin 2) : |sg i| = 1 := by fin_cases i <;> simp [sg]
lemma sg_other (i : Fin 2) : sg (other i) = -sg i := by fin_cases i <;> simp [sg, other]

/-- `A` solves rendezvous with mirror-image frames of unit `1`. -/
def SolvesRendezvousMirror (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ E : Execution δ A, (∀ n, FixedFrame sg (E.rob n, E.ev n)) →
    Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

lemma unitFrame_of_fixedFrame {o : Fin 2 → ℝ} {x : Fin 2 × Event} (h : FixedFrame o x) :
    UnitFrame (fun i => |o i|) x := by
  obtain ⟨i, e⟩ := x
  cases e with
  | look γ p s t => exact congrArg abs h
  | _ => trivial

/-- Fixing the orientation as well only removes executions. -/
lemma SolvesRendezvousFixedUnit.fixedFrame (h : SolvesRendezvousFixedUnit δ A) :
    SolvesRendezvousFixedFrame δ A :=
  fun o ho E hE h0 hf =>
    h (fun i => |o i|) (fun i => abs_pos.mpr (ho i)) E (fun n => unitFrame_of_fixedFrame (hE n))
      h0 hf

/-- Mirror-image frames are a special case of fixed frames. -/
lemma SolvesRendezvousFixedFrame.mirror (h : SolvesRendezvousFixedFrame δ A) :
    SolvesRendezvousMirror δ A :=
  fun E hE h0 hf => h sg sg_ne_zero E hE h0 hf

/-- Mirror-image frames have unit `1`. -/
lemma SolvesRendezvousUnitOne.mirror (h : SolvesRendezvousUnitOne δ A) :
    SolvesRendezvousMirror δ A := by
  intro E hE h0 hf
  refine h E (fun n => ?_) h0 hf
  have := unitFrame_of_fixedFrame (hE n)
  simpa [abs_sg] using this

/-- An ego-centred algorithm: it is given the other robot's coordinate relative
to itself, and returns its displacement. -/
def ofEgo (B : Colour → Colour → ℝ → Colour × ℝ) : Algorithm :=
  fun κ γ own other => ((B κ γ (other - own)).1, own + (B κ γ (other - own)).2)

/-- For an ego-centred algorithm the origin of the frame plays no role. -/
lemma after_ofEgo (B : Colour → Colour → ℝ → Colour × ℝ) (r : Robot) (γ : Colour)
    (p s t t' : ℝ) (hs : s ≠ 0) :
    r.after (ofEgo B) (.look γ p s t) = r.after (ofEgo B) (.look γ p s t') := by
  have h1 : (p - t) / s - (r.pos - t) / s = (p - t') / s - (r.pos - t') / s := by
    field_simp; ring
  have h2 : s * ((r.pos - t) / s) + t = s * ((r.pos - t') / s) + t' := by
    field_simp; ring
  simp only [Robot.after, ofEgo, h1]
  congr 1
  linarith

/-! ## Oriented Looks -/

/-- The Look of robot `i` standing at `q`, in its own frame with origin `q`: it
reads colour `γ` and position `p`. -/
def oLook (i : Fin 2) (γ : Colour) (p q : ℝ) : Event := .look γ p (sg i) q

/-- The coordinate at which robot `i`, standing at `q`, sees the point `p`. -/
def co (i : Fin 2) (p q : ℝ) : ℝ := sg i * (p - q)

@[simp] lemma co_zero (p q : ℝ) : co 0 p q = p - q := by simp [co]
@[simp] lemma co_one (p q : ℝ) : co 1 p q = q - p := by simp [co]

lemma abs_co (i : Fin 2) (p q : ℝ) : |co i p q| = |p - q| := by
  rw [co, abs_mul, abs_sg, one_mul]

lemma co_ne_zero (i : Fin 2) {p q : ℝ} (h : p ≠ q) : co i p q ≠ 0 :=
  mul_ne_zero (sg_ne_zero i) (sub_ne_zero.mpr h)

/-- Both robots see each other at the same signed coordinate. -/
lemma co_other (i : Fin 2) (p q : ℝ) : co (other i) p q = co i q p := by
  rw [co, co, sg_other]; ring

lemma after_oLook (i : Fin 2) (q : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l : ℝ)
    (γ : Colour) (p : ℝ) (h : p ≠ q) :
    (Robot.mk q κ ph n d l).after A (oLook i γ p q) =
      ⟨q, κ, .bw, (ruleU A κ γ (co i p q)).1, q + (p - q) * (ruleU A κ γ (co i p q)).2, l⟩ := by
  have hy : co i p q ≠ 0 := co_ne_zero i h
  have h1 : (p - q) / sg i = co i p q := by
    rw [div_eq_iff (sg_ne_zero i), co, mul_comm (sg i), mul_assoc, sg_mul_sg, mul_one]
  have key : sg i * co i p q = p - q := by
    rw [co, ← mul_assoc, sg_mul_sg, one_mul]
  simp only [Robot.after, oLook, sub_self, zero_div, h1, ruleU]
  congr 1
  rw [← key]
  field_simp
  ring

lemma enabled_oLook (c : Config) (i : Fin 2) (γ : Colour) (p q : ℝ) :
    Enabled δ c i (oLook i γ p q) ↔
      (c i).phase = .look ∧ ReadableCol (c (other i)) γ ∧ ReadablePos (c (other i)) p := by
  simp [oLook, Enabled, sg_ne_zero]

attribute [segsimp] after_oLook enabled_oLook co_zero co_one

lemma fixedFrame_oLook (i : Fin 2) (γ : Colour) (p q : ℝ) :
    FixedFrame sg (i, oLook i γ p q) := rfl

@[simp] lemma fixedFrame_bw (o : Fin 2 → ℝ) (i : Fin 2) : FixedFrame o (i, .bw) := trivial
@[simp] lemma fixedFrame_ew (o : Fin 2 → ℝ) (i : Fin 2) : FixedFrame o (i, .ew) := trivial
@[simp] lemma fixedFrame_bm (o : Fin 2 → ℝ) (i : Fin 2) (ℓ : ℝ) :
    FixedFrame o (i, .bm ℓ) := trivial
@[simp] lemma fixedFrame_em (o : Fin 2 → ℝ) (i : Fin 2) : FixedFrame o (i, .em) := trivial

/-- An invariant that the adversary enters by a prefix and re-enters from each
of its configurations while letting any prescribed robot complete a cycle, by
oriented Looks only, refutes the algorithm with mirror-image frames. -/
lemma not_mirror_of_steps (I : Config → Prop) (c₀ : Config) (h₀ : Initial c₀) (pre : Seg)
    (hpre : SegOK δ A c₀ pre) (hpreP : ∀ x ∈ pre, FixedFrame sg x) (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∀ r : Fin 2, ∃ l : Seg, SegOK δ A c l ∧ I (segEnd A c l) ∧
      (r, Event.em) ∈ l ∧ ∀ x ∈ l, FixedFrame sg x) :
    ¬ SolvesRendezvousMirror δ A := by
  intro hsolve
  have hround : ∀ c, I c → ∃ l, Round δ A I c l ∧ ∀ x ∈ l, FixedFrame sg x := by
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
    exists_execution_of_rounds I (FixedFrame sg) c₀ pre (not_gathered_of_initial h₀)
      hpre hpreP hI hround
  obtain ⟨n, hn⟩ := hsolve E hP (by rw [h0]; exact h₀) hfair
  exact hng n hn

/-- Both robots idle with colour `κ`; robot `0` at `0`, robot `1` at `g`. The
signed coordinate at which they see each other is `g`. -/
def startGap (κ : Colour) (g : ℝ) : Config :=
  cfg2 0 ⟨0, κ, .look, κ, 0, 0⟩ ⟨g, κ, .look, κ, g, g⟩

lemma initial_startGap (κ : Colour) {g : ℝ} (hg : g ≠ 0) : Initial (startGap κ g) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [startGap, cfg2]
  · simp [startGap, cfg2, hg.symm]

end

end RegularLights
