import RegularLights.OrientedFlight
import RegularLights.Lengths

/-!
# Fixed frames: fractions or lengths from a countable field

`Lengths.lean` carried over to fixed frames (`Oriented.lean`): each robot keeps
its unit and its orientation. The adversary gives the robots mirror-image
frames, so both see each other at the same signed coordinate, and the
same-colour entries `ncU A κ y`, `lamU A κ y` are consulted at signed
coordinates `y ≠ 0`.

This file refutes every algorithm whose same-colour entries are, at each signed
coordinate `y`, either a **fraction** `λ(y)` that lies in a countable subfield
`K` of `ℝ` and is not `1`, or a **move** `y * λ(y)`, measured in the robot's own
frame, that lies in `K` (`no_mirror_of_field_lengths_near`, with fractions in
`[0, 1]` at small distances; `no_mirror_of_field_lengths`, at every coordinate,
with no condition on the range of the fractions). For `K = ℚ`: rational
fractions or rational moves (`no_mirror_of_rational_lengths_near`,
`no_mirror_of_rational_lengths`). These are the first fixed-frames results that
cover steps of fixed length and fractions outside `[0, 1]`. Which entry, and
the next colour, may depend in any way on the colour, the distance and the side.

## The adversary

That of `Lengths.lean`, with the bookkeeping of `OrientedZones.lean`: the
coordinate at which robot `j`, standing at `w`, sees the point `u` is
`co j u w` instead of `|u - w|`. Three facts make the port work.

* Genericity does not see the sign: `co j a b = ± (a - b)`, so `co j a b ∉ K`
  exactly when `a - b ∉ K`; and the move of robot `j` from `w`, in global
  coordinates, is `sg j * (y * λ(y))`, in `K` exactly when `y * λ(y)` is.
* The one place where two destinations computed at the same coordinate must
  differ, the handover at a stay, compares the entries of the two robots read
  at one moment. With mirror-image frames both robots see each other at the
  same signed coordinate (`co_other`), so it is one entry, as with fixed units.
* No move ever reaches the other robot, so the crossing, the one step of the
  fixed-unit adversaries that needs a free orientation, never occurs. What is
  used holds with fixed frames: keep-runs from generic coordinates end (they
  stay generic, so no entry on them heads for the other robot, and an endless
  one is an endless simple run, `no_mirror_of_endless_simple_run`), and no entry
  keeps the colour and stays (`no_mirror_of_keep_stay`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {B : ℝ → Prop} {K : Subfield ℝ} {X : ℝ}

/-! ## Keep-runs with signed coordinates -/

/-- Robot `j`, of colour `κ`, idle at `w`, completes cycles towards a robot
standing at `u` as long as it keeps its colour, never heading exactly for that
robot. `KeepRunO A κ j u w w'` says that it stops at `w'`, the first position
where its entry flips the colour. -/
inductive KeepRunO (A : Algorithm) (κ : Colour) (j : Fin 2) (u : ℝ) : ℝ → ℝ → Prop
  | stop (w : ℝ) : ncU A κ (co j u w) ≠ κ → KeepRunO A κ j u w w
  | step (w w' : ℝ) : ncU A κ (co j u w) = κ → lamU A κ (co j u w) ≠ 1 →
      KeepRunO A κ j u (w + (u - w) * lamU A κ (co j u w)) w' → KeepRunO A κ j u w w'

lemma keepRunO_exists (κ : Colour) (j : Fin 2) (u : ℝ) {y : ℝ} (hy : ReachO A κ y) :
    ∀ w, co j u w = y → ∃ w', KeepRunO A κ j u w w' := by
  induction hy with
  | flip y hf =>
    intro w hw
    subst hw
    exact ⟨w, KeepRunO.stop w hf⟩
  | keep y hk hl _ ih =>
    intro w hw
    subst hw
    obtain ⟨w', hw'⟩ := ih (w + (u - w) * lamU A κ (co j u w)) (co_cycle j u w _)
    exact ⟨w', KeepRunO.step w w' hk hl hw'⟩

/-! ## Hypotheses -/

/-- What the adversary of this file uses, on a set `B` of positions that
contains the starting points and a countable subfield `K`: `Lengths` of
`Lengths.lean` with signed coordinates. An offset outside `K` stays outside `K`
after a move (`res`); two destinations computed at the same coordinate from both
ends differ by an offset outside `K` unless the fraction is `1/2` (`sym`); each
move outside `K` is taken at countably many coordinates (`level`); keep-runs
from offsets outside `K` end (`reach`); and no entry keeps the colour and stays
(`stay`). -/
structure LengthsO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) : Prop where
  between : ∀ {a b p : ℝ}, B a → B b → min a b ≤ p → p ≤ max a b → B p
  dest : ∀ (κ : Colour) (j : Fin 2) {u w : ℝ}, u ≠ w → B u → B w →
    B (w + (u - w) * lamU A κ (co j u w))
  count : (K : Set ℝ).Countable
  level : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
    {y | ∃ j a b, a ≠ b ∧ B a ∧ B b ∧ co j a b = y ∧ y * lamU A κ y = ℓ}.Countable
  res : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    (a - b) * (1 - lamU A κ (co j a b)) ∉ K
  sym : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ (co j a b) = 1 / 2 ∨ (a - b) * (1 - 2 * lamU A κ (co j a b)) ∉ K
  reach : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    ReachO A κ (co j a b)
  stay : ∀ (κ : Colour) (y : ℝ), y ≠ 0 → ncU A κ y = κ → lamU A κ y ≠ 0

lemma ne_zero_of_nmem {y : ℝ} (h : y ∉ K) : y ≠ 0 := by
  rintro rfl
  exact h K.zero_mem

lemma sg_mul_nmem {g : ℝ} (h : g ∉ K) (j : Fin 2) : sg j * g ∉ K := by
  fin_cases j
  · simpa [sg] using h
  · simpa [sg] using neg_nmem h

lemma co_nmem (j : Fin 2) {a b : ℝ} (h : a - b ∉ K) : co j a b ∉ K := sg_mul_nmem h j

/-- A robot `j` at `w` that moves towards `u`, at an offset outside `K`, stays at
an offset outside `K`. In particular it does not reach `u`. -/
lemma LengthsO.cycle (hL : LengthsO A B K) (κ : Colour) (j : Fin 2) {u w : ℝ} (hu : B u)
    (hw : B w) (h : u - w ∉ K) : u - (w + (u - w) * lamU A κ (co j u w)) ∉ K := by
  have := hL.res κ j hu hw h
  rwa [show (u - w) * (1 - lamU A κ (co j u w)) = u - (w + (u - w) * lamU A κ (co j u w)) by
    ring] at this

lemma LengthsO.keepRun (hL : LengthsO A B K) (κ : Colour) (j : Fin 2) {u w : ℝ}
    (hu : B u) (hw : B w) (h : u - w ∉ K) : ∃ w', KeepRunO A κ j u w w' :=
  keepRunO_exists κ j u (hL.reach κ j hu hw h) w rfl

/-- A keep-run keeps the offset outside `K`. -/
lemma LengthsO.keepRun_nmem (hL : LengthsO A B K) {κ : Colour} {j : Fin 2} {u w w' : ℝ}
    (h : KeepRunO A κ j u w w') (hu : B u) : B w → u - w ∉ K → B w' ∧ u - w' ∉ K := by
  induction h with
  | stop w _ => exact fun hw h => ⟨hw, h⟩
  | step w w' _ _ _ ih =>
    intro hw h
    exact ih (hL.dest κ j (ne_of_sub_nmem h) hu hw) (hL.cycle κ j hu hw h)

/-- The cycles of a keep-run, while robot `i` stays frozen in a flipping window. -/
lemma keepRunKO_seg (hL : LengthsO A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRunO A κ (other i) u w w') (f : Colour) (v lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u ≠ w → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l =
        cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w', κ, .look, nQ', dQ', lQ'⟩ ∧
      u ≠ w' ∧ B w' ∧ ncU A κ (co (other i) u w') = !κ ∧ ∀ e ∈ l, FixedFrame sg e := by
  induction h with
  | stop w hf =>
    intro nQ dQ lQ huw hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, huw, hw, bool_eq_not_of_ne hf, by simp⟩
  | step w w' hk hl _ ih =>
    intro nQ dQ lQ huw hw
    obtain ⟨ok1, end1⟩ := cycleO_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, hn2, fr2⟩ :=
      ih _ _ _ (window_sep huw hl) (hL.dest κ (other i) huw hu hw)
    refine ⟨cycleO A (other i) κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2, hn2,
      frames_append (frames_cycleO (other i) κ u w) fr2⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2

/-! ## Choosing a point in flight -/

/-- The points of a segment from which a robot `j` at `w` is sent into `c + K`
form a countable set, when `c - w ∉ K`. -/
lemma LengthsO.bad_countable (hL : LengthsO A B K) (κ : Colour) (j : Fin 2) {a b : ℝ}
    (ha : B a) (hb : B b) {w : ℝ} (hw : B w) {c : ℝ} (hc : c - w ∉ K) :
    {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
      w + (p - w) * lamU A κ (co j p w) - c ∈ K}.Countable := by
  refine (Set.Countable.biUnion hL.count fun m hm =>
    (hL.level κ (sg j * (c - w + m)) (sg_mul_nmem (add_nmem hc hm) j)).image
      (fun y => w + sg j * y)).mono ?_
  rintro p ⟨h1, h2, hpw, hD⟩
  have hpB : B p := hL.between ha hb h1.le h2.le
  refine Set.mem_iUnion₂.2 ⟨_, hD, co j p w, ⟨j, p, w, hpw, hpB, hw, rfl, ?_⟩, ?_⟩
  · unfold co; ring
  · show w + sg j * co j p w = p
    rw [co, ← mul_assoc, sg_mul_sg, one_mul]; ring

/-- In a segment, some point `p` sends a robot `j` at `w` outside `c₁ + K`,
`c₂ + K` and `c₃ + K`. -/
lemma LengthsO.exists_generic (hL : LengthsO A B K) (κ : Colour) (j : Fin 2) {a b : ℝ}
    (hab : a ≠ b) (ha : B a) (hb : B b) {w : ℝ} (hw : B w) {c₁ c₂ c₃ : ℝ} (h₁ : c₁ - w ∉ K)
    (h₂ : c₂ - w ∉ K) (h₃ : c₃ - w ∉ K) :
    ∃ p, min a b < p ∧ p < max a b ∧ p ≠ w ∧
      w + (p - w) * lamU A κ (co j p w) - c₁ ∉ K ∧
      w + (p - w) * lamU A κ (co j p w) - c₂ ∉ K ∧
      w + (p - w) * lamU A κ (co j p w) - c₃ ∉ K := by
  set bad : ℝ → Set ℝ := fun c => {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
    w + (p - w) * lamU A κ (co j p w) - c ∈ K} with hbad
  have hBc : (({w} ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃)).Countable :=
    ((Set.countable_singleton w).union (hL.bad_countable κ j ha hb hw h₁)).union
      ((hL.bad_countable κ j ha hb hw h₂).union (hL.bad_countable κ j ha hb hw h₃))
  have hlt : min a b < max a b := min_lt_max.mpr hab
  have hnot : ¬ Set.Ioo (min a b) (max a b) ⊆ ({w} ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃) := by
    intro hsub
    have := (hBc.mono hsub)
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact absurd hlt (not_lt.mpr this)
  obtain ⟨p, hp, hpB⟩ := Set.not_subset.mp hnot
  have hpw : p ≠ w := fun h => hpB (Or.inl (Or.inl h))
  exact ⟨p, hp.1, hp.2, hpw, fun h => hpB (Or.inl (Or.inr ⟨hp.1, hp.2, hpw, h⟩)),
    fun h => hpB (Or.inr (Or.inl ⟨hp.1, hp.2, hpw, h⟩)),
    fun h => hpB (Or.inr (Or.inr ⟨hp.1, hp.2, hpw, h⟩))⟩

/-! ## The invariants -/

/-- `HeldK` of `Lengths.lean` with signed coordinates: robot `i` is frozen at
`u`, leaving colour `f` and owing a move to `v`; the other robot is idle at `w`,
with `u - w ∉ K` and `v - w ∉ K`; if it has colour `f` and `v ≠ u`, its
keep-run towards `u` ends at `w'` with `v - w' ∉ K`, and the destination it
heads for from there differs from `v` by an offset outside `K`. The flying form
is `FlyingK` of `Lengths.lean`, which reads no entry. -/
def HeldKO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧
    B u ∧ B v ∧ B w ∧ u - w ∉ K ∧ v - w ∉ K ∧
    (κ = f → v ≠ u →
      ∃ w', KeepRunO A f (other i) u w w' ∧ v - w' ∉ K ∧
        v - (w' + (u - w') * lamU A f (co (other i) u w')) ∉ K)

def LiveKO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  HeldKO A B K i c ∨ FlyingK B K i c

def ProgressKO (δ : ℝ) (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2)
    (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (i, Event.em) ∈ l ∧ (∀ e ∈ l, FixedFrame sg e) ∧
    ∃ j, LiveKO A B K j (segEnd A c l) ∧ (j = other i ∨ (other i, Event.em) ∈ l)

lemma ProgressKO.prepend {i : Fin 2} {c : Config} (l₁ : Seg) (ok : SegOK δ A c l₁)
    (fr : ∀ e ∈ l₁, FixedFrame sg e) (h : ProgressKO δ A B K i (segEnd A c l₁)) :
    ProgressKO δ A B K i c := by
  obtain ⟨l₂, ok₂, m₂, fr₂, j, hj, hj'⟩ := h
  refine ⟨l₁ ++ l₂, (SegOK_append _ _ _).2 ⟨ok, ok₂⟩, List.mem_append_right _ m₂,
    frames_append fr fr₂, j, ?_, ?_⟩
  · rw [segEnd_append]; exact hj
  · rcases hj' with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)

/-! ## Segments -/

lemma frames_launchSegO (j : Fin 2) (D : ℝ) : ∀ e ∈ launchSeg j D, FixedFrame sg e := by
  simp [launchSeg]

/-- Robot `z` is in flight towards `l`; the other robot, idle at `x`, sees it at
`p` and begins to write; robot `z` lands. -/
def readO (z : Fin 2) (κ : Colour) (p x : ℝ) : Seg :=
  [(other z, oLook (other z) κ p x), (other z, .bw), (z, .em)]

lemma readO_ok (z : Fin 2) (a l x p : ℝ) (k nZ nX : Colour) (dZ dX lX : ℝ) (hal : a ≠ l)
    (hxl : x ≠ l) (hpx : p ≠ x) (hmin : min a l ≤ p) (hmax : p ≤ max a l) :
    SegOK δ A (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) (readO z k p x) ∧
      segEnd A (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) (readO z k p x) =
        cfg2 z ⟨l, k, .look, nZ, dZ, l⟩
          ⟨x, k, .ew, ncU A k (co (other z) p x), x + (p - x) * lamU A k (co (other z) p x),
            lX⟩ := by
  have hla : l ≠ a := hal.symm
  have hlx : l ≠ x := hxl.symm
  simp only [segsimp, readO, hla, hlx, hpx, hmin, hmax]

lemma frames_readO (z : Fin 2) (κ : Colour) (p x : ℝ) : ∀ e ∈ readO z κ p x, FixedFrame sg e := by
  simp [readO, FixedFrame, oLook]

/-- The idle robot keeps its colour and takes off for `D`; the frozen robot `i`
completes its write and lands where it stands. -/
def keepOffO (i : Fin 2) (κ : Colour) (u w D : ℝ) : Seg :=
  [(other i, oLook (other i) κ u w), (other i, .bw), (other i, .ew), (other i, .bm D),
   (i, .ew), (i, .bm u), (i, .em)]

lemma keepOffO_ok (i : Fin 2) (u w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (keepOffO i κ u w (w + (u - w) * lamU A κ (co (other i) u w))) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (keepOffO i κ u w (w + (u - w) * lamU A κ (co (other i) u w))) =
        cfg2 i ⟨u, !f, .look, !f, u, u⟩
          ⟨w, ncU A κ (co (other i) u w), .em, ncU A κ (co (other i) u w),
            w + (u - w) * lamU A κ (co (other i) u w),
            w + (u - w) * lamU A κ (co (other i) u w)⟩ := by
  simp only [segsimp, keepOffO, huw]

lemma frames_keepOffO (i : Fin 2) (κ : Colour) (u w D : ℝ) :
    ∀ e ∈ keepOffO i κ u w D, FixedFrame sg e := by
  simp [keepOffO, FixedFrame, oLook]

/-! ## Steps from a frozen robot -/

/-- The idle robot, whose entry flips its colour, Looks and begins to write; the
frozen robot `i` lands on `v`. -/
lemma handoverKO (i : Fin 2) (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hv : B v) (hw : B w) (hD : B (w + (u - w) * lamU A κ (co (other i) u w)))
    (hn : ncU A κ (co (other i) u w) = !κ) (hwv : w - v ∉ K)
    (hDv : w + (u - w) * lamU A κ (co (other i) u w) - v ∉ K)
    (hcond : (!f) = κ → w + (u - w) * lamU A κ (co (other i) u w) ≠ w →
      ∃ v', KeepRunO A κ i w v v' ∧ w + (u - w) * lamU A κ (co (other i) u w) - v' ∉ K ∧
        w + (u - w) * lamU A κ (co (other i) u w) -
          (v' + (w - v') * lamU A κ (co i w v')) ∉ K) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalO i κ u v w) ∧
      HeldKO A B K (other i)
        (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalO i κ u v w)) := by
  obtain ⟨ok, hend⟩ := finalO_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw
    (ne_of_sub_nmem hwv).symm
  refine ⟨ok, ?_⟩
  rw [hend, hn, cfg2_swap i]
  refine ⟨w, _, v, κ, !f, !f, lQ, v, v, rfl, hw, hD, hv, hwv, hDv, ?_⟩
  rw [other_other]
  exact hcond

/-- The idle robot has the colour the frozen robot is leaving, and the frozen
robot owes a real move: keep-run, then handover. -/
lemma held_minus_stepKO (hL : LengthsO A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K)
    (hcond : ∃ w', KeepRunO A f (other i) u w w' ∧ v - w' ∉ K ∧
      v - (w' + (u - w') * lamU A f (co (other i) u w')) ∉ K) :
    ProgressKO δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun, hvw', hvD⟩ := hcond
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunKO_seg (δ := δ) hL i f u hrun f v lP hu nQ dQ lQ (ne_of_sub_nmem huw) hw
  refine ProgressKO.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handoverKO (δ := δ) (A := A) (B := B) (K := K) i u v w' f f n1 lP d1
    l1' huw' hv hw' (hL.dest f (other i) huw' hu hw') hn' (sub_nmem_comm hvw')
    (sub_nmem_comm hvD) (fun h => absurd h (bool_not_ne f))
  exact ⟨finalO i f u v w', ok2, by simp [finalO], frames_finalO i f u v w', other i,
    Or.inl held2, Or.inl rfl⟩

/-- The idle robot has the colour the frozen robot is leaving, and the frozen
robot owes no move: keep-run, then handover. No move reaches the frozen robot. -/
lemma held_sminus_stepKO (hL : LengthsO A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (huw : u - w ∉ K) :
    ProgressKO δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun⟩ := hL.keepRun f (other i) hu hw huw
  obtain ⟨-, huwK⟩ := hL.keepRun_nmem hrun hu hw huw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunKO_seg (δ := δ) hL i f u hrun f u lP hu nQ dQ lQ (ne_of_sub_nmem huw) hw
  refine ProgressKO.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handoverKO (δ := δ) (A := A) (B := B) (K := K) i u u w' f f n1 lP d1
    l1' huw' hu hw' (hL.dest f (other i) huw' hu hw') hn' (sub_nmem_comm huwK)
    (sub_nmem_comm (hL.cycle f (other i) hu hw' huwK)) (fun h => absurd h (bool_not_ne f))
  exact ⟨finalO i f u u w', ok2, by simp [finalO], frames_finalO i f u u w', other i,
    Or.inl held2, Or.inl rfl⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes a real move: it takes off, and the idle robot sees it in flight at a
point chosen so that the invariant holds again. -/
lemma held_plus_stepKO (hL : LengthsO A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K) (hvw : v - w ∉ K)
    (hvu : v ≠ u) :
    ProgressKO δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have hwv : w - v ∉ K := sub_nmem_comm hvw
  obtain ⟨vN, hrun⟩ := hL.keepRun (!f) i hw hv hwv
  obtain ⟨hbN, hwN⟩ := hL.keepRun_nmem hrun hw hv hwv
  have hwD := hL.cycle (!f) i hw hbN hwN
  obtain ⟨p, hp1, hp2, hpw, g1, g2, g3⟩ := hL.exists_generic (!f) (other i) hvu.symm hu hv hw
    hvw (sub_nmem_comm hwN) (sub_nmem_comm hwD)
  have hp : B p := hL.between hu hv hp1.le hp2.le
  have hDb : B (w + (p - w) * lamU A (!f) (co (other i) p w)) :=
    hL.dest (!f) (other i) hpw hp hw
  obtain ⟨ok, hend⟩ := flightO_ok (δ := δ) (A := A) i u v w p f nQ lP dQ lQ
    (ne_of_sub_nmem huw) (ne_of_sub_nmem hvw) hpw hp1.le hp2.le
  have hmem : (i, Event.em) ∈ flightO i (!f) v p w := by simp [flightO]
  by_cases hk : ncU A (!f) (co (other i) p w) = !f
  · have h0 := hL.stay (!f) _ (co_ne_zero (other i) hpw) hk
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) i v w
      (w + (p - w) * lamU A (!f) (co (other i) p w)) (!f) (!f) (!f)
      (ncU A (!f) (co (other i) p w)) v v lQ (ne_of_sub_nmem hvw)
    refine ⟨flightO i (!f) v p w ++
      launchSeg (other i) (w + (p - w) * lamU A (!f) (co (other i) p w)),
      ?_, List.mem_append_left _ hmem,
      frames_append (frames_flightO i (!f) v p w) (frames_launchSegO _ _), other i, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap i]
      exact Or.inr ⟨w, _, v, !f, !f, !f, _, v, v, rfl, hw, hDb, hv, ne_add_mul hpw.symm h0,
        sub_nmem_comm g1⟩
  · have hn' : ncU A (!f) (co (other i) p w) = !(!f) := bool_eq_not_of_ne hk
    refine ⟨flightO i (!f) v p w, ok, hmem, frames_flightO i (!f) v p w, other i, ?_,
      Or.inl rfl⟩
    rw [hend, hn', cfg2_swap i]
    refine Or.inl ⟨w, _, v, !f, !f, !f, lQ, v, v, rfl, hw, hDb, hv, hwv, g1, ?_⟩
    rw [other_other]
    exact fun _ _ => ⟨vN, hrun, g2, g3⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes no move. -/
lemma held_s_stepKO (hL : LengthsO A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (huw : u - w ∉ K) :
    ProgressKO δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have huw' : u ≠ w := ne_of_sub_nmem huw
  have hDb := hL.dest (!f) (other i) huw' hu hw
  have huD := hL.cycle (!f) (other i) hu hw huw
  by_cases hk : ncU A (!f) (co (other i) u w) = !f
  · -- it keeps its colour and takes off; the frozen robot lands where it stands
    have h0 := hL.stay (!f) _ (co_ne_zero (other i) huw') hk
    obtain ⟨ok, hend⟩ := keepOffO_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw'
    refine ⟨keepOffO i (!f) u w _, ok, by simp [keepOffO], frames_keepOffO i (!f) u w _,
      other i, ?_, Or.inl rfl⟩
    rw [hend, hk, cfg2_swap i]
    exact Or.inr ⟨w, _, u, !f, !f, !f, _, u, u, rfl, hw, hDb, hu, ne_add_mul huw'.symm h0, huD⟩
  · have hn : ncU A (!f) (co (other i) u w) = !(!f) := bool_eq_not_of_ne hk
    have h1 : lamU A (!f) (co (other i) u w) ≠ 1 := by
      intro h1
      apply huD
      rw [h1, show u - (w + (u - w) * 1) = 0 by ring]
      exact K.zero_mem
    by_cases hh : lamU A (!f) (co (other i) u w) = 1 / 2
    · -- it halves alone, back to the colour the frozen robot is leaving
      obtain ⟨ok1, end1⟩ := cycleO_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw' h1
      rw [hn, Bool.not_not] at end1
      refine ProgressKO.prepend _ ok1 (frames_cycleO _ _ _ _) ?_
      rw [end1]
      exact held_sminus_stepKO hL i u _ f f _ _ _ hu hDb huD
    · -- the handover: both robots read the same entry, and the two destinations
      -- differ by an offset outside `K`
      have hco : co i w u = co (other i) u w := (co_other i u w).symm
      have hsym : w + (u - w) * lamU A (!f) (co (other i) u w) -
          (u + (w - u) * lamU A (!f) (co i w u)) ∉ K := by
        rw [hco]
        rcases hL.sym (!f) i hw hu (sub_nmem_comm huw) with h | h
        · rw [hco] at h; exact absurd h hh
        · rw [hco] at h
          rwa [show w + (u - w) * lamU A (!f) (co (other i) u w) -
              (u + (w - u) * lamU A (!f) (co (other i) u w)) =
            (w - u) * (1 - 2 * lamU A (!f) (co (other i) u w)) by ring]
      have hstop : KeepRunO A (!f) i w u u := KeepRunO.stop u (by rw [hco]; exact hk)
      obtain ⟨ok, held⟩ := handoverKO (δ := δ) (A := A) (B := B) (K := K) i u u w f (!f) nQ lP
        dQ lQ huw' hu hw hDb hn (sub_nmem_comm huw) (sub_nmem_comm huD)
        (fun _ _ => ⟨u, hstop, sub_nmem_comm huD, hsym⟩)
      exact ⟨finalO i (!f) u u w, ok, by simp [finalO], frames_finalO i (!f) u u w, other i,
        Or.inl held, Or.inl rfl⟩

/-- Robot `z` is in flight; the other robot sees it at a point of its path chosen
so that the invariant holds again. -/
lemma flying_stepKO (hL : LengthsO A B K) (z : Fin 2) (a l x : ℝ) (k nZ nX : Colour)
    (dZ dX lX : ℝ) (ha : B a) (hl : B l) (hx : B x) (hal : a ≠ l) (hxl : x - l ∉ K) :
    ProgressKO δ A B K z (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) := by
  have hxl' : x ≠ l := ne_of_sub_nmem hxl
  obtain ⟨lN, hrun⟩ := hL.keepRun k z hx hl hxl
  obtain ⟨hbN, hxN⟩ := hL.keepRun_nmem hrun hx hl hxl
  have hxD := hL.cycle k z hx hbN hxN
  obtain ⟨p, hp1, hp2, hpx, g1, g2, g3⟩ := hL.exists_generic k (other z) hal ha hl hx
    (sub_nmem_comm hxl) (sub_nmem_comm hxN) (sub_nmem_comm hxD)
  have hp : B p := hL.between ha hl hp1.le hp2.le
  have hDb : B (x + (p - x) * lamU A k (co (other z) p x)) := hL.dest k (other z) hpx hp hx
  obtain ⟨ok, hend⟩ := readO_ok (δ := δ) (A := A) z a l x p k nZ nX dZ dX lX hal hxl' hpx
    hp1.le hp2.le
  have hmem : (z, Event.em) ∈ readO z k p x := by simp [readO]
  by_cases hk : ncU A k (co (other z) p x) = k
  · have h0 := hL.stay k _ (co_ne_zero (other z) hpx) hk
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) z l x
      (x + (p - x) * lamU A k (co (other z) p x)) k nZ k (ncU A k (co (other z) p x)) dZ l lX
      hxl'.symm
    refine ⟨readO z k p x ++ launchSeg (other z) (x + (p - x) * lamU A k (co (other z) p x)),
      ?_, List.mem_append_left _ hmem,
      frames_append (frames_readO z k p x) (frames_launchSegO _ _), other z, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap z]
      exact Or.inr ⟨x, _, l, k, k, nZ, _, dZ, l, rfl, hx, hDb, hl, ne_add_mul hpx.symm h0,
        sub_nmem_comm g1⟩
  · have hn' : ncU A k (co (other z) p x) = !k := bool_eq_not_of_ne hk
    refine ⟨readO z k p x, ok, hmem, frames_readO z k p x, other z, ?_, Or.inl rfl⟩
    rw [hend, hn', cfg2_swap z]
    refine Or.inl ⟨x, _, l, k, k, nZ, lX, dZ, l, rfl, hx, hDb, hl, hxl, g1, ?_⟩
    rw [other_other]
    exact fun _ _ => ⟨lN, hrun, g2, g3⟩

/-! ## The adversary -/

lemma live_stepKO (hL : LengthsO A B K) (i : Fin 2) (c : Config) (hc : LiveKO A B K i c) :
    ProgressKO δ A B K i c := by
  rcases hc with ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, rfl, hu, hv, hw, huw, hvw, hcond⟩ |
    ⟨a, l, x, k, nZ, nX, dZ, dX, lX, rfl, ha, hl, hx, hal, hxl⟩
  · obtain rfl | rfl := Bool.eq_or_eq_not κ f
    · by_cases hvu : v = u
      · subst hvu
        exact held_sminus_stepKO hL i v w κ nQ lP dQ lQ hv hw huw
      · exact held_minus_stepKO hL i u v w κ nQ lP dQ lQ hu hv hw huw (hcond rfl hvu)
    · by_cases hvu : v = u
      · subst hvu
        exact held_s_stepKO hL i v w f nQ lP dQ lQ hv hw huw
      · exact held_plus_stepKO hL i u v w f nQ lP dQ lQ hu hv hw huw hvw hvu
  · exact flying_stepKO hL i a l x k nZ nX dZ dX lX ha hl hx hal hxl

lemma live_stepsKO (hL : LengthsO A B K) (c : Config) (hc : ∃ i, LiveKO A B K i c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, LiveKO A B K i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, FixedFrame sg x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, m1, fr1, j, live1, hj⟩ := live_stepKO (δ := δ) hL i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨j, live1⟩, m1, fr1⟩
  · by_cases hm : (other i, Event.em) ∈ l1
    · exact ⟨l1, ok1, ⟨j, live1⟩, hm, fr1⟩
    · obtain rfl : j = other i := hj.resolve_right hm
      obtain ⟨l2, ok2, m2, fr2, j2, live2, -⟩ := live_stepKO (δ := δ) hL (other i) _ live1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩, List.mem_append_right _ m2,
        frames_append fr1 fr2⟩
      rw [segEnd_append]; exact live2

/-! ## The start

Robot `0` stands at `0` and robot `1` at `d > 0`; both see each other at the
signed coordinate `d`. -/

/-- From both robots idle with colour `κ` at a coordinate `d ∉ K` whose entry
does not flip and halve, robot `0` Looks and the invariant is reached. -/
lemma start_liveKO (hL : LengthsO A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (hnh : ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)) :
    ∃ pre : Seg, SegOK δ A (startGap κ d) pre ∧ (∀ e ∈ pre, FixedFrame sg e) ∧
      ∃ i, LiveKO A B K i (segEnd A (startGap κ d) pre) := by
  have hd0K : d - 0 ∉ K := by rwa [sub_zero]
  have h0dK : 0 - d ∉ K := sub_nmem_comm hd0K
  have hc0 : co 0 d 0 = d := by simp
  have hc1 : co (other 0) 0 d = d := by simp
  have hc1' : co 1 0 d = d := by simp
  have hbD : B (d * lamU A κ d) := by
    have h := hL.dest κ 0 hd.ne' hbd hb0
    rwa [hc0, show (0 : ℝ) + (d - 0) * lamU A κ d = d * lamU A κ d by ring] at h
  have hres : d - d * lamU A κ d ∉ K := by
    have h := hL.res κ 0 hbd hb0 hd0K
    rwa [hc0, show (d - 0) * (1 - lamU A κ d) = d - d * lamU A κ d by ring] at h
  obtain ⟨ok, hend⟩ := look_bwO (δ := δ) (A := A) κ κ κ 0 d 0 0 d d hd.ne
  rw [sub_zero, zero_add] at hend
  have hfr : ∀ e ∈ [((0 : Fin 2), oLook 0 κ d 0), (0, Event.bw)], FixedFrame sg e := by
    simp [FixedFrame, oLook]
  by_cases hk : ncU A κ d = κ
  · -- robot `0` keeps its colour and takes off
    have h0 : lamU A κ d ≠ 0 := hL.stay κ d hd.ne' hk
    obtain ⟨ok2, end2⟩ := launch_self_ok (δ := δ) (A := A) 0 d 0 (d * lamU A κ d) κ κ κ
      (ncU A κ d) d d 0 hd.ne'
    refine ⟨_ ++ launchSeg 0 (d * lamU A κ d), ?_, frames_append hfr (frames_launchSegO _ _),
      0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show LiveKO A B K 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend, end2, hk]
      refine Or.inr ⟨0, _, d, κ, κ, κ, _, d, d, rfl, hb0, hbD, hbd, fun h => h0 ?_, hres⟩
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' hd.ne'
      · exact h'
  have hn : ncU A κ d = !κ := bool_eq_not_of_ne hk
  rw [hn] at hend
  have hh : lamU A κ d ≠ 1 / 2 := fun hh => hnh ⟨hn, hh⟩
  -- robot `0` is frozen in a flipping window; robot `1` reads the same entry
  have hsym : d * lamU A κ d - (d + (0 - d) * lamU A κ (co (other 0) 0 d)) ∉ K := by
    rw [hc1]
    rcases hL.sym κ 1 hb0 hbd h0dK with h | h
    · rw [hc1'] at h; exact absurd h hh
    · rw [hc1'] at h
      rwa [show d * lamU A κ d - (d + (0 - d) * lamU A κ d) =
        (0 - d) * (1 - 2 * lamU A κ d) by ring]
  refine ⟨_, ok, hfr, 0, ?_⟩
  show LiveKO A B K 0 (segEnd A (cfg2 0 _ _) _)
  rw [hend]
  refine Or.inl ⟨0, _, d, κ, κ, κ, 0, d, d, rfl, hb0, hbD, hbd, h0dK, sub_nmem_comm hres,
    fun _ _ => ⟨d, KeepRunO.stop d ?_, sub_nmem_comm hres, hsym⟩⟩
  rw [hc1, hn]
  exact bool_not_ne κ

/-- If every entry flips and halves at `d`, `d / 2` and `d / 4`: both robots
Look at once, robot `0` lands on the midpoint, halves on towards robot `1`, and
the invariant is reached with robot `1` still frozen. -/
lemma start_halveKO (hL : LengthsO A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (h1 : ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
    (h2 : ncU A (!κ) (d / 2) = !(!κ) ∧ lamU A (!κ) (d / 2) = 1 / 2)
    (h3 : ncU A κ (d / 4) = !κ ∧ lamU A κ (d / 4) = 1 / 2) :
    ∃ pre : Seg, SegOK δ A (startGap κ d) pre ∧ (∀ e ∈ pre, FixedFrame sg e) ∧
      ∃ i, LiveKO A B K i (segEnd A (startGap κ d) pre) := by
  have hc : co (other 1) d 0 = d := by simp
  have hst : startGap κ d = cfg2 1 ⟨d, κ, .look, κ, d, d⟩ ⟨0, κ, .look, κ, 0, 0⟩ :=
    cfg2_swap 0 _ _
  have hdm : d ≠ d / 2 := by intro h; linarith
  have hbm : B (d / 2) := hL.between hb0 hbd (by rw [min_eq_left hd.le]; linarith)
    (by rw [max_eq_right hd.le]; linarith)
  have hy : co (other 1) d (d / 2) = d / 2 := by simp only [other_one, co_zero]; ring
  obtain ⟨okF, endF⟩ := formO_ok (δ := δ) (A := A) 1 d 0 κ κ κ d d 0 0 hd.ne'
    (by rw [hc]; exact h1.2)
  rw [hc, h1.1, show d + (0 - d) * (1 / 2 : ℝ) = d / 2 by ring,
    show (0 : ℝ) + (d - 0) * (1 / 2) = d / 2 by ring] at endF
  have hl1 : lamU A (!κ) (co (other 1) d (d / 2)) ≠ 1 := by rw [hy, h2.2]; norm_num
  obtain ⟨okC, endC⟩ := cycleO_ok (δ := δ) (A := A) 1 d (d / 2) (d / 2) κ (!κ) (!κ) d
    (d / 2) (d / 2) hdm hl1
  rw [hy, h2.1, h2.2, Bool.not_not,
    show d / 2 + (d - d / 2) * (1 / 2 : ℝ) = 3 * d / 4 by ring] at endC
  -- the offsets that the invariant needs, rational multiples of `d`
  have hq : ∀ (q : ℚ), q ≠ 0 → ∀ y : ℝ, y = (q : ℝ) * d → y ∉ K := by
    intro q hq y hy'
    rw [hy']
    exact rat_mul_nmem hdK q hq
  have hb3 : B (3 * d / 4) := hL.between hb0 hbd (by rw [min_eq_left hd.le]; linarith)
    (by rw [max_eq_right hd.le]; linarith)
  have hd4 : co (other 1) d (3 * d / 4) = d / 4 := by simp only [other_one, co_zero]; ring
  refine ⟨formO A 1 κ d 0 ++ cycleO A (other 1) (!κ) d (d / 2), ?_,
    frames_append (frames_formO 1 κ d 0) (frames_cycleO _ _ _ _), 1, ?_⟩
  · rw [hst, SegOK_append, endF]; exact ⟨okF, okC⟩
  · rw [hst, segEnd_append, endF, endC]
    refine Or.inl ⟨d, d / 2, 3 * d / 4, κ, κ, κ, d, 3 * d / 4, 3 * d / 4, rfl, hbd, hbm, hb3,
      hq (1 / 4) (by norm_num) _ (by push_cast; ring),
      hq (-1 / 4) (by norm_num) _ (by push_cast; ring), fun _ _ => ?_⟩
    have hstop : KeepRunO A κ (other 1) d (3 * d / 4) (3 * d / 4) :=
      KeepRunO.stop _ (by rw [hd4, h3.1]; exact bool_not_ne κ)
    refine ⟨3 * d / 4, hstop, hq (-1 / 4) (by norm_num) _ (by push_cast; ring), ?_⟩
    rw [hd4, h3.2]
    exact hq (-3 / 8) (by norm_num) _ (by push_cast; ring)

/-! ## The theorems -/

/-- Under the hypotheses `LengthsO A B K`, with both robots starting in `B`, the
adversary refutes the algorithm, even with fixed frames. -/
theorem no_mirror_of_lengths (hX : 0 < X) (h0 : B 0) (hXB : B X) (hL : LengthsO A B K) :
    ¬ SolvesRendezvousMirror δ A := by
  have hB : ∀ d, 0 ≤ d → d ≤ X → B d := fun d h1 h2 =>
    hL.between h0 hXB (by rw [min_eq_left hX.le]; exact h1) (by rw [max_eq_right hX.le]; exact h2)
  obtain ⟨d0, hd0, hd0K⟩ : ∃ d, d ∈ Set.Ioo 0 X ∧ d ∉ K := by
    by_contra h
    push_neg at h
    have hc := hL.count.mono (fun d hd => h d hd)
    rw [Cardinal.Real.Ioo_countable_iff] at hc
    linarith
  have run : ∀ (κ : Colour) (d : ℝ), 0 < d → ∀ pre : Seg, SegOK δ A (startGap κ d) pre →
      (∀ e ∈ pre, FixedFrame sg e) →
      (∃ i, LiveKO A B K i (segEnd A (startGap κ d) pre)) → ¬ SolvesRendezvousMirror δ A :=
    fun κ d hd pre ok fr live =>
      not_mirror_of_steps (fun c => ∃ i, LiveKO A B K i c) _ (initial_startGap κ hd.ne') pre ok
        fr live (live_stepsKO hL)
  by_cases hS : ∃ d κ, 0 < d ∧ d ≤ X ∧ d ∉ K ∧ ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
  · obtain ⟨d, κ, hd, hdX, hdK, hnh⟩ := hS
    obtain ⟨pre, ok, fr, live⟩ := start_liveKO (δ := δ) hL κ hd h0 (hB d hd.le hdX) hdK hnh
    exact run κ d hd pre ok fr live
  · push_neg at hS
    have hd0' : 0 < d0 := hd0.1
    have h2 : d0 / 2 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 2) (by norm_num)
      rwa [show ((1 / 2 : ℚ) : ℝ) * d0 = d0 / 2 by push_cast; ring] at this
    have h4 : d0 / 4 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 4) (by norm_num)
      rwa [show ((1 / 4 : ℚ) : ℝ) * d0 = d0 / 4 by push_cast; ring] at this
    obtain ⟨pre, ok, fr, live⟩ := start_halveKO (δ := δ) hL false hd0' h0
      (hB d0 hd0'.le hd0.2.le) hd0K (hS d0 false hd0' hd0.2.le hd0K)
      (hS (d0 / 2) (!false) (by linarith) (by linarith [hd0.2]) h2)
      (hS (d0 / 4) false (by linarith) (by linarith [hd0.2]) h4)
    exact run false d0 hd0' pre ok fr live

/-! ## Entries from a countable field -/

lemma abs_entry {y lam : ℝ} (h : (lam ∈ K ∧ lam ≠ 1) ∨ y * lam ∈ K) :
    (lam ∈ K ∧ lam ≠ 1) ∨ |y| * lam ∈ K := by
  rcases h with h | h
  · exact Or.inl h
  · right
    rcases abs_choice y with hy | hy
    · rwa [hy]
    · rw [hy]
      simpa using K.neg_mem h

/-- An entry read at the signed coordinate `co j a b`, in the form that
`res_of_entry` and `sym_of_entry` of `Lengths.lean` take. -/
lemma entry_co {j : Fin 2} {a b lam : ℝ} (h : (lam ∈ K ∧ lam ≠ 1) ∨ co j a b * lam ∈ K) :
    (lam ∈ K ∧ lam ≠ 1) ∨ |a - b| * lam ∈ K := by
  rw [← abs_co j a b]
  exact abs_entry h

/-- Keep-runs from a set of signed coordinates that keep-runs never leave, and
on which no entry keeps the colour and heads for the other robot, end; or the
algorithm fails with fixed frames. -/
lemma reachO_of_closed (hsolve : SolvesRendezvousMirror δ A) (G : ℝ → Prop)
    (hG0 : ∀ y, G y → y ≠ 0)
    (hG1 : ∀ κ y, G y → ncU A κ y = κ → lamU A κ y ≠ 1 ∧ G ((1 - lamU A κ y) * y))
    (κ : Colour) {y : ℝ} (hy : G y) : ReachO A κ y := by
  have key : ∀ κ' y', HaltsO A κ' y' → G y' → ReachO A κ' y' := by
    intro κ' y' hh
    induction hh with
    | mk κ' y' _ _ ih1 _ =>
      intro hy'
      by_cases hk : ncU A κ' y' = κ'
      · obtain ⟨h1, hG⟩ := hG1 κ' y' hy' hk
        exact ReachO.keep y' hk h1 (ih1 hk h1 hG)
      · exact ReachO.flip y' hk
  by_contra h
  exact no_mirror_of_endless_simple_run (hG0 y hy) (fun hh => h (key _ _ hh hy)) hsolve

/-- An entry from `K` at a coordinate outside `K` keeps the colour only with a
fraction other than `1`, and leaves the coordinate outside `K`. -/
lemma keep_of_entry {lam y : ℝ} (hy : y ∉ K) (h : (lam ∈ K ∧ lam ≠ 1) ∨ y * lam ∈ K) :
    lam ≠ 1 ∧ (1 - lam) * y ∉ K := by
  have hr := res_of_entry hy (abs_entry h)
  refine ⟨fun h1 => hr ?_, by rwa [mul_comm]⟩
  rw [h1, sub_self, mul_zero]
  exact K.zero_mem

/-- **Fractions or lengths from a countable field, near zero, fixed frames.**
Let `K` be a countable subfield of `ℝ`, such as `ℚ`. Suppose that, at every
signed coordinate `y` with `|y|` up to some `X`, a robot that reads its own
colour heads for a point between itself and the other robot, and that either the
fraction `λ(y)` of the way lies in `K` and is not `1`, or the move `y * λ(y)` in
its own frame lies in `K`. Then the algorithm does not solve rendezvous, even
when each robot keeps its unit and its orientation. Which entry, and the next
colour, may depend in any way on the colour, the distance and the side. -/
theorem no_mirror_of_field_lengths_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ y, y ≠ 0 → |y| ≤ X → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hent : ∀ κ y, y ≠ 0 → |y| ≤ X →
      (lamU A κ y ∈ K ∧ lamU A κ y ≠ 1) ∨ y * lamU A κ y ∈ K) :
    ¬ SolvesRendezvousMirror δ A := by
  intro hsolve
  have hu : ∀ κ j {a b : ℝ}, a ≠ b → Box X a → Box X b →
      0 ≤ lamU A κ (co j a b) ∧ lamU A κ (co j a b) ≤ 1 :=
    fun κ j _ _ hab ha hb => hunit κ _ (co_ne_zero j hab) (by rw [abs_co]; exact ha.dist hb)
  have he : ∀ κ j {a b : ℝ}, Box X a → Box X b → a - b ∉ K →
      (lamU A κ (co j a b) ∈ K ∧ lamU A κ (co j a b) ≠ 1) ∨
        |a - b| * lamU A κ (co j a b) ∈ K :=
    fun κ j _ _ ha hb h => entry_co (hent κ _ (co_ne_zero j (ne_of_sub_nmem h))
      (by rw [abs_co]; exact ha.dist hb))
  -- keep-runs from coordinates outside `K` stay outside `K` and do not grow
  have hG1 : ∀ κ y, (y ∉ K ∧ |y| ≤ X) → ncU A κ y = κ →
      lamU A κ y ≠ 1 ∧ ((1 - lamU A κ y) * y ∉ K ∧ |(1 - lamU A κ y) * y| ≤ X) := by
    rintro κ y ⟨hyK, hyX⟩ -
    have hy0 := ne_zero_of_nmem hyK
    obtain ⟨h1, hr⟩ := keep_of_entry hyK (hent κ y hy0 hyX)
    obtain ⟨hl0, hl1⟩ := hunit κ y hy0 hyX
    refine ⟨h1, hr, ?_⟩
    rw [abs_mul]
    calc |1 - lamU A κ y| * |y| ≤ 1 * |y| := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ = |y| := one_mul _
      _ ≤ X := hyX
  have hreach : ∀ κ y, y ∉ K ∧ |y| ≤ X → ReachO A κ y := fun κ y hy =>
    reachO_of_closed hsolve (fun y => y ∉ K ∧ |y| ≤ X) (fun y hy => ne_zero_of_nmem hy.1) hG1
      κ hy
  refine no_mirror_of_lengths (B := Box X) (K := K) hX ⟨le_rfl, hX.le⟩ ⟨hX.le, le_rfl⟩
    ⟨fun {_ _ _} ha hb h1 h2 => Box.of_between ha hb h1 h2,
      fun κ j {_ _} huw hu' hw => hw.combo hu' (hu κ j huw hu' hw).1 (hu κ j huw hu' hw).2,
      hK, fun κ ℓ hℓ => ?_,
      fun κ j {_ _} ha hb h => res_of_entry h (he κ j ha hb h),
      fun κ j {_ _} ha hb h => sym_of_entry h (he κ j ha hb h),
      fun κ j {_ _} ha hb h => hreach κ _ ⟨co_nmem j h, by rw [abs_co]; exact ha.dist hb⟩,
      fun κ y hy hk h0 => no_mirror_of_keep_stay hy hk h0 hsolve⟩ hsolve
  refine (level_of_entry hK hℓ (P := fun y => y ≠ 0 ∧ |y| ≤ X)
    (fun y hy => hent κ y hy.1 hy.2)).mono ?_
  rintro y ⟨j, a, b, hab, ha, hb, rfl, h⟩
  exact ⟨⟨co_ne_zero j hab, by rw [abs_co]; exact ha.dist hb⟩, h⟩

/-- **Fractions or lengths from a countable field, at every coordinate, fixed
frames.** The same at every signed coordinate, with **no condition on the range
of the fractions**: a robot may move away from the other robot, or past it by
any length. -/
theorem no_mirror_of_field_lengths (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ≠ 0 → (lamU A κ y ∈ K ∧ lamU A κ y ≠ 1) ∨ y * lamU A κ y ∈ K) :
    ¬ SolvesRendezvousMirror δ A := by
  intro hsolve
  have he : ∀ κ j {a b : ℝ}, a - b ∉ K →
      (lamU A κ (co j a b) ∈ K ∧ lamU A κ (co j a b) ≠ 1) ∨
        |a - b| * lamU A κ (co j a b) ∈ K :=
    fun κ j _ _ h => entry_co (hent κ _ (co_ne_zero j (ne_of_sub_nmem h)))
  have hreach : ∀ κ y, y ∉ K → ReachO A κ y := fun κ y hy =>
    reachO_of_closed hsolve (fun y => y ∉ K) (fun y hy => ne_zero_of_nmem hy)
      (fun κ y hy _ => keep_of_entry hy (hent κ y (ne_zero_of_nmem hy))) κ hy
  refine no_mirror_of_lengths (B := fun _ => True) (K := K) (X := 1) one_pos trivial trivial
    ⟨fun {_ _ _} _ _ _ _ => trivial, fun _ _ {_ _} _ _ _ => trivial, hK, fun κ ℓ hℓ => ?_,
      fun κ j {_ _} _ _ h => res_of_entry h (he κ j h),
      fun κ j {_ _} _ _ h => sym_of_entry h (he κ j h),
      fun κ j {_ _} _ _ h => hreach κ _ (co_nmem j h),
      fun κ y hy hk h0 => no_mirror_of_keep_stay hy hk h0 hsolve⟩ hsolve
  refine (level_of_entry hK hℓ (P := fun y => y ≠ 0) (fun y hy => hent κ y hy)).mono ?_
  rintro y ⟨j, a, b, hab, -, -, rfl, h⟩
  exact ⟨co_ne_zero j hab, h⟩

/-! ## Rational fractions or rational moves -/

/-- **Rational fractions or rational moves, near zero, fixed frames.** At every
signed coordinate `y` with `|y|` up to some `X`, a robot that reads its own
colour heads for a point between itself and the other robot, by a rational
fraction other than `1` or by a rational move. Then the algorithm does not solve
rendezvous, even when each robot keeps its unit and its orientation. This covers
steps of fixed rational length, such as `1`, mixed in any way, depending on the
side, with `Stay`, `ToHalf` and the other rational fractions below `1`. -/
theorem no_mirror_of_rational_lengths_near (hX : 0 < X)
    (hunit : ∀ κ y, y ≠ 0 → |y| ≤ X → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hent : ∀ κ y, y ≠ 0 → |y| ≤ X →
      (∃ q : ℚ, q ≠ 1 ∧ lamU A κ y = q) ∨ ∃ q : ℚ, y * lamU A κ y = q) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_field_lengths_near (K := ratField) hX ratField_countable hunit
    fun κ y hy hyX => rat_entry (hent κ y hy hyX)

/-- **Rational fractions or rational moves, at every coordinate, fixed frames**,
with no condition on the range of the fractions. -/
theorem no_mirror_of_rational_lengths
    (hent : ∀ κ y, y ≠ 0 →
      (∃ q : ℚ, q ≠ 1 ∧ lamU A κ y = q) ∨ ∃ q : ℚ, y * lamU A κ y = q) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_field_lengths (K := ratField) ratField_countable
    fun κ y hy => rat_entry (hent κ y hy)

theorem no_fixedFrame_of_field_lengths_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ y, y ≠ 0 → |y| ≤ X → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hent : ∀ κ y, y ≠ 0 → |y| ≤ X →
      (lamU A κ y ∈ K ∧ lamU A κ y ≠ 1) ∨ y * lamU A κ y ∈ K) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun h => no_mirror_of_field_lengths_near hX hK hunit hent h.mirror

theorem no_fixedFrame_of_field_lengths (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ≠ 0 → (lamU A κ y ∈ K ∧ lamU A κ y ≠ 1) ∨ y * lamU A κ y ∈ K) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun h => no_mirror_of_field_lengths hK hent h.mirror

/-- **Quantized moves, fixed frames.** A robot that reads its own colour stays,
heads for the midpoint, or moves towards the other robot by `2^⌊log₂ |y|⌋` or by
half of it, in any combination depending on the colour, the distance and the
side: the algorithm fails, even when each robot keeps its unit and its
orientation. -/
theorem no_mirror_of_quantized
    (hent : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨
      |y| * lamU A κ y = 2 ^ Int.log 2 |y| ∨ |y| * lamU A κ y = 2 ^ (Int.log 2 |y| - 1)) :
    ¬ SolvesRendezvousMirror δ A := by
  have hsign : ∀ y lam : ℝ, ∀ q : ℚ, |y| * lam = q → ∃ q' : ℚ, y * lam = q' := by
    intro y lam q h
    rcases abs_choice y with hy | hy
    · exact ⟨q, by rw [← h, hy]⟩
    · exact ⟨-q, by rw [Rat.cast_neg, ← h, hy]; ring⟩
  refine no_mirror_of_rational_lengths fun κ y hy => ?_
  rcases hent κ y hy with h | h | h | h
  · exact Or.inl ⟨0, by norm_num, by rw [h]; norm_num⟩
  · exact Or.inl ⟨1 / 2, by norm_num, by rw [h]; norm_num⟩
  · exact Or.inr (hsign y _ (2 ^ Int.log 2 |y|) (by rw [h]; push_cast; rfl))
  · exact Or.inr (hsign y _ (2 ^ (Int.log 2 |y| - 1)) (by rw [h]; push_cast; rfl))

end

end RegularLights
