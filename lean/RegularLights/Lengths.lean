import RegularLights.Fractions

/-!
# Fixed units: fractions or lengths from a countable field

`Fractions.lean` refutes every algorithm whose moves have each length taken at
countably many distances only. A **move of fixed length** on a whole range of
distances defeats its adversary: reading the other robot in flight at another
point no longer changes the destination.

This file refutes, with a common known unit, every algorithm whose same-colour
entries are, at each distance `x`, either a **fraction** `λ(x)` of the way
towards the other robot that lies in a countable subfield `K` of `ℝ`, or a
**length** `x * λ(x)` that lies in `K`, provided the robot heads exactly for the
other robot (`λ(x) = 1`) only at distances in `K`
(`no_rendezvous_of_field_lengths_near`, with fractions in `[0, 1]` at small
distances; `no_rendezvous_of_field_lengths`, at every distance, with no
condition on the range of the fractions). For `K = ℚ`: rational fractions or
rational lengths (`no_rendezvous_of_rational_lengths_near`,
`no_rendezvous_of_rational_lengths`). This covers steps of fixed length, steps
of length `2^⌊log₂ x⌋`, and their mixtures with `Stay`, `ToHalf` and any
rational fraction other than `1`. Which entry, and the next colour, may depend
in any way on the colour and on the measured distance.

## The adversary

The start distance `d` is chosen outside `K`. The adversary is that of
`Fractions.lean`, and every gap it needs stays outside `K`: if `g ∉ K`, then a
move by a fraction `λ ∈ K`, `λ ≠ 1`, leaves the offset `g * (1 - λ) ∉ K`, and a
move by a length `ℓ ∈ K` leaves `g - ℓ ∉ K` (`Lengths.res`). So no move ever
reaches the other robot, and a move of length in `K` never lands on a point at
an offset outside `K`. Reads in flight avoid `c + K` instead of `c`
(`Lengths.exists_generic`): a point of the segment sends the robot to `c + m`
only if its length of move is `c - w + m ∉ K`, which only fractions in `K`
produce, at countably many distances.

The forms are those of `Fractions.lean`, with `≠` strengthened to "the
difference is not in `K`" (`HeldK`, `FlyingK`). Since no move reaches, the
crossing and the robot stepping off a destination never occur, and the range of
the fractions is never used: it only serves to keep the robots in `[0, X]` in
the near version. The one place where two destinations computed at the same
distance could coincide is a handover at a stay; there the two destinations
differ by `g * (1 - 2λ)`, outside `K` unless `λ = 1/2` (`Lengths.sym`).

## What it does not cover

A robot that heads exactly for the other robot on uncountably many distances
(the fraction `1`, `ToOther`), together with moves of fixed length: a robot may
then land exactly where the other robot was, while that robot steps away by a
length of `K`; the gap is then in `K`, and moves of fixed length can close it.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {B : ℝ → Prop} {K : Subfield ℝ} {X : ℝ}

/-! ## Hypotheses -/

/-- What the adversary of this file uses, on a set `B` of positions that
contains the starting points and a countable subfield `K`. An offset outside `K`
stays outside `K` after a move (`res`); two destinations computed at the same
distance from both ends differ by an offset outside `K` unless the fraction is
`1/2` (`sym`); and each length outside `K` is taken at countably many distances
(`level`). -/
structure Lengths (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) : Prop where
  between : ∀ {a b p : ℝ}, B a → B b → min a b ≤ p → p ≤ max a b → B p
  dest : ∀ (κ : Colour) {u w : ℝ}, u ≠ w → B u → B w → B (w + (u - w) * lamU A κ |u - w|)
  count : (K : Set ℝ).Countable
  level : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
    {x | ∃ a b, a ≠ b ∧ B a ∧ B b ∧ |a - b| = x ∧ x * lamU A κ x = ℓ}.Countable
  res : ∀ (κ : Colour) {a b : ℝ}, B a → B b → a - b ∉ K →
    (a - b) * (1 - lamU A κ |a - b|) ∉ K
  sym : ∀ (κ : Colour) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ |a - b| = 1 / 2 ∨ (a - b) * (1 - 2 * lamU A κ |a - b|) ∉ K
  reach : ∀ (κ : Colour) {a b : ℝ}, a ≠ b → B a → B b → Reach A κ |a - b|

lemma ne_of_sub_nmem {a b : ℝ} (h : a - b ∉ K) : a ≠ b := by
  rintro rfl
  exact h (by rw [sub_self]; exact K.zero_mem)

lemma sub_nmem_comm {a b : ℝ} (h : a - b ∉ K) : b - a ∉ K := by
  intro h'
  apply h
  rw [← neg_sub]
  exact K.neg_mem h'

lemma add_nmem {g m : ℝ} (h : g ∉ K) (hm : m ∈ K) : g + m ∉ K := by
  intro h'
  apply h
  simpa using K.sub_mem h' hm

lemma neg_nmem {g : ℝ} (h : g ∉ K) : -g ∉ K := by
  intro h'
  apply h
  simpa using K.neg_mem h'

/-- A nonzero rational multiple of a point outside `K` is outside `K`. -/
lemma rat_mul_nmem {d : ℝ} (hd : d ∉ K) (q : ℚ) (hq : q ≠ 0) : (q : ℝ) * d ∉ K := by
  intro h
  apply hd
  have := K.mul_mem (SubfieldClass.ratCast_mem K q⁻¹) h
  rwa [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hq, Rat.cast_one, one_mul] at this

lemma Lengths.keep_ne_one (hL : Lengths A B K) {κ : Colour} {a b : ℝ} (hab : a ≠ b) (ha : B a)
    (hb : B b) (hk : ncU A κ |a - b| = κ) : lamU A κ |a - b| ≠ 1 := by
  have hr := hL.reach κ hab ha hb
  generalize |a - b| = x at hr hk ⊢
  cases hr with
  | flip _ hf => exact absurd hk hf
  | keep _ _ hl _ => exact hl

lemma Lengths.keep_ne_zero (hL : Lengths A B K) {κ : Colour} {a b : ℝ} (hab : a ≠ b) (ha : B a)
    (hb : B b) (hk : ncU A κ |a - b| = κ) : lamU A κ |a - b| ≠ 0 :=
  (hL.reach κ hab ha hb).lam_ne_zero hk

/-- A robot at `w` that moves towards `u`, at an offset outside `K`, stays at an
offset outside `K`. In particular it does not reach `u`. -/
lemma Lengths.cycle (hL : Lengths A B K) (κ : Colour) {u w : ℝ} (hu : B u) (hw : B w)
    (h : u - w ∉ K) : u - (w + (u - w) * lamU A κ |u - w|) ∉ K := by
  have := hL.res κ hu hw h
  rwa [show (u - w) * (1 - lamU A κ |u - w|) = u - (w + (u - w) * lamU A κ |u - w|) by ring]
    at this

lemma Lengths.keepRun (hL : Lengths A B K) (κ : Colour) {u w : ℝ} (huw : u ≠ w)
    (hu : B u) (hw : B w) : ∃ w', KeepRun A κ u w w' :=
  keepRun_exists κ u (hL.reach κ huw hu hw) w huw rfl

/-- A keep-run keeps the offset outside `K`. -/
lemma Lengths.keepRun_nmem (hL : Lengths A B K) {κ : Colour} {u w w' : ℝ}
    (h : KeepRun A κ u w w') (hu : B u) : B w → u - w ∉ K → B w' ∧ u - w' ∉ K := by
  induction h with
  | stop w _ => exact fun hw h => ⟨hw, h⟩
  | step w w' _ _ ih =>
    intro hw h
    exact ih (hL.dest κ (ne_of_sub_nmem h) hu hw) (hL.cycle κ hu hw h)

/-- The cycles of a keep-run, while robot `i` stays frozen in a flipping window. -/
lemma keepRunK_seg (hL : Lengths A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRun A κ u w w') (f : Colour) (v lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u ≠ w → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l =
        cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w', κ, .look, nQ', dQ', lQ'⟩ ∧
      u ≠ w' ∧ B w' ∧ ncU A κ |u - w'| = !κ ∧ ∀ e ∈ l, UnitFrame (fun _ => 1) e := by
  induction h with
  | stop w hf =>
    intro nQ dQ lQ huw hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, huw, hw, bool_eq_not_of_ne hf, by simp⟩
  | step w w' hk _ ih =>
    intro nQ dQ lQ huw hw
    have hl := hL.keep_ne_one huw hu hw hk
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, hn2, fr2⟩ :=
      ih _ _ _ (window_sep huw hl) (hL.dest κ huw hu hw)
    refine ⟨cycleU A (other i) κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2, hn2, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU (other i) κ u w huw e h
      · exact fr2 e h

/-! ## Choosing a point in flight -/

/-- The points of a segment from which a robot at `w` is sent into `c + K` form a
countable set, when `c - w ∉ K`. -/
lemma Lengths.bad_countable (hL : Lengths A B K) (κ : Colour) {a b : ℝ} (ha : B a) (hb : B b)
    {w : ℝ} (hw : B w) {c : ℝ} (hc : c - w ∉ K) :
    {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
      w + (p - w) * lamU A κ |p - w| - c ∈ K}.Countable := by
  refine (Set.Countable.biUnion hL.count fun m hm =>
    ((hL.level κ (c - w + m) (add_nmem hc hm)).image (fun x => w + x)).union
      ((hL.level κ (-(c - w + m)) (neg_nmem (add_nmem hc hm))).image
        (fun x => w - x))).mono ?_
  rintro p ⟨h1, h2, hpw, hD⟩
  have hpB : B p := hL.between ha hb h1.le h2.le
  refine Set.mem_iUnion₂.2 ⟨_, hD, ?_⟩
  rcases abs_choice (p - w) with h | h
  · set x := |p - w| with hx
    refine Or.inl ⟨x, ⟨p, w, hpw, hpB, hw, hx.symm, ?_⟩, by simp only; linarith⟩
    linear_combination lamU A κ x * h
  · set x := |p - w| with hx
    refine Or.inr ⟨x, ⟨p, w, hpw, hpB, hw, hx.symm, ?_⟩, by simp only; linarith⟩
    linear_combination lamU A κ x * h

/-- In a segment, some point `p` sends a robot at `w` outside `c₁ + K`, `c₂ + K`
and `c₃ + K`. -/
lemma Lengths.exists_generic (hL : Lengths A B K) (κ : Colour) {a b : ℝ} (hab : a ≠ b)
    (ha : B a) (hb : B b) {w : ℝ} (hw : B w) {c₁ c₂ c₃ : ℝ} (h₁ : c₁ - w ∉ K)
    (h₂ : c₂ - w ∉ K) (h₃ : c₃ - w ∉ K) :
    ∃ p, min a b < p ∧ p < max a b ∧ p ≠ w ∧
      w + (p - w) * lamU A κ |p - w| - c₁ ∉ K ∧ w + (p - w) * lamU A κ |p - w| - c₂ ∉ K ∧
      w + (p - w) * lamU A κ |p - w| - c₃ ∉ K := by
  set bad : ℝ → Set ℝ := fun c => {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
    w + (p - w) * lamU A κ |p - w| - c ∈ K} with hbad
  have hBc : (({w} ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃)).Countable :=
    ((Set.countable_singleton w).union (hL.bad_countable κ ha hb hw h₁)).union
      ((hL.bad_countable κ ha hb hw h₂).union (hL.bad_countable κ ha hb hw h₃))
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

/-- `Held` of `Fractions.lean`, with every difference it needs outside `K`:
robot `i` is frozen at `u`, leaving colour `f` and owing a move to `v`; the
other robot is idle at `w`, with `u - w ∉ K` and `v - w ∉ K`; if it has colour
`f` and `v ≠ u`, its keep-run towards `u` ends at `w'` with `v - w' ∉ K`, and
the destination it heads for from there differs from `v` by an offset outside
`K`. -/
def HeldK (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧
    B u ∧ B v ∧ B w ∧ u - w ∉ K ∧ v - w ∉ K ∧
    (κ = f → v ≠ u →
      ∃ w', KeepRun A f u w w' ∧ v - w' ∉ K ∧ v - (w' + (u - w') * lamU A f |u - w'|) ∉ K)

/-- Robot `z` is in flight from `a` to `l`; the other robot is idle at `x`, with
`x - l ∉ K`; both have colour `k`. -/
def FlyingK (B : ℝ → Prop) (K : Subfield ℝ) (z : Fin 2) (c : Config) : Prop :=
  ∃ (a l x : ℝ) (k nZ nX : Colour) (dZ dX lX : ℝ),
    c = cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩ ∧
    B a ∧ B l ∧ B x ∧ a ≠ l ∧ x - l ∉ K

def LiveK (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  HeldK A B K i c ∨ FlyingK B K i c

def ProgressK (δ : ℝ) (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2)
    (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (i, Event.em) ∈ l ∧ (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧
    ∃ j, LiveK A B K j (segEnd A c l) ∧ (j = other i ∨ (other i, Event.em) ∈ l)

lemma ProgressK.prepend {i : Fin 2} {c : Config} (l₁ : Seg) (ok : SegOK δ A c l₁)
    (fr : ∀ e ∈ l₁, UnitFrame (fun _ => 1) e) (h : ProgressK δ A B K i (segEnd A c l₁)) :
    ProgressK δ A B K i c := by
  obtain ⟨l₂, ok₂, m₂, fr₂, j, hj, hj'⟩ := h
  refine ⟨l₁ ++ l₂, (SegOK_append _ _ _).2 ⟨ok, ok₂⟩, List.mem_append_right _ m₂,
    frames_append' fr fr₂, j, ?_, ?_⟩
  · rw [segEnd_append]; exact hj
  · rcases hj' with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)

/-! ## Steps from a frozen robot -/

/-- The idle robot, whose entry flips its colour, Looks and begins to write; the
frozen robot `i` lands on `v`. -/
lemma handoverK (i : Fin 2) (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hv : B v) (hw : B w) (hD : B (w + (u - w) * lamU A κ |u - w|))
    (hn : ncU A κ |u - w| = !κ) (hwv : w - v ∉ K)
    (hDv : w + (u - w) * lamU A κ |u - w| - v ∉ K)
    (hcond : (!f) = κ → w + (u - w) * lamU A κ |u - w| ≠ w →
      ∃ v', KeepRun A κ w v v' ∧ w + (u - w) * lamU A κ |u - w| - v' ∉ K ∧
        w + (u - w) * lamU A κ |u - w| - (v' + (w - v') * lamU A κ |w - v'|) ∉ K) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalU i κ u v w) ∧
      HeldK A B K (other i)
        (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalU i κ u v w)) := by
  obtain ⟨ok, hend⟩ := finalU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw
    (ne_of_sub_nmem hwv).symm
  refine ⟨ok, ?_⟩
  rw [hend, hn, cfg2_swap i]
  exact ⟨w, _, v, κ, !f, !f, lQ, v, v, rfl, hw, hD, hv, hwv, hDv, hcond⟩

/-- The idle robot has the colour the frozen robot is leaving, and the frozen
robot owes a real move: keep-run, then handover. -/
lemma held_minus_stepK (hL : Lengths A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K)
    (hcond : ∃ w', KeepRun A f u w w' ∧ v - w' ∉ K ∧
      v - (w' + (u - w') * lamU A f |u - w'|) ∉ K) :
    ProgressK δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun, hvw', hvD⟩ := hcond
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunK_seg (δ := δ) hL i f u hrun f v lP hu nQ dQ lQ (ne_of_sub_nmem huw) hw
  refine ProgressK.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handoverK (δ := δ) (A := A) (B := B) (K := K) i u v w' f f n1 lP d1
    l1' huw' hv hw' (hL.dest f huw' hu hw') hn' (sub_nmem_comm hvw') (sub_nmem_comm hvD)
    (fun h => absurd h (bool_not_ne f))
  exact ⟨finalU i f u v w', ok2, by simp [finalU], frames_finalU i f u v w' huw', other i,
    Or.inl held2, Or.inl rfl⟩

/-- The idle robot has the colour the frozen robot is leaving, and the frozen
robot owes no move: keep-run, then handover. No move reaches the frozen robot. -/
lemma held_sminus_stepK (hL : Lengths A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (huw : u - w ∉ K) :
    ProgressK δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun⟩ := hL.keepRun f (ne_of_sub_nmem huw) hu hw
  obtain ⟨-, huwK⟩ := hL.keepRun_nmem hrun hu hw huw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunK_seg (δ := δ) hL i f u hrun f u lP hu nQ dQ lQ (ne_of_sub_nmem huw) hw
  refine ProgressK.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handoverK (δ := δ) (A := A) (B := B) (K := K) i u u w' f f n1 lP d1
    l1' huw' hu hw' (hL.dest f huw' hu hw') hn' (sub_nmem_comm huwK)
    (sub_nmem_comm (hL.cycle f hu hw' huwK)) (fun h => absurd h (bool_not_ne f))
  exact ⟨finalU i f u u w', ok2, by simp [finalU], frames_finalU i f u u w' huw', other i,
    Or.inl held2, Or.inl rfl⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes a real move: it takes off, and the idle robot sees it in flight at a
point chosen so that the invariant holds again. -/
lemma held_plus_stepK (hL : Lengths A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K) (hvw : v - w ∉ K)
    (hvu : v ≠ u) :
    ProgressK δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have hwv : w - v ∉ K := sub_nmem_comm hvw
  obtain ⟨vN, hrun⟩ := hL.keepRun (!f) (ne_of_sub_nmem hwv) hw hv
  obtain ⟨hbN, hwN⟩ := hL.keepRun_nmem hrun hw hv hwv
  have hwD := hL.cycle (!f) hw hbN hwN
  obtain ⟨p, hp1, hp2, hpw, g1, g2, g3⟩ := hL.exists_generic (!f) hvu.symm hu hv hw hvw
    (sub_nmem_comm hwN) (sub_nmem_comm hwD)
  have hp : B p := hL.between hu hv hp1.le hp2.le
  have hDb : B (w + (p - w) * lamU A (!f) |p - w|) := hL.dest (!f) hpw hp hw
  obtain ⟨ok, hend⟩ := takeoff_ok (δ := δ) (A := A) i u v w p f nQ lP dQ lQ
    (ne_of_sub_nmem huw) (ne_of_sub_nmem hwv) hpw hp1.le hp2.le
  have hmem : (i, Event.em) ∈ takeoffSeg i (!f) v w p := by simp [takeoffSeg]
  by_cases hk : ncU A (!f) |p - w| = !f
  · have h0 := hL.keep_ne_zero hpw hp hw hk
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) i v w (w + (p - w) * lamU A (!f) |p - w|)
      (!f) (!f) (!f) (ncU A (!f) |p - w|) v v lQ (ne_of_sub_nmem hvw)
    refine ⟨takeoffSeg i (!f) v w p ++ launchSeg (other i) (w + (p - w) * lamU A (!f) |p - w|),
      ?_, List.mem_append_left _ hmem,
      frames_append' (frames_takeoffSeg i (!f) v w p hpw) (frames_launchSeg _ _), other i, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap i]
      exact Or.inr ⟨w, _, v, !f, !f, !f, _, v, v, rfl, hw, hDb, hv, ne_add_mul hpw.symm h0,
        sub_nmem_comm g1⟩
  · have hn' : ncU A (!f) |p - w| = !(!f) := bool_eq_not_of_ne hk
    refine ⟨takeoffSeg i (!f) v w p, ok, hmem, frames_takeoffSeg i (!f) v w p hpw, other i, ?_,
      Or.inl rfl⟩
    rw [hend, hn', cfg2_swap i]
    exact Or.inl ⟨w, _, v, !f, !f, !f, lQ, v, v, rfl, hw, hDb, hv, hwv, g1,
      fun _ _ => ⟨vN, hrun, g2, g3⟩⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes no move. -/
lemma held_s_stepK (hL : Lengths A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ)
    (hu : B u) (hw : B w) (huw : u - w ∉ K) :
    ProgressK δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have huw' : u ≠ w := ne_of_sub_nmem huw
  have hDb := hL.dest (!f) huw' hu hw
  have huD := hL.cycle (!f) hu hw huw
  by_cases hk : ncU A (!f) |u - w| = !f
  · -- it keeps its colour and takes off; the frozen robot lands where it stands
    have h0 := hL.keep_ne_zero huw' hu hw hk
    obtain ⟨ok, hend⟩ := keepOff_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw'
    refine ⟨keepOffSeg i (!f) u w _, ok, by simp [keepOffSeg],
      frames_keepOffSeg i (!f) u w _ huw', other i, ?_, Or.inl rfl⟩
    rw [hend, hk, cfg2_swap i]
    exact Or.inr ⟨w, _, u, !f, !f, !f, _, u, u, rfl, hw, hDb, hu, ne_add_mul huw'.symm h0, huD⟩
  · have hn : ncU A (!f) |u - w| = !(!f) := bool_eq_not_of_ne hk
    have h1 : lamU A (!f) |u - w| ≠ 1 := by
      intro h1
      apply huD
      rw [h1, show u - (w + (u - w) * 1) = 0 by ring]
      exact K.zero_mem
    by_cases hh : lamU A (!f) |u - w| = 1 / 2
    · -- it halves alone, back to the colour the frozen robot is leaving
      obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw' h1
      rw [hn, Bool.not_not] at end1
      refine ProgressK.prepend _ ok1 (frames_cycleU _ _ _ _ huw') ?_
      rw [end1]
      exact held_sminus_stepK hL i u _ f f _ _ _ hu hDb huD
    · -- the handover: the two destinations differ by an offset outside `K`
      have hsym : w + (u - w) * lamU A (!f) |u - w| - (u + (w - u) * lamU A (!f) |w - u|) ∉ K := by
        rcases hL.sym (!f) hw hu (sub_nmem_comm huw) with h | h
        · rw [abs_sub_comm] at h; exact absurd h hh
        · rw [abs_sub_comm w u] at h ⊢
          rwa [show w + (u - w) * lamU A (!f) |u - w| - (u + (w - u) * lamU A (!f) |u - w|) =
            (w - u) * (1 - 2 * lamU A (!f) |u - w|) by ring]
      have hstop : KeepRun A (!f) w u u := KeepRun.stop u (by rw [abs_sub_comm]; exact hk)
      obtain ⟨ok, held⟩ := handoverK (δ := δ) (A := A) (B := B) (K := K) i u u w f (!f) nQ lP
        dQ lQ huw' hu hw hDb hn (sub_nmem_comm huw) (sub_nmem_comm huD)
        (fun _ _ => ⟨u, hstop, sub_nmem_comm huD, hsym⟩)
      exact ⟨finalU i (!f) u u w, ok, by simp [finalU], frames_finalU i (!f) u u w huw', other i,
        Or.inl held, Or.inl rfl⟩

/-- Robot `z` is in flight; the other robot sees it at a point of its path chosen
so that the invariant holds again. -/
lemma flying_stepK (hL : Lengths A B K) (z : Fin 2) (a l x : ℝ) (k nZ nX : Colour)
    (dZ dX lX : ℝ) (ha : B a) (hl : B l) (hx : B x) (hal : a ≠ l) (hxl : x - l ∉ K) :
    ProgressK δ A B K z (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) := by
  have hxl' : x ≠ l := ne_of_sub_nmem hxl
  obtain ⟨lN, hrun⟩ := hL.keepRun k hxl' hx hl
  obtain ⟨hbN, hxN⟩ := hL.keepRun_nmem hrun hx hl hxl
  have hxD := hL.cycle k hx hbN hxN
  obtain ⟨p, hp1, hp2, hpx, g1, g2, g3⟩ := hL.exists_generic k hal ha hl hx (sub_nmem_comm hxl)
    (sub_nmem_comm hxN) (sub_nmem_comm hxD)
  have hp : B p := hL.between ha hl hp1.le hp2.le
  have hDb : B (x + (p - x) * lamU A k |p - x|) := hL.dest k hpx hp hx
  obtain ⟨ok, hend⟩ := read_ok (δ := δ) (A := A) z a l x p k nZ nX dZ dX lX hal hxl' hpx hp1.le
    hp2.le
  have hmem : (z, Event.em) ∈ readSeg z k p x := by simp [readSeg]
  by_cases hk : ncU A k |p - x| = k
  · have h0 := hL.keep_ne_zero hpx hp hx hk
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) z l x (x + (p - x) * lamU A k |p - x|)
      k nZ k (ncU A k |p - x|) dZ l lX hxl'.symm
    refine ⟨readSeg z k p x ++ launchSeg (other z) (x + (p - x) * lamU A k |p - x|), ?_,
      List.mem_append_left _ hmem,
      frames_append' (frames_readSeg z k p x hpx) (frames_launchSeg _ _), other z, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap z]
      exact Or.inr ⟨x, _, l, k, k, nZ, _, dZ, l, rfl, hx, hDb, hl, ne_add_mul hpx.symm h0,
        sub_nmem_comm g1⟩
  · have hn' : ncU A k |p - x| = !k := bool_eq_not_of_ne hk
    refine ⟨readSeg z k p x, ok, hmem, frames_readSeg z k p x hpx, other z, ?_, Or.inl rfl⟩
    rw [hend, hn', cfg2_swap z]
    exact Or.inl ⟨x, _, l, k, k, nZ, lX, dZ, l, rfl, hx, hDb, hl, hxl, g1,
      fun _ _ => ⟨lN, hrun, g2, g3⟩⟩

/-! ## The adversary -/

lemma live_stepK (hL : Lengths A B K) (i : Fin 2) (c : Config) (hc : LiveK A B K i c) :
    ProgressK δ A B K i c := by
  rcases hc with ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, rfl, hu, hv, hw, huw, hvw, hcond⟩ |
    ⟨a, l, x, k, nZ, nX, dZ, dX, lX, rfl, ha, hl, hx, hal, hxl⟩
  · obtain rfl | rfl := Bool.eq_or_eq_not κ f
    · by_cases hvu : v = u
      · subst hvu
        exact held_sminus_stepK hL i v w κ nQ lP dQ lQ hv hw huw
      · exact held_minus_stepK hL i u v w κ nQ lP dQ lQ hu hv hw huw (hcond rfl hvu)
    · by_cases hvu : v = u
      · subst hvu
        exact held_s_stepK hL i v w f nQ lP dQ lQ hv hw huw
      · exact held_plus_stepK hL i u v w f nQ lP dQ lQ hu hv hw huw hvw hvu
  · exact flying_stepK hL i a l x k nZ nX dZ dX lX ha hl hx hal hxl

lemma live_stepsK (hL : Lengths A B K) (c : Config) (hc : ∃ i, LiveK A B K i c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, LiveK A B K i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, m1, fr1, j, live1, hj⟩ := live_stepK (δ := δ) hL i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨j, live1⟩, m1, fr1⟩
  · by_cases hm : (other i, Event.em) ∈ l1
    · exact ⟨l1, ok1, ⟨j, live1⟩, hm, fr1⟩
    · obtain rfl : j = other i := hj.resolve_right hm
      obtain ⟨l2, ok2, m2, fr2, j2, live2, -⟩ := live_stepK (δ := δ) hL (other i) _ live1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩, List.mem_append_right _ m2,
        frames_append' fr1 fr2⟩
      rw [segEnd_append]; exact live2

/-! ## The start -/

/-- From both robots idle with colour `κ` at a distance `d ∉ K` whose entry does
not flip and halve, robot `0` Looks and the invariant is reached. -/
lemma start_liveK (hL : Lengths A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (hnh : ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)) :
    ∃ pre : Seg, SegOK δ A (startAt κ d) pre ∧ (∀ e ∈ pre, UnitFrame (fun _ => 1) e) ∧
      ∃ i, LiveK A B K i (segEnd A (startAt κ d) pre) := by
  have h0d : (0 : ℝ) ≠ d := hd.ne
  have hx : |d - 0| = d := by rw [sub_zero, abs_of_pos hd]
  have hx' : |(0 : ℝ) - d| = d := by rw [zero_sub, abs_neg, abs_of_pos hd]
  have hd0K : d - 0 ∉ K := by rwa [sub_zero]
  have h0dK : 0 - d ∉ K := sub_nmem_comm hd0K
  have hbD : B (d * lamU A κ d) := by
    have h := hL.dest κ hd.ne' hbd hb0
    rwa [hx, show (0 : ℝ) + (d - 0) * lamU A κ d = d * lamU A κ d by ring] at h
  have hres : d - d * lamU A κ d ∉ K := by
    have h := hL.res κ hbd hb0 hd0K
    rwa [hx, show (d - 0) * (1 - lamU A κ d) = d - d * lamU A κ d by ring] at h
  obtain ⟨ok, hend⟩ := look_bw_ok (δ := δ) (A := A) κ κ κ 0 d 0 0 d d h0d
  rw [hx] at hend
  have hfr : ∀ e ∈ [((0 : Fin 2), unitLook κ d 0), (0, Event.bw)],
      UnitFrame (fun _ => 1) e := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      unitFrame_bw, and_true]
    exact unitFrame_unitLook _ _ _ _ hd.ne'
  have hD : (0 : ℝ) + (d - 0) * lamU A κ d = d * lamU A κ d := by ring
  rw [hD] at hend
  by_cases hk : ncU A κ d = κ
  · -- robot `0` keeps its colour and takes off
    have h0 : lamU A κ d ≠ 0 := by
      have h := hL.keep_ne_zero hd.ne' hbd hb0 (by rw [hx]; exact hk); rwa [hx] at h
    obtain ⟨ok2, end2⟩ := launch_self_ok (δ := δ) (A := A) 0 d 0 (d * lamU A κ d) κ κ κ
      (ncU A κ d) d d 0 hd.ne'
    refine ⟨_ ++ launchSeg 0 (d * lamU A κ d), ?_, frames_append' hfr (frames_launchSeg _ _),
      0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show LiveK A B K 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend, end2, hk]
      refine Or.inr ⟨0, _, d, κ, κ, κ, _, d, d, rfl, hb0, hbD, hbd, fun h => h0 ?_, hres⟩
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' hd.ne'
      · exact h'
  have hn : ncU A κ d = !κ := bool_eq_not_of_ne hk
  rw [hn] at hend
  have hh : lamU A κ d ≠ 1 / 2 := fun hh => hnh ⟨hn, hh⟩
  -- robot `0` is frozen in a flipping window
  have hsym : d * lamU A κ d - (d + (0 - d) * lamU A κ |0 - d|) ∉ K := by
    rcases hL.sym κ hb0 hbd h0dK with h | h
    · rw [hx'] at h; exact absurd h hh
    · rw [hx'] at h ⊢
      rwa [show d * lamU A κ d - (d + (0 - d) * lamU A κ d) =
        (0 - d) * (1 - 2 * lamU A κ d) by ring]
  refine ⟨_, ok, hfr, 0, ?_⟩
  show LiveK A B K 0 (segEnd A (cfg2 0 _ _) _)
  rw [hend]
  exact Or.inl ⟨0, _, d, κ, κ, κ, 0, d, d, rfl, hb0, hbD, hbd, h0dK, sub_nmem_comm hres,
    fun _ _ => ⟨d, KeepRun.stop d (by rw [hx', hn]; exact bool_not_ne κ), sub_nmem_comm hres,
      hsym⟩⟩

/-- If every entry flips and halves at `d`, `d / 2` and `d / 4`: both robots
Look at once, robot `0` lands on the midpoint, halves on towards robot `1`, and
the invariant is reached with robot `1` still frozen. -/
lemma start_halveK (hL : Lengths A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (h1 : ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
    (h2 : ncU A (!κ) (d / 2) = !(!κ) ∧ lamU A (!κ) (d / 2) = 1 / 2)
    (h3 : ncU A κ (d / 4) = !κ ∧ lamU A κ (d / 4) = 1 / 2) :
    ∃ pre : Seg, SegOK δ A (startAt κ d) pre ∧ (∀ e ∈ pre, UnitFrame (fun _ => 1) e) ∧
      ∃ i, LiveK A B K i (segEnd A (startAt κ d) pre) := by
  have hx : |d - 0| = d := by rw [sub_zero, abs_of_pos hd]
  have hst : startAt κ d = cfg2 1 ⟨d, κ, .look, κ, d, d⟩ ⟨0, κ, .look, κ, 0, 0⟩ :=
    cfg2_swap 0 _ _
  have hdm : d ≠ d / 2 := by intro h; linarith
  have hbm : B (d / 2) := hL.between hb0 hbd (by rw [min_eq_left hd.le]; linarith)
    (by rw [max_eq_right hd.le]; linarith)
  have hy : |d - d / 2| = d / 2 := by
    rw [show d - d / 2 = d / 2 by ring, abs_of_pos (by linarith)]
  obtain ⟨okF, endF⟩ := form_ok (δ := δ) (A := A) 1 d 0 κ κ κ d d 0 0 hd.ne'
    (by rw [hx]; exact h1.2)
  rw [hx, h1.1, show d + (0 - d) * (1 / 2 : ℝ) = d / 2 by ring,
    show (0 : ℝ) + (d - 0) * (1 / 2) = d / 2 by ring] at endF
  have hfrF := frames_formSeg (A := A) 1 κ d 0 hd.ne'
  have hl1 : lamU A (!κ) |d - d / 2| ≠ 1 := by rw [hy, h2.2]; norm_num
  obtain ⟨okC, endC⟩ := cycleU_ok (δ := δ) (A := A) 1 d (d / 2) (d / 2) κ (!κ) (!κ) d
    (d / 2) (d / 2) hdm hl1
  rw [hy, h2.1, h2.2, Bool.not_not, show d / 2 + (d - d / 2) * (1 / 2 : ℝ) = 3 * d / 4 by ring] at endC
  -- the offsets that the invariant needs, rational multiples of `d`
  have hq : ∀ (q : ℚ), q ≠ 0 → ∀ y : ℝ, y = (q : ℝ) * d → y ∉ K := by
    intro q hq y hy'
    rw [hy']
    exact rat_mul_nmem hdK q hq
  have hb3 : B (3 * d / 4) := hL.between hb0 hbd (by rw [min_eq_left hd.le]; linarith)
    (by rw [max_eq_right hd.le]; linarith)
  have hd4 : |d - 3 * d / 4| = d / 4 := by
    rw [show d - 3 * d / 4 = d / 4 by ring, abs_of_pos (by linarith)]
  refine ⟨formSeg A 1 κ d 0 ++ cycleU A (other 1) (!κ) d (d / 2), ?_,
    frames_append' hfrF (frames_cycleU _ _ _ _ hdm), 1, ?_⟩
  · rw [hst, SegOK_append, endF]; exact ⟨okF, okC⟩
  · rw [hst, segEnd_append, endF, endC]
    refine Or.inl ⟨d, d / 2, 3 * d / 4, κ, κ, κ, d, 3 * d / 4, 3 * d / 4, rfl, hbd, hbm, hb3,
      hq (1 / 4) (by norm_num) _ (by push_cast; ring),
      hq (-1 / 4) (by norm_num) _ (by push_cast; ring), fun _ _ => ?_⟩
    have hstop : KeepRun A κ d (3 * d / 4) (3 * d / 4) :=
      KeepRun.stop _ (by rw [hd4, h3.1]; exact bool_not_ne κ)
    refine ⟨3 * d / 4, hstop, hq (-1 / 4) (by norm_num) _ (by push_cast; ring), ?_⟩
    rw [hd4, h3.2]
    exact hq (-3 / 8) (by norm_num) _ (by push_cast; ring)

/-! ## The theorems -/

/-- Under the hypotheses `Lengths A B K`, with both robots starting in `B`, the
adversary refutes the algorithm. The start distance is chosen outside `K`; it
is one whose entry does not flip and halve, if there is one, and otherwise both
robots Look at once and the invariant is reached a little later. -/
theorem no_rendezvous_of_lengths (hX : 0 < X) (h0 : B 0) (hXB : B X) (hL : Lengths A B K) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have hB : ∀ d, 0 ≤ d → d ≤ X → B d := fun d h1 h2 =>
    hL.between h0 hXB (by rw [min_eq_left hX.le]; exact h1) (by rw [max_eq_right hX.le]; exact h2)
  obtain ⟨d0, hd0, hd0K⟩ : ∃ d, d ∈ Set.Ioo 0 X ∧ d ∉ K := by
    by_contra h
    push_neg at h
    have hc := hL.count.mono (fun d hd => h d hd)
    rw [Cardinal.Real.Ioo_countable_iff] at hc
    linarith
  have run : ∀ (κ : Colour) (d : ℝ), 0 < d → ∀ pre : Seg, SegOK δ A (startAt κ d) pre →
      (∀ e ∈ pre, UnitFrame (fun _ => 1) e) →
      (∃ i, LiveK A B K i (segEnd A (startAt κ d) pre)) → ¬ SolvesRendezvousUnitOne δ A :=
    fun κ d hd pre ok fr live =>
      not_unitOne_of_steps_pre (fun c => ∃ i, LiveK A B K i c) _ (initial_startAt κ hd) pre ok
        fr live (live_stepsK hL)
  by_cases hS : ∃ d κ, 0 < d ∧ d ≤ X ∧ d ∉ K ∧ ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
  · obtain ⟨d, κ, hd, hdX, hdK, hnh⟩ := hS
    obtain ⟨pre, ok, fr, live⟩ := start_liveK (δ := δ) hL κ hd h0 (hB d hd.le hdX) hdK hnh
    exact run κ d hd pre ok fr live
  · push_neg at hS
    have hd0' : 0 < d0 := hd0.1
    have h2 : d0 / 2 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 2) (by norm_num)
      rwa [show ((1 / 2 : ℚ) : ℝ) * d0 = d0 / 2 by push_cast; ring] at this
    have h4 : d0 / 4 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 4) (by norm_num)
      rwa [show ((1 / 4 : ℚ) : ℝ) * d0 = d0 / 4 by push_cast; ring] at this
    obtain ⟨pre, ok, fr, live⟩ := start_halveK (δ := δ) hL false hd0' h0
      (hB d0 hd0'.le hd0.2.le) hd0K (hS d0 false hd0' hd0.2.le hd0K)
      (hS (d0 / 2) (!false) (by linarith) (by linarith [hd0.2]) h2)
      (hS (d0 / 4) false (by linarith) (by linarith [hd0.2]) h4)
    exact run false d0 hd0' pre ok fr live

/-! ## Entries from a countable field -/

/-- An entry whose fraction lies in `K` and is not `1`, or whose length lies in
`K`, as seen from an offset `g`. -/
lemma glam_of_entry {g lam : ℝ} (h : (lam ∈ K ∧ lam ≠ 1) ∨ |g| * lam ∈ K) :
    (lam ∈ K ∧ lam ≠ 1) ∨ g * lam ∈ K := by
  rcases h with h | h
  · exact Or.inl h
  · right
    rcases abs_choice g with hg | hg
    · rwa [hg] at h
    · rw [hg] at h
      simpa using K.neg_mem h

lemma res_of_entry {g lam : ℝ} (hg : g ∉ K) (h : (lam ∈ K ∧ lam ≠ 1) ∨ |g| * lam ∈ K) :
    g * (1 - lam) ∉ K := by
  intro hm
  apply hg
  rcases glam_of_entry h with ⟨h1, h2⟩ | h
  · have hne : 1 - lam ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
    have := K.mul_mem hm (K.inv_mem (K.sub_mem K.one_mem h1))
    rwa [mul_assoc, mul_inv_cancel₀ hne, mul_one] at this
  · have := K.add_mem hm h
    rwa [show g * (1 - lam) + g * lam = g by ring] at this

lemma sym_of_entry {g lam : ℝ} (hg : g ∉ K) (h : (lam ∈ K ∧ lam ≠ 1) ∨ |g| * lam ∈ K) :
    lam = 1 / 2 ∨ g * (1 - 2 * lam) ∉ K := by
  by_cases hh : lam = 1 / 2
  · exact Or.inl hh
  right
  intro hm
  apply hg
  rcases glam_of_entry h with ⟨h1, -⟩ | h
  · have hne : 1 - 2 * lam ≠ 0 := by intro h; apply hh; linarith
    have hmem : 1 - 2 * lam ∈ K := by
      rw [show 1 - 2 * lam = (1 - lam) - lam by ring]
      exact K.sub_mem (K.sub_mem K.one_mem h1) h1
    have := K.mul_mem hm (K.inv_mem hmem)
    rwa [mul_assoc, mul_inv_cancel₀ hne, mul_one] at this
  · have := K.add_mem (K.add_mem hm h) h
    rwa [show g * (1 - 2 * lam) + g * lam + g * lam = g by ring] at this

lemma level_of_entry (hK : (K : Set ℝ).Countable) {P : ℝ → Prop} {κ : Colour} {ℓ : ℝ}
    (hℓ : ℓ ∉ K) (hent : ∀ x, P x → (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    {x | P x ∧ x * lamU A κ x = ℓ}.Countable := by
  refine (hK.image (fun s => ℓ / s)).mono ?_
  rintro x ⟨hP, h⟩
  rcases hent x hP with ⟨h1, -⟩ | h2
  · have h0 : lamU A κ x ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at h
      exact hℓ (by rw [← h]; exact K.zero_mem)
    exact ⟨lamU A κ x, h1, by
      show ℓ / lamU A κ x = x
      rw [← h, mul_div_assoc, div_self h0, mul_one]⟩
  · exact absurd (h ▸ h2) hℓ

/-- **Fractions or lengths from a countable field, near zero.** Let `K` be a
countable subfield of `ℝ`, such as `ℚ`. Suppose that, at every distance `x` up
to some `X`, a robot that reads its own colour heads for a point between itself
and the other robot, and that either the fraction `λ(x)` of the way lies in `K`
and is not `1`, or the length `x * λ(x)` of the move lies in `K`. Then the
algorithm does not solve rendezvous, even when both robots measure distances in
one common unit that the algorithm knows. Which entry, and the next colour, may
depend in any way on the colour and on the measured distance. -/
theorem no_rendezvous_of_field_lengths_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hent : ∀ κ x, 0 < x → x ≤ X →
      (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have hu : ∀ κ {a b : ℝ}, a ≠ b → Box X a → Box X b →
      0 ≤ lamU A κ |a - b| ∧ lamU A κ |a - b| ≤ 1 :=
    fun κ _ _ hab ha hb => hunit κ _ (pos_dist hab) (ha.dist hb)
  have he : ∀ κ {a b : ℝ}, Box X a → Box X b → a - b ∉ K →
      (lamU A κ |a - b| ∈ K ∧ lamU A κ |a - b| ≠ 1) ∨ |a - b| * lamU A κ |a - b| ∈ K :=
    fun κ _ _ ha hb h => hent κ _ (pos_dist (ne_of_sub_nmem h)) (ha.dist hb)
  refine no_rendezvous_of_lengths (B := Box X) (K := K) hX ⟨le_rfl, hX.le⟩ ⟨hX.le, le_rfl⟩
    ⟨fun {_ _ _} ha hb h1 h2 => Box.of_between ha hb h1 h2,
      fun κ {_ _} huw hu' hw => hw.combo hu' (hu κ huw hu' hw).1 (hu κ huw hu' hw).2,
      hK, fun κ ℓ hℓ => ?_,
      fun κ {_ _} ha hb h => res_of_entry h (he κ ha hb h),
      fun κ {_ _} ha hb h => sym_of_entry h (he κ ha hb h),
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ⟩ hsolve
  refine (level_of_entry hK hℓ (P := fun x => 0 < x ∧ x ≤ X)
    (fun x hx => hent κ x hx.1 hx.2)).mono ?_
  rintro x ⟨a, b, hab, ha, hb, rfl, h⟩
  exact ⟨⟨pos_dist hab, ha.dist hb⟩, h⟩

/-- **Fractions or lengths from a countable field, at every distance.** The same
at every distance, with **no condition on the range of the fractions**: a robot
may move away from the other robot, or past it by any length. -/
theorem no_rendezvous_of_field_lengths (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have he : ∀ κ {a b : ℝ}, a - b ∉ K →
      (lamU A κ |a - b| ∈ K ∧ lamU A κ |a - b| ≠ 1) ∨ |a - b| * lamU A κ |a - b| ∈ K :=
    fun κ _ _ h => hent κ _ (pos_dist (ne_of_sub_nmem h))
  refine no_rendezvous_of_lengths (B := fun _ => True) (K := K) (X := 1) one_pos trivial trivial
    ⟨fun {_ _ _} _ _ _ _ => trivial, fun _ {_ _} _ _ _ => trivial, hK, fun κ ℓ hℓ => ?_,
      fun κ {_ _} _ _ h => res_of_entry h (he κ h),
      fun κ {_ _} _ _ h => sym_of_entry h (he κ h),
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ⟩ hsolve
  refine (level_of_entry hK hℓ (P := fun x => 0 < x) (fun x hx => hent κ x hx)).mono ?_
  rintro x ⟨a, b, hab, -, -, rfl, h⟩
  exact ⟨pos_dist hab, h⟩

/-! ## Rational fractions or rational lengths -/

/-- The rationals, as a subfield of `ℝ`. -/
abbrev ratField : Subfield ℝ := (Rat.castHom ℝ).fieldRange

lemma ratField_countable : (ratField : Set ℝ).Countable := by
  rw [RingHom.coe_fieldRange]
  exact Set.countable_range _

lemma rat_entry {lam x : ℝ}
    (h : (∃ q : ℚ, q ≠ 1 ∧ lam = q) ∨ ∃ q : ℚ, x * lam = q) :
    (lam ∈ ratField ∧ lam ≠ 1) ∨ x * lam ∈ ratField := by
  rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨RingHom.mem_fieldRange.2 ⟨q, rfl⟩, by exact_mod_cast hq⟩
  · exact Or.inr (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)

/-- **Rational fractions or rational lengths, near zero.** At every distance up
to some `X`, a robot that reads its own colour heads for a point between itself
and the other robot, by a rational fraction other than `1` or by a rational
length. Then the algorithm does not solve rendezvous with a common known unit.
This covers steps of fixed rational length, such as `1`, or `2^⌊log₂ x⌋`, mixed
in any way with `Stay`, `ToHalf` and the other rational fractions below `1`. -/
theorem no_rendezvous_of_rational_lengths_near (hX : 0 < X)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hent : ∀ κ x, 0 < x → x ≤ X →
      (∃ q : ℚ, q ≠ 1 ∧ lamU A κ x = q) ∨ ∃ q : ℚ, x * lamU A κ x = q) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_field_lengths_near (K := ratField) hX ratField_countable hunit
    fun κ x hx hxX => rat_entry (hent κ x hx hxX)

/-- **Rational fractions or rational lengths, at every distance**, with no
condition on the range of the fractions. -/
theorem no_rendezvous_of_rational_lengths
    (hent : ∀ κ x, 0 < x → (∃ q : ℚ, q ≠ 1 ∧ lamU A κ x = q) ∨ ∃ q : ℚ, x * lamU A κ x = q) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_field_lengths (K := ratField) ratField_countable
    fun κ x hx => rat_entry (hent κ x hx)

theorem no_rendezvous_fixedUnit_of_field_lengths_near (hX : 0 < X)
    (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hent : ∀ κ x, 0 < x → x ≤ X →
      (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_lengths_near hX hK hunit hent h.unitOne

theorem no_rendezvous_fixedUnit_of_field_lengths (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_lengths hK hent h.unitOne

/-- **Quantized moves.** A robot that reads its own colour stays, heads for the
midpoint, or moves towards the other robot by `2^⌊log₂ x⌋` or by half of it,
in any combination depending on the colour and the distance: the algorithm
fails. The move `2^⌊log₂ x⌋` reaches the other robot exactly when `x` is a
power of `2`, and is a step of fixed length on each octave. -/
theorem no_rendezvous_of_quantized
    (hent : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨
      x * lamU A κ x = 2 ^ Int.log 2 x ∨ x * lamU A κ x = 2 ^ (Int.log 2 x - 1)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_rational_lengths fun κ x hx => ?_
  rcases hent κ x hx with h | h | h | h
  · exact Or.inl ⟨0, by norm_num, by rw [h]; norm_num⟩
  · exact Or.inl ⟨1 / 2, by norm_num, by rw [h]; norm_num⟩
  · exact Or.inr ⟨2 ^ Int.log 2 x, by rw [h]; push_cast; rfl⟩
  · exact Or.inr ⟨2 ^ (Int.log 2 x - 1), by rw [h]; push_cast; rfl⟩

end

end RegularLights
