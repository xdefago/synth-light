import RegularLights.OrientedLengths
import RegularLights.LengthsReach

/-!
# Fixed frames: fixed lengths together with `ToOther`

`LengthsReach.lean` carried over to fixed frames, as `OrientedLengths.lean`
carries over `Lengths.lean`: the adversary gives the robots mirror-image frames,
so both see each other at the same signed coordinate, and the same-colour
entries are consulted at signed coordinates `y ≠ 0`.

At each signed coordinate `y` outside a countable subfield `K` of `ℝ`, the
fraction `λ(y)` of a same-colour entry lies in `K` (`1`, `ToOther`, included) or
its move `y * λ(y)`, in the robot's own frame, does. Entries that keep the
colour may head exactly for the other robot ("keep-and-reach"). One condition is
added, that of `LengthsReach.lean`: if a colour `κ` flips in place at some
coordinate outside `K` and flips and heads for the other robot at another, the
other colour **steps off** there by a fraction of `K` (`StepOffO`); and if that
step-off flips and moves, `κ` has no keep-and-reach entry at coordinates outside
`K` (`NoKRO`). Nothing is needed when no colour flips both ways. A step-off that
flips in place needs nothing either: the robot reads the frozen robot again with
the colour it is leaving, at the same coordinate, and the two cross.

Theorems: `no_mirror_of_field_stepoff(_near)`, `no_mirror_of_field_reach(_near)`;
for `K = ℚ`, `no_mirror_of_rational_reach`, `no_mirror_of_rational_stepoff`; for
quantized moves, `no_mirror_of_quantized_reach`, `no_mirror_of_quantized_stepoff`;
and the fixed-frame forms.

## Why the port works

* Genericity does not see the sign (`OrientedLengths.lean`).
* The **crossing** (`crossing_stepRO`) needs both robots to read the same entry:
  the robot standing on the point where the other is about to land must read the
  entry that sent the other one there. With mirror-image frames both robots see
  each other at the same signed coordinate (`co_other`), so it is the same entry.
* The **step-off** (`od_leaveRO`) is read by the robot standing on the point, at
  the coordinate at which the frozen robot read its `ToOther` entry, again by
  `co_other`; the hypothesis `stepoff` is stated at signed coordinates.
* Keep-runs from generic coordinates stay generic. Each one ends, at an entry
  that flips or at a keep-and-reach entry (`ReachKO`); an endless one is an
  endless simple run (`reachKO_of_closed`).

## Keep-and-reach entries

An entry that keeps the colour and heads for the other robot sends the reader
onto the other robot's position. The adversary arranges that the other robot is
then idle with the same colour, or frozen while writing that colour with no
move owed, so the two land on one point and the invariant goes on:

* a keep-run that starts at a keep-and-reach entry, or ends at one, between idle
  robots of the same colour: the robots cross (`crossKRO`); before a robot in
  flight is read, the restart lets it land and runs the reader's keep-run, ending
  with a crossing if it reaches the other robot (`flying_stepRO`);
* a frozen robot with no move owed, the active robot already showing its new
  colour: the frozen robot completes (`stayO`) and the robots cross;
* the halving route (`held_s_stepRO`): if, after both robots halve, the active
  robot's keep-run heads onto the frozen robot, which is still writing that
  colour, it lands on it (`cycleKRO_ok`) and the frozen robot takes off
  (`launch_on_ok`);
* a step-off that keeps and reaches: the robots swap (`crossPreKO`);
* a step-off that flips in place (not an entry that keeps and reaches, but new
  with fixed frames, where `no_rendezvous_of_stay_or_reach_at` does not apply):
  the robot reads the frozen robot again and the two cross (`held_sminus_stepRO`).

The invariant `HeldRO` now says that, when the active robot shows the frozen
robot's leaving colour, its keep-run towards the frozen robot ends with a flip.
The only case left is a step-off that flips, followed by a keep-run ending at a
keep-and-reach entry; `NoKRO` excludes it.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {B : ℝ → Prop} {K : Subfield ℝ} {X : ℝ}

/-! ## Hypotheses -/

/-- The fractions of `K` that colour `κ` uses at offsets outside `K` lie in
`[0, 2]`. -/
def RangeKO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (κ : Colour) : Prop :=
  ∀ (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K → lamU A κ (co j a b) ∈ K →
    0 ≤ lamU A κ (co j a b) ∧ lamU A κ (co j a b) ≤ 2

/-- No entry of colour `κ` at an offset outside `K` keeps the colour and heads
exactly for the other robot. -/
def NoKRO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (κ : Colour) : Prop :=
  ∀ (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K → ncU A κ (co j a b) = κ →
    lamU A κ (co j a b) ≠ 1

/-- At the signed coordinate `y`, where colour `κ` flips and heads for the other
robot, the other colour **steps off** by a fraction of `K`; if it flips to `κ`
meanwhile, either it stays where it is, or that fraction lies in `(0, 2)` and is
not `1`, the fractions of `K` that `κ` uses lie in `[0, 2]`, and no entry of `κ`
keeps the colour and heads for the other robot. -/
def StepOffO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (κ : Colour) (y : ℝ) : Prop :=
  lamU A (!κ) y ∈ K ∧ (ncU A (!κ) y = κ → lamU A (!κ) y = 0 ∨
    (0 < lamU A (!κ) y ∧ lamU A (!κ) y < 2 ∧ lamU A (!κ) y ≠ 1 ∧ RangeKO A B K κ ∧
      NoKRO A B K κ))

/-- The keep-run from the signed coordinate `y` ends, at an entry that flips the
colour or at one that keeps it and heads for the other robot. -/
inductive ReachKO (A : Algorithm) (κ : Colour) : ℝ → Prop
  | flip (y : ℝ) : ncU A κ y ≠ κ → ReachKO A κ y
  | kr (y : ℝ) : ncU A κ y = κ → lamU A κ y = 1 → ReachKO A κ y
  | keep (y : ℝ) : ncU A κ y = κ → lamU A κ y ≠ 1 →
      ReachKO A κ ((1 - lamU A κ y) * y) → ReachKO A κ y

/-- Robot `j`, of colour `κ`, idle at `w`, completes cycles towards a robot
standing at `u` as long as it keeps its colour without heading exactly for that
robot; `KeepRunKR A κ j u w w'` says that it stops at `w'`, where its entry keeps
the colour and heads for that robot. -/
inductive KeepRunKR (A : Algorithm) (κ : Colour) (j : Fin 2) (u : ℝ) : ℝ → ℝ → Prop
  | stop (w : ℝ) : ncU A κ (co j u w) = κ → lamU A κ (co j u w) = 1 → KeepRunKR A κ j u w w
  | step (w w' : ℝ) : ncU A κ (co j u w) = κ → lamU A κ (co j u w) ≠ 1 →
      KeepRunKR A κ j u (w + (u - w) * lamU A κ (co j u w)) w' → KeepRunKR A κ j u w w'

lemma KeepRunKR.last {κ : Colour} {j : Fin 2} {u w w' : ℝ} (h : KeepRunKR A κ j u w w') :
    ncU A κ (co j u w') = κ ∧ lamU A κ (co j u w') = 1 := by
  induction h with
  | stop w hk hl => exact ⟨hk, hl⟩
  | step _ _ _ _ _ ih => exact ih

lemma keepRunKO_exists (κ : Colour) (j : Fin 2) (u : ℝ) {y : ℝ} (hy : ReachKO A κ y) :
    ∀ w, co j u w = y → (∃ w', KeepRunO A κ j u w w') ∨ ∃ w', KeepRunKR A κ j u w w' := by
  induction hy with
  | flip y hf =>
    intro w hw
    subst hw
    exact Or.inl ⟨w, KeepRunO.stop w hf⟩
  | kr y hk hl =>
    intro w hw
    subst hw
    exact Or.inr ⟨w, KeepRunKR.stop w hk hl⟩
  | keep y hk hl _ ih =>
    intro w hw
    subst hw
    rcases ih (w + (u - w) * lamU A κ (co j u w)) (co_cycle j u w _) with ⟨w', hw'⟩ | ⟨w', hw'⟩
    · exact Or.inl ⟨w', KeepRunO.step w w' hk hl hw'⟩
    · exact Or.inr ⟨w', KeepRunKR.step w w' hk hl hw'⟩

/-- `LengthsR` of `LengthsReach.lean` with signed coordinates. Keep-runs from
offsets outside `K` end, at an entry that flips or at one that keeps the colour
and heads for the other robot (`reach`); no entry keeps the colour and stays
(`stay`). -/
structure LengthsRO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) : Prop where
  between : ∀ {a b p : ℝ}, B a → B b → min a b ≤ p → p ≤ max a b → B p
  dest : ∀ (κ : Colour) (j : Fin 2) {u w : ℝ}, u ≠ w → B u → B w →
    B (w + (u - w) * lamU A κ (co j u w))
  count : (K : Set ℝ).Countable
  level : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
    {y | ∃ j a b, a ≠ b ∧ B a ∧ B b ∧ co j a b = y ∧ y * lamU A κ y = ℓ}.Countable
  res : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ (co j a b) ≠ 1 → (a - b) * (1 - lamU A κ (co j a b)) ∉ K
  sym : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ (co j a b) = 1 / 2 ∨ (a - b) * (1 - 2 * lamU A κ (co j a b)) ∉ K
  entry : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ (co j a b) ∈ K ∨ co j a b * lamU A κ (co j a b) ∈ K
  stepoff : ∀ (κ : Colour) (j j' : Fin 2) {a b c d : ℝ}, B a → B b → B c → B d →
    a - b ∉ K → c - d ∉ K → ncU A κ (co j a b) = !κ → lamU A κ (co j a b) = 1 →
    ncU A κ (co j' c d) = !κ → lamU A κ (co j' c d) = 0 → StepOffO A B K κ (co j a b)
  reach : ∀ (κ : Colour) (j : Fin 2) {a b : ℝ}, B a → B b → a - b ∉ K →
    ReachKO A κ (co j a b)
  stay : ∀ (κ : Colour) (y : ℝ), y ≠ 0 → ncU A κ y = κ → lamU A κ y ≠ 0

/-- A move towards `u` that does not reach leaves an offset outside `K`. -/
lemma LengthsRO.cycle (hL : LengthsRO A B K) (κ : Colour) (j : Fin 2) {u w : ℝ} (hu : B u)
    (hw : B w) (h : u - w ∉ K) (h1 : lamU A κ (co j u w) ≠ 1) :
    u - (w + (u - w) * lamU A κ (co j u w)) ∉ K := by
  have := hL.res κ j hu hw h h1
  rwa [show (u - w) * (1 - lamU A κ (co j u w)) = u - (w + (u - w) * lamU A κ (co j u w)) by
    ring] at this

lemma LengthsRO.keepRun (hL : LengthsRO A B K) (κ : Colour) (j : Fin 2) {u w : ℝ}
    (hu : B u) (hw : B w) (h : u - w ∉ K) :
    (∃ w', KeepRunO A κ j u w w') ∨ ∃ w', KeepRunKR A κ j u w w' :=
  keepRunKO_exists κ j u (hL.reach κ j hu hw h) w rfl

lemma LengthsRO.keepRun_nmem (hL : LengthsRO A B K) {κ : Colour} {j : Fin 2} {u w w' : ℝ}
    (h : KeepRunO A κ j u w w') (hu : B u) : B w → u - w ∉ K → B w' ∧ u - w' ∉ K := by
  induction h with
  | stop w _ => exact fun hw h => ⟨hw, h⟩
  | step w w' _ hl _ ih =>
    intro hw h
    exact ih (hL.dest κ j (ne_of_sub_nmem h) hu hw) (hL.cycle κ j hu hw h hl)

lemma LengthsRO.keepRunKR_nmem (hL : LengthsRO A B K) {κ : Colour} {j : Fin 2} {u w w' : ℝ}
    (h : KeepRunKR A κ j u w w') (hu : B u) : B w → u - w ∉ K → B w' ∧ u - w' ∉ K := by
  induction h with
  | stop w _ _ => exact fun hw h => ⟨hw, h⟩
  | step w w' _ hl _ ih =>
    intro hw h
    exact ih (hL.dest κ j (ne_of_sub_nmem h) hu hw) (hL.cycle κ j hu hw h hl)

/-- Without keep-and-reach entries for colour `κ`, its keep-runs end at an entry
that flips. -/
lemma LengthsRO.keepRun_flip (hL : LengthsRO A B K) {κ : Colour} (hno : NoKRO A B K κ)
    (j : Fin 2) {u w : ℝ} (hu : B u) (hw : B w) (h : u - w ∉ K) :
    ∃ w', KeepRunO A κ j u w w' := by
  rcases hL.keepRun κ j hu hw h with hr | ⟨w', hr⟩
  · exact hr
  · obtain ⟨hb', huw'⟩ := hL.keepRunKR_nmem hr hu hw h
    obtain ⟨hk, hl⟩ := hr.last
    exact absurd hl (hno j hu hb' huw' hk)

/-! ## Offsets modulo `K` -/

lemma sg_mem (j : Fin 2) : sg j ∈ K := by
  fin_cases j <;> simp

/-- A move in the robot's own frame that lies in `K` is a move in `K`. -/
lemma co_mul_mem {j : Fin 2} {a b lam : ℝ} (h : co j a b * lam ∈ K) : (a - b) * lam ∈ K := by
  have e : (a - b) * lam = sg j * (co j a b * lam) := by
    unfold co; linear_combination (-(a - b) * lam) * sg_mul_sg j
  rw [e]
  exact K.mul_mem (sg_mem j) h

/-- A move towards `a` multiplies the offset from `a` by a factor of `K` of
absolute value at most `1`, up to an element of `K`. -/
lemma LengthsRO.move_factor (hL : LengthsRO A B K) {κ : Colour} {j : Fin 2} {a w : ℝ}
    (ha : B a) (hw : B w) (haw : a - w ∉ K) (hr : RangeKO A B K κ) :
    ∃ R ∈ K, |R| ≤ 1 ∧ ∃ m ∈ K, a - (w + (a - w) * lamU A κ (co j a w)) = (a - w) * R + m := by
  rcases hL.entry κ j ha hw haw with h | h
  · obtain ⟨h0, h2⟩ := hr j ha hw haw h
    exact ⟨1 - lamU A κ (co j a w), K.sub_mem K.one_mem h,
      abs_le.mpr ⟨by linarith, by linarith⟩, 0, K.zero_mem, by ring⟩
  · exact ⟨1, K.one_mem, by simp, -((a - w) * lamU A κ (co j a w)), K.neg_mem (co_mul_mem h),
      by ring⟩

/-- A keep-run towards `a` multiplies the offset from `a` by a factor of `K` of
absolute value at most `1`, up to an element of `K`. -/
lemma LengthsRO.keepRun_factor (hL : LengthsRO A B K) {κ : Colour} {j : Fin 2} {a w w' : ℝ}
    (h : KeepRunO A κ j a w w') (ha : B a) (hr : RangeKO A B K κ) :
    B w → a - w ∉ K → ∃ T ∈ K, |T| ≤ 1 ∧ ∃ m ∈ K, a - w' = (a - w) * T + m := by
  induction h with
  | stop w _ => exact fun _ _ => ⟨1, K.one_mem, by simp, 0, K.zero_mem, by ring⟩
  | step w w' _ hl _ ih =>
    intro hw haw
    have hne := ne_of_sub_nmem haw
    obtain ⟨T, hT, hT1, m, hm, he⟩ := ih (hL.dest κ j hne ha hw) (hL.cycle κ j ha hw haw hl)
    obtain ⟨R, hR, hR1, m₂, hm₂, he₂⟩ := hL.move_factor (j := j) ha hw haw hr
    refine ⟨R * T, K.mul_mem hR hT, ?_, m₂ * T + m, K.add_mem (K.mul_mem hm₂ hT) hm, ?_⟩
    · rw [abs_mul]
      calc |R| * |T| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · rw [he, he₂]; ring

/-- The cycles of a keep-run, while robot `i` stays frozen in a flipping window. -/
lemma keepRunRO_seg (hL : LengthsRO A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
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

lemma LengthsRO.bad_countable (hL : LengthsRO A B K) (κ : Colour) (j : Fin 2) {a b : ℝ}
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

/-- In a segment, some point `p` at an offset outside `K` from a robot `j` at `w`
sends it outside `c₁ + K`, `c₂ + K` and `c₃ + K`. -/
lemma LengthsRO.exists_generic (hL : LengthsRO A B K) (κ : Colour) (j : Fin 2) {a b : ℝ}
    (hab : a ≠ b) (ha : B a) (hb : B b) {w : ℝ} (hw : B w) {c₁ c₂ c₃ : ℝ} (h₁ : c₁ - w ∉ K)
    (h₂ : c₂ - w ∉ K) (h₃ : c₃ - w ∉ K) :
    ∃ p, min a b < p ∧ p < max a b ∧ p - w ∉ K ∧
      w + (p - w) * lamU A κ (co j p w) - c₁ ∉ K ∧
      w + (p - w) * lamU A κ (co j p w) - c₂ ∉ K ∧
      w + (p - w) * lamU A κ (co j p w) - c₃ ∉ K := by
  set bad : ℝ → Set ℝ := fun c => {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
    w + (p - w) * lamU A κ (co j p w) - c ∈ K} with hbad
  have hW : ((fun m => w + m) '' (K : Set ℝ)).Countable := hL.count.image _
  have hBc : ((((fun m => w + m) '' (K : Set ℝ)) ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃)).Countable :=
    (hW.union (hL.bad_countable κ j ha hb hw h₁)).union
      ((hL.bad_countable κ j ha hb hw h₂).union (hL.bad_countable κ j ha hb hw h₃))
  have hlt : min a b < max a b := min_lt_max.mpr hab
  have hnot : ¬ Set.Ioo (min a b) (max a b) ⊆
      (((fun m => w + m) '' (K : Set ℝ)) ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃) := by
    intro hsub
    have := (hBc.mono hsub)
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact absurd hlt (not_lt.mpr this)
  obtain ⟨p, hp, hpB⟩ := Set.not_subset.mp hnot
  have hpw : p - w ∉ K := fun h => hpB (Or.inl (Or.inl ⟨p - w, h, by ring⟩))
  have hpw' : p ≠ w := ne_of_sub_nmem hpw
  exact ⟨p, hp.1, hp.2, hpw, fun h => hpB (Or.inl (Or.inr ⟨hp.1, hp.2, hpw', h⟩)),
    fun h => hpB (Or.inr (Or.inl ⟨hp.1, hp.2, hpw', h⟩)),
    fun h => hpB (Or.inr (Or.inr ⟨hp.1, hp.2, hpw', h⟩))⟩

/-! ## Segments with an idle partner, and the crossing up to the flight -/

/-- Robot `i`, idle at `w`, completes a cycle towards robot `other i`, idle at
`u` with the same colour. -/
lemma cycleO_self_ok (i : Fin 2) (u w : ℝ) (κ nP nQ : Colour) (dP lP dQ lQ : ℝ) (huw : u ≠ w)
    (hl : lamU A κ (co i u w) ≠ 1) :
    SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) (cycleO A i κ u w) ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) (cycleO A i κ u w) =
        cfg2 i ⟨w + (u - w) * lamU A κ (co i u w), ncU A κ (co i u w), .look, ncU A κ (co i u w),
          w + (u - w) * lamU A κ (co i u w), w + (u - w) * lamU A κ (co i u w)⟩
          ⟨u, κ, .look, nP, dP, lP⟩ := by
  have hwu := huw.symm
  have h1' := (window_sep huw hl).symm
  simp only [segsimp, cycleO, huw, hwu, h1']

/-- The keep-run of robot `i` towards robot `other i`, idle with the same colour. -/
lemma keepRunSelfO_seg (hL : LengthsRO A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRunO A κ i u w w') (nP : Colour) (dP lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u ≠ w → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) l ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) l =
        cfg2 i ⟨w', κ, .look, nQ', dQ', lQ'⟩ ⟨u, κ, .look, nP, dP, lP⟩ ∧
      u ≠ w' ∧ B w' ∧ ncU A κ (co i u w') = !κ ∧ ∀ e ∈ l, FixedFrame sg e := by
  induction h with
  | stop w hf =>
    intro nQ dQ lQ huw hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, huw, hw, bool_eq_not_of_ne hf, by simp⟩
  | step w w' hk hl _ ih =>
    intro nQ dQ lQ huw hw
    obtain ⟨ok1, end1⟩ := cycleO_self_ok (δ := δ) (A := A) i u w κ nP nQ dP lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, hn2, fr2⟩ :=
      ih _ _ _ (window_sep huw hl) (hL.dest κ i huw hu hw)
    refine ⟨cycleO A i κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2, hn2,
      frames_append (frames_cycleO i κ u w) fr2⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2

/-- Robot `i`, idle at `w`, Looks at robot `other i`, idle at `u` with the same
colour, and begins to write. -/
lemma lookbwO_self_ok (i : Fin 2) (u w : ℝ) (κ nP nQ : Colour) (dP lP dQ lQ : ℝ)
    (huw : u ≠ w) :
    SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩)
        [(i, oLook i κ u w), (i, .bw)] ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩)
          [(i, oLook i κ u w), (i, .bw)] =
        cfg2 i ⟨w, κ, .ew, ncU A κ (co i u w), w + (u - w) * lamU A κ (co i u w), lQ⟩
          ⟨u, κ, .look, nP, dP, lP⟩ := by
  have hwu := huw.symm
  simp only [segsimp, huw, hwu]

/-- The crossing up to the second flight: the robot standing on `v` heads for
`u` too, robot `i` lands on `v`, and the other robot takes off for `u`. -/
def crossPreO (i : Fin 2) (κ : Colour) (u v : ℝ) : Seg :=
  [(other i, oLook (other i) κ u v), (other i, .bw), (i, .ew), (i, .bm v), (i, .em),
   (other i, .ew), (other i, .bm u)]

lemma crossPreO_ok (i : Fin 2) (u v : ℝ) (κ nQ : Colour) (lP dQ lQ : ℝ) (huv : u ≠ v)
    (hn : ncU A κ (co (other i) u v) = !κ) (hl : lamU A κ (co (other i) u v) = 1) :
    SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossPreO i κ u v) ∧
      segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossPreO i κ u v) =
        cfg2 i ⟨v, !κ, .look, !κ, v, v⟩ ⟨v, !κ, .em, !κ, u, u⟩ := by
  have hvu : v ≠ u := huv.symm
  have hd : v + (u - v) * 1 = u := by ring
  simp only [segsimp, crossPreO, huv, hvu, hn, hl, hd]

lemma frames_crossPreO (i : Fin 2) (κ : Colour) (u v : ℝ) :
    ∀ x ∈ crossPreO i κ u v, FixedFrame sg x := by
  simp [crossPreO, FixedFrame, oLook]

/-! ## Segments for the entries that keep the colour and reach -/

/-- The cycles of a keep-run that ends at a keep-and-reach entry, while robot `i`
stays frozen in a flipping window. -/
lemma keepRunKR_seg (hL : LengthsRO A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRunKR A κ (other i) u w w') (f : Colour) (v lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u ≠ w → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l =
        cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w', κ, .look, nQ', dQ', lQ'⟩ ∧
      u ≠ w' ∧ B w' ∧ ∀ e ∈ l, FixedFrame sg e := by
  induction h with
  | stop w _ _ =>
    intro nQ dQ lQ huw hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, huw, hw, by simp⟩
  | step w w' hk hl _ ih =>
    intro nQ dQ lQ huw hw
    obtain ⟨ok1, end1⟩ := cycleO_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, fr2⟩ :=
      ih _ _ _ (window_sep huw hl) (hL.dest κ (other i) huw hu hw)
    refine ⟨cycleO A (other i) κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2,
      frames_append (frames_cycleO (other i) κ u w) fr2⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2

/-- The keep-run of robot `i` towards robot `other i`, idle with the same colour,
up to a keep-and-reach entry. -/
lemma keepRunSelfKR_seg (hL : LengthsRO A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRunKR A κ i u w w') (nP : Colour) (dP lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u ≠ w → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) l ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) l =
        cfg2 i ⟨w', κ, .look, nQ', dQ', lQ'⟩ ⟨u, κ, .look, nP, dP, lP⟩ ∧
      u ≠ w' ∧ B w' ∧ ∀ e ∈ l, FixedFrame sg e := by
  induction h with
  | stop w _ _ =>
    intro nQ dQ lQ huw hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, huw, hw, by simp⟩
  | step w w' hk hl _ ih =>
    intro nQ dQ lQ huw hw
    obtain ⟨ok1, end1⟩ := cycleO_self_ok (δ := δ) (A := A) i u w κ nP nQ dP lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, fr2⟩ :=
      ih _ _ _ (window_sep huw hl) (hL.dest κ i huw hu hw)
    refine ⟨cycleO A i κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2,
      frames_append (frames_cycleO i κ u w) fr2⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2

/-- Both robots idle with colour `κ`, robot `a` at `w` and the other at `u`; the
entry keeps `κ` and heads for the other robot. Robot `a` Looks, the other robot
Looks before `a` moves and reads the same entry: robot `a` lands on `u`, where the
other robot still owes its move, and the other robot takes off for `w`. -/
def crossKRO (a : Fin 2) (κ : Colour) (u w : ℝ) : Seg :=
  [(a, oLook a κ u w), (other a, oLook (other a) κ w u), (a, .bw), (a, .ew), (a, .bm u),
   (a, .em), (other a, .bw), (other a, .ew), (other a, .bm w)]

lemma crossKRO_ok (a : Fin 2) (u w : ℝ) (κ nP nQ : Colour) (dP lP dQ lQ : ℝ) (huw : u ≠ w)
    (hn : ncU A κ (co a u w) = κ) (hl : lamU A κ (co a u w) = 1) :
    SegOK δ A (cfg2 a ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) (crossKRO a κ u w) ∧
      segEnd A (cfg2 a ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) (crossKRO a κ u w) =
        cfg2 a ⟨u, κ, .look, κ, u, u⟩ ⟨u, κ, .em, κ, w, w⟩ := by
  have hwu : w ≠ u := huw.symm
  have hco : co (other a) w u = co a u w := co_other a w u
  have hd : w + (u - w) * 1 = u := by ring
  have hd' : u + (w - u) * 1 = w := by ring
  simp only [segsimp, crossKRO, huw, hwu, hco, hn, hl, hd, hd']

lemma frames_crossKRO (a : Fin 2) (κ : Colour) (u w : ℝ) :
    ∀ x ∈ crossKRO a κ u w, FixedFrame sg x := by
  simp [crossKRO, FixedFrame, oLook]

/-- Robot `i` is frozen at `u`, writing `κ` and owing a move to `v`, where the other
robot stands with colour `κ`; that robot's entry keeps `κ` and heads for `u`.
It Looks, robot `i` lands on `v`, and the other robot takes off for `u`. -/
def crossPreKO (i : Fin 2) (κ : Colour) (u v : ℝ) : Seg :=
  [(other i, oLook (other i) κ u v), (other i, .bw), (i, .ew), (i, .bm v), (i, .em),
   (other i, .ew), (other i, .bm u)]

lemma crossPreKO_ok (i : Fin 2) (u v : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huv : u ≠ v)
    (hn : ncU A κ (co (other i) u v) = κ) (hl : lamU A κ (co (other i) u v) = 1) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossPreKO i κ u v) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossPreKO i κ u v) =
        cfg2 i ⟨v, κ, .look, κ, v, v⟩ ⟨v, κ, .em, κ, u, u⟩ := by
  have hvu : v ≠ u := huv.symm
  have hd : v + (u - v) * 1 = u := by ring
  simp only [segsimp, crossPreKO, huv, hvu, hn, hl, hd]

lemma frames_crossPreKO (i : Fin 2) (κ : Colour) (u v : ℝ) :
    ∀ x ∈ crossPreKO i κ u v, FixedFrame sg x := by
  simp [crossPreKO, FixedFrame, oLook]

/-- The frozen robot `i`, which owes no move, completes its cycle. -/
def stayO (i : Fin 2) (u : ℝ) : Seg := [(i, .ew), (i, .bm u), (i, .em)]

lemma stayO_ok (i : Fin 2) (u w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (stayO i u) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (stayO i u) =
        cfg2 i ⟨u, !f, .look, !f, u, u⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ := by
  simp only [segsimp, stayO, huw]

lemma frames_stayO (i : Fin 2) (u : ℝ) : ∀ x ∈ stayO i u, FixedFrame sg x := by
  simp [stayO]

/-- The idle robot completes a cycle at a keep-and-reach entry: it lands on the
frozen robot `i`, which owes a move elsewhere. -/
lemma cycleKRO_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hvu : v ≠ u) (hn : ncU A κ (co (other i) u w) = κ) (hl : lamU A κ (co (other i) u w) = 1) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (cycleO A (other i) κ u w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (cycleO A (other i) κ u w) =
        cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨u, κ, .look, κ, u, u⟩ := by
  have hd : w + (u - w) * 1 = u := by ring
  simp only [segsimp, cycleO, huw, hvu, hn, hl, hd]

/-- The frozen robot `i`, standing on the other robot's position, completes its
write and takes off for `D ≠ w`. -/
lemma launch_on_ok (i : Fin 2) (w D : ℝ) (k nX κ n : Colour) (dX lX lQ : ℝ) (hDw : D ≠ w) :
    SegOK δ A (cfg2 i ⟨w, κ, .ew, n, D, lQ⟩ ⟨w, k, .look, nX, dX, lX⟩) (launchSeg i D) ∧
      segEnd A (cfg2 i ⟨w, κ, .ew, n, D, lQ⟩ ⟨w, k, .look, nX, dX, lX⟩) (launchSeg i D) =
        cfg2 i ⟨w, n, .em, n, D, D⟩ ⟨w, k, .look, nX, dX, lX⟩ := by
  simp only [segsimp, launchSeg, hDw]

/-! ## The invariants -/

/-- The colour `f` flips in place at some offset outside `K`. -/
def StayRec (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (f : Colour) : Prop :=
  ∃ (j : Fin 2) (a b : ℝ), B a ∧ B b ∧ a - b ∉ K ∧ ncU A f (co j a b) = !f ∧
    lamU A f (co j a b) = 0

/-- `HeldKO` of `OrientedLengths.lean`, with two changes. If the idle robot has
the colour `f` the frozen robot is leaving, its keep-run towards the frozen robot
ends at an entry that **flips** (not at one that keeps the colour and heads for
the frozen robot), whether or not the frozen robot owes a move. When the frozen
robot owes no move, the colour `f` is recorded to flip in place at some offset
outside `K`. -/
def HeldRO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧
    B u ∧ B v ∧ B w ∧ u - w ∉ K ∧ v - w ∉ K ∧
    (κ = f → ∃ w', KeepRunO A f (other i) u w w' ∧
      (v ≠ u → v - w' ∉ K ∧ v - (w' + (u - w') * lamU A f (co (other i) u w')) ∉ K)) ∧
    (v = u → StayRec A B K f)

def LiveRO (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  HeldRO A B K i c ∨ FlyingK B K i c

def ProgressRO (δ : ℝ) (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2)
    (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (i, Event.em) ∈ l ∧ (∀ e ∈ l, FixedFrame sg e) ∧
    ∃ j, LiveRO A B K j (segEnd A c l) ∧ (j = other i ∨ (other i, Event.em) ∈ l)

lemma ProgressRO.prepend {i : Fin 2} {c : Config} (l₁ : Seg) (ok : SegOK δ A c l₁)
    (fr : ∀ e ∈ l₁, FixedFrame sg e) (h : ProgressRO δ A B K i (segEnd A c l₁)) :
    ProgressRO δ A B K i c := by
  obtain ⟨l₂, ok₂, m₂, fr₂, j, hj, hj'⟩ := h
  refine ⟨l₁ ++ l₂, (SegOK_append _ _ _).2 ⟨ok, ok₂⟩, List.mem_append_right _ m₂,
    frames_append fr fr₂, j, ?_, ?_⟩
  · rw [segEnd_append]; exact hj
  · rcases hj' with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)

/-- If a robot `j` at `w` that read a robot at `p` heads for `w` itself, with an
entry that flips, its colour flips in place at an offset outside `K`. -/
lemma stay_recordO {κ : Colour} {j : Fin 2} {p w : ℝ} (hB : B p ∧ B w) (hpw : p - w ∉ K)
    (hn : ncU A κ (co j p w) = !κ) (hD : w + (p - w) * lamU A κ (co j p w) = w) :
    StayRec A B K κ := by
  refine ⟨j, p, w, hB.1, hB.2, hpw, hn, ?_⟩
  have : (p - w) * lamU A κ (co j p w) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by rw [h]; exact K.zero_mem) hpw
  · exact h

/-! ## Steps from a frozen robot -/

lemma handoverRO (i : Fin 2) (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (hu : B u)
    (huw : u - w ∉ K) (hv : B v) (hw : B w)
    (hD : B (w + (u - w) * lamU A κ (co (other i) u w)))
    (hn : ncU A κ (co (other i) u w) = !κ) (hwv : w - v ∉ K)
    (hDv : w + (u - w) * lamU A κ (co (other i) u w) - v ∉ K)
    (hcond : (!f) = κ → ∃ v', KeepRunO A κ i w v v' ∧
      (w + (u - w) * lamU A κ (co (other i) u w) ≠ w →
        w + (u - w) * lamU A κ (co (other i) u w) - v' ∉ K ∧
        w + (u - w) * lamU A κ (co (other i) u w) -
          (v' + (w - v') * lamU A κ (co i w v')) ∉ K)) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalO i κ u v w) ∧
      HeldRO A B K (other i)
        (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalO i κ u v w)) := by
  obtain ⟨ok, hend⟩ := finalO_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ
    (ne_of_sub_nmem huw) (ne_of_sub_nmem hwv).symm
  refine ⟨ok, ?_⟩
  rw [hend, hn, cfg2_swap i]
  refine ⟨w, _, v, κ, !f, !f, lQ, v, v, rfl, hw, hD, hv, hwv, hDv, ?_,
    fun h => stay_recordO ⟨hu, hw⟩ huw hn h⟩
  rw [other_other]
  exact hcond

lemma held_minus_stepRO (hL : LengthsRO A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K)
    (hcond : ∃ w', KeepRunO A f (other i) u w w' ∧ v - w' ∉ K ∧
      v - (w' + (u - w') * lamU A f (co (other i) u w')) ∉ K) :
    ProgressRO δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun, hvw', hvD⟩ := hcond
  obtain ⟨-, huwK⟩ := hL.keepRun_nmem hrun hu hw huw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunRO_seg (δ := δ) hL i f u hrun f v lP hu nQ dQ lQ (ne_of_sub_nmem huw) hw
  refine ProgressRO.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handoverRO (δ := δ) (A := A) (B := B) (K := K) i u v w' f f n1 lP d1
    l1' hu huwK hv hw' (hL.dest f (other i) huw' hu hw') hn' (sub_nmem_comm hvw')
    (sub_nmem_comm hvD) (fun h => absurd h (bool_not_ne f))
  exact ⟨finalO i f u v w', ok2, by simp [finalO], frames_finalO i f u v w', other i,
    Or.inl held2, Or.inl rfl⟩

/-- The crossing: robot `i` is frozen at `u`, leaving colour `κ` and heading for
`v`, where the other robot stands with colour `κ` and, reading the same entry,
heads for `u`. Robot `i` lands on `v`, and the other robot takes off for `u`: a
flight. -/
lemma crossing_stepRO (i : Fin 2) (u v : ℝ) (κ nQ : Colour) (lP dQ lQ : ℝ) (hu : B u)
    (hv : B v) (huv : u - v ∉ K) (hn : ncU A κ (co (other i) u v) = !κ)
    (hl : lamU A κ (co (other i) u v) = 1) :
    ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l ∧
      (i, Event.em) ∈ l ∧ (∀ e ∈ l, FixedFrame sg e) ∧
      LiveRO A B K (other i)
        (segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l) := by
  have huv' : u ≠ v := ne_of_sub_nmem huv
  obtain ⟨ok, hend⟩ := crossPreO_ok (δ := δ) (A := A) i u v κ nQ lP dQ lQ huv' hn hl
  refine ⟨crossPreO i κ u v, ok, by simp [crossPreO], frames_crossPreO i κ u v, ?_⟩
  rw [hend, cfg2_swap i]
  exact Or.inr ⟨v, u, v, !κ, !κ, !κ, u, v, v, rfl, hv, hu, hv, huv'.symm, sub_nmem_comm huv⟩

/-- Robot `o` is frozen at `w`, leaving colour `f` and owing a move to `u`; the
other robot stands on `u` with colour `!f`. It completes a cycle and steps off by
a fraction of `K`, read at the coordinate at which robot `o` sees it. If it keeps
`!f` without heading for robot `o`, the frozen robot's take-off comes next (if
it heads for robot `o`, the caller makes the two cross; so it does if it flips to
`f` in place). If it flips to `f` and moves, its
keep-run towards `w` ends at an entry that flips (`NoKRO`) and multiplies its
offset from `w` by factors of absolute value at most `1` modulo `K`, the first
(the step-off) strictly less, so it does not come back to `u` modulo `K`. -/
lemma od_leaveRO (hL : LengthsRO A B K) (o : Fin 2) (u w : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ)
    (hu : B u) (hw : B w) (hwu : w - u ∉ K) (hst : StepOffO A B K f (co (other o) w u))
    (hnkr : ¬ (ncU A (!f) (co (other o) w u) = !f ∧ lamU A (!f) (co (other o) w u) = 1))
    (hnsf : ¬ (ncU A (!f) (co (other o) w u) = f ∧ lamU A (!f) (co (other o) w u) = 0)) :
    SegOK δ A (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨u, !f, .look, nQ, dQ, lQ⟩)
        (cycleO A (other o) (!f) w u) ∧
      HeldRO A B K o (segEnd A (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨u, !f, .look, nQ, dQ, lQ⟩)
        (cycleO A (other o) (!f) w u)) := by
  have hwu' : w ≠ u := ne_of_sub_nmem hwu
  obtain ⟨hsK, hflip⟩ := hst
  have h01 : lamU A (!f) (co (other o) w u) ≠ 0 ∧ lamU A (!f) (co (other o) w u) ≠ 1 := by
    by_cases hk : ncU A (!f) (co (other o) w u) = !f
    · exact ⟨hL.stay (!f) _ (co_ne_zero (other o) hwu') hk, fun h => hnkr ⟨hk, h⟩⟩
    · have hk' := bool_eq_not_of_ne hk
      rw [Bool.not_not] at hk'
      rcases hflip hk' with h0 | ⟨h0, -, h1, -⟩
      · exact absurd ⟨hk', h0⟩ hnsf
      · exact ⟨h0.ne', h1⟩
  obtain ⟨ok, hend⟩ := cycleO_ok (δ := δ) (A := A) o w u u f (!f) nQ lP dQ lQ hwu' h01.2
  refine ⟨ok, ?_⟩
  rw [hend]
  have hb₁ : B (u + (w - u) * lamU A (!f) (co (other o) w u)) :=
    hL.dest (!f) (other o) hwu' hw hu
  have hw₁ : w - (u + (w - u) * lamU A (!f) (co (other o) w u)) ∉ K :=
    hL.cycle (!f) (other o) hw hu hwu h01.2
  have hv₁ : u - (u + (w - u) * lamU A (!f) (co (other o) w u)) ∉ K := by
    rw [show u - (u + (w - u) * lamU A (!f) (co (other o) w u)) =
      (w - u) * (-lamU A (!f) (co (other o) w u)) by ring]
    exact mul_mem_nmem hwu (K.neg_mem hsK) (neg_ne_zero.mpr h01.1)
  refine ⟨w, u, _, f, _, _, lP, _, _, rfl, hw, hu, hb₁, hw₁, hv₁, fun hκ => ?_,
    fun h => absurd h.symm hwu'⟩
  obtain ⟨h0, h2, -, hr, hno⟩ := (hflip hκ).resolve_left fun h => hnsf ⟨hκ, h⟩
  set s := lamU A (!f) (co (other o) w u)
  obtain ⟨w', hrun⟩ := hL.keepRun_flip hno (other o) hw hb₁ hw₁
  obtain ⟨hb', hww'⟩ := hL.keepRun_nmem hrun hw hb₁ hw₁
  obtain ⟨T, hT, hT1, m, hm, he⟩ := hL.keepRun_factor hrun hw hr hb₁ hw₁
  obtain ⟨R, hR, hR1, m₂, hm₂, he₂⟩ := hL.move_factor (κ := f) (j := other o) hw hb' hww' hr
  -- offsets from `w`, as multiples of `w - u` modulo `K`, of absolute value less than `1`
  have hs1 : |1 - s| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have key : ∀ k : ℝ, k ∈ K → |k| < 1 → ∀ m' ∈ K, (w - u) * (k - 1) + m' ∉ K := by
    intro k hk hk1 m' hm'
    refine affine_nmem hwu (K.sub_mem hk K.one_mem) (fun h => ?_) hm'
    rw [show k = 1 by linarith, abs_one] at hk1
    exact lt_irrefl _ hk1
  have hk1 : |(1 - s) * T| < 1 := by
    rw [abs_mul]
    calc |1 - s| * |T| ≤ |1 - s| * 1 := by gcongr
      _ < 1 := by linarith
  have hk2 : |(1 - s) * T * R| < 1 := by
    rw [abs_mul]
    calc |(1 - s) * T| * |R| ≤ |(1 - s) * T| * 1 := by gcongr
      _ < 1 := by linarith
  have h1s : 1 - s ∈ K := K.sub_mem K.one_mem hsK
  refine ⟨w', hrun, fun _ => ⟨?_, ?_⟩⟩
  · rw [show u - w' = (w - u) * ((1 - s) * T - 1) + m by linear_combination he]
    exact key _ (K.mul_mem h1s hT) hk1 m hm
  · rw [show u - (w' + (w - w') * lamU A f (co (other o) w w')) =
      (w - u) * ((1 - s) * T * R - 1) + (m * R + m₂) by linear_combination he₂ + R * he]
    exact key _ (K.mul_mem (K.mul_mem h1s hT) hR) hk2 _ (K.add_mem (K.mul_mem hm hR) hm₂)

/-- The frozen robot owes no move: the idle robot of its colour runs its
keep-run, which ends at an entry that flips. If that entry heads for the frozen
robot, the frozen robot's colour flips in place somewhere (the record of
`HeldRO`), so the robot standing on the point steps off by a fraction
(`od_leaveRO`); if its entry keeps its colour and heads for the other robot, the
two robots cross, and if it flips in place, it reads the frozen robot again and
the two cross. -/
lemma held_sminus_stepRO (hL : LengthsRO A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (huw : u - w ∉ K) (hrec : StayRec A B K f)
    {w' : ℝ} (hrun : KeepRunO A f (other i) u w w') :
    ProgressRO δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨-, huwK⟩ := hL.keepRun_nmem hrun hu hw huw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunRO_seg (δ := δ) hL i f u hrun f u lP hu nQ dQ lQ (ne_of_sub_nmem huw) hw
  refine ProgressRO.prepend l1 ok1 fr1 ?_
  rw [end1]
  by_cases h1 : lamU A f (co (other i) u w') = 1
  · -- it heads for the frozen robot, which stays: after the handover, the robot
    -- standing on `u` steps off
    obtain ⟨j', a, b, ha, hb, hab, hna, hla⟩ := hrec
    have hst := hL.stepoff f (other i) j' hu hw' ha hb huwK hab hn' h1 hna hla
    obtain ⟨ok2, end2⟩ := finalO_ok (δ := δ) (A := A) i u u w' f f n1 lP d1 l1' huw' huw'
    have hD : w' + (u - w') * 1 = u := by ring
    rw [hn', h1, hD] at end2
    replace end2 := end2.trans (cfg2_swap i _ _)
    by_cases hkr : ncU A (!f) (co (other (other i)) w' u) = !f ∧
        lamU A (!f) (co (other (other i)) w' u) = 1
    · -- its entry keeps the colour and heads for the frozen robot: they cross
      obtain ⟨ok3, end3⟩ := crossPreKO_ok (δ := δ) (A := A) (other i) w' u f (!f) (!f) l1' u u
        huw'.symm hkr.1 hkr.2
      refine ⟨finalO i f u u w' ++ crossPreKO (other i) (!f) w' u, ?_, ?_, ?_, i, ?_,
        Or.inr (List.mem_append_right _ (by simp [crossPreKO]))⟩
      · rw [SegOK_append, end2]; exact ⟨ok2, ok3⟩
      · exact List.mem_append_left _ (by simp [finalO])
      · exact frames_append (frames_finalO i f u u w') (frames_crossPreKO _ _ _ _)
      · rw [segEnd_append, end2, end3, cfg2_swap (other i), other_other]
        exact Or.inr ⟨u, w', u, !f, !f, !f, w', u, u, rfl, hu, hw', hu, huw', huwK⟩
    have hco : co (other (other i)) w' u = co (other i) u w' := co_other (other i) w' u
    by_cases hsf : ncU A (!f) (co (other (other i)) w' u) = f ∧
        lamU A (!f) (co (other (other i)) w' u) = 0
    · -- its entry flips to `f` in place: it reads the frozen robot again, with
      -- colour `f`, at the same coordinate, the entry that sent that robot here,
      -- and the two cross
      obtain ⟨ok3, end3⟩ := cycleO_ok (δ := δ) (A := A) (other i) w' u u f (!f) (!f) l1' u u
        huw'.symm (by rw [hsf.2]; norm_num)
      rw [hsf.1, hsf.2, mul_zero, add_zero] at end3
      obtain ⟨l4, ok4, m4, fr4, live4⟩ := crossing_stepRO (δ := δ) (A := A) (B := B) (K := K)
        (other i) w' u f f l1' u u hw' hu (sub_nmem_comm huwK)
        (by rw [hco]; exact hn') (by rw [hco]; exact h1)
      refine ⟨finalO i f u u w' ++ (cycleO A (other (other i)) (!f) w' u ++ l4), ?_, ?_, ?_,
        other (other i), ?_, Or.inr (List.mem_append_right _ (List.mem_append_right _ m4))⟩
      · rw [SegOK_append, end2, SegOK_append, end3]; exact ⟨ok2, ok3, ok4⟩
      · exact List.mem_append_left _ (by simp [finalO])
      · exact frames_append (frames_finalO i f u u w')
          (frames_append (frames_cycleO _ _ _ _) fr4)
      · rw [segEnd_append, end2, segEnd_append, end3]; exact live4
    obtain ⟨ok3, held3⟩ := od_leaveRO (δ := δ) hL (other i) u w' f (!f) l1' u u hu hw'
      (sub_nmem_comm huwK) (by rw [other_other, ← co_other i u w']; exact hst) hkr hsf
    refine ⟨finalO i f u u w' ++ cycleO A (other (other i)) (!f) w' u, ?_, ?_, ?_, other i, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, end2]; exact ⟨ok2, ok3⟩
    · exact List.mem_append_left _ (by simp [finalO])
    · exact frames_append (frames_finalO i f u u w') (frames_cycleO _ _ _ _)
    · rw [segEnd_append, end2]; exact Or.inl held3
  obtain ⟨ok2, held2⟩ := handoverRO (δ := δ) (A := A) (B := B) (K := K) i u u w' f f n1 lP d1
    l1' hu huwK hu hw' (hL.dest f (other i) huw' hu hw') hn' (sub_nmem_comm huwK)
    (sub_nmem_comm (hL.cycle f (other i) hu hw' huwK h1)) (fun h => absurd h (bool_not_ne f))
  exact ⟨finalO i f u u w', ok2, by simp [finalO], frames_finalO i f u u w', other i,
    Or.inl held2, Or.inl rfl⟩

/-- Robot `z` is in flight towards `l`; the other robot is idle at `x`. If the
keep-run of `z` after landing would end by heading for `x`, whether its last
entry keeps the colour or flips it, robot `z` lands, runs it, and the two robots
cross. Otherwise the other robot sees `z` in flight at a point chosen so that the
invariant holds again. -/
lemma flying_stepRO (hL : LengthsRO A B K) (z : Fin 2) (a l x : ℝ) (k nZ nX : Colour)
    (dZ dX lX : ℝ) (ha : B a) (hl : B l) (hx : B x) (hal : a ≠ l) (hxl : x - l ∉ K) :
    ProgressRO δ A B K z (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) := by
  have hxl' : x ≠ l := ne_of_sub_nmem hxl
  rcases hL.keepRun k z hx hl hxl with ⟨lN, hrun⟩ | ⟨lN, hrunK⟩
  swap
  · -- the restart, at an entry that keeps the colour and heads for `x`
    obtain ⟨hbN, hxN⟩ := hL.keepRunKR_nmem hrunK hx hl hxl
    obtain ⟨hkN, hlN⟩ := hrunK.last
    obtain ⟨ok1, end1⟩ := landR_ok (δ := δ) (A := A) z a l x k nZ nX dZ dX lX hxl'
    obtain ⟨l2, n2, d2, l2', ok2, end2, hxN', hbN', fr2⟩ :=
      keepRunSelfKR_seg (δ := δ) hL z k x hrunK nX dX lX hx nZ dZ l hxl' hl
    obtain ⟨ok3, end3⟩ := crossKRO_ok (δ := δ) (A := A) z x lN k nX n2 dX lX d2 l2' hxN' hkN hlN
    refine ⟨[(z, Event.em)] ++ (l2 ++ crossKRO z k x lN), ?_,
      List.mem_append_left _ (by simp), ?_, other z, ?_, Or.inl rfl⟩
    · rw [SegOK_append, end1, SegOK_append, end2]
      exact ⟨ok1, ok2, ok3⟩
    · exact frames_append (by simp) (frames_append fr2 (frames_crossKRO z k x lN))
    · rw [segEnd_append, end1, segEnd_append, end2, end3, cfg2_swap z]
      exact Or.inr ⟨x, lN, x, k, k, k, lN, x, x, rfl, hx, hbN, hx, hxN', hxN⟩
  obtain ⟨hbN, hxN⟩ := hL.keepRun_nmem hrun hx hl hxl
  by_cases hr : lamU A k (co z x lN) = 1
  · -- the restart
    obtain ⟨ok1, end1⟩ := landR_ok (δ := δ) (A := A) z a l x k nZ nX dZ dX lX hxl'
    obtain ⟨l2, n2, d2, l2', ok2, end2, hxN', hbN', hn2, fr2⟩ :=
      keepRunSelfO_seg (δ := δ) hL z k x hrun nX dX lX hx nZ dZ l hxl' hl
    obtain ⟨ok3, end3⟩ := lookbwO_self_ok (δ := δ) (A := A) z x lN k nX n2 dX lX d2 l2' hxN'
    rw [hn2, hr, show lN + (x - lN) * 1 = x by ring] at end3
    have hNx : lN - x ∉ K := sub_nmem_comm hxN
    have hco : co (other z) lN x = co z x lN := co_other z lN x
    obtain ⟨l4, ok4, m4, fr4, live4⟩ := crossing_stepRO (δ := δ) (A := A) (B := B) (K := K) z
      lN x k nX l2' dX lX hbN hx hNx (by rw [hco]; exact hn2) (by rw [hco]; exact hr)
    refine ⟨[(z, Event.em)] ++ (l2 ++ ([(z, oLook z k x lN), (z, .bw)] ++ l4)), ?_,
      List.mem_append_left _ (by simp), ?_, other z, ?_, Or.inl rfl⟩
    · rw [SegOK_append, end1, SegOK_append, end2, SegOK_append, end3]
      exact ⟨ok1, ok2, ok3, ok4⟩
    · refine frames_append (by simp) (frames_append fr2 (frames_append ?_ fr4))
      simp [FixedFrame, oLook]
    · rw [segEnd_append, end1, segEnd_append, end2, segEnd_append, end3]
      exact live4
  -- read in flight
  have hxD := hL.cycle k z hx hbN hxN hr
  obtain ⟨p, hp1, hp2, hpx, g1, g2, g3⟩ := hL.exists_generic k (other z) hal ha hl hx
    (sub_nmem_comm hxl) (sub_nmem_comm hxN) (sub_nmem_comm hxD)
  have hpx' : p ≠ x := ne_of_sub_nmem hpx
  have hp : B p := hL.between ha hl hp1.le hp2.le
  have hDb : B (x + (p - x) * lamU A k (co (other z) p x)) := hL.dest k (other z) hpx' hp hx
  obtain ⟨ok, hend⟩ := readO_ok (δ := δ) (A := A) z a l x p k nZ nX dZ dX lX hal hxl' hpx'
    hp1.le hp2.le
  have hmem : (z, Event.em) ∈ readO z k p x := by simp [readO]
  by_cases hk : ncU A k (co (other z) p x) = k
  · have h0 := hL.stay k _ (co_ne_zero (other z) hpx') hk
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) z l x
      (x + (p - x) * lamU A k (co (other z) p x)) k nZ k (ncU A k (co (other z) p x)) dZ l lX
      hxl'.symm
    refine ⟨readO z k p x ++ launchSeg (other z) (x + (p - x) * lamU A k (co (other z) p x)),
      ?_, List.mem_append_left _ hmem,
      frames_append (frames_readO z k p x) (frames_launchSegO _ _), other z, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap z]
      exact Or.inr ⟨x, _, l, k, k, nZ, _, dZ, l, rfl, hx, hDb, hl, ne_add_mul hpx'.symm h0,
        sub_nmem_comm g1⟩
  · have hn' : ncU A k (co (other z) p x) = !k := bool_eq_not_of_ne hk
    refine ⟨readO z k p x, ok, hmem, frames_readO z k p x, other z, ?_, Or.inl rfl⟩
    rw [hend, hn', cfg2_swap z]
    refine Or.inl ⟨x, _, l, k, k, nZ, lX, dZ, l, rfl, hx, hDb, hl, hxl, g1, ?_,
      fun h => stay_recordO ⟨hp, hx⟩ hpx hn' h⟩
    rw [other_other]
    exact fun _ => ⟨lN, hrun, fun _ => ⟨g2, g3⟩⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes a real move: it completes its write and takes off, a flight. -/
lemma held_plus_stepRO (hL : LengthsRO A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K) (hvw : v - w ∉ K)
    (hvu : v ≠ u) :
    ProgressRO δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨ok, hend⟩ := launch_self_ok (δ := δ) (A := A) i w u v (!f) nQ f (!f) dQ lQ lP
    (ne_of_sub_nmem huw).symm
  refine ProgressRO.prepend _ ok (frames_launchSegO _ _) ?_
  rw [hend]
  exact flying_stepRO hL i u v w (!f) (!f) nQ v dQ lQ hu hv hw hvu.symm (sub_nmem_comm hvw)

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes no move. If the idle robot's entry keeps the colour and heads for the
frozen robot, the frozen robot completes its cycle and the two cross. If it flips
and halves, and the keep-run from the midpoint would end by heading for the
frozen robot with the colour kept, the halving route lands the idle robot on the
frozen one before that one takes off. -/
lemma held_s_stepRO (hL : LengthsRO A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (huw : u - w ∉ K) (hrec : StayRec A B K f) :
    ProgressRO δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have huw' : u ≠ w := ne_of_sub_nmem huw
  have hDb := hL.dest (!f) (other i) huw' hu hw
  by_cases hk : ncU A (!f) (co (other i) u w) = !f
  · by_cases hkr : lamU A (!f) (co (other i) u w) = 1
    · -- it keeps its colour and heads for the frozen robot: the frozen robot
      -- completes its cycle, and the two robots cross
      obtain ⟨ok1, end1⟩ := stayO_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw'
      replace end1 := end1.trans (cfg2_swap i _ _)
      obtain ⟨ok2, end2⟩ := crossKRO_ok (δ := δ) (A := A) (other i) u w (!f) (!f) nQ u u dQ lQ
        huw' hk hkr
      refine ⟨stayO i u ++ crossKRO (other i) (!f) u w, ?_,
        List.mem_append_left _ (by simp [stayO]),
        frames_append (frames_stayO i u) (frames_crossKRO _ _ _ _), other (other i), ?_,
        Or.inr (List.mem_append_right _ (by simp [crossKRO]))⟩
      · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
      · rw [segEnd_append, end1, end2, cfg2_swap (other i)]
        exact Or.inr ⟨u, w, u, !f, !f, !f, w, u, u, rfl, hu, hw, hu, huw', huw⟩
    -- it keeps its colour and takes off; the frozen robot lands where it stands
    have h0 := hL.stay (!f) _ (co_ne_zero (other i) huw') hk
    have huD := hL.cycle (!f) (other i) hu hw huw hkr
    obtain ⟨ok, hend⟩ := keepOffO_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw'
    refine ⟨keepOffO i (!f) u w _, ok, by simp [keepOffO], frames_keepOffO i (!f) u w _,
      other i, ?_, Or.inl rfl⟩
    rw [hend, hk, cfg2_swap i]
    exact Or.inr ⟨w, _, u, !f, !f, !f, _, u, u, rfl, hw, hDb, hu, ne_add_mul huw'.symm h0, huD⟩
  have hn : ncU A (!f) (co (other i) u w) = !(!f) := bool_eq_not_of_ne hk
  have hco : co i w u = co (other i) u w := (co_other i u w).symm
  by_cases h1 : lamU A (!f) (co (other i) u w) = 1
  · -- it heads for the frozen robot: the handover, then the crossing
    obtain ⟨ok1, end1⟩ := finalO_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw' huw'
    have hD : w + (u - w) * 1 = u := by ring
    rw [hn, h1, hD] at end1
    replace end1 := end1.trans (cfg2_swap i _ _)
    obtain ⟨l2, ok2, m2, fr2, live2⟩ := crossing_stepRO (δ := δ) (A := A) (B := B) (K := K)
      (other i) w u (!f) (!f) lQ u u hw hu (sub_nmem_comm huw)
      (by rw [other_other, hco]; exact hn) (by rw [other_other, hco]; exact h1)
    refine ⟨finalO i (!f) u u w ++ l2, ?_, List.mem_append_left _ (by simp [finalO]),
      frames_append (frames_finalO i (!f) u u w) fr2, other (other i), ?_,
      Or.inr (List.mem_append_right _ m2)⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact live2
  have huD := hL.cycle (!f) (other i) hu hw huw h1
  by_cases hh : lamU A (!f) (co (other i) u w) = 1 / 2
  · rcases hL.keepRun f (other i) hu hDb huD with ⟨w', hrun⟩ | ⟨w'', hrunK⟩
    · -- it halves alone, back to the colour the frozen robot is leaving
      obtain ⟨ok1, end1⟩ := cycleO_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw' h1
      rw [hn, Bool.not_not] at end1
      refine ProgressRO.prepend _ ok1 (frames_cycleO _ _ _ _) ?_
      rw [end1]
      exact held_sminus_stepRO hL i u _ f f _ _ _ hu hDb huD hrec hrun
    -- the halving route: the keep-run from the midpoint would end by heading for
    -- the frozen robot with the colour kept. The frozen robot completes its cycle,
    -- both robots Look and halve, one lands on the midpoint and runs that keep-run
    -- onto the other, which is still writing the same colour, and that one takes off.
    rw [hh] at hrunK hDb huD
    have hVM : u + (w - u) * (1 / 2) = w + (u - w) * (1 / 2) := by ring
    have huM : u ≠ w + (u - w) * (1 / 2) := ne_of_sub_nmem huD
    have hrunK' : KeepRunKR A (!(!f)) (other i) u (w + (u - w) * (1 / 2)) w'' := by
      rw [Bool.not_not]; exact hrunK
    obtain ⟨ok1, end1⟩ := stayO_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw'
    obtain ⟨ok2, end2⟩ := formO_ok (δ := δ) (A := A) i u w (!f) (!f) nQ u u dQ lQ huw' hh
    rw [hn] at end2
    obtain ⟨l3, n3, d3, l3', ok3, end3, hu3, -, fr3⟩ :=
      keepRunKR_seg (δ := δ) hL i (!(!f)) u hrunK' (!f) (u + (w - u) * (1 / 2)) u hu
        (!(!f)) (w + (u - w) * (1 / 2)) (w + (u - w) * (1 / 2)) huM hDb
    obtain ⟨hk3, hl3⟩ := hrunK'.last
    have hVu : u + (w - u) * (1 / 2) ≠ u := by rw [hVM]; exact huM.symm
    obtain ⟨ok4, end4⟩ := cycleKRO_ok (δ := δ) (A := A) i u (u + (w - u) * (1 / 2)) w'' (!f)
      (!(!f)) n3 u d3 l3' hu3 hVu hk3 hl3
    obtain ⟨ok5, end5⟩ := launch_on_ok (δ := δ) (A := A) i u (u + (w - u) * (1 / 2)) (!(!f))
      (!(!f)) (!f) (!(!f)) u u u hVu
    refine ⟨stayO i u ++ (formO A i (!f) u w ++ (l3 ++ (cycleO A (other i) (!(!f)) u w'' ++
      launchSeg i (u + (w - u) * (1 / 2))))), ?_, List.mem_append_left _ (by simp [stayO]), ?_,
      i, ?_, Or.inr (List.mem_append_right _ (List.mem_append_left _ (by simp [formO])))⟩
    · rw [SegOK_append, end1, SegOK_append, end2, SegOK_append, end3, SegOK_append, end4]
      exact ⟨ok1, ok2, ok3, ok4, ok5⟩
    · exact frames_append (frames_stayO i u) (frames_append (frames_formO i (!f) u w)
        (frames_append fr3 (frames_append (frames_cycleO _ _ _ _) (frames_launchSegO _ _))))
    · rw [segEnd_append, end1, segEnd_append, end2, segEnd_append, end3, segEnd_append, end4,
        end5]
      refine Or.inr ⟨u, u + (w - u) * (1 / 2), u, !(!f), !(!f), !(!f), _, u, u, rfl, hu,
        by rw [hVM]; exact hDb, hu, hVu.symm, by rw [hVM]; exact huD⟩
  · -- the handover: both robots read the same entry, and the two destinations
    -- differ by an offset outside `K`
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
    obtain ⟨ok, held⟩ := handoverRO (δ := δ) (A := A) (B := B) (K := K) i u u w f (!f) nQ lP
      dQ lQ hu huw hu hw hDb hn (sub_nmem_comm huw) (sub_nmem_comm huD)
      (fun _ => ⟨u, hstop, fun _ => ⟨sub_nmem_comm huD, hsym⟩⟩)
    exact ⟨finalO i (!f) u u w, ok, by simp [finalO], frames_finalO i (!f) u u w, other i,
      Or.inl held, Or.inl rfl⟩

/-! ## The adversary -/

lemma live_stepRO (hL : LengthsRO A B K) (i : Fin 2) (c : Config) (hc : LiveRO A B K i c) :
    ProgressRO δ A B K i c := by
  rcases hc with ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, rfl, hu, hv, hw, huw, hvw, hcond, hrec⟩ |
    ⟨a, l, x, k, nZ, nX, dZ, dX, lX, rfl, ha, hl, hx, hal, hxl⟩
  · obtain rfl | rfl := Bool.eq_or_eq_not κ f
    · obtain ⟨w', hrun, hcv⟩ := hcond rfl
      by_cases hvu : v = u
      · subst hvu
        exact held_sminus_stepRO hL i v w κ nQ lP dQ lQ hv hw huw (hrec rfl) hrun
      · obtain ⟨g1, g2⟩ := hcv hvu
        exact held_minus_stepRO hL i u v w κ nQ lP dQ lQ hu hv hw huw ⟨w', hrun, g1, g2⟩
    · by_cases hvu : v = u
      · subst hvu
        exact held_s_stepRO hL i v w f nQ lP dQ lQ hv hw huw (hrec rfl)
      · exact held_plus_stepRO hL i u v w f nQ lP dQ lQ hu hv hw huw hvw hvu
  · exact flying_stepRO hL i a l x k nZ nX dZ dX lX ha hl hx hal hxl

lemma live_stepsRO (hL : LengthsRO A B K) (c : Config) (hc : ∃ i, LiveRO A B K i c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, LiveRO A B K i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, FixedFrame sg x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, m1, fr1, j, live1, hj⟩ := live_stepRO (δ := δ) hL i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨j, live1⟩, m1, fr1⟩
  · by_cases hm : (other i, Event.em) ∈ l1
    · exact ⟨l1, ok1, ⟨j, live1⟩, hm, fr1⟩
    · obtain rfl : j = other i := hj.resolve_right hm
      obtain ⟨l2, ok2, m2, fr2, j2, live2, -⟩ := live_stepRO (δ := δ) hL (other i) _ live1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩, List.mem_append_right _ m2,
        frames_append fr1 fr2⟩
      rw [segEnd_append]; exact live2

/-! ## The start -/

lemma start_liveRO (hL : LengthsRO A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (hnh : ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)) :
    ∃ pre : Seg, SegOK δ A (startGap κ d) pre ∧ (∀ e ∈ pre, FixedFrame sg e) ∧
      ∃ i, LiveRO A B K i (segEnd A (startGap κ d) pre) := by
  have hd0K : d - 0 ∉ K := by rwa [sub_zero]
  have h0dK : 0 - d ∉ K := sub_nmem_comm hd0K
  have hc0 : co 0 d 0 = d := by simp
  have hc1 : co (other 0) 0 d = d := by simp
  have hc1' : co 1 0 d = d := by simp
  have hbD : B (d * lamU A κ d) := by
    have h := hL.dest κ 0 hd.ne' hbd hb0
    rwa [hc0, show (0 : ℝ) + (d - 0) * lamU A κ d = d * lamU A κ d by ring] at h
  obtain ⟨ok, hend⟩ := look_bwO (δ := δ) (A := A) κ κ κ 0 d 0 0 d d hd.ne
  rw [sub_zero, zero_add] at hend
  have hfr : ∀ e ∈ [((0 : Fin 2), oLook 0 κ d 0), (0, Event.bw)], FixedFrame sg e := by
    simp [FixedFrame, oLook]
  by_cases hk : ncU A κ d = κ
  · by_cases h1 : lamU A κ d = 1
    · -- robot `0` keeps its colour and heads for robot `1`, which reads the same
      -- entry: the two robots cross
      obtain ⟨ok2, end2⟩ := crossKRO_ok (δ := δ) (A := A) 0 d 0 κ κ κ d d 0 0 hd.ne'
        (by rw [hc0]; exact hk) (by rw [hc0]; exact h1)
      refine ⟨crossKRO 0 κ d 0, ok2, frames_crossKRO 0 κ d 0, other 0, ?_⟩
      show LiveRO A B K (other 0) (segEnd A (cfg2 0 _ _) _)
      rw [end2, cfg2_swap 0]
      exact Or.inr ⟨d, 0, d, κ, κ, κ, 0, d, d, rfl, hbd, hb0, hbd, hd.ne', hd0K⟩
    -- robot `0` keeps its colour and takes off
    have h0 : lamU A κ d ≠ 0 := hL.stay κ d hd.ne' hk
    have hres : d - d * lamU A κ d ∉ K := by
      have h := hL.res κ 0 hbd hb0 hd0K (by rw [hc0]; exact h1)
      rwa [hc0, show (d - 0) * (1 - lamU A κ d) = d - d * lamU A κ d by ring] at h
    obtain ⟨ok2, end2⟩ := launch_self_ok (δ := δ) (A := A) 0 d 0 (d * lamU A κ d) κ κ κ
      (ncU A κ d) d d 0 hd.ne'
    refine ⟨_ ++ launchSeg 0 (d * lamU A κ d), ?_, frames_append hfr (frames_launchSegO _ _),
      0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show LiveRO A B K 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend, end2, hk]
      refine Or.inr ⟨0, _, d, κ, κ, κ, _, d, d, rfl, hb0, hbD, hbd, fun h => h0 ?_, hres⟩
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' hd.ne'
      · exact h'
  have hn : ncU A κ d = !κ := bool_eq_not_of_ne hk
  rw [hn] at hend
  by_cases h1 : lamU A κ d = 1
  · -- robot `0` heads for robot `1`, which reads the same entry: the crossing
    rw [h1, mul_one] at hend
    obtain ⟨l2, ok2, -, fr2, live2⟩ := crossing_stepRO (δ := δ) (A := A) (B := B) (K := K) 0 0 d
      κ κ 0 d d hb0 hbd h0dK (by rw [hc1]; exact hn) (by rw [hc1]; exact h1)
    refine ⟨_ ++ l2, ?_, frames_append hfr fr2, other 0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show LiveRO A B K (other 0) (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend]; exact live2
  have hh : lamU A κ d ≠ 1 / 2 := fun hh => hnh ⟨hn, hh⟩
  have hres : d - d * lamU A κ d ∉ K := by
    have h := hL.res κ 0 hbd hb0 hd0K (by rw [hc0]; exact h1)
    rwa [hc0, show (d - 0) * (1 - lamU A κ d) = d - d * lamU A κ d by ring] at h
  -- robot `0` is frozen in a flipping window; robot `1` reads the same entry
  have hsym : d * lamU A κ d - (d + (0 - d) * lamU A κ (co (other 0) 0 d)) ∉ K := by
    rw [hc1]
    rcases hL.sym κ 1 hb0 hbd h0dK with h | h
    · rw [hc1'] at h; exact absurd h hh
    · rw [hc1'] at h
      rwa [show d * lamU A κ d - (d + (0 - d) * lamU A κ d) =
        (0 - d) * (1 - 2 * lamU A κ d) by ring]
  refine ⟨_, ok, hfr, 0, ?_⟩
  show LiveRO A B K 0 (segEnd A (cfg2 0 _ _) _)
  rw [hend]
  refine Or.inl ⟨0, _, d, κ, κ, κ, 0, d, d, rfl, hb0, hbD, hbd, h0dK, sub_nmem_comm hres,
    fun _ => ⟨d, KeepRunO.stop d ?_, fun _ => ⟨sub_nmem_comm hres, hsym⟩⟩,
    fun h => ⟨0, d, 0, hbd, hb0, hd0K, by rw [hc0]; exact hn, ?_⟩⟩
  · rw [hc1, hn]
    exact bool_not_ne κ
  · rw [hc0]
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hd.ne'
    · exact h'

lemma start_halveRO (hL : LengthsRO A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (h1 : ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
    (h2 : ncU A (!κ) (d / 2) = !(!κ) ∧ lamU A (!κ) (d / 2) = 1 / 2)
    (h3 : ncU A κ (d / 4) = !κ ∧ lamU A κ (d / 4) = 1 / 2) :
    ∃ pre : Seg, SegOK δ A (startGap κ d) pre ∧ (∀ e ∈ pre, FixedFrame sg e) ∧
      ∃ i, LiveRO A B K i (segEnd A (startGap κ d) pre) := by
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
      hq (-1 / 4) (by norm_num) _ (by push_cast; ring), fun _ => ?_,
      fun h => absurd h (by intro h'; linarith)⟩
    have hstop : KeepRunO A κ (other 1) d (3 * d / 4) (3 * d / 4) :=
      KeepRunO.stop _ (by rw [hd4, h3.1]; exact bool_not_ne κ)
    refine ⟨3 * d / 4, hstop, fun _ => ⟨hq (-1 / 4) (by norm_num) _ (by push_cast; ring), ?_⟩⟩
    rw [hd4, h3.2]
    exact hq (-3 / 8) (by norm_num) _ (by push_cast; ring)

/-! ## The theorems -/

/-- Under the hypotheses `LengthsRO A B K`, with both robots starting in `B`,
the adversary refutes the algorithm, even with fixed frames. -/
theorem no_mirror_of_lengthsR (hX : 0 < X) (h0 : B 0) (hXB : B X) (hL : LengthsRO A B K) :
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
      (∃ i, LiveRO A B K i (segEnd A (startGap κ d) pre)) → ¬ SolvesRendezvousMirror δ A :=
    fun κ d hd pre ok fr live =>
      not_mirror_of_steps (fun c => ∃ i, LiveRO A B K i c) _ (initial_startGap κ hd.ne') pre ok
        fr live (live_stepsRO hL)
  by_cases hS : ∃ d κ, 0 < d ∧ d ≤ X ∧ d ∉ K ∧ ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
  · obtain ⟨d, κ, hd, hdX, hdK, hnh⟩ := hS
    obtain ⟨pre, ok, fr, live⟩ := start_liveRO (δ := δ) hL κ hd h0 (hB d hd.le hdX) hdK hnh
    exact run κ d hd pre ok fr live
  · push_neg at hS
    have hd0' : 0 < d0 := hd0.1
    have h2 : d0 / 2 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 2) (by norm_num)
      rwa [show ((1 / 2 : ℚ) : ℝ) * d0 = d0 / 2 by push_cast; ring] at this
    have h4 : d0 / 4 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 4) (by norm_num)
      rwa [show ((1 / 4 : ℚ) : ℝ) * d0 = d0 / 4 by push_cast; ring] at this
    obtain ⟨pre, ok, fr, live⟩ := start_halveRO (δ := δ) hL false hd0' h0
      (hB d0 hd0'.le hd0.2.le) hd0K (hS d0 false hd0' hd0.2.le hd0K)
      (hS (d0 / 2) (!false) (by linarith) (by linarith [hd0.2]) h2)
      (hS (d0 / 4) false (by linarith) (by linarith [hd0.2]) h4)
    exact run false d0 hd0' pre ok fr live

/-! ## Entries from a countable field -/

lemma abs_entryR {y lam : ℝ} (h : lam ∈ K ∨ y * lam ∈ K) : lam ∈ K ∨ |y| * lam ∈ K := by
  rcases h with h | h
  · exact Or.inl h
  · right
    rcases abs_choice y with hy | hy
    · rwa [hy]
    · rw [hy]
      simpa using K.neg_mem h

lemma entry_coR {j : Fin 2} {a b lam : ℝ} (h : lam ∈ K ∨ co j a b * lam ∈ K) :
    lam ∈ K ∨ |a - b| * lam ∈ K := by
  rw [← abs_co j a b]
  exact abs_entryR h

/-- Keep-runs from a set of signed coordinates that the keep steps not heading
for the other robot never leave end, at an entry that flips or at one that keeps
the colour and heads for the other robot; or the algorithm fails with fixed
frames. -/
lemma reachKO_of_closed (hsolve : SolvesRendezvousMirror δ A) (G : ℝ → Prop)
    (hG0 : ∀ y, G y → y ≠ 0)
    (hG1 : ∀ κ y, G y → ncU A κ y = κ → lamU A κ y ≠ 1 → G ((1 - lamU A κ y) * y))
    (κ : Colour) {y : ℝ} (hy : G y) : ReachKO A κ y := by
  have key : ∀ κ' y', HaltsO A κ' y' → G y' → ReachKO A κ' y' := by
    intro κ' y' hh
    induction hh with
    | mk κ' y' _ _ ih1 _ =>
      intro hy'
      by_cases hk : ncU A κ' y' = κ'
      · by_cases h1 : lamU A κ' y' = 1
        · exact ReachKO.kr y' hk h1
        · exact ReachKO.keep y' hk h1 (ih1 hk h1 (hG1 κ' y' hy' hk h1))
      · exact ReachKO.flip y' hk
  by_contra h
  exact no_mirror_of_endless_simple_run (hG0 y hy) (fun hh => h (key _ _ hh hy)) hsolve

/-- **Fixed lengths, `ToOther` and stepping off, near zero, fixed frames.** Let
`K` be a countable subfield of `ℝ`, such as `ℚ`. Suppose that, at every signed
coordinate `y` with `|y|` up to some `X`, a robot that reads its own colour heads
for a point between itself and the other robot, and that, at every such
coordinate outside `K`, its fraction `λ(y)` or its move `y * λ(y)` lies in `K`.
Entries that keep the colour may head exactly for the other robot. Suppose
finally that, if a colour `κ`, on flipping, stays where it is at some coordinate
outside `K` (up to `X`), then at every coordinate `y` outside `K` (up to `X`)
where `κ` flips and heads exactly for the other robot, the other colour moves by
a fraction of `K`; if it flips there, that fraction is not `1`, and, unless it is
`0`, no entry of `κ` outside `K` (up to `X`) keeps the colour and heads for the
other robot. Then the algorithm does not solve rendezvous, even when each robot keeps
its unit and its orientation. -/
theorem no_mirror_of_field_stepoff_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ y, y ≠ 0 → |y| ≤ X → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hent : ∀ κ y, y ∉ K → |y| ≤ X → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hstep : ∀ κ y y', y ∉ K → |y| ≤ X → y' ∉ K → |y'| ≤ X →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' = 0 →
      lamU A (!κ) y ∈ K ∧ (ncU A (!κ) y = κ → lamU A (!κ) y ≠ 1 ∧ (lamU A (!κ) y ≠ 0 →
        ∀ z, z ∉ K → |z| ≤ X → ncU A κ z = κ → lamU A κ z ≠ 1))) :
    ¬ SolvesRendezvousMirror δ A := by
  intro hsolve
  have hcX : ∀ j {a b : ℝ}, Box X a → Box X b → |co j a b| ≤ X :=
    fun j _ _ ha hb => by rw [abs_co]; exact ha.dist hb
  have hu : ∀ κ j {a b : ℝ}, a ≠ b → Box X a → Box X b →
      0 ≤ lamU A κ (co j a b) ∧ lamU A κ (co j a b) ≤ 1 :=
    fun κ j _ _ hab ha hb => hunit κ _ (co_ne_zero j hab) (hcX j ha hb)
  have he : ∀ κ j {a b : ℝ}, Box X a → Box X b → a - b ∉ K →
      lamU A κ (co j a b) ∈ K ∨ co j a b * lamU A κ (co j a b) ∈ K :=
    fun κ j _ _ ha hb h => hent κ _ (co_nmem j h) (hcX j ha hb)
  -- keep steps that do not reach, from coordinates outside `K`, stay outside `K`
  -- and do not grow
  have hG1 : ∀ κ y, (y ∉ K ∧ |y| ≤ X) → ncU A κ y = κ → lamU A κ y ≠ 1 →
      ((1 - lamU A κ y) * y ∉ K ∧ |(1 - lamU A κ y) * y| ≤ X) := by
    rintro κ y ⟨hyK, hyX⟩ - h1
    have hy0 := ne_zero_of_nmem hyK
    have hr := res_of_entryR hyK (abs_entryR (hent κ y hyK hyX)) h1
    obtain ⟨hl0, hl1⟩ := hunit κ y hy0 hyX
    refine ⟨by rwa [mul_comm], ?_⟩
    rw [abs_mul]
    calc |1 - lamU A κ y| * |y| ≤ 1 * |y| := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ = |y| := one_mul _
      _ ≤ X := hyX
  have hreach : ∀ κ y, y ∉ K ∧ |y| ≤ X → ReachKO A κ y := fun κ y hy =>
    reachKO_of_closed hsolve (fun y => y ∉ K ∧ |y| ≤ X) (fun y hy => ne_zero_of_nmem hy.1) hG1
      κ hy
  refine no_mirror_of_lengthsR (B := Box X) (K := K) hX ⟨le_rfl, hX.le⟩ ⟨hX.le, le_rfl⟩
    ⟨fun {_ _ _} ha hb h1 h2 => Box.of_between ha hb h1 h2,
      fun κ j {_ _} huw hu' hw => hw.combo hu' (hu κ j huw hu' hw).1 (hu κ j huw hu' hw).2,
      hK, fun κ ℓ hℓ => ?_,
      fun κ j {_ _} ha hb h h1 => res_of_entryR h (entry_coR (he κ j ha hb h)) h1,
      fun κ j {_ _} ha hb h => sym_of_entryR h (entry_coR (he κ j ha hb h)), he,
      fun κ j j' {a b c d} ha hb hc hd hab hcd hn hr hn' hs => ?_,
      fun κ j {_ _} ha hb h => hreach κ _ ⟨co_nmem j h, hcX j ha hb⟩,
      fun κ y hy hk h0 => no_mirror_of_keep_stay hy hk h0 hsolve⟩ hsolve
  · refine (level_of_entryR hK hℓ (P := fun y => y ≠ 0 ∧ |y| ≤ X)
      (fun y hy hyK => hent κ y hyK hy.2)).mono ?_
    rintro y ⟨j, a, b, hab, ha, hb, rfl, h⟩
    exact ⟨⟨co_ne_zero j hab, hcX j ha hb⟩, h⟩
  · have hab' := ne_of_sub_nmem hab
    obtain ⟨hK', hfl⟩ := hstep κ _ _ (co_nmem j hab) (hcX j ha hb) (co_nmem j' hcd)
      (hcX j' hc hd) hn hr hn' hs
    have hu1 := hu (!κ) j hab' ha hb
    refine ⟨hK', fun hf => ?_⟩
    obtain ⟨h1, hno⟩ := hfl hf
    by_cases h0 : lamU A (!κ) (co j a b) = 0
    · exact Or.inl h0
    exact Or.inr ⟨lt_of_le_of_ne hu1.1 (Ne.symm h0), by linarith [hu1.2], h1,
      fun j {a b} ha hb hab _ => ⟨(hu κ j (ne_of_sub_nmem hab) ha hb).1,
        by linarith [(hu κ j (ne_of_sub_nmem hab) ha hb).2]⟩,
      fun j {a b} ha hb hab hk => hno h0 _ (co_nmem j hab) (hcX j ha hb) hk⟩

/-- **Fixed lengths, `ToOther` and stepping off, at every coordinate, fixed
frames.** Let `K` be a countable subfield of `ℝ`. Suppose that, at every signed
coordinate `y` outside `K`, a robot that reads its own colour moves by a
fraction `λ(y)` of `K` or by a move `y * λ(y)` of `K`; entries that keep the
colour may head exactly for the other robot. Suppose finally that, if a colour
`κ`, on flipping, stays where it is at some coordinate outside `K`, then at every
coordinate `y` outside `K` where `κ` flips and heads exactly for the other
robot, the other colour moves by a fraction `s` of `K`; and, if it flips,
`s = 0`, or `0 < s < 2`, `s ≠ 1`, the fractions of `K` that `κ` uses at
coordinates outside `K` lie in `[0, 2]`, and no entry of `κ` outside `K` keeps
the colour and heads for the other robot. Then the algorithm does not solve rendezvous, even when
each robot keeps its unit and its orientation. -/
theorem no_mirror_of_field_stepoff (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ∉ K → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hstep : ∀ κ y y', y ∉ K → y' ∉ K →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' = 0 →
      lamU A (!κ) y ∈ K ∧ (ncU A (!κ) y = κ → lamU A (!κ) y = 0 ∨
        (0 < lamU A (!κ) y ∧ lamU A (!κ) y < 2 ∧ lamU A (!κ) y ≠ 1 ∧
        (∀ z, z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2) ∧
        ∀ z, z ∉ K → ncU A κ z = κ → lamU A κ z ≠ 1))) :
    ¬ SolvesRendezvousMirror δ A := by
  intro hsolve
  have hreach : ∀ κ y, y ∉ K → ReachKO A κ y := fun κ y hy =>
    reachKO_of_closed hsolve (fun y => y ∉ K) (fun y hy => ne_zero_of_nmem hy)
      (fun κ y hy _ h1 => by
        rw [mul_comm]; exact res_of_entryR hy (abs_entryR (hent κ y hy)) h1) κ hy
  refine no_mirror_of_lengthsR (B := fun _ => True) (K := K) (X := 1) one_pos trivial trivial
    ⟨fun {_ _ _} _ _ _ _ => trivial, fun _ _ {_ _} _ _ _ => trivial, hK, fun κ ℓ hℓ => ?_,
      fun κ j {_ _} _ _ h h1 => res_of_entryR h (entry_coR (hent κ _ (co_nmem j h))) h1,
      fun κ j {_ _} _ _ h => sym_of_entryR h (entry_coR (hent κ _ (co_nmem j h))),
      fun κ j {_ _} _ _ h => hent κ _ (co_nmem j h),
      fun κ j j' {a b c d} _ _ _ _ hab hcd hn hr hn' hs => ?_,
      fun κ j {_ _} _ _ h => hreach κ _ (co_nmem j h),
      fun κ y hy hk h0 => no_mirror_of_keep_stay hy hk h0 hsolve⟩ hsolve
  · refine (level_of_entryR hK hℓ (P := fun y => y ≠ 0)
      (fun y _ hyK => hent κ y hyK)).mono ?_
    rintro y ⟨j, a, b, hab, -, -, rfl, h⟩
    exact ⟨co_ne_zero j hab, h⟩
  · obtain ⟨hK', hfl⟩ := hstep κ _ _ (co_nmem j hab) (co_nmem j' hcd) hn hr hn' hs
    refine ⟨hK', fun hf => ?_⟩
    rcases hfl hf with h0 | ⟨h0, h2, h1, hr2, hno⟩
    · exact Or.inl h0
    exact Or.inr ⟨h0, h2, h1, fun j {a b} _ _ hab => hr2 _ (co_nmem j hab),
      fun j {a b} _ _ hab hk => hno _ (co_nmem j hab) hk⟩

/-- **Fixed lengths and `ToOther`, near zero, fixed frames.** As
`no_mirror_of_field_stepoff_near`, when no colour, on flipping, heads exactly for
the other robot at one coordinate outside `K` and stays where it is at another
(up to `X`): no step-off is ever needed, and nothing is assumed about the entries
that keep the colour beyond the field condition; they may head exactly for the
other robot. -/
theorem no_mirror_of_field_reach_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ y, y ≠ 0 → |y| ≤ X → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hent : ∀ κ y, y ∉ K → |y| ≤ X → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hnostay : ∀ κ y y', y ∉ K → |y| ≤ X → y' ∉ K → |y'| ≤ X →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' ≠ 0) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_field_stepoff_near hX hK hunit hent
    fun κ y y' hy hyX hy' hy'X hn hr hn' h0 =>
      absurd h0 (hnostay κ y y' hy hyX hy' hy'X hn hr hn')

/-- **Fixed lengths and `ToOther`, at every coordinate, fixed frames**, with no
condition on the range of the fractions and none on the entries that keep the
colour. -/
theorem no_mirror_of_field_reach (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ∉ K → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hnostay : ∀ κ y y', y ∉ K → y' ∉ K →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' ≠ 0) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_field_stepoff hK hent
    fun κ y y' hy hy' hn hr hn' h0 => absurd h0 (hnostay κ y y' hy hy' hn hr hn')

theorem no_fixedFrame_of_field_reach (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ∉ K → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hnostay : ∀ κ y y', y ∉ K → y' ∉ K →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' ≠ 0) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun h => no_mirror_of_field_reach hK hent hnostay h.mirror

theorem no_fixedFrame_of_field_stepoff (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ∉ K → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hstep : ∀ κ y y', y ∉ K → y' ∉ K →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' = 0 →
      lamU A (!κ) y ∈ K ∧ (ncU A (!κ) y = κ → lamU A (!κ) y = 0 ∨
        (0 < lamU A (!κ) y ∧ lamU A (!κ) y < 2 ∧ lamU A (!κ) y ≠ 1 ∧
        (∀ z, z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2) ∧
        ∀ z, z ∉ K → ncU A κ z = κ → lamU A κ z ≠ 1))) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun h => no_mirror_of_field_stepoff hK hent hstep h.mirror

/-! ## Rational fractions or moves, with `ToOther` -/

lemma rat_entryR {lam y : ℝ} (h : (∃ q : ℚ, lam = q) ∨ ∃ q : ℚ, y * lam = q) :
    lam ∈ ratField ∨ y * lam ∈ ratField := by
  rcases h with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)
  · exact Or.inr (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)

/-- **Rational fractions or moves, with `ToOther`, fixed frames.** At every
irrational signed coordinate, a robot that reads its own colour moves by a
rational fraction of the way, possibly `1` (whether it keeps or flips its
colour), or by a rational move; and no colour, on flipping, heads exactly for the
other robot at one irrational coordinate and stays where it is at another. Then
the algorithm does not solve rendezvous, even when each robot keeps its unit and
its orientation. -/
theorem no_mirror_of_rational_reach
    (hent : ∀ κ y, Irrational y →
      (∃ q : ℚ, lamU A κ y = q) ∨ ∃ q : ℚ, y * lamU A κ y = q)
    (hnostay : ∀ κ y y', Irrational y → Irrational y' →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' ≠ 0) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_field_reach (K := ratField) ratField_countable
    (fun κ y hyK => rat_entryR (hent κ y (not_mem_ratField.1 hyK)))
    (fun κ y y' hyK hyK' => hnostay κ y y' (not_mem_ratField.1 hyK) (not_mem_ratField.1 hyK'))

/-- **Rational fractions or moves, with `ToOther` and stepping off, fixed
frames.** As `no_mirror_of_rational_reach`, but a colour may flip both in place
and with `ToOther`, provided the other colour steps off by a rational fraction
where it heads for the other robot (with the conditions of
`no_mirror_of_field_stepoff` if it flips). -/
theorem no_mirror_of_rational_stepoff
    (hent : ∀ κ y, Irrational y →
      (∃ q : ℚ, lamU A κ y = q) ∨ ∃ q : ℚ, y * lamU A κ y = q)
    (hstep : ∀ κ y y', Irrational y → Irrational y' →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' = 0 →
      (∃ q : ℚ, lamU A (!κ) y = q) ∧ (ncU A (!κ) y = κ → lamU A (!κ) y = 0 ∨
        (0 < lamU A (!κ) y ∧ lamU A (!κ) y < 2 ∧ lamU A (!κ) y ≠ 1 ∧
        (∀ z, Irrational z → (∃ q : ℚ, lamU A κ z = q) →
          0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2) ∧
        ∀ z, Irrational z → ncU A κ z = κ → lamU A κ z ≠ 1))) :
    ¬ SolvesRendezvousMirror δ A := by
  refine no_mirror_of_field_stepoff (K := ratField) ratField_countable
    (fun κ y hyK => rat_entryR (hent κ y (not_mem_ratField.1 hyK)))
    (fun κ y y' hyK hyK' hn hr hn' h0 => ?_)
  obtain ⟨⟨q, hq⟩, hfl⟩ := hstep κ y y' (not_mem_ratField.1 hyK) (not_mem_ratField.1 hyK')
    hn hr hn' h0
  refine ⟨RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩, fun hf => ?_⟩
  rcases hfl hf with h0' | ⟨h0', h2, h1, hr2, hno⟩
  · exact Or.inl h0'
  refine Or.inr ⟨h0', h2, h1, fun z hzK hzm => hr2 z (not_mem_ratField.1 hzK) ?_,
    fun z hzK hk => hno z (not_mem_ratField.1 hzK) hk⟩
  obtain ⟨q', hq'⟩ := RingHom.mem_fieldRange.1 hzm
  exact ⟨q', hq'.symm⟩

lemma rat_of_abs_mul {y lam : ℝ} {q : ℚ} (h : |y| * lam = q) : ∃ q' : ℚ, y * lam = q' := by
  rcases abs_choice y with hy | hy
  · exact ⟨q, by rw [← h, hy]⟩
  · exact ⟨-q, by rw [Rat.cast_neg, ← h, hy]; ring⟩

/-- A quantized entry at a signed coordinate is a rational fraction or a
rational move. -/
lemma quantized_entryR {y lam : ℝ}
    (h : lam = 0 ∨ lam = 1 / 2 ∨ lam = 1 ∨ |y| * lam = 2 ^ Int.log 2 |y| ∨
      |y| * lam = 2 ^ (Int.log 2 |y| - 1)) :
    (∃ q : ℚ, lam = q) ∨ ∃ q : ℚ, y * lam = q := by
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨0, by rw [h]; norm_num⟩
  · exact Or.inl ⟨1 / 2, by rw [h]; norm_num⟩
  · exact Or.inl ⟨1, by rw [h]; norm_num⟩
  · exact Or.inr (rat_of_abs_mul (q := 2 ^ Int.log 2 |y|) (by rw [h]; push_cast; rfl))
  · exact Or.inr (rat_of_abs_mul (q := 2 ^ (Int.log 2 |y| - 1)) (by rw [h]; push_cast; rfl))

/-- **Quantized moves with `ToOther`, fixed frames.** A robot that reads its
own colour stays, heads for the midpoint, heads for the other robot, or moves
towards it by `2^⌊log₂ |y|⌋` or half of it, in any combination depending on the
colour, the distance and the side, except that no colour, on flipping, heads for
the other robot at one irrational coordinate and stays where it is at another.
Then the algorithm fails, even with fixed frames. -/
theorem no_mirror_of_quantized_reach
    (hent : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1 ∨
      |y| * lamU A κ y = 2 ^ Int.log 2 |y| ∨ |y| * lamU A κ y = 2 ^ (Int.log 2 |y| - 1))
    (hnostay : ∀ κ y y', Irrational y → Irrational y' →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' ≠ 0) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_rational_reach (fun κ y hy => quantized_entryR (hent κ y hy.ne_zero)) hnostay

/-- **Quantized moves with `ToOther` and stepping off, fixed frames.** As
`no_mirror_of_quantized_reach`, except that a colour may flip in place at some
irrational coordinate, provided the other colour takes no quantized step at every
irrational coordinate where the first one flips and heads for the other robot:
it heads for the midpoint, stays, or keeps its colour and heads for the other
robot; and, if it flips there and heads for the midpoint, no entry of the first
colour at an irrational coordinate keeps the colour and heads for the other
robot. -/
theorem no_mirror_of_quantized_stepoff
    (hent : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1 ∨
      |y| * lamU A κ y = 2 ^ Int.log 2 |y| ∨ |y| * lamU A κ y = 2 ^ (Int.log 2 |y| - 1))
    (hstep : ∀ κ y y', Irrational y → Irrational y' →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' = 0 →
      (lamU A (!κ) y = 0 ∨ lamU A (!κ) y = 1 / 2 ∨ lamU A (!κ) y = 1) ∧
        (ncU A (!κ) y = κ → lamU A (!κ) y ≠ 1 ∧ (lamU A (!κ) y ≠ 0 →
          ∀ z, Irrational z → ncU A κ z = κ → lamU A κ z ≠ 1))) :
    ¬ SolvesRendezvousMirror δ A := by
  refine no_mirror_of_rational_stepoff (fun κ y hy => quantized_entryR (hent κ y hy.ne_zero))
    (fun κ y y' hy hy' hn hr hn' h0 => ?_)
  obtain ⟨hq3, hfl⟩ := hstep κ y y' hy hy' hn hr hn' h0
  refine ⟨?_, fun hf => ?_⟩
  · rcases hq3 with h | h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1 / 2, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
  obtain ⟨h1, hno⟩ := hfl hf
  by_cases hs0 : lamU A (!κ) y = 0
  · exact Or.inl hs0
  have hh : lamU A (!κ) y = 1 / 2 := by
    rcases hq3 with h | h | h
    · exact absurd h hs0
    · exact h
    · exact absurd h h1
  refine Or.inr ⟨by rw [hh]; norm_num, by rw [hh]; norm_num,
    by rw [hh]; norm_num, fun z hzi ⟨q, hq⟩ => ?_, hno hs0⟩
  -- a rational fraction at an irrational coordinate is not a quantized move
  have hza : Irrational |z| := by
    rcases abs_choice z with h | h
    · rw [h]; exact hzi
    · rw [h]; exact hzi.neg
  have hlen : ∀ k : ℤ, |z| * lamU A κ z ≠ 2 ^ k := by
    intro k hk
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [hq, Rat.cast_zero, mul_zero] at hk
      have : (0 : ℝ) < 2 ^ k := by positivity
      linarith
    have := Irrational.mul_ratCast hza hq0
    rw [← hq, hk] at this
    exact this ⟨2 ^ k, by push_cast; rfl⟩
  rcases hent κ z hzi.ne_zero with h | h | h | h | h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · exact absurd h (hlen _)
  · exact absurd h (hlen _)

end

end RegularLights
