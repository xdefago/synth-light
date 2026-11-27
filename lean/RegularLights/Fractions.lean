import RegularLights.Relay

/-!
# Fixed units: countably many fractions

`Relay.lean` refutes, with a common known unit, every algorithm whose
same-colour moves are `Stay`, `ToHalf` or `ToOther`. This file refutes every
algorithm whose same-colour moves are fractions `λ(x)` of the way towards the
other robot such that each nonzero **length of move** `x * λ(x)` is taken at
**countably many distances** `x` only, in two cases:

* the fractions lie in `[0, 1]` at small distances
  (`no_rendezvous_of_countable_lengths_near`);
* the fractions lie in `[0, 2)` at every distance
  (`no_rendezvous_of_countable_lengths_lt_two`): every move other than a stay
  ends strictly closer to the point where the robot saw the other robot, and
  may overshoot it.

This holds in particular when the fractions take **countably many values**
(finitely many, or rational ones, for instance:
`no_rendezvous_of_countable_fractions_near`,
`no_rendezvous_of_countable_fractions_lt_two`), but also for fractions that vary
with the distance, such as `1 - x` (a move to distance `x²`). Which fraction,
and the next colour, may depend in any way on the colour and on the measured
distance. The three moves are the special case of the fractions `0`, `1/2` and
`1`.

## The adversary

Every Look reads the looking robot's own colour. The adversary keeps one of
two invariants.

* `Held`: one robot is frozen inside a write window that flips its colour,
  owing a move; the other is idle, away from it and from its destination.
  The idle robot can read either colour off it.
* `Flying`: one robot is in flight; the other is idle, with the same colour,
  away from the landing point.

The steps are the relay of `Relay.lean` (the idle robot Looks and enters its
own window, the frozen robot lands) and **reads in flight**: when the idle
robot has the colour that the frozen one is writing, the frozen robot takes
off and the idle robot sees it anywhere on its path. A read in flight gives
the adversary a point to choose in a whole segment. Since each length of move
is taken at countably many distances, all but countably many points of the
segment send the idle robot elsewhere than to a given point
(`bad_countable`, `exists_generic`). This is how the
adversary avoids the coincidences that could make the robots meet, without a
case analysis on the values of the fractions.

When a robot keeps its colour while the other is frozen, it completes cycles
alone until its first colour-flipping entry (`KeepRun`); such a run ends,
since otherwise `no_rendezvous_of_endless_keep_run` applies. At a distance
where both colours stay or reach, `no_rendezvous_of_stay_or_reach_at` applies.

The only step that uses the range of the fractions is `od_leave`, where a
robot steps off the frozen robot's destination and must not come back to it
alone: with fractions in `[0, 2)`, each of its cycles multiplies its offset
from the frozen robot by `1 - λ`, of absolute value at most `1`, and the first
by less than `1` (`keepRun_factor`).

The adversary is written for a set `B` of positions closed under the moves
(`Fractions`). With fractions in `[0, 1]`, every destination lies between two
points already in play, so all positions stay in the segment `[0, X]` where
the robots start (`Box`), and only the entries at distances up to `X` are read.
With fractions in `[0, 2)`, `B` is the whole line.

## What it does not cover

A length of move taken at uncountably many distances near zero, such as a
move of fixed length `ℓ` on a range of distances (the fraction `ℓ / x`): a read
in flight then no longer moves the destination. Fractions below `0` or from `2` on, which move away from the
other robot or overshoot it by at least the distance: a robot that steps off
the frozen robot's destination may then come back to it alone.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Hypotheses -/

/-- What the adversary of this file uses, on a set `B` of positions that
contains the starting points. `B` contains every point between two of its
points and every destination computed from two of its points, so all positions
stay in `B`. Between points of `B`, the fractions lie in `[0, 2)` and take
countably many values. The last two conditions follow from the others unless an
earlier adversary applies (`Reach`: `no_rendezvous_of_endless_keep_run`;
`noSR`: `no_rendezvous_of_stay_or_reach_at`).

Two choices of `B` are used: the segment `[0, X]` with fractions in `[0, 1]`
at distances up to `X` (`Box`), and the whole line with fractions in `[0, 2)`
at every distance. -/
structure Fractions (A : Algorithm) (B : ℝ → Prop) : Prop where
  between : ∀ {a b p : ℝ}, B a → B b → min a b ≤ p → p ≤ max a b → B p
  dest : ∀ (κ : Colour) {u w : ℝ}, u ≠ w → B u → B w → B (w + (u - w) * lamU A κ |u - w|)
  range : ∀ (κ : Colour) {a b : ℝ}, a ≠ b → B a → B b →
    0 ≤ lamU A κ |a - b| ∧ lamU A κ |a - b| < 2
  level : ∀ (κ : Colour) (ℓ : ℝ), ℓ ≠ 0 →
    {x | ∃ a b, a ≠ b ∧ B a ∧ B b ∧ |a - b| = x ∧ x * lamU A κ x = ℓ}.Countable
  reach : ∀ (κ : Colour) {a b : ℝ}, a ≠ b → B a → B b → Reach A κ |a - b|
  noSR : ∀ {a b : ℝ}, a ≠ b → B a → B b → ∃ κ, lamU A κ |a - b| ≠ 0 ∧ lamU A κ |a - b| ≠ 1

variable {B : ℝ → Prop}

lemma Fractions.keep_ne_one (hF : Fractions A B) {κ : Colour} {a b : ℝ} (hab : a ≠ b) (ha : B a)
    (hb : B b) (hk : ncU A κ |a - b| = κ) : lamU A κ |a - b| ≠ 1 := by
  have hr := hF.reach κ hab ha hb
  generalize |a - b| = x at hr hk ⊢
  cases hr with
  | flip _ hf => exact absurd hk hf
  | keep _ _ hl _ => exact hl

lemma Fractions.keep_ne_zero (hF : Fractions A B) {κ : Colour} {a b : ℝ} (hab : a ≠ b) (ha : B a)
    (hb : B b) (hk : ncU A κ |a - b| = κ) : lamU A κ |a - b| ≠ 0 :=
  (hF.reach κ hab ha hb).lam_ne_zero hk

/-- At a distance where colour `κ` stays or reaches, the other colour does
neither. -/
lemma Fractions.other (hF : Fractions A B) {κ : Colour} {a b : ℝ} (hab : a ≠ b) (ha : B a)
    (hb : B b) (h : lamU A κ |a - b| = 0 ∨ lamU A κ |a - b| = 1) :
    lamU A (!κ) |a - b| ≠ 0 ∧ lamU A (!κ) |a - b| ≠ 1 := by
  obtain ⟨κ', h0, h1⟩ := hF.noSR hab ha hb
  rcases Bool.eq_or_eq_not κ' κ with rfl | rfl
  · rcases h with h | h
    · exact absurd h h0
    · exact absurd h h1
  · exact ⟨h0, h1⟩

lemma pos_dist {a b : ℝ} (h : a ≠ b) : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr h)

/-! ## The box

With fractions in `[0, 1]`, every destination lies between two points already
in play, and so does every point at which a robot in flight is seen. All
positions therefore stay in the segment `[0, X]` where the robots start, and
every distance read is at most `X`. -/

/-- The point `y` lies in `[0, X]`. -/
def Box (X y : ℝ) : Prop := 0 ≤ y ∧ y ≤ X

variable {X : ℝ}

lemma Box.dist {a b : ℝ} (ha : Box X a) (hb : Box X b) : |a - b| ≤ X := by
  rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma Box.combo {a b s : ℝ} (ha : Box X a) (hb : Box X b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Box X (a + (b - a) * s) := by
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

lemma Box.of_between {a b p : ℝ} (ha : Box X a) (hb : Box X b) (h1 : min a b ≤ p)
    (h2 : p ≤ max a b) : Box X p :=
  ⟨le_trans (le_min ha.1 hb.1) h1, le_trans h2 (max_le ha.2 hb.2)⟩

/-! ## Choosing a point in a segment

A robot at `w` that sees the other robot at `p` heads for `w ± g(x)`, where
`x = |p - w|` and `g(x) = x λ(x)` is the length of its move. If each nonzero
length is taken at countably many distances only, all but countably many points
of a segment send the robot elsewhere than to a given point. -/

lemma ne_add_mul {a b s : ℝ} (hab : a ≠ b) (hs : s ≠ 0) : a ≠ a + (b - a) * s := by
  intro h
  have : (b - a) * s = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact hab (by linarith)
  · exact hs h'

/-- The points of a segment from which a robot at `w` is sent to `c`, without
staying, form a countable set. -/
lemma bad_countable (hF : Fractions A B) (κ : Colour) {a b : ℝ} (ha : B a) (hb : B b) {w : ℝ}
    (hw : B w) (c : ℝ) :
    {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧ lamU A κ |p - w| ≠ 0 ∧
      w + (p - w) * lamU A κ |p - w| = c}.Countable := by
  by_cases hc : c = w
  · refine Set.Countable.mono ?_ Set.countable_empty
    rintro p ⟨-, -, hpw, h0, hD⟩
    exact ne_add_mul hpw.symm h0 (hD.trans hc).symm
  · refine (((hF.level κ (c - w) (sub_ne_zero.2 hc)).image (fun x => w + x)).union
      ((hF.level κ (w - c) (sub_ne_zero.2 (Ne.symm hc))).image (fun x => w - x))).mono ?_
    rintro p ⟨h1, h2, hpw, -, hD⟩
    have hpB : B p := hF.between ha hb h1.le h2.le
    rcases abs_choice (p - w) with h | h
    · set x := |p - w| with hx
      refine Or.inl ⟨x, ⟨p, w, hpw, hpB, hw, hx.symm, ?_⟩, by simp only; linarith⟩
      linear_combination hD + lamU A κ x * h
    · set x := |p - w| with hx
      refine Or.inr ⟨x, ⟨p, w, hpw, hpB, hw, hx.symm, ?_⟩, by simp only; linarith⟩
      linear_combination -hD + lamU A κ x * h

/-- In a segment, all but countably many points `p` send a robot at `w` that
sees the other robot at `p` elsewhere than to `c₁`, `c₂` or `c₃` (unless it
stays). -/
lemma exists_generic (hF : Fractions A B) (κ : Colour) {a b : ℝ} (hab : a ≠ b) (ha : B a)
    (hb : B b) {w : ℝ} (hw : B w) (c₁ c₂ c₃ : ℝ) :
    ∃ p, min a b < p ∧ p < max a b ∧ p ≠ w ∧
      (lamU A κ |p - w| ≠ 0 → w + (p - w) * lamU A κ |p - w| ≠ c₁ ∧
        w + (p - w) * lamU A κ |p - w| ≠ c₂ ∧ w + (p - w) * lamU A κ |p - w| ≠ c₃) := by
  set bad : ℝ → Set ℝ := fun c => {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
    lamU A κ |p - w| ≠ 0 ∧ w + (p - w) * lamU A κ |p - w| = c} with hbad
  have hBc : (({w} ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃)).Countable :=
    ((Set.countable_singleton w).union (bad_countable hF κ ha hb hw c₁)).union
      ((bad_countable hF κ ha hb hw c₂).union (bad_countable hF κ ha hb hw c₃))
  have hlt : min a b < max a b := min_lt_max.mpr hab
  have hnot : ¬ Set.Ioo (min a b) (max a b) ⊆ ({w} ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃) := by
    intro hsub
    have := (hBc.mono hsub)
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact absurd hlt (not_lt.mpr this)
  obtain ⟨p, hp, hpB⟩ := Set.not_subset.mp hnot
  have hpw : p ≠ w := fun h => hpB (Or.inl (Or.inl h))
  refine ⟨p, hp.1, hp.2, hpw, fun h0 => ⟨fun h => hpB (Or.inl (Or.inr ⟨hp.1, hp.2, hpw, h0, h⟩)),
    fun h => hpB (Or.inr (Or.inl ⟨hp.1, hp.2, hpw, h0, h⟩)),
    fun h => hpB (Or.inr (Or.inr ⟨hp.1, hp.2, hpw, h0, h⟩))⟩⟩

/-! ## Keep-runs inside a write window -/

/-- A robot of colour `κ`, idle at `w`, completes cycles towards a robot standing
at `u` as long as it keeps its colour. `KeepRun A κ u w w'` says that it stops at
`w'`, the first position where its entry flips the colour. -/
inductive KeepRun (A : Algorithm) (κ : Colour) (u : ℝ) : ℝ → ℝ → Prop
  | stop (w : ℝ) : ncU A κ |u - w| ≠ κ → KeepRun A κ u w w
  | step (w w' : ℝ) : ncU A κ |u - w| = κ →
      KeepRun A κ u (w + (u - w) * lamU A κ |u - w|) w' → KeepRun A κ u w w'

lemma abs_cycle (u w lam : ℝ) : |u - (w + (u - w) * lam)| = |1 - lam| * |u - w| := by
  have : u - (w + (u - w) * lam) = (1 - lam) * (u - w) := by ring
  rw [this, abs_mul]

lemma keepRun_exists (κ : Colour) (u : ℝ) {x : ℝ} (hx : Reach A κ x) :
    ∀ w, u ≠ w → |u - w| = x → ∃ w', KeepRun A κ u w w' := by
  induction hx with
  | flip x hf =>
    intro w _ hxw
    subst hxw
    exact ⟨w, KeepRun.stop w hf⟩
  | keep x hk hl _ ih =>
    intro w huw hxw
    subst hxw
    obtain ⟨w', hw'⟩ := ih (w + (u - w) * lamU A κ |u - w|) (window_sep huw hl) (abs_cycle u w _)
    exact ⟨w', KeepRun.step w w' hk hw'⟩

lemma Fractions.keepRun (hF : Fractions A B) (κ : Colour) {u w : ℝ} (huw : u ≠ w)
    (hu : B u) (hw : B w) : ∃ w', KeepRun A κ u w w' :=
  keepRun_exists κ u (hF.reach κ huw hu hw) w huw rfl

/-- The cycles of a keep-run, while robot `i` stays frozen in a flipping window. -/
lemma keepRun_seg (hF : Fractions A B) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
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
    have hl := hF.keep_ne_one huw hu hw hk
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, hn2, fr2⟩ :=
      ih _ _ _ (window_sep huw hl) (hF.dest κ huw hu hw)
    refine ⟨cycleU A (other i) κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2, hn2, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU (other i) κ u w huw e h
      · exact fr2 e h

/-- A keep-run towards `a` multiplies the offset from `a` by a factor of absolute
value at most `1`: each cycle multiplies it by `1 - λ`, with `0 ≤ λ < 2`. -/
lemma keepRun_factor (hF : Fractions A B) {κ : Colour} {a w w' : ℝ} (h : KeepRun A κ a w w')
    (ha : B a) : a ≠ w → B w → B w' ∧ a ≠ w' ∧ ∃ T, |T| ≤ 1 ∧ a - w' = (a - w) * T := by
  induction h with
  | stop w _ => exact fun haw hw => ⟨hw, haw, 1, by simp, by ring⟩
  | step w w' hk _ ih =>
    intro haw hw
    have hl1 := hF.keep_ne_one haw ha hw hk
    obtain ⟨h0, h2⟩ := hF.range κ haw ha hw
    obtain ⟨hb, haw', T, hT, hT'⟩ := ih (window_sep haw hl1) (hF.dest κ haw ha hw)
    set t := lamU A κ |a - w|
    have h1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hb, haw', (1 - t) * T, ?_, ?_⟩
    · rw [abs_mul]
      calc |1 - t| * |T| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · rw [hT']; ring

/-! ## The invariants -/

/-- Robot `i` is frozen at `u` inside a write window that flips its colour `f`,
owing a move to `v`. The other robot is idle at `w`, away from `u` and from `v`,
with colour `κ`. If `κ = f` and the frozen robot owes a real move, the other
robot's keep-run ends at a point away from `v`, from which it does not head for
`v`. -/
def Held (A : Algorithm) (B : ℝ → Prop) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧
    B u ∧ B v ∧ B w ∧ w ≠ u ∧ w ≠ v ∧
    (κ = f → v ≠ u →
      ∃ w', KeepRun A f u w w' ∧ v ≠ w' ∧ v ≠ w' + (u - w') * lamU A f |u - w'|)

/-- Robot `z` is in flight from `a` to `l`; the other robot is idle at `x`, away
from `l`; both have colour `k`. -/
def Flying (B : ℝ → Prop) (z : Fin 2) (c : Config) : Prop :=
  ∃ (a l x : ℝ) (k nZ nX : Colour) (dZ dX lX : ℝ),
    c = cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩ ∧
    B a ∧ B l ∧ B x ∧ a ≠ l ∧ x ≠ l

/-- Robot `i` is the frozen one, or the one in flight. -/
def Live (A : Algorithm) (B : ℝ → Prop) (i : Fin 2) (c : Config) : Prop :=
  Held A B i c ∨ Flying B i c

/-- One step of the adversary from a configuration in which robot `i` is frozen
or in flight: robot `i` completes a cycle, the invariant holds again, and either
the other robot is now the frozen or flying one, or it has completed a cycle too. -/
def Progress (δ : ℝ) (A : Algorithm) (B : ℝ → Prop) (i : Fin 2) (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (i, Event.em) ∈ l ∧ (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧
    ∃ j, Live A B j (segEnd A c l) ∧ (j = other i ∨ (other i, Event.em) ∈ l)

lemma frames_append' {l₁ l₂ : Seg} (h₁ : ∀ e ∈ l₁, UnitFrame (fun _ => 1) e)
    (h₂ : ∀ e ∈ l₂, UnitFrame (fun _ => 1) e) : ∀ e ∈ l₁ ++ l₂, UnitFrame (fun _ => 1) e := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h₁ e h
  · exact h₂ e h

/-- A prefix that leads to a configuration from which the adversary progresses. -/
lemma Progress.prepend {i : Fin 2} {c : Config} (l₁ : Seg) (ok : SegOK δ A c l₁)
    (fr : ∀ e ∈ l₁, UnitFrame (fun _ => 1) e) (h : Progress δ A B i (segEnd A c l₁)) :
    Progress δ A B i c := by
  obtain ⟨l₂, ok₂, m₂, fr₂, j, hj, hj'⟩ := h
  refine ⟨l₁ ++ l₂, (SegOK_append _ _ _).2 ⟨ok, ok₂⟩, List.mem_append_right _ m₂,
    frames_append' fr fr₂, j, ?_, ?_⟩
  · rw [segEnd_append]; exact hj
  · rcases hj' with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)

/-! ## Segments -/

/-- The idle robot, which has begun to write, completes its write and takes off
for `D`. -/
def launchSeg (j : Fin 2) (D : ℝ) : Seg := [(j, .ew), (j, .bm D)]

lemma launch_ok (i : Fin 2) (x w D : ℝ) (k nX κ n : Colour) (dX lX lQ : ℝ) (hxw : x ≠ w) :
    SegOK δ A (cfg2 i ⟨x, k, .look, nX, dX, lX⟩ ⟨w, κ, .ew, n, D, lQ⟩) (launchSeg (other i) D) ∧
      segEnd A (cfg2 i ⟨x, k, .look, nX, dX, lX⟩ ⟨w, κ, .ew, n, D, lQ⟩) (launchSeg (other i) D) =
        cfg2 i ⟨x, k, .look, nX, dX, lX⟩ ⟨w, n, .em, n, D, D⟩ := by
  simp only [segsimp, launchSeg, hxw]

lemma launch_self_ok (i : Fin 2) (x w D : ℝ) (k nX κ n : Colour) (dX lX lQ : ℝ) (hxw : x ≠ w) :
    SegOK δ A (cfg2 i ⟨w, κ, .ew, n, D, lQ⟩ ⟨x, k, .look, nX, dX, lX⟩) (launchSeg i D) ∧
      segEnd A (cfg2 i ⟨w, κ, .ew, n, D, lQ⟩ ⟨x, k, .look, nX, dX, lX⟩) (launchSeg i D) =
        cfg2 i ⟨w, n, .em, n, D, D⟩ ⟨x, k, .look, nX, dX, lX⟩ := by
  have hwx : w ≠ x := hxw.symm
  simp only [segsimp, launchSeg, hwx]

lemma frames_launchSeg (j : Fin 2) (D : ℝ) : ∀ e ∈ launchSeg j D, UnitFrame (fun _ => 1) e := by
  simp [launchSeg]

/-- The frozen robot `i` takes off from `u` for `v`; the other robot, idle at
`w`, sees it in flight at `p` and begins to write; robot `i` lands. -/
def takeoffSeg (i : Fin 2) (κ : Colour) (v w p : ℝ) : Seg :=
  [(i, .ew), (i, .bm v), (other i, unitLook κ p w), (other i, .bw), (i, .em)]

lemma takeoff_ok (i : Fin 2) (u v w p : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hwv : w ≠ v) (hpw : p ≠ w) (hmin : min u v ≤ p) (hmax : p ≤ max u v) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩)
        (takeoffSeg i (!f) v w p) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩)
          (takeoffSeg i (!f) v w p) =
        cfg2 i ⟨v, !f, .look, !f, v, v⟩
          ⟨w, !f, .ew, ncU A (!f) |p - w|, w + (p - w) * lamU A (!f) |p - w|, lQ⟩ := by
  have hvw : v ≠ w := hwv.symm
  simp only [segsimp, takeoffSeg, huw, hvw, hpw, hmin, hmax]

lemma frames_takeoffSeg (i : Fin 2) (κ : Colour) (v w p : ℝ) (hpw : p ≠ w) :
    ∀ e ∈ takeoffSeg i κ v w p, UnitFrame (fun _ => 1) e := by
  simp only [takeoffSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, true_and]
  exact unitFrame_unitLook _ _ _ _ hpw

/-- Robot `z` is in flight towards `l`; the other robot, idle at `x`, sees it at
`p` and begins to write; robot `z` lands. -/
def readSeg (z : Fin 2) (κ : Colour) (p x : ℝ) : Seg :=
  [(other z, unitLook κ p x), (other z, .bw), (z, .em)]

lemma read_ok (z : Fin 2) (a l x p : ℝ) (k nZ nX : Colour) (dZ dX lX : ℝ) (hal : a ≠ l)
    (hxl : x ≠ l) (hpx : p ≠ x) (hmin : min a l ≤ p) (hmax : p ≤ max a l) :
    SegOK δ A (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) (readSeg z k p x) ∧
      segEnd A (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) (readSeg z k p x) =
        cfg2 z ⟨l, k, .look, nZ, dZ, l⟩
          ⟨x, k, .ew, ncU A k |p - x|, x + (p - x) * lamU A k |p - x|, lX⟩ := by
  have hla : l ≠ a := hal.symm
  have hlx : l ≠ x := hxl.symm
  simp only [segsimp, readSeg, hla, hlx, hpx, hmin, hmax]

lemma frames_readSeg (z : Fin 2) (κ : Colour) (p x : ℝ) (hpx : p ≠ x) :
    ∀ e ∈ readSeg z κ p x, UnitFrame (fun _ => 1) e := by
  simp only [readSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ hpx

/-- The idle robot keeps its colour and takes off for `D`; the frozen robot `i`
completes its write and lands where it stands. -/
def keepOffSeg (i : Fin 2) (κ : Colour) (u w D : ℝ) : Seg :=
  [(other i, unitLook κ u w), (other i, .bw), (other i, .ew), (other i, .bm D),
   (i, .ew), (i, .bm u), (i, .em)]

lemma keepOff_ok (i : Fin 2) (u w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (keepOffSeg i κ u w (w + (u - w) * lamU A κ |u - w|)) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (keepOffSeg i κ u w (w + (u - w) * lamU A κ |u - w|)) =
        cfg2 i ⟨u, !f, .look, !f, u, u⟩
          ⟨w, ncU A κ |u - w|, .em, ncU A κ |u - w|, w + (u - w) * lamU A κ |u - w|,
            w + (u - w) * lamU A κ |u - w|⟩ := by
  have hwu : w ≠ u := huw.symm
  simp only [segsimp, keepOffSeg, huw]

lemma frames_keepOffSeg (i : Fin 2) (κ : Colour) (u w D : ℝ) (huw : u ≠ w) :
    ∀ e ∈ keepOffSeg i κ u w D, UnitFrame (fun _ => 1) e := by
  simp only [keepOffSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ huw

lemma bool_not_ne (f : Colour) : (!f) ≠ f := by cases f <;> decide

/-! ## Steps from a frozen robot -/

/-- The idle robot, whose entry flips its colour, Looks and begins to write; the
frozen robot `i` lands on `v`. Now the other robot is the frozen one. -/
lemma handover_step (i : Fin 2) (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hvw : v ≠ w) (hv : B v) (hw : B w) (hD : B (w + (u - w) * lamU A κ |u - w|))
    (hn : ncU A κ |u - w| = !κ) (hvD : v ≠ w + (u - w) * lamU A κ |u - w|)
    (hcond : (!f) = κ → w + (u - w) * lamU A κ |u - w| ≠ w →
      ∃ v', KeepRun A κ w v v' ∧ w + (u - w) * lamU A κ |u - w| ≠ v' ∧
        w + (u - w) * lamU A κ |u - w| ≠ v' + (w - v') * lamU A κ |w - v'|) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalU i κ u v w) ∧
      Held A B (other i) (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (finalU i κ u v w)) := by
  obtain ⟨ok, hend⟩ := finalU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hvw
  refine ⟨ok, ?_⟩
  rw [hend, hn, cfg2_swap i]
  exact ⟨w, _, v, κ, !f, !f, lQ, v, v, rfl, hw, hD, hv, hvw, hvD, hcond⟩

/-- The idle robot has the colour the frozen robot is leaving, and the frozen
robot owes a real move: the idle robot runs its keep-run, then the handover. -/
lemma held_minus_step (hF : Fractions A B) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (hwu : w ≠ u)
    (hcond : ∃ w', KeepRun A f u w w' ∧ v ≠ w' ∧ v ≠ w' + (u - w') * lamU A f |u - w'|) :
    Progress δ A B i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun, hvw', hvD⟩ := hcond
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRun_seg (δ := δ) hF i f u hrun f v lP hu nQ dQ lQ hwu.symm hw
  refine Progress.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handover_step (δ := δ) (A := A) i u v w' f f n1 lP d1 l1' huw' hvw'
    hv hw' (hF.dest f huw' hu hw') hn' hvD (fun h => absurd h (bool_not_ne f))
  exact ⟨finalU i f u v w', ok2, by simp [finalU], frames_finalU i f u v w' huw', other i,
    Or.inl held2, Or.inl rfl⟩

/-- Robot `o` is frozen at `w`, owing a move to `u`; the other robot stands on
`u` with colour `c`, and its entry sends it strictly between `u` and `w`. It
completes a cycle and steps off. -/
lemma od_leave (hF : Fractions A B) (o : Fin 2) (u w : ℝ) (f c nQ : Colour) (lP dQ lQ : ℝ)
    (hu : B u) (hw : B w) (hwu : w ≠ u) (h0 : lamU A c |w - u| ≠ 0)
    (h1 : lamU A c |w - u| ≠ 1) :
    SegOK δ A (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨u, c, .look, nQ, dQ, lQ⟩)
        (cycleU A (other o) c w u) ∧
      Held A B o (segEnd A (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨u, c, .look, nQ, dQ, lQ⟩)
        (cycleU A (other o) c w u)) := by
  obtain ⟨ok, hend⟩ := cycleU_ok (δ := δ) (A := A) o w u u f c nQ lP dQ lQ hwu h1
  refine ⟨ok, ?_⟩
  rw [hend]
  set s := lamU A c |w - u| with hs
  obtain ⟨hs0', hs2⟩ := hF.range c hwu hw hu
  have hs0 : 0 < s := lt_of_le_of_ne hs0' (Ne.symm h0)
  have hww₁ : w ≠ u + (w - u) * s := window_sep hwu h1
  have hb₁ : B (u + (w - u) * s) := hF.dest c hwu hw hu
  refine ⟨w, u, _, f, _, _, lP, _, _, rfl, hw, hu, hb₁, hww₁.symm, (ne_add_mul hwu.symm h0).symm,
    fun _ _ => ?_⟩
  obtain ⟨w', hrun⟩ := hF.keepRun f hww₁ hw hb₁
  obtain ⟨hb', hww', T, hT, hT'⟩ := keepRun_factor hF hrun hw hww₁ hb₁
  obtain ⟨hr0, hr2⟩ := hF.range f hww' hw hb'
  set r := lamU A f |w - w'| with hr
  -- offsets from `w`, as multiples of `w - u`, of absolute value less than `1`
  have hs1 : |1 - s| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr1 : |1 - r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have key : ∀ k : ℝ, |k| < 1 → w - u ≠ (w - u) * k := by
    intro k hk h
    have : (w - u) * (1 - k) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact hwu (by linarith)
    · rw [show k = 1 by linarith, abs_one] at hk; exact lt_irrefl _ hk
  have hk1 : |(1 - s) * T| < 1 := by
    rw [abs_mul]
    calc |1 - s| * |T| ≤ |1 - s| * 1 := by gcongr
      _ < 1 := by linarith
  have hk2 : |(1 - s) * T * (1 - r)| < 1 := by
    rw [abs_mul]
    calc |(1 - s) * T| * |1 - r| ≤ |(1 - s) * T| * 1 := by gcongr
      _ < 1 := by linarith
  have hw' : w - w' = (w - u) * ((1 - s) * T) := by rw [hT']; ring
  refine ⟨w', hrun, fun h => key _ hk1 ?_, fun h => key _ hk2 ?_⟩
  · rw [← h] at hw'; exact hw'
  · have hD : w - (w' + (w - w') * r) = (w - u) * ((1 - s) * T * (1 - r)) := by
      rw [show w - (w' + (w - w') * r) = (w - w') * (1 - r) by ring, hw']; ring
    rw [← h] at hD; exact hD

/-- The idle robot has the colour the frozen robot is leaving, and the frozen
robot owes no move. -/
lemma held_sminus_step (hF : Fractions A B) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (hwu : w ≠ u) :
    Progress δ A B i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun⟩ := hF.keepRun f hwu.symm hu hw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRun_seg (δ := δ) hF i f u hrun f u lP hu nQ dQ lQ hwu.symm hw
  refine Progress.prepend l1 ok1 fr1 ?_
  rw [end1]
  by_cases h1 : lamU A f |u - w'| = 1
  · -- it heads for the frozen robot: after the handover, the robot on `u` steps off
    obtain ⟨ok2, end2⟩ := finalU_ok (δ := δ) (A := A) i u u w' f f n1 lP d1 l1' huw' huw'
    have hD : w' + (u - w') * 1 = u := by ring
    rw [hn', h1, hD] at end2
    replace end2 := end2.trans (cfg2_swap i _ _)
    have hother := hF.other huw' hu hw' (Or.inr h1)
    rw [abs_sub_comm] at hother
    obtain ⟨ok3, held3⟩ := od_leave (δ := δ) hF (other i) u w' f (!f) (!f) l1' u u hu hw'
      huw'.symm hother.1 hother.2
    refine ⟨finalU i f u u w' ++ cycleU A (other (other i)) (!f) w' u, ?_, ?_, ?_, other i, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, end2]; exact ⟨ok2, ok3⟩
    · exact List.mem_append_left _ (by simp [finalU])
    · exact frames_append' (frames_finalU i f u u w' huw') (frames_cycleU _ _ _ _ huw'.symm)
    · rw [segEnd_append, end2]; exact Or.inl held3
  · obtain ⟨ok2, held2⟩ := handover_step (δ := δ) (A := A) i u u w' f f n1 lP d1 l1' huw' huw'
      hu hw' (hF.dest f huw' hu hw') hn' (window_sep huw' h1)
      (fun h => absurd h (bool_not_ne f))
    exact ⟨finalU i f u u w', ok2, by simp [finalU], frames_finalU i f u u w' huw', other i,
      Or.inl held2, Or.inl rfl⟩

/-- The crossing (`crossSeg`, `Relay.lean`): robot `i` is frozen at `u`, leaving
colour `κ` and owing a move to `v`; the other robot stands on `v` with colour `κ`
and heads for `u`. They swap places; robot `i` lands first and sees the other in
flight at a point chosen so that the invariant holds again. -/
lemma crossing_step (hF : Fractions A B) (i : Fin 2) (u v : ℝ) (κ nQ : Colour) (lP dQ lQ : ℝ)
    (hu : B u) (hv : B v) (huv : u ≠ v) (hn : ncU A κ |u - v| = !κ)
    (hl : lamU A κ |u - v| = 1) :
    ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l ∧
      (i, Event.em) ∈ l ∧ (other i, Event.em) ∈ l ∧ (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧
      Live A B i (segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l) := by
  obtain ⟨uN, hrun⟩ := hF.keepRun (!κ) huv.symm hv hu
  obtain ⟨p, hp1, hp2, hpv, hgen⟩ := exists_generic hF (!κ) huv.symm hv hu hv uN
    (uN + (v - uN) * lamU A (!κ) |v - uN|) u
  have hp : B p := hF.between hv hu hp1.le hp2.le
  have hDb : B (v + (p - v) * lamU A (!κ) |p - v|) := hF.dest (!κ) hpv hp hv
  obtain ⟨ok, hend⟩ := cross_ok (δ := δ) (A := A) i u v p κ nQ lP dQ lQ huv hn hl hpv hp1.le
    hp2.le
  have hmem : (i, Event.em) ∈ crossSeg i κ u v p ∧ (other i, Event.em) ∈ crossSeg i κ u v p := by
    simp [crossSeg]
  by_cases hk : ncU A (!κ) |p - v| = !κ
  · have h0 := hF.keep_ne_zero hpv hp hv hk
    obtain ⟨-, -, hDu⟩ := hgen h0
    obtain ⟨ok2, end2⟩ := launch_self_ok (δ := δ) (A := A) i u v
      (v + (p - v) * lamU A (!κ) |p - v|) (!κ) (!κ) (!κ) (ncU A (!κ) |p - v|) u u v huv
    refine ⟨crossSeg i κ u v p ++ launchSeg i (v + (p - v) * lamU A (!κ) |p - v|), ?_,
      List.mem_append_left _ hmem.1, List.mem_append_left _ hmem.2,
      frames_append' (frames_crossSeg i κ u v p huv hpv) (frames_launchSeg _ _), ?_⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk]
      exact Or.inr ⟨v, _, u, !κ, !κ, !κ, _, u, u, rfl, hv, hDb, hu, ne_add_mul hpv.symm h0,
        Ne.symm hDu⟩
  · have hn' : ncU A (!κ) |p - v| = !(!κ) := bool_eq_not_of_ne hk
    refine ⟨crossSeg i κ u v p, ok, hmem.1, hmem.2, frames_crossSeg i κ u v p huv hpv, ?_⟩
    rw [hend, hn']
    refine Or.inl ⟨v, _, u, !κ, !κ, !κ, v, u, u, rfl, hv, hDb, hu, huv, ?_, fun _ hDv => ?_⟩
    · by_cases h0 : lamU A (!κ) |p - v| = 0
      · rw [h0, mul_zero, add_zero]; exact huv
      · exact Ne.symm (hgen h0).2.2
    · have h0 : lamU A (!κ) |p - v| ≠ 0 := fun h0 => hDv (by rw [h0, mul_zero, add_zero])
      obtain ⟨h1, h2, -⟩ := hgen h0
      exact ⟨uN, hrun, h1, h2⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes a real move: it takes off, and the idle robot sees it in flight at a
point chosen so that the invariant holds again. -/
lemma held_plus_step (hF : Fractions A B) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (hwu : w ≠ u) (hwv : w ≠ v)
    (hvu : v ≠ u) :
    Progress δ A B i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨vN, hrun⟩ := hF.keepRun (!f) hwv hw hv
  obtain ⟨p, hp1, hp2, hpw, hgen⟩ := exists_generic hF (!f) hvu.symm hu hv hw v vN
    (vN + (w - vN) * lamU A (!f) |w - vN|)
  have hp : B p := hF.between hu hv hp1.le hp2.le
  have hDb : B (w + (p - w) * lamU A (!f) |p - w|) := hF.dest (!f) hpw hp hw
  obtain ⟨ok, hend⟩ := takeoff_ok (δ := δ) (A := A) i u v w p f nQ lP dQ lQ hwu.symm hwv hpw
    hp1.le hp2.le
  have hmem : (i, Event.em) ∈ takeoffSeg i (!f) v w p := by simp [takeoffSeg]
  by_cases hk : ncU A (!f) |p - w| = !f
  · have h0 := hF.keep_ne_zero hpw hp hw hk
    obtain ⟨hDv, -, -⟩ := hgen h0
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) i v w (w + (p - w) * lamU A (!f) |p - w|)
      (!f) (!f) (!f) (ncU A (!f) |p - w|) v v lQ hwv.symm
    refine ⟨takeoffSeg i (!f) v w p ++ launchSeg (other i) (w + (p - w) * lamU A (!f) |p - w|),
      ?_, List.mem_append_left _ hmem,
      frames_append' (frames_takeoffSeg i (!f) v w p hpw) (frames_launchSeg _ _), other i, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap i]
      exact Or.inr ⟨w, _, v, !f, !f, !f, _, v, v, rfl, hw, hDb, hv, ne_add_mul hpw.symm h0,
        Ne.symm hDv⟩
  · have hn' : ncU A (!f) |p - w| = !(!f) := bool_eq_not_of_ne hk
    refine ⟨takeoffSeg i (!f) v w p, ok, hmem, frames_takeoffSeg i (!f) v w p hpw, other i, ?_,
      Or.inl rfl⟩
    rw [hend, hn', cfg2_swap i]
    refine Or.inl ⟨w, _, v, !f, !f, !f, lQ, v, v, rfl, hw, hDb, hv, hwv.symm, ?_,
      fun _ hDw => ?_⟩
    · by_cases h0 : lamU A (!f) |p - w| = 0
      · rw [h0, mul_zero, add_zero]; exact hwv.symm
      · exact Ne.symm (hgen h0).1
    · have h0 : lamU A (!f) |p - w| ≠ 0 := fun h0 => hDw (by rw [h0, mul_zero, add_zero])
      obtain ⟨-, h1, h2⟩ := hgen h0
      exact ⟨vN, hrun, h1, h2⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes no move. -/
lemma held_s_step (hF : Fractions A B) (i : Fin 2) (u w : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ)
    (hu : B u) (hw : B w) (hwu : w ≠ u) :
    Progress δ A B i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have huw := hwu.symm
  have hDb := hF.dest (!f) huw hu hw
  by_cases hk : ncU A (!f) |u - w| = !f
  · -- it keeps its colour and takes off; the frozen robot lands where it stands
    have h0 := hF.keep_ne_zero huw hu hw hk
    have h1 := hF.keep_ne_one huw hu hw hk
    obtain ⟨ok, hend⟩ := keepOff_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw
    refine ⟨keepOffSeg i (!f) u w _, ok, by simp [keepOffSeg], frames_keepOffSeg i (!f) u w _ huw,
      other i, ?_, Or.inl rfl⟩
    rw [hend, hk, cfg2_swap i]
    exact Or.inr ⟨w, _, u, !f, !f, !f, _, u, u, rfl, hw, hDb, hu, ne_add_mul hwu h0,
      window_sep huw h1⟩
  · have hn : ncU A (!f) |u - w| = !(!f) := bool_eq_not_of_ne hk
    by_cases hh : lamU A (!f) |u - w| = 1 / 2
    · -- it halves alone, back to the colour the frozen robot is leaving
      have h1 : lamU A (!f) |u - w| ≠ 1 := by rw [hh]; norm_num
      obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw h1
      rw [hn, Bool.not_not] at end1
      refine Progress.prepend _ ok1 (frames_cycleU _ _ _ _ huw) ?_
      rw [end1]
      exact held_sminus_step hF i u _ f f _ _ _ hu hDb (window_sep huw h1).symm
    · by_cases h1 : lamU A (!f) |u - w| = 1
      · -- it heads for the frozen robot: the handover, then the crossing
        obtain ⟨ok1, end1⟩ := finalU_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw huw
        have hD : w + (u - w) * 1 = u := by ring
        rw [hn, h1, hD] at end1
        replace end1 := end1.trans (cfg2_swap i _ _)
        obtain ⟨l2, ok2, -, -, fr2, live2⟩ := crossing_step (δ := δ) hF (other i) w u (!f) (!f)
          lQ u u hw hu hwu (by rw [abs_sub_comm]; exact hn) (by rw [abs_sub_comm]; exact h1)
        refine ⟨finalU i (!f) u u w ++ l2, ?_, List.mem_append_left _ (by simp [finalU]),
          frames_append' (frames_finalU i (!f) u u w huw) fr2, other i, ?_, Or.inl rfl⟩
        · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
        · rw [segEnd_append, end1]; exact live2
      · -- the handover
        have hstop : KeepRun A (!f) w u u := KeepRun.stop u (by rw [abs_sub_comm]; exact hk)
        obtain ⟨ok, held⟩ := handover_step (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw huw
          hu hw hDb hn (window_sep huw h1) (fun _ _ => ⟨u, hstop, (window_sep huw h1).symm, by
            rw [abs_sub_comm w u]; exact fsync_sep hwu hh⟩)
        exact ⟨finalU i (!f) u u w, ok, by simp [finalU], frames_finalU i (!f) u u w huw, other i,
          Or.inl held, Or.inl rfl⟩

/-! ## A step from a flight -/

/-- Robot `z` is in flight; the other robot sees it at a point of its path chosen
so that the invariant holds again. -/
lemma flying_step (hF : Fractions A B) (z : Fin 2) (a l x : ℝ) (k nZ nX : Colour)
    (dZ dX lX : ℝ) (ha : B a) (hl : B l) (hx : B x) (hal : a ≠ l) (hxl : x ≠ l) :
    Progress δ A B z (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) := by
  obtain ⟨lN, hrun⟩ := hF.keepRun k hxl hx hl
  obtain ⟨p, hp1, hp2, hpx, hgen⟩ := exists_generic hF k hal ha hl hx l lN
    (lN + (x - lN) * lamU A k |x - lN|)
  have hp : B p := hF.between ha hl hp1.le hp2.le
  have hDb : B (x + (p - x) * lamU A k |p - x|) := hF.dest k hpx hp hx
  obtain ⟨ok, hend⟩ := read_ok (δ := δ) (A := A) z a l x p k nZ nX dZ dX lX hal hxl hpx hp1.le
    hp2.le
  have hmem : (z, Event.em) ∈ readSeg z k p x := by simp [readSeg]
  by_cases hk : ncU A k |p - x| = k
  · have h0 := hF.keep_ne_zero hpx hp hx hk
    obtain ⟨hDl, -, -⟩ := hgen h0
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) z l x (x + (p - x) * lamU A k |p - x|)
      k nZ k (ncU A k |p - x|) dZ l lX hxl.symm
    refine ⟨readSeg z k p x ++ launchSeg (other z) (x + (p - x) * lamU A k |p - x|), ?_,
      List.mem_append_left _ hmem,
      frames_append' (frames_readSeg z k p x hpx) (frames_launchSeg _ _), other z, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap z]
      exact Or.inr ⟨x, _, l, k, k, nZ, _, dZ, l, rfl, hx, hDb, hl, ne_add_mul hpx.symm h0,
        Ne.symm hDl⟩
  · have hn' : ncU A k |p - x| = !k := bool_eq_not_of_ne hk
    refine ⟨readSeg z k p x, ok, hmem, frames_readSeg z k p x hpx, other z, ?_, Or.inl rfl⟩
    rw [hend, hn', cfg2_swap z]
    refine Or.inl ⟨x, _, l, k, k, nZ, lX, dZ, l, rfl, hx, hDb, hl, hxl.symm, ?_, fun _ hDx => ?_⟩
    · by_cases h0 : lamU A k |p - x| = 0
      · rw [h0, mul_zero, add_zero]; exact hxl.symm
      · exact Ne.symm (hgen h0).1
    · have h0 : lamU A k |p - x| ≠ 0 := fun h0 => hDx (by rw [h0, mul_zero, add_zero])
      obtain ⟨-, h1, h2⟩ := hgen h0
      exact ⟨lN, hrun, h1, h2⟩

/-! ## The adversary -/

lemma live_step (hF : Fractions A B) (i : Fin 2) (c : Config) (hc : Live A B i c) :
    Progress δ A B i c := by
  rcases hc with ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, rfl, hu, hv, hw, hwu, hwv, hcond⟩ |
    ⟨a, l, x, k, nZ, nX, dZ, dX, lX, rfl, ha, hl, hx, hal, hxl⟩
  · obtain rfl | rfl := Bool.eq_or_eq_not κ f
    · by_cases hvu : v = u
      · subst hvu
        exact held_sminus_step hF i v w κ nQ lP dQ lQ hv hw hwu
      · exact held_minus_step hF i u v w κ nQ lP dQ lQ hu hv hw hwu (hcond rfl hvu)
    · by_cases hvu : v = u
      · subst hvu
        exact held_s_step hF i v w f nQ lP dQ lQ hv hw hwu
      · exact held_plus_step hF i u v w f nQ lP dQ lQ hu hv hw hwu hwv hvu
  · exact flying_step hF i a l x k nZ nX dZ dX lX ha hl hx hal hxl

lemma live_steps (hF : Fractions A B) (c : Config) (hc : ∃ i, Live A B i c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, Live A B i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, m1, fr1, j, live1, hj⟩ := live_step (δ := δ) hF i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨j, live1⟩, m1, fr1⟩
  · by_cases hm : (other i, Event.em) ∈ l1
    · exact ⟨l1, ok1, ⟨j, live1⟩, hm, fr1⟩
    · obtain rfl : j = other i := hj.resolve_right hm
      obtain ⟨l2, ok2, m2, fr2, j2, live2, -⟩ := live_step (δ := δ) hF (other i) _ live1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩, List.mem_append_right _ m2,
        frames_append' fr1 fr2⟩
      rw [segEnd_append]; exact live2

/-- From both robots idle with colour `κ` at distance `d ≤ X`, the adversary
reaches its invariant, unless the entry flips and halves while the other colour
heads for the other robot at `d / 2`. -/
lemma start_live (hF : Fractions A B) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0) (hbd : B d)
    (hgood : lamU A κ d = 1 / 2 → ncU A κ d = !κ → lamU A (!κ) (d / 2) ≠ 1) :
    ∃ pre : Seg, SegOK δ A (startAt κ d) pre ∧ (∀ e ∈ pre, UnitFrame (fun _ => 1) e) ∧
      ∃ i, Live A B i (segEnd A (startAt κ d) pre) := by
  have h0d : (0 : ℝ) ≠ d := hd.ne
  have hx : |d - 0| = d := by rw [sub_zero, abs_of_pos hd]
  have hx' : |(0 : ℝ) - d| = d := by rw [zero_sub, abs_neg, abs_of_pos hd]
  have hbD : B (d * lamU A κ d) := by
    have h := hF.dest κ hd.ne' hbd hb0
    rwa [hx, show (0 : ℝ) + (d - 0) * lamU A κ d = d * lamU A κ d by ring] at h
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
      have h := hF.keep_ne_zero hd.ne' hbd hb0 (by rw [hx]; exact hk); rwa [hx] at h
    have h1 : lamU A κ d ≠ 1 := by
      have h := hF.keep_ne_one hd.ne' hbd hb0 (by rw [hx]; exact hk); rwa [hx] at h
    obtain ⟨ok2, end2⟩ := launch_self_ok (δ := δ) (A := A) 0 d 0 (d * lamU A κ d) κ κ κ
      (ncU A κ d) d d 0 hd.ne'
    refine ⟨_ ++ launchSeg 0 (d * lamU A κ d), ?_, frames_append' hfr (frames_launchSeg _ _),
      0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show Live A B 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend, end2, hk]
      refine Or.inr ⟨0, _, d, κ, κ, κ, _, d, d, rfl, hb0, hbD, hbd, fun h => h0 ?_,
        fun h => h1 ?_⟩
      · rcases mul_eq_zero.1 h.symm with h' | h'
        · exact absurd h' hd.ne'
        · exact h'
      · have : d * (lamU A κ d - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' hd.ne'
        · linarith
  have hn : ncU A κ d = !κ := bool_eq_not_of_ne hk
  rw [hn] at hend
  by_cases h1 : lamU A κ d = 1
  · -- robot `0` heads for robot `1`: the crossing
    rw [h1, mul_one] at hend
    obtain ⟨l2, ok2, -, -, fr2, live2⟩ := crossing_step (δ := δ) hF 0 0 d κ κ 0 d d hb0 hbd h0d
      (by rw [hx']; exact hn) (by rw [hx']; exact h1)
    refine ⟨_ ++ l2, ?_, frames_append' hfr fr2, 0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show Live A B 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend]; exact live2
  by_cases hh : lamU A κ d = 1 / 2
  · -- flip and halve: both Look, robot `0` lands on the midpoint, then steps off
    have hgood' := hgood hh hn
    have hst : startAt κ d = cfg2 1 ⟨d, κ, .look, κ, d, d⟩ ⟨0, κ, .look, κ, 0, 0⟩ :=
      cfg2_swap 0 _ _
    have hdm : d ≠ d / 2 := by intro h; linarith
    have hbm : B (d / 2) := hF.between hb0 hbd (by rw [min_eq_left hd.le]; linarith)
      (by rw [max_eq_right hd.le]; linarith)
    have hy : |d - d / 2| = d / 2 := by
      rw [show d - d / 2 = d / 2 by ring, abs_of_pos (by linarith)]
    obtain ⟨okF, endF⟩ := form_ok (δ := δ) (A := A) 1 d 0 κ κ κ d d 0 0 hd.ne'
      (by rw [hx]; exact hh)
    rw [hx, hn, show d + (0 - d) * (1 / 2 : ℝ) = d / 2 by ring,
      show (0 : ℝ) + (d - 0) * (1 / 2) = d / 2 by ring] at endF
    have hfrF := frames_formSeg (A := A) 1 κ d 0 hd.ne'
    by_cases hz : lamU A (!κ) |d - d / 2| = 0
    · -- robot `0` flips in place first
      have hz1 : lamU A (!κ) |d - d / 2| ≠ 1 := by rw [hz]; norm_num
      obtain ⟨okC, endC⟩ := cycleU_ok (δ := δ) (A := A) 1 d (d / 2) (d / 2) κ (!κ) (!κ) d
        (d / 2) (d / 2) hdm hz1
      have hkz : ncU A (!κ) |d - d / 2| = κ := by
        by_contra hne
        exact hF.keep_ne_zero hdm hbd hbm (bool_eq_of_ne_not (by simpa using hne)) hz
      rw [hz, mul_zero, add_zero, hkz] at endC
      have hother := hF.other hdm hbd hbm (Or.inl hz)
      rw [Bool.not_not] at hother
      obtain ⟨okL, heldL⟩ := od_leave (δ := δ) hF 1 (d / 2) d κ κ κ d (d / 2) (d / 2) hbm hbd
        hdm hother.1 hother.2
      refine ⟨formSeg A 1 κ d 0 ++ (cycleU A (other 1) (!κ) d (d / 2) ++
        cycleU A (other 1) κ d (d / 2)), ?_, frames_append' hfrF
        (frames_append' (frames_cycleU _ _ _ _ hdm) (frames_cycleU _ _ _ _ hdm)), 1, ?_⟩
      · rw [hst, SegOK_append, endF, SegOK_append, endC]; exact ⟨okF, okC, okL⟩
      · rw [hst, segEnd_append, endF, segEnd_append, endC]; exact Or.inl heldL
    · obtain ⟨okL, heldL⟩ := od_leave (δ := δ) hF 1 (d / 2) d κ (!κ) (!κ) d (d / 2) (d / 2) hbm
        hbd hdm hz (by rw [hy]; exact hgood')
      refine ⟨formSeg A 1 κ d 0 ++ cycleU A (other 1) (!κ) d (d / 2), ?_,
        frames_append' hfrF (frames_cycleU _ _ _ _ hdm), 1, ?_⟩
      · rw [hst, SegOK_append, endF]; exact ⟨okF, okL⟩
      · rw [hst, segEnd_append, endF]; exact Or.inl heldL
  · -- robot `0` is frozen in a flipping window
    refine ⟨_, ok, hfr, 0, ?_⟩
    show Live A B 0 (segEnd A (cfg2 0 _ _) _)
    rw [hend]
    refine Or.inl ⟨0, _, d, κ, κ, κ, 0, d, d, rfl, hb0, hbD, hbd, hd.ne', fun h => h1 ?_,
      fun _ _ => ?_⟩
    · have : d * (lamU A κ d - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hd.ne'
      · linarith
    · refine ⟨d, KeepRun.stop d (by rw [hx', hn]; exact bool_not_ne κ), fun h => h1 ?_,
        fun h => hh ?_⟩
      · have : d * (lamU A κ d - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' hd.ne'
        · linarith
      · rw [hx'] at h
        have : d * (2 * lamU A κ d - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' hd.ne'
        · linarith

/-! ## The theorems -/

/-- Under the hypotheses `Fractions A B`, with both robots starting in `B`, the
adversary refutes the algorithm. -/
theorem no_rendezvous_of_fractions (hX : 0 < X) (h0 : B 0) (hXB : B X) (hF : Fractions A B) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have hX2 : B (X / 2) := hF.between h0 hXB (by rw [min_eq_left hX.le]; linarith)
    (by rw [max_eq_right hX.le]; linarith)
  by_cases hV : lamU A false X = 1 / 2 ∧ ncU A false X = !false ∧ lamU A (!false) (X / 2) = 1
  · -- start with the other colour, at half the distance
    have hgood : lamU A true (X / 2) = 1 / 2 → ncU A true (X / 2) = !true →
        lamU A (!true) (X / 2 / 2) ≠ 1 := by
      intro h
      have h' : lamU A true (X / 2) = 1 := hV.2.2
      rw [h'] at h
      norm_num at h
    obtain ⟨pre, ok, fr, i, live⟩ := start_live (δ := δ) hF true (d := X / 2) (by linarith)
      h0 hX2 hgood
    exact not_unitOne_of_steps_pre (fun c => ∃ i, Live A B i c) _
      (initial_startAt true (by linarith)) pre ok fr ⟨i, live⟩ (live_steps hF)
  · have hgood : lamU A false X = 1 / 2 → ncU A false X = !false →
        lamU A (!false) (X / 2) ≠ 1 := fun h1 h2 h3 => hV ⟨h1, h2, h3⟩
    obtain ⟨pre, ok, fr, i, live⟩ := start_live (δ := δ) hF false hX h0 hXB hgood
    exact not_unitOne_of_steps_pre (fun c => ∃ i, Live A B i c) _
      (initial_startAt false hX) pre ok fr ⟨i, live⟩ (live_steps hF)

/-- The last two conditions of `Fractions` hold at every distance, unless an
earlier adversary applies. -/
lemma reach_noSR_of_solves (hsolve : SolvesRendezvousUnitOne δ A) {x : ℝ} (hx : 0 < x) :
    (∀ κ, Reach A κ x) ∧ ∃ κ, lamU A κ x ≠ 0 ∧ lamU A κ x ≠ 1 := by
  refine ⟨fun κ => ?_, ?_⟩
  · by_contra h
    exact no_rendezvous_of_endless_keep_run hx h hsolve
  · by_contra h
    push_neg at h
    refine no_rendezvous_of_stay_or_reach_at hx (fun κ => ?_) hsolve
    by_cases h0 : lamU A κ x = 0
    · exact Or.inl h0
    · exact Or.inr (h κ h0)

/-- **Move lengths taken at countably many distances.** Suppose that, at every
distance up to some `X`, a robot that reads its own colour heads for a point
between itself and the other robot, and that each nonzero length of move
`x * λ(x)` is taken at countably many distances `x ≤ X` only. Then the algorithm
does not solve rendezvous, even when both robots measure distances in one
common unit that the algorithm knows. The fraction and the next colour may
depend in any way on the colour and on the measured distance; what a robot does
at larger distances, or on reading the other colour, is unrestricted. A move of
fixed length on a whole range of distances is what this leaves out. -/
theorem no_rendezvous_of_countable_lengths_near (hX : 0 < X)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {x | 0 < x ∧ x ≤ X ∧ x * lamU A κ x = ℓ}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have hu : ∀ κ {a b : ℝ}, a ≠ b → Box X a → Box X b →
      0 ≤ lamU A κ |a - b| ∧ lamU A κ |a - b| ≤ 1 :=
    fun κ _ _ hab ha hb => hunit κ _ (pos_dist hab) (ha.dist hb)
  refine no_rendezvous_of_fractions (B := Box X) hX ⟨le_rfl, hX.le⟩ ⟨hX.le, le_rfl⟩
    ⟨fun {_ _ _} ha hb h1 h2 => Box.of_between ha hb h1 h2,
      fun κ {_ _} huw hu' hw => hw.combo hu' (hu κ huw hu' hw).1 (hu κ huw hu' hw).2,
      fun κ {_ _} hab ha hb => ⟨(hu κ hab ha hb).1, by linarith [(hu κ hab ha hb).2]⟩,
      fun κ ℓ hℓ => (hlevel κ ℓ hℓ).mono ?_,
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ,
      fun {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).2⟩ hsolve
  rintro x ⟨a, b, hab, ha, hb, rfl, h⟩
  exact ⟨pos_dist hab, ha.dist hb, h⟩

/-- **Move lengths taken at countably many distances, moves that end closer.**
The same at every distance, with fractions in `[0, 2)`. -/
theorem no_rendezvous_of_countable_lengths_lt_two
    (hrange : ∀ κ x, 0 < x → 0 ≤ lamU A κ x ∧ lamU A κ x < 2)
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {x | 0 < x ∧ x * lamU A κ x = ℓ}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  refine no_rendezvous_of_fractions (B := fun _ => True) one_pos trivial trivial
    ⟨fun {_ _ _} _ _ _ _ => trivial, fun _ {_ _} _ _ _ => trivial,
      fun κ {_ _} hab _ _ => hrange κ _ (pos_dist hab),
      fun κ ℓ hℓ => (hlevel κ ℓ hℓ).mono ?_,
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ,
      fun {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).2⟩ hsolve
  rintro x ⟨a, b, hab, -, -, rfl, h⟩
  exact ⟨pos_dist hab, h⟩

/-- The length of a move is `x * λ(x)`: the destination the rule outputs in the
frame of the robot. -/
lemma mul_lamU {κ : Colour} {x : ℝ} (hx : 0 < x) : x * lamU A κ x = (A κ κ 0 x).2 := by
  unfold lamU ruleU
  field_simp

/-- Countably many fractions give, for each nonzero length, countably many
distances at which a move has that length. -/
lemma level_countable {P : ℝ → Prop} {S : Set ℝ} (hS : S.Countable) (κ : Colour) {ℓ : ℝ}
    (hℓ : ℓ ≠ 0) (hmem : ∀ x, P x → lamU A κ x ∈ S) :
    {x | P x ∧ x * lamU A κ x = ℓ}.Countable := by
  refine (hS.image (fun s => ℓ / s)).mono ?_
  rintro x ⟨hP, h⟩
  have h0 : lamU A κ x ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact hℓ h.symm
  exact ⟨lamU A κ x, hmem x hP, by
    show ℓ / lamU A κ x = x
    rw [← h, mul_div_assoc, div_self h0, mul_one]⟩

/-- **Countably many fractions.** Suppose that, at every distance up to some
`X`, a robot that reads its own colour heads for a point between itself and the
other robot, at a fraction of the way that takes countably many values
(finitely many, or rational ones, for instance). Which fraction, and the next
colour, may depend in any way on the colour and on the measured distance. Then
the algorithm does not solve rendezvous, even when both robots measure
distances in one common unit that the algorithm knows. What a robot does at
larger distances, or on reading the other colour, is unrestricted. -/
theorem no_rendezvous_of_countable_fractions_near (hX : 0 < X)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hcount : {s | ∃ κ x, 0 < x ∧ x ≤ X ∧ lamU A κ x = s}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_countable_lengths_near hX hunit fun κ ℓ hℓ =>
    (level_countable (P := fun x => 0 < x ∧ x ≤ X) hcount κ hℓ
      fun x hx => ⟨κ, x, hx.1, hx.2, rfl⟩).mono ?_
  rintro x ⟨h1, h2, h3⟩
  exact ⟨⟨h1, h2⟩, h3⟩

/-- The same with a countable set of allowed fractions in `[0, 1]`. -/
theorem no_rendezvous_of_fractions_in_near {S : Set ℝ} (hS : S.Countable) (hS01 : S ⊆ Set.Icc 0 1)
    (hX : 0 < X) (hmem : ∀ κ x, 0 < x → x ≤ X → lamU A κ x ∈ S) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_countable_fractions_near hX
    (fun κ x hx hxX => hS01 (hmem κ x hx hxX)) (hS.mono ?_)
  rintro s ⟨κ, x, hx, hxX, rfl⟩
  exact hmem κ x hx hxX

/-- **Moves that end closer.** Suppose that, at every distance, a robot that
reads its own colour stays, or heads for a point strictly closer than itself to
where it sees the other robot: a fraction of the way in `[0, 2)`, so that it
may overshoot the other robot, but by less than the distance. If these
fractions take countably many values, the algorithm does not solve rendezvous,
even with a common unit known to the algorithm. What a robot does on reading the
other colour is unrestricted. -/
theorem no_rendezvous_of_countable_fractions_lt_two
    (hrange : ∀ κ x, 0 < x → 0 ≤ lamU A κ x ∧ lamU A κ x < 2)
    (hcount : {s | ∃ κ x, 0 < x ∧ lamU A κ x = s}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_countable_lengths_lt_two hrange fun κ _ hℓ =>
    level_countable (P := fun x => 0 < x) hcount κ hℓ fun x hx => ⟨κ, x, hx, rfl⟩

/-- The same with a countable set of allowed fractions in `[0, 2)`. -/
theorem no_rendezvous_of_fractions_in {S : Set ℝ} (hS : S.Countable) (hS02 : S ⊆ Set.Ico 0 2)
    (hmem : ∀ κ x, 0 < x → lamU A κ x ∈ S) : ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_countable_fractions_lt_two (fun κ x hx => hS02 (hmem κ x hx))
    (hS.mono ?_)
  rintro s ⟨κ, x, hx, rfl⟩
  exact hmem κ x hx

/-- Countably many fractions in `[0, 1]`, at every distance. -/
theorem no_rendezvous_of_countable_fractions
    (hunit : ∀ κ x, 0 < x → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hcount : {s | ∃ κ x, 0 < x ∧ lamU A κ x = s}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_countable_fractions_lt_two
    (fun κ x hx => ⟨(hunit κ x hx).1, by linarith [(hunit κ x hx).2]⟩) hcount

/-- Finitely many fractions in `[0, 2)`. -/
theorem no_rendezvous_of_finite_fractions {S : Set ℝ} (hS : S.Finite) (hS02 : S ⊆ Set.Ico 0 2)
    (hmem : ∀ κ x, 0 < x → lamU A κ x ∈ S) : ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_fractions_in hS.countable hS02 hmem

/-- Rational fractions in `[0, 2)`. -/
theorem no_rendezvous_of_rational_fractions
    (hq : ∀ κ x, 0 < x → ∃ q : ℚ, (0 : ℚ) ≤ q ∧ q < 2 ∧ lamU A κ x = q) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_fractions_in (S := Set.range ((↑) : ℚ → ℝ) ∩ Set.Ico 0 2)
    ((Set.countable_range _).mono Set.inter_subset_left) Set.inter_subset_right
    (fun κ x hx => ?_)
  obtain ⟨q, h0, h2, hq⟩ := hq κ x hx
  refine ⟨⟨q, hq.symm⟩, ?_, ?_⟩ <;> rw [hq]
  · exact_mod_cast h0
  · exact_mod_cast h2

/-- The same with fixed, possibly different, units chosen by the adversary. -/
theorem no_rendezvous_fixedUnit_of_countable_fractions_near (hX : 0 < X)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hcount : {s | ∃ κ x, 0 < x ∧ x ≤ X ∧ lamU A κ x = s}.Countable) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_countable_fractions_near hX hunit hcount h.unitOne

/-- The same with fixed, possibly different, units chosen by the adversary. -/
theorem no_rendezvous_fixedUnit_of_countable_fractions_lt_two
    (hrange : ∀ κ x, 0 < x → 0 ≤ lamU A κ x ∧ lamU A κ x < 2)
    (hcount : {s | ∃ κ x, 0 < x ∧ lamU A κ x = s}.Countable) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_countable_fractions_lt_two hrange hcount h.unitOne

/-- The same with fixed, possibly different, units chosen by the adversary. -/
theorem no_rendezvous_fixedUnit_of_countable_lengths_near (hX : 0 < X)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {x | 0 < x ∧ x ≤ X ∧ x * lamU A κ x = ℓ}.Countable) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_countable_lengths_near hX hunit hlevel h.unitOne

/-- Uncountably many fractions are covered too: here a robot that reads its own
colour at a distance `x ≤ 1/2` moves to distance `x²` from where it sees the
other robot, the fraction `1 - x`. Each length of move is taken at one distance
at most. -/
example (hL : ∀ κ x, 0 < x → x ≤ 1 / 2 → lamU A κ x = 1 - x) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_countable_lengths_near (X := 1 / 2) (by norm_num)
    (fun κ x hx hxX => by rw [hL κ x hx hxX]; constructor <;> linarith) (fun κ ℓ _ => ?_)
  refine Set.Subsingleton.countable ?_
  rintro x ⟨hx, hxX, h⟩ y ⟨hy, hyX, h'⟩
  rw [hL κ x hx hxX] at h
  rw [hL κ y hy hyX] at h'
  have : (x - y) * (1 - x - y) = 0 := by linear_combination h - h'
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- The three moves are a special case: this reproves
`no_rendezvous_threeMoves_near` (`Relay.lean`). -/
example {X : ℝ} (hX : 0 < X)
    (hL : ∀ κ x, 0 < x → x ≤ X → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_fractions_in_near (S := {0, 1 / 2, 1}) (Set.toFinite _).countable
    ?_ hX (fun κ x hx hxX => ?_)
  · intro s hs
    rcases hs with rfl | rfl | rfl <;> constructor <;> norm_num
  · rcases hL κ x hx hxX with h | h | h <;> simp [h]

end

end RegularLights
