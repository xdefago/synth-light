import RegularLights.Lengths

/-!
# Fixed units: fixed lengths together with `ToOther`

`Lengths.lean` refutes the algorithms whose same-colour entries are, at each
distance, a fraction of a countable field `K` other than `1` or a length of
`K`. This file lets a robot also head exactly for the other robot (the
fraction `1`, `ToOther`) at any distance. Steps of fixed length are unrestricted,
and so is the behaviour at distances in `K`. One situation needs a condition:
a colour `κ` that, on flipping, heads for the other robot at some distance
outside `K` and stays where it is at another.

* If there is no such colour, nothing else is assumed
  (`no_rendezvous_of_field_reach`, `no_rendezvous_of_field_reach_near`; for
  `K = ℚ`, `no_rendezvous_of_rational_reach`; for quantized moves,
  `no_rendezvous_of_quantized_reach`). This contains `Lengths.lean`'s theorem.
* Otherwise, at each distance outside `K` where such a colour `κ` flips and heads
  for the other robot, the other colour must **step off** by a fraction `s` of
  `K`; if it flips to `κ` meanwhile, `0 < s < 2` and the fractions of `K` that
  `κ` uses lie in `[0, 2]` (`StepOff`;
  `no_rendezvous_of_field_stepoff`, `no_rendezvous_of_field_stepoff_near`,
  `no_rendezvous_of_rational_stepoff`, `no_rendezvous_of_quantized_stepoff`).
  This contains the first case. That `s` is neither `0` nor `1` needs no
  hypothesis: the first colour heads for the other robot at that distance, so if
  the other one stayed or did too, each colour would stay or reach there
  (`stepoff_ne_of_solves`, from `no_rendezvous_of_stay_or_reach_at`).
* In general, the robot of the other colour, left on the point that `κ` reached,
  may also flip in place or move by lengths of `K` while the robot that reached
  it is frozen: it **walks** (`WalkR`). It suffices that every such walk ends in
  one of four ways (`no_rendezvous_of_field_walk`). A step-off by a fraction is
  a walk of one step (`walkR_of_stepOff`), so this contains the second case.
  The fourth way, the **escape**, needs nothing of the entry at `x`: it suffices
  that the other colour keeps its colour, with a fraction of `K`, at some
  distance below `x` outside `K` (`no_rendezvous_of_field_escape`). Left out:
  the other colour flipping and heading for the frozen robot where it cannot
  escape, and walks that never end. `LengthsNull.lean` allows both on a null set
  of distances (`no_rendezvous_of_field_walk_null`).

## Why `ToOther` is a difficulty

A robot that heads exactly for the other one lands where it saw it. If that
robot meanwhile leaves the point by a length of `K`, or stays there, the gap
falls into `K`, and steps of fixed length can then close it.

## The adversary

That of `Lengths.lean`, with three changes. It keeps the robots on a set `B`
of positions (`LengthsR`, `no_rendezvous_of_lengthsR'`): the destinations of
moves from points of `B` stay in `B` (`dest`), and the points it reads in flight
are chosen in `B` (`pick`). Here `B` contains an interval, where a countability
argument chooses them (`pick_of_between`); in `LengthsNull.lean`, `B` is a
countable `K`-subspace of `ℝ`.

* **Restart.** Before reading a robot in flight, the adversary looks at that
  robot's keep-run after landing. If it ends by heading straight for the reader,
  reading in flight could make the gap fall into `K`; instead the robot lands,
  runs that keep-run while the reader waits idle (both read their own colour),
  and heads for the reader: the two robots cross (`crossing_stepR`), which
  leads to a flight again (`flying_stepR`). Otherwise the reader's destination
  is chosen as in `Lengths.lean`.
* **Stays.** When the frozen robot owes no move, the held form records that its
  colour flips in place somewhere outside `K` (`HeldR`).
* **The walk.** If the idle robot of that colour ends its keep-run by heading
  for the frozen robot, which stays, it becomes the frozen one and owes a move
  onto the point `u` where the other robot stands (`held_sminus_stepR`). The
  adversary keeps it frozen while that robot walks (`walk_stepR`): a flip in
  place or a move by a length of `K` keeps the walker at an offset of `K` from
  `u`, so the frozen robot must not land yet. At an exit, the walker moves by a
  fraction of `K`, which takes it outside `u + K`. If it then has the colour the
  frozen robot writes, either the frozen robot takes off (`launch`) or the walker
  takes off before the frozen robot lands, so the two never stand together
  (`fly`). The walker may also leave `u + K` by reading the frozen robot in
  flight (`escape`, `escape_stepR`): when it has the colour the frozen robot
  writes, the frozen robot completes its write and takes off, and the walker,
  which now reads its own colour off it at a point of the adversary's choice,
  takes off by a fraction of `K` before it lands. If it has the colour the frozen robot leaves (`hold`), its keep-run
  towards the frozen robot multiplies its offset from the frozen robot by
  factors of `K` of absolute value at most `1`, up to elements of `K`
  (`LengthsR.keepRun_factor`), the exit move strictly less, so it does not come
  back to `u` modulo `K`: the argument of `od_leave` (`Fractions.lean`), modulo
  `K`.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {B E : ℝ → Prop} {K : Subfield ℝ} {X : ℝ}

/-! ## Hypotheses -/

/-- The fractions of `K` that colour `κ` uses at offsets outside `K` lie in
`[0, 2]`. -/
def RangeK (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (κ : Colour) : Prop :=
  ∀ {a b : ℝ}, B a → B b → a - b ∉ K → lamU A κ |a - b| ∈ K →
    0 ≤ lamU A κ |a - b| ∧ lamU A κ |a - b| ≤ 2

/-- At the distance `x`, where colour `κ` flips and heads for the other robot,
the other colour **steps off** by a fraction of `K`; if it flips to `κ`
meanwhile, that fraction lies in `(0, 2)` and is not `1`, and the fractions of
`K` that `κ` uses lie in `[0, 2]`. -/
def StepOff (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (κ : Colour) (x : ℝ) : Prop :=
  lamU A (!κ) x ∈ K ∧ (ncU A (!κ) x = κ →
    0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧ lamU A (!κ) x ≠ 1 ∧ RangeK A B K κ)

lemma mul_mem_nmem {x s : ℝ} (hx : x ∉ K) (hs : s ∈ K) (hs0 : s ≠ 0) : x * s ∉ K := by
  intro h
  apply hx
  have := K.mul_mem h (K.inv_mem hs)
  rwa [mul_assoc, mul_inv_cancel₀ hs0, mul_one] at this

/-- **The walk.** A robot frozen at `w` leaves colour `f` (it writes `!f`) and owes
a move to `u`; the other robot stands at `p` with colour `c`, idle, and reads it
at `|w - p|`. While its entry flips in place, or moves it by a length of `K`, it
goes on reading the frozen robot, which the adversary keeps frozen.
`WalkR A B E K f u w p c` says that this walk ends, in one of four ways; `B`
holds of the positions the adversary uses (the range condition of `hold` is
needed there only), and `E` of the points at which it may read an escape:

* `fly`: colour `f` flips by a fraction of `K` other than `0` (possibly `1`): the
  walker takes off, and the frozen robot lands;
* `launch`: colour `!f` keeps by a fraction of `K`: the walker moves, and the
  frozen robot takes off;
* `hold`: the walker ends with colour `f` after a fraction of `K` in `(0, 2)`
  other than `1`, and the fractions of `K` that `f` uses lie in `[0, 2]`: a held
  form again, by the argument of `od_leave`;
* `escape`: the walker has colour `!f`, and some `q` strictly between `w` and `u`
  is at a distance outside `K` from it where `!f` keeps by a fraction of `K`,
  whatever its entry at `|w - p|`: the frozen robot takes off, and the walker
  reads it in flight at `q` and takes off before it lands.

The exit it does not allow is colour `!f` flipping and heading for the frozen
robot, with no escape: both would cross with different colours. -/
inductive WalkR (A : Algorithm) (B E : ℝ → Prop) (K : Subfield ℝ) (f : Colour) (u w : ℝ) :
    ℝ → Colour → Prop
  | fly (p : ℝ) : lamU A f |w - p| ∈ K → ncU A f |w - p| = !f → lamU A f |w - p| ≠ 0 →
      WalkR A B E K f u w p f
  | launch (p : ℝ) : lamU A (!f) |w - p| ∈ K → ncU A (!f) |w - p| = !f →
      WalkR A B E K f u w p (!f)
  | hold (p : ℝ) (c : Colour) : lamU A c |w - p| ∈ K → ncU A c |w - p| = f →
      0 < lamU A c |w - p| → lamU A c |w - p| < 2 → lamU A c |w - p| ≠ 1 → RangeK A B K f →
      WalkR A B E K f u w p c
  | escape (p q : ℝ) : E q → (q - w) * (q - u) < 0 → q - p ∉ K → ncU A (!f) |q - p| = !f →
      lamU A (!f) |q - p| ∈ K → WalkR A B E K f u w p (!f)
  | step (p : ℝ) (c : Colour) :
      (lamU A c |w - p| ∉ K ∨ (ncU A c |w - p| = !c ∧ lamU A c |w - p| = 0)) →
      WalkR A B E K f u w (p + (w - p) * lamU A c |w - p|) (ncU A c |w - p|) →
      WalkR A B E K f u w p c

/-- A step-off by a fraction is a walk of one step. -/
lemma walkR_of_stepOff {κ : Colour} {a b : ℝ} (hst : StepOff A B K κ |a - b|) :
    WalkR A B E K κ a b a (!κ) := by
  obtain ⟨hK, hfl⟩ := hst
  rw [abs_sub_comm] at hK hfl
  by_cases hk : ncU A (!κ) |b - a| = !κ
  · exact WalkR.launch a hK hk
  · have hf : ncU A (!κ) |b - a| = κ := by
      have := bool_eq_not_of_ne hk; rwa [Bool.not_not] at this
    obtain ⟨h0, h2, h1, hr⟩ := hfl hf
    exact WalkR.hold a (!κ) hK hf h0 h2 h1 hr

/-- `q` strictly between `w` and `u`. -/
lemma between_of_mul_neg {q w u : ℝ} (h : (q - w) * (q - u) < 0) :
    min w u < q ∧ q < max w u := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  · exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩

/-- The walk depends only on the distances: it is unchanged by a translation or a
reflection. -/
lemma WalkR.map {f c : Colour} {u w p : ℝ} (h : WalkR A B E K f u w p c) (σ t : ℝ)
    (hσ : |σ| = 1) (hE : ∀ q, E q → E (σ * q + t)) :
    WalkR A B E K f (σ * u + t) (σ * w + t) (σ * p + t) c := by
  have e : ∀ a b : ℝ, |σ * a + t - (σ * b + t)| = |a - b| := fun a b => by
    rw [show σ * a + t - (σ * b + t) = σ * (a - b) by ring, abs_mul, hσ, one_mul]
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
  have hσK : σ ∈ K := by
    rcases (abs_eq zero_le_one).1 hσ with h | h <;> rw [h]
    · exact K.one_mem
    · exact K.neg_mem K.one_mem
  have hσ0 : σ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hσ; exact zero_ne_one hσ
  induction h with
  | fly p hK hn h0 =>
    exact WalkR.fly _ (by rw [e]; exact hK) (by rw [e]; exact hn) (by rw [e]; exact h0)
  | launch p hK hk => exact WalkR.launch _ (by rw [e]; exact hK) (by rw [e]; exact hk)
  | hold p c hK hn h0 h2 h1 hr =>
    exact WalkR.hold _ _ (by rw [e]; exact hK) (by rw [e]; exact hn) (by rw [e]; exact h0)
      (by rw [e]; exact h2) (by rw [e]; exact h1) hr
  | escape p q hEq hq hqp hk hK =>
    refine WalkR.escape _ (σ * q + t) (hE q hEq) ?_ ?_ (by rw [e]; exact hk) (by rw [e]; exact hK)
    · rw [show (σ * q + t - (σ * w + t)) * (σ * q + t - (σ * u + t)) =
        (σ * σ) * ((q - w) * (q - u)) by ring, hσ2, one_mul]
      exact hq
    · rw [show σ * q + t - (σ * p + t) = (q - p) * σ by ring]
      exact mul_mem_nmem hqp hσK hσ0
  | step p c hc _ ih =>
    refine WalkR.step _ _ (by rw [e]; exact hc) ?_
    rw [e, show σ * p + t + (σ * w + t - (σ * p + t)) * lamU A c |w - p| =
      σ * (p + (w - p) * lamU A c |w - p|) + t by ring]
    exact ih

/-- The walk from distance `x`, with the walker at `0`, on the point the frozen
robot at `x` owes a move to, is the walk of any two robots at distance `x`. -/
lemma WalkR.of_dist {f c : Colour} {x a b : ℝ} (h : WalkR A B E K f 0 x 0 c)
    (hx : |a - b| = x) (hE : ∀ q, E q → E (q + a) ∧ E (-q + a)) :
    WalkR A B E K f a b a c := by
  rcases abs_choice (a - b) with e | e
  · have := h.map (-1) a (by simp) (fun q hq => by rw [neg_one_mul]; exact (hE q hq).2)
    rwa [show -1 * x + a = b by linarith, show -1 * 0 + a = a by ring] at this
  · have := h.map 1 a (by simp) (fun q hq => by rw [one_mul]; exact (hE q hq).1)
    rwa [show 1 * x + a = b by linarith, show 1 * 0 + a = a by ring] at this

/-- A walk for fewer points in the range condition and more escape points. -/
lemma WalkR.mono {B' E' : ℝ → Prop} {f c : Colour} {u w p : ℝ} (h : WalkR A B E K f u w p c)
    (hB : ∀ x, B' x → B x) (hE : ∀ q, E q → E' q) : WalkR A B' E' K f u w p c := by
  induction h with
  | fly p hK hn h0 => exact WalkR.fly p hK hn h0
  | launch p hK hk => exact WalkR.launch p hK hk
  | hold p c hK hn h0 h2 h1 hr =>
    exact WalkR.hold p c hK hn h0 h2 h1 (fun ha hb hab hl => hr (hB _ ha) (hB _ hb) hab hl)
  | escape p q hEq hq hqp hk hK => exact WalkR.escape p q (hE q hEq) hq hqp hk hK
  | step p c hc _ ih => exact WalkR.step p c hc ih

/-- `Lengths` with `ToOther` allowed: `res` only for entries that do not reach;
`entry`: at offsets outside `K`, a fraction or a length of `K`; and `walk`:
where a colour that also flips in place at some offset outside `K` flips and
reaches at an offset outside `K`, the robot of the other colour left on the point
it reached walks (`WalkR`). -/
structure LengthsR (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) : Prop where
  pick : ∀ (κ : Colour) {a b w c₁ c₂ c₃ : ℝ}, a ≠ b → B a → B b → B w → B c₁ → B c₂ → B c₃ →
    c₁ - w ∉ K → c₂ - w ∉ K → c₃ - w ∉ K →
    ∃ p, min a b < p ∧ p < max a b ∧ B p ∧ p - w ∉ K ∧
      w + (p - w) * lamU A κ |p - w| - c₁ ∉ K ∧ w + (p - w) * lamU A κ |p - w| - c₂ ∉ K ∧
      w + (p - w) * lamU A κ |p - w| - c₃ ∉ K
  dest : ∀ (κ : Colour) {u w : ℝ}, u - w ∉ K → B u → B w → B (w + (u - w) * lamU A κ |u - w|)
  count : (K : Set ℝ).Countable
  level : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
    {x | ∃ a b, a ≠ b ∧ B a ∧ B b ∧ |a - b| = x ∧ x * lamU A κ x = ℓ}.Countable
  res : ∀ (κ : Colour) {a b : ℝ}, B a → B b → a - b ∉ K → lamU A κ |a - b| ≠ 1 →
    (a - b) * (1 - lamU A κ |a - b|) ∉ K
  sym : ∀ (κ : Colour) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ |a - b| = 1 / 2 ∨ (a - b) * (1 - 2 * lamU A κ |a - b|) ∉ K
  entry : ∀ (κ : Colour) {a b : ℝ}, B a → B b → a - b ∉ K →
    lamU A κ |a - b| ∈ K ∨ |a - b| * lamU A κ |a - b| ∈ K
  walk : ∀ (κ : Colour) {a b c d : ℝ}, B a → B b → B c → B d → a - b ∉ K → c - d ∉ K →
    ncU A κ |a - b| = !κ → lamU A κ |a - b| = 1 → ncU A κ |c - d| = !κ →
    lamU A κ |c - d| = 0 → WalkR A B B K κ a b a (!κ)
  reach : ∀ (κ : Colour) {a b : ℝ}, a ≠ b → B a → B b → Reach A κ |a - b|

lemma LengthsR.keep_ne_one (hL : LengthsR A B K) {κ : Colour} {a b : ℝ} (hab : a ≠ b)
    (ha : B a) (hb : B b) (hk : ncU A κ |a - b| = κ) : lamU A κ |a - b| ≠ 1 := by
  have hr := hL.reach κ hab ha hb
  generalize |a - b| = x at hr hk ⊢
  cases hr with
  | flip _ hf => exact absurd hk hf
  | keep _ _ hl _ => exact hl

lemma LengthsR.keep_ne_zero (hL : LengthsR A B K) {κ : Colour} {a b : ℝ} (hab : a ≠ b)
    (ha : B a) (hb : B b) (hk : ncU A κ |a - b| = κ) : lamU A κ |a - b| ≠ 0 :=
  (hL.reach κ hab ha hb).lam_ne_zero hk

/-- A move towards `u` that does not reach leaves an offset outside `K`. -/
lemma LengthsR.cycle (hL : LengthsR A B K) (κ : Colour) {u w : ℝ} (hu : B u) (hw : B w)
    (h : u - w ∉ K) (h1 : lamU A κ |u - w| ≠ 1) :
    u - (w + (u - w) * lamU A κ |u - w|) ∉ K := by
  have := hL.res κ hu hw h h1
  rwa [show (u - w) * (1 - lamU A κ |u - w|) = u - (w + (u - w) * lamU A κ |u - w|) by ring]
    at this

lemma LengthsR.keepRun (hL : LengthsR A B K) (κ : Colour) {u w : ℝ} (huw : u ≠ w)
    (hu : B u) (hw : B w) : ∃ w', KeepRun A κ u w w' :=
  keepRun_exists κ u (hL.reach κ huw hu hw) w huw rfl

lemma LengthsR.keepRun_nmem (hL : LengthsR A B K) {κ : Colour} {u w w' : ℝ}
    (h : KeepRun A κ u w w') (hu : B u) : B w → u - w ∉ K → B w' ∧ u - w' ∉ K := by
  induction h with
  | stop w _ => exact fun hw h => ⟨hw, h⟩
  | step w w' hk _ ih =>
    intro hw h
    have hne := ne_of_sub_nmem h
    exact ih (hL.dest κ h hu hw) (hL.cycle κ hu hw h (hL.keep_ne_one hne hu hw hk))

/-- A keep-run ends at an entry that flips. -/
lemma KeepRun.flips {κ : Colour} {u w w' : ℝ} (h : KeepRun A κ u w w') :
    ncU A κ |u - w'| = !κ := by
  induction h with
  | stop w hf => exact bool_eq_not_of_ne hf
  | step _ _ _ _ ih => exact ih

/-! ## Offsets modulo `K` -/

/-- `e * k + m` with `k`, `m` in `K`, `k ≠ 0` and `e` outside `K` is outside `K`. -/
lemma affine_nmem {e k m : ℝ} (he : e ∉ K) (hk : k ∈ K) (hk0 : k ≠ 0) (hm : m ∈ K) :
    e * k + m ∉ K :=
  add_nmem (mul_mem_nmem he hk hk0) hm

/-- A move towards `a` multiplies the offset from `a` by a factor of `K` of
absolute value at most `1`, up to an element of `K`: the factor is `1 - λ` for a
fraction `λ` of `K`, and `1` for a length of `K`. -/
lemma LengthsR.move_factor (hL : LengthsR A B K) {κ : Colour} {a w : ℝ} (ha : B a) (hw : B w)
    (haw : a - w ∉ K) (hr : RangeK A B K κ) :
    ∃ R ∈ K, |R| ≤ 1 ∧ ∃ m ∈ K, a - (w + (a - w) * lamU A κ |a - w|) = (a - w) * R + m := by
  rcases hL.entry κ ha hw haw with h | h
  · obtain ⟨h0, h2⟩ := hr ha hw haw h
    exact ⟨1 - lamU A κ |a - w|, K.sub_mem K.one_mem h, abs_le.mpr ⟨by linarith, by linarith⟩,
      0, K.zero_mem, by ring⟩
  · have h' : (a - w) * lamU A κ |a - w| ∈ K := by
      set t := lamU A κ |a - w|
      rcases abs_choice (a - w) with e | e
      · rwa [e] at h
      · rw [e] at h
        have := K.neg_mem h
        rwa [neg_mul, neg_neg] at this
    exact ⟨1, K.one_mem, by simp, -((a - w) * lamU A κ |a - w|), K.neg_mem h', by ring⟩

/-- A keep-run towards `a` multiplies the offset from `a` by a factor of `K` of
absolute value at most `1`, up to an element of `K`. -/
lemma LengthsR.keepRun_factor (hL : LengthsR A B K) {κ : Colour} {a w w' : ℝ}
    (h : KeepRun A κ a w w') (ha : B a) (hr : RangeK A B K κ) :
    B w → a - w ∉ K → ∃ T ∈ K, |T| ≤ 1 ∧ ∃ m ∈ K, a - w' = (a - w) * T + m := by
  induction h with
  | stop w _ => exact fun _ _ => ⟨1, K.one_mem, by simp, 0, K.zero_mem, by ring⟩
  | step w w' hk _ ih =>
    intro hw haw
    have hne := ne_of_sub_nmem haw
    obtain ⟨T, hT, hT1, m, hm, he⟩ := ih (hL.dest κ haw ha hw)
      (hL.cycle κ ha hw haw (hL.keep_ne_one hne ha hw hk))
    obtain ⟨R, hR, hR1, m₂, hm₂, he₂⟩ := hL.move_factor ha hw haw hr
    refine ⟨R * T, K.mul_mem hR hT, ?_, m₂ * T + m, K.add_mem (K.mul_mem hm₂ hT) hm, ?_⟩
    · rw [abs_mul]
      calc |R| * |T| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · rw [he, he₂]; ring

lemma keepRunR_seg (hL : LengthsR A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRun A κ u w w') (f : Colour) (v lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u - w ∉ K → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) l =
        cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w', κ, .look, nQ', dQ', lQ'⟩ ∧
      u ≠ w' ∧ B w' ∧ ncU A κ |u - w'| = !κ ∧ ∀ e ∈ l, UnitFrame (fun _ => 1) e := by
  induction h with
  | stop w hf =>
    intro nQ dQ lQ huwK hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, ne_of_sub_nmem huwK, hw, bool_eq_not_of_ne hf, by simp⟩
  | step w w' hk _ ih =>
    intro nQ dQ lQ huwK hw
    have huw := ne_of_sub_nmem huwK
    have hl := hL.keep_ne_one huw hu hw hk
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, hn2, fr2⟩ :=
      ih _ _ _ (hL.cycle κ hu hw huwK hl) (hL.dest κ huwK hu hw)
    refine ⟨cycleU A (other i) κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2, hn2, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU (other i) κ u w huw e h
      · exact fr2 e h

/-! ## Choosing a point in flight -/

/-- With a convex set of positions, the choice of a point in flight: in a segment,
some point `p` at an offset outside `K` from a robot at `w` sends it outside
`c₁ + K`, `c₂ + K` and `c₃ + K` (the `pick` field of `LengthsR`). -/
lemma pick_of_between
    (hbet : ∀ {a b p : ℝ}, B a → B b → min a b ≤ p → p ≤ max a b → B p)
    (hcount : (K : Set ℝ).Countable)
    (hlevel : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
      {x | ∃ a b, a ≠ b ∧ B a ∧ B b ∧ |a - b| = x ∧ x * lamU A κ x = ℓ}.Countable)
    (κ : Colour) {a b w c₁ c₂ c₃ : ℝ} (hab : a ≠ b) (ha : B a) (hb : B b) (hw : B w)
    (_ : B c₁) (_ : B c₂) (_ : B c₃) (h₁ : c₁ - w ∉ K) (h₂ : c₂ - w ∉ K) (h₃ : c₃ - w ∉ K) :
    ∃ p, min a b < p ∧ p < max a b ∧ B p ∧ p - w ∉ K ∧
      w + (p - w) * lamU A κ |p - w| - c₁ ∉ K ∧ w + (p - w) * lamU A κ |p - w| - c₂ ∉ K ∧
      w + (p - w) * lamU A κ |p - w| - c₃ ∉ K := by
  have bad_countable : ∀ {c : ℝ}, c - w ∉ K →
      {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
        w + (p - w) * lamU A κ |p - w| - c ∈ K}.Countable := by
    intro c hc
    refine (Set.Countable.biUnion hcount fun m hm =>
      ((hlevel κ (c - w + m) (add_nmem hc hm)).image (fun x => w + x)).union
        ((hlevel κ (-(c - w + m)) (neg_nmem (add_nmem hc hm))).image
          (fun x => w - x))).mono ?_
    rintro p ⟨h1, h2, hpw, hD⟩
    have hpB : B p := hbet ha hb h1.le h2.le
    refine Set.mem_iUnion₂.2 ⟨_, hD, ?_⟩
    rcases abs_choice (p - w) with h | h
    · set x := |p - w| with hx
      refine Or.inl ⟨x, ⟨p, w, hpw, hpB, hw, hx.symm, ?_⟩, by simp only; linarith⟩
      linear_combination lamU A κ x * h
    · set x := |p - w| with hx
      refine Or.inr ⟨x, ⟨p, w, hpw, hpB, hw, hx.symm, ?_⟩, by simp only; linarith⟩
      linear_combination lamU A κ x * h
  set bad : ℝ → Set ℝ := fun c => {p | min a b < p ∧ p < max a b ∧ p ≠ w ∧
    w + (p - w) * lamU A κ |p - w| - c ∈ K} with hbad
  have hW : ((fun m => w + m) '' (K : Set ℝ)).Countable := hcount.image _
  have hBc : ((((fun m => w + m) '' (K : Set ℝ)) ∪ bad c₁) ∪ (bad c₂ ∪ bad c₃)).Countable :=
    (hW.union (bad_countable h₁)).union ((bad_countable h₂).union (bad_countable h₃))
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
  exact ⟨p, hp.1, hp.2, hbet ha hb hp.1.le hp.2.le, hpw,
    fun h => hpB (Or.inl (Or.inr ⟨hp.1, hp.2, hpw', h⟩)),
    fun h => hpB (Or.inr (Or.inl ⟨hp.1, hp.2, hpw', h⟩)),
    fun h => hpB (Or.inr (Or.inr ⟨hp.1, hp.2, hpw', h⟩))⟩

/-! ## Segments with an idle partner, and the crossing up to the flight -/

/-- Robot `i`, idle at `w`, completes a cycle towards robot `other i`, idle at
`u` with the same colour. -/
lemma cycleU_self_ok (i : Fin 2) (u w : ℝ) (κ nP nQ : Colour) (dP lP dQ lQ : ℝ) (huw : u ≠ w)
    (hl : lamU A κ |u - w| ≠ 1) :
    SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) (cycleU A i κ u w) ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) (cycleU A i κ u w) =
        cfg2 i ⟨w + (u - w) * lamU A κ |u - w|, ncU A κ |u - w|, .look, ncU A κ |u - w|,
          w + (u - w) * lamU A κ |u - w|, w + (u - w) * lamU A κ |u - w|⟩
          ⟨u, κ, .look, nP, dP, lP⟩ := by
  have hwu := huw.symm
  have h1' := (window_sep huw hl).symm
  simp only [segsimp, cycleU, huw, hwu, h1']

/-- The keep-run of robot `i` towards robot `other i`, idle with the same colour. -/
lemma keepRunSelf_seg (hL : LengthsR A B K) (i : Fin 2) (κ : Colour) (u : ℝ) {w w' : ℝ}
    (h : KeepRun A κ u w w') (nP : Colour) (dP lP : ℝ) (hu : B u) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), u - w ∉ K → B w →
    ∃ (l : Seg) (nQ' : Colour) (dQ' lQ' : ℝ),
      SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) l ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩) l =
        cfg2 i ⟨w', κ, .look, nQ', dQ', lQ'⟩ ⟨u, κ, .look, nP, dP, lP⟩ ∧
      u ≠ w' ∧ B w' ∧ ncU A κ |u - w'| = !κ ∧ ∀ e ∈ l, UnitFrame (fun _ => 1) e := by
  induction h with
  | stop w hf =>
    intro nQ dQ lQ huwK hw
    exact ⟨[], nQ, dQ, lQ, trivial, rfl, ne_of_sub_nmem huwK, hw, bool_eq_not_of_ne hf, by simp⟩
  | step w w' hk _ ih =>
    intro nQ dQ lQ huwK hw
    have huw := ne_of_sub_nmem huwK
    have hl := hL.keep_ne_one huw hu hw hk
    obtain ⟨ok1, end1⟩ := cycleU_self_ok (δ := δ) (A := A) i u w κ nP nQ dP lP dQ lQ huw hl
    rw [hk] at end1
    obtain ⟨l2, n2, d2, l2', ok2, end2, h2, hb2, hn2, fr2⟩ :=
      ih _ _ _ (hL.cycle κ hu hw huwK hl) (hL.dest κ huwK hu hw)
    refine ⟨cycleU A i κ u w ++ l2, n2, d2, l2', ?_, ?_, h2, hb2, hn2, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact end2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU i κ u w huw e h
      · exact fr2 e h

/-- Robot `i`, idle at `w`, Looks at robot `other i`, idle at `u` with the same
colour, and begins to write. -/
lemma lookbw_self_ok (i : Fin 2) (u w : ℝ) (κ nP nQ : Colour) (dP lP dQ lQ : ℝ) (huw : u ≠ w) :
    SegOK δ A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩)
        [(i, unitLook κ u w), (i, .bw)] ∧
      segEnd A (cfg2 i ⟨w, κ, .look, nQ, dQ, lQ⟩ ⟨u, κ, .look, nP, dP, lP⟩)
          [(i, unitLook κ u w), (i, .bw)] =
        cfg2 i ⟨w, κ, .ew, ncU A κ |u - w|, w + (u - w) * lamU A κ |u - w|, lQ⟩
          ⟨u, κ, .look, nP, dP, lP⟩ := by
  have hwu := huw.symm
  simp only [segsimp, huw, hwu]

/-- Robot `z`, in flight, lands. -/
lemma landR_ok (z : Fin 2) (a l x : ℝ) (k nZ nX : Colour) (dZ dX lX : ℝ) (hxl : x ≠ l) :
    SegOK δ A (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) [(z, .em)] ∧
      segEnd A (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) [(z, .em)] =
        cfg2 z ⟨l, k, .look, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩ := by
  have hlx := hxl.symm
  simp only [segsimp, hlx]

/-- The crossing up to the second flight: the robot standing on `v` heads for
`u` too, robot `i` lands on `v`, and the other robot takes off for `u`. -/
def crossPre (i : Fin 2) (κ : Colour) (u v : ℝ) : Seg :=
  [(other i, unitLook κ u v), (other i, .bw), (i, .ew), (i, .bm v), (i, .em),
   (other i, .ew), (other i, .bm u)]

lemma crossPre_ok (i : Fin 2) (u v : ℝ) (κ nQ : Colour) (lP dQ lQ : ℝ) (huv : u ≠ v)
    (hn : ncU A κ |u - v| = !κ) (hl : lamU A κ |u - v| = 1) :
    SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossPre i κ u v) ∧
      segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossPre i κ u v) =
        cfg2 i ⟨v, !κ, .look, !κ, v, v⟩ ⟨v, !κ, .em, !κ, u, u⟩ := by
  have hvu : v ≠ u := huv.symm
  have hd : v + (u - v) * 1 = u := by ring
  simp only [segsimp, crossPre, huv, hvu, hn, hl, hd]

lemma frames_crossPre (i : Fin 2) (κ : Colour) (u v : ℝ) (huv : u ≠ v) :
    ∀ x ∈ crossPre i κ u v, UnitFrame (fun _ => 1) x := by
  simp only [crossPre, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ huv

/-! ## The invariants -/

/-- `HeldK`, with the keep-run condition, and, when the frozen robot owes no
move, the record that its colour flips in place at some offset outside `K`. -/
def HeldR (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧
    B u ∧ B v ∧ B w ∧ u - w ∉ K ∧ v - w ∉ K ∧
    (κ = f → v ≠ u →
      ∃ w', KeepRun A f u w w' ∧ v - w' ∉ K ∧ v - (w' + (u - w') * lamU A f |u - w'|) ∉ K) ∧
    (v = u → ∃ a b, B a ∧ B b ∧ a - b ∉ K ∧ ncU A f |a - b| = !f ∧ lamU A f |a - b| = 0)

def LiveR (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2) (c : Config) : Prop :=
  HeldR A B K i c ∨ FlyingK B K i c

def ProgressR (δ : ℝ) (A : Algorithm) (B : ℝ → Prop) (K : Subfield ℝ) (i : Fin 2)
    (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (i, Event.em) ∈ l ∧ (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧
    ∃ j, LiveR A B K j (segEnd A c l) ∧ (j = other i ∨ (other i, Event.em) ∈ l)

lemma ProgressR.prepend {i : Fin 2} {c : Config} (l₁ : Seg) (ok : SegOK δ A c l₁)
    (fr : ∀ e ∈ l₁, UnitFrame (fun _ => 1) e) (h : ProgressR δ A B K i (segEnd A c l₁)) :
    ProgressR δ A B K i c := by
  obtain ⟨l₂, ok₂, m₂, fr₂, j, hj, hj'⟩ := h
  refine ⟨l₁ ++ l₂, (SegOK_append _ _ _).2 ⟨ok, ok₂⟩, List.mem_append_right _ m₂,
    frames_append' fr fr₂, j, ?_, ?_⟩
  · rw [segEnd_append]; exact hj
  · rcases hj' with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)

/-- As `ProgressR.prepend`, when the first segment contains the landing of robot
`i` and the rest makes progress for the other robot. -/
lemma ProgressR.prepend_other {i : Fin 2} {c : Config} (l₁ : Seg) (ok : SegOK δ A c l₁)
    (fr : ∀ e ∈ l₁, UnitFrame (fun _ => 1) e) (hm : (i, Event.em) ∈ l₁)
    (h : ProgressR δ A B K (other i) (segEnd A c l₁)) : ProgressR δ A B K i c := by
  obtain ⟨l₂, ok₂, m₂, fr₂, j, hj, -⟩ := h
  refine ⟨l₁ ++ l₂, (SegOK_append _ _ _).2 ⟨ok, ok₂⟩, List.mem_append_left _ hm,
    frames_append' fr fr₂, j, ?_, Or.inr (List.mem_append_right _ m₂)⟩
  rw [segEnd_append]; exact hj

/-- If a robot at `w` that read a robot at `p` heads for `w` itself, with an
entry that flips, its colour flips in place at the offset `p - w`. -/
lemma stay_record {κ : Colour} {p w : ℝ} (hB : B p ∧ B w) (hpw : p - w ∉ K)
    (hn : ncU A κ |p - w| = !κ) (hD : w + (p - w) * lamU A κ |p - w| = w) :
    ∃ a b, B a ∧ B b ∧ a - b ∉ K ∧ ncU A κ |a - b| = !κ ∧ lamU A κ |a - b| = 0 := by
  refine ⟨p, w, hB.1, hB.2, hpw, hn, ?_⟩
  have : (p - w) * lamU A κ |p - w| = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by rw [h]; exact K.zero_mem) hpw
  · exact h

/-! ## Steps from a frozen robot -/

lemma handoverR (i : Fin 2) (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (hu : B u)
    (huw : u - w ∉ K) (hv : B v) (hw : B w) (hD : B (w + (u - w) * lamU A κ |u - w|))
    (hn : ncU A κ |u - w| = !κ) (hwv : w - v ∉ K)
    (hDv : w + (u - w) * lamU A κ |u - w| - v ∉ K)
    (hcond : (!f) = κ → w + (u - w) * lamU A κ |u - w| ≠ w →
      ∃ v', KeepRun A κ w v v' ∧ w + (u - w) * lamU A κ |u - w| - v' ∉ K ∧
        w + (u - w) * lamU A κ |u - w| - (v' + (w - v') * lamU A κ |w - v'|) ∉ K) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalU i κ u v w) ∧
      HeldR A B K (other i)
        (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalU i κ u v w)) := by
  obtain ⟨ok, hend⟩ := finalU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ
    (ne_of_sub_nmem huw) (ne_of_sub_nmem hwv).symm
  refine ⟨ok, ?_⟩
  rw [hend, hn, cfg2_swap i]
  exact ⟨w, _, v, κ, !f, !f, lQ, v, v, rfl, hw, hD, hv, hwv, hDv, hcond,
    fun h => stay_record ⟨hu, hw⟩ huw hn h⟩

lemma held_minus_stepR (hL : LengthsR A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K)
    (hcond : ∃ w', KeepRun A f u w w' ∧ v - w' ∉ K ∧
      v - (w' + (u - w') * lamU A f |u - w'|) ∉ K) :
    ProgressR δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun, hvw', hvD⟩ := hcond
  obtain ⟨-, huwK⟩ := hL.keepRun_nmem hrun hu hw huw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunR_seg (δ := δ) hL i f u hrun f v lP hu nQ dQ lQ huw hw
  refine ProgressR.prepend l1 ok1 fr1 ?_
  rw [end1]
  obtain ⟨ok2, held2⟩ := handoverR (δ := δ) (A := A) (B := B) (K := K) i u v w' f f n1 lP d1
    l1' hu huwK hv hw' (hL.dest f huwK hu hw') hn' (sub_nmem_comm hvw') (sub_nmem_comm hvD)
    (fun h => absurd h (bool_not_ne f))
  exact ⟨finalU i f u v w', ok2, by simp [finalU], frames_finalU i f u v w' huw', other i,
    Or.inl held2, Or.inl rfl⟩

/-- The crossing: robot `i` is frozen at `u`, leaving colour `κ` and heading for
`v`, where the other robot stands with colour `κ` and heads for `u`. Robot `i`
lands on `v`, and the other robot takes off for `u`: a flight. -/
lemma crossing_stepR (_hL : LengthsR A B K) (i : Fin 2) (u v : ℝ) (κ nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (huv : u - v ∉ K) (hn : ncU A κ |u - v| = !κ)
    (hl : lamU A κ |u - v| = 1) :
    ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l ∧
      (i, Event.em) ∈ l ∧ (∀ e ∈ l, UnitFrame (fun _ => 1) e) ∧
      LiveR A B K (other i)
        (segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l) := by
  have huv' : u ≠ v := ne_of_sub_nmem huv
  obtain ⟨ok, hend⟩ := crossPre_ok (δ := δ) (A := A) i u v κ nQ lP dQ lQ huv' hn hl
  refine ⟨crossPre i κ u v, ok, by simp [crossPre], frames_crossPre i κ u v huv', ?_⟩
  rw [hend, cfg2_swap i]
  exact Or.inr ⟨v, u, v, !κ, !κ, !κ, u, v, v, rfl, hv, hu, hv, huv'.symm, sub_nmem_comm huv⟩

/-- Robot `z` is in flight towards `l`; the other robot is idle at `x`. If the
keep-run of `z` after landing would end by heading for `x`, robot `z` lands,
runs it, and the two robots cross. Otherwise the other robot sees `z` in flight
at a point chosen so that the invariant holds again. -/
lemma flying_stepR (hL : LengthsR A B K) (z : Fin 2) (a l x : ℝ) (k nZ nX : Colour)
    (dZ dX lX : ℝ) (ha : B a) (hl : B l) (hx : B x) (hal : a ≠ l) (hxl : x - l ∉ K) :
    ProgressR δ A B K z (cfg2 z ⟨a, k, .em, nZ, dZ, l⟩ ⟨x, k, .look, nX, dX, lX⟩) := by
  have hxl' : x ≠ l := ne_of_sub_nmem hxl
  obtain ⟨lN, hrun⟩ := hL.keepRun k hxl' hx hl
  obtain ⟨hbN, hxN⟩ := hL.keepRun_nmem hrun hx hl hxl
  by_cases hr : lamU A k |x - lN| = 1
  · -- the restart
    obtain ⟨ok1, end1⟩ := landR_ok (δ := δ) (A := A) z a l x k nZ nX dZ dX lX hxl'
    obtain ⟨l2, n2, d2, l2', ok2, end2, hxN', hbN', hn2, fr2⟩ :=
      keepRunSelf_seg (δ := δ) hL z k x hrun nX dX lX hx nZ dZ l hxl hl
    obtain ⟨ok3, end3⟩ := lookbw_self_ok (δ := δ) (A := A) z x lN k nX n2 dX lX d2 l2' hxN'
    rw [hn2, hr, show lN + (x - lN) * 1 = x by ring] at end3
    have hNx : lN - x ∉ K := sub_nmem_comm hxN
    obtain ⟨l4, ok4, m4, fr4, live4⟩ := crossing_stepR (δ := δ) hL z lN x k nX l2' dX lX hbN hx
      hNx (by rw [abs_sub_comm]; exact hn2) (by rw [abs_sub_comm]; exact hr)
    refine ⟨[(z, Event.em)] ++ (l2 ++ ([(z, unitLook k x lN), (z, .bw)] ++ l4)), ?_,
      List.mem_append_left _ (by simp), ?_, other z, ?_, Or.inl rfl⟩
    · rw [SegOK_append, end1, SegOK_append, end2, SegOK_append, end3]
      exact ⟨ok1, ok2, ok3, ok4⟩
    · refine frames_append' (by simp) (frames_append' fr2 (frames_append' ?_ fr4))
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        unitFrame_bw, and_true]
      exact unitFrame_unitLook _ _ _ _ hxN'
    · rw [segEnd_append, end1, segEnd_append, end2, segEnd_append, end3]
      exact live4
  -- read in flight
  have hxD := hL.cycle k hx hbN hxN hr
  obtain ⟨p, hp1, hp2, hp, hpx, g1, g2, g3⟩ := hL.pick k hal ha hl hx hl hbN
    (hL.dest k hxN hx hbN) (sub_nmem_comm hxl) (sub_nmem_comm hxN) (sub_nmem_comm hxD)
  have hpx' : p ≠ x := ne_of_sub_nmem hpx
  have hDb : B (x + (p - x) * lamU A k |p - x|) := hL.dest k hpx hp hx
  obtain ⟨ok, hend⟩ := read_ok (δ := δ) (A := A) z a l x p k nZ nX dZ dX lX hal hxl' hpx'
    hp1.le hp2.le
  have hmem : (z, Event.em) ∈ readSeg z k p x := by simp [readSeg]
  by_cases hk : ncU A k |p - x| = k
  · have h0 := hL.keep_ne_zero hpx' hp hx hk
    obtain ⟨ok2, end2⟩ := launch_ok (δ := δ) (A := A) z l x (x + (p - x) * lamU A k |p - x|)
      k nZ k (ncU A k |p - x|) dZ l lX hxl'.symm
    refine ⟨readSeg z k p x ++ launchSeg (other z) (x + (p - x) * lamU A k |p - x|), ?_,
      List.mem_append_left _ hmem,
      frames_append' (frames_readSeg z k p x hpx') (frames_launchSeg _ _), other z, ?_,
      Or.inl rfl⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend, end2, hk, cfg2_swap z]
      exact Or.inr ⟨x, _, l, k, k, nZ, _, dZ, l, rfl, hx, hDb, hl, ne_add_mul hpx'.symm h0,
        sub_nmem_comm g1⟩
  · have hn' : ncU A k |p - x| = !k := bool_eq_not_of_ne hk
    refine ⟨readSeg z k p x, ok, hmem, frames_readSeg z k p x hpx', other z, ?_, Or.inl rfl⟩
    rw [hend, hn', cfg2_swap z]
    exact Or.inl ⟨x, _, l, k, k, nZ, lX, dZ, l, rfl, hx, hDb, hl, hxl, g1,
      fun _ _ => ⟨lN, hrun, g2, g3⟩, fun h => stay_record ⟨hp, hx⟩ hpx hn' h⟩

/-- The idle robot has the colour the frozen robot is writing, and the frozen
robot owes a real move: it completes its write and takes off, a flight. -/
lemma held_plus_stepR (hL : LengthsR A B K) (i : Fin 2) (u v w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hv : B v) (hw : B w) (huw : u - w ∉ K) (hvw : v - w ∉ K)
    (hvu : v ≠ u) :
    ProgressR δ A B K i (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨ok, hend⟩ := launch_self_ok (δ := δ) (A := A) i w u v (!f) nQ f (!f) dQ lQ lP
    (ne_of_sub_nmem huw).symm
  refine ProgressR.prepend _ ok (frames_launchSeg _ _) ?_
  rw [hend]
  exact flying_stepR hL i u v w (!f) (!f) nQ v dQ lQ hu hv hw hvu.symm (sub_nmem_comm hvw)

/-! ## The walk -/

/-- The walker Looks, takes off for its destination, and the frozen robot `o`
completes its move to `v`. -/
def flyOffSeg (A : Algorithm) (o : Fin 2) (κ : Colour) (w v p : ℝ) : Seg :=
  [(other o, unitLook κ w p), (other o, .bw), (other o, .ew),
   (other o, .bm (p + (w - p) * lamU A κ |w - p|)), (o, .ew), (o, .bm v), (o, .em)]

lemma flyOff_ok (o : Fin 2) (w v p : ℝ) (f κ nQ : Colour) (lP dQ lQ : ℝ) (hwp : w ≠ p)
    (hDv : p + (w - p) * lamU A κ |w - p| ≠ v) :
    SegOK δ A (cfg2 o ⟨w, f, .ew, !f, v, lP⟩ ⟨p, κ, .look, nQ, dQ, lQ⟩)
        (flyOffSeg A o κ w v p) ∧
      segEnd A (cfg2 o ⟨w, f, .ew, !f, v, lP⟩ ⟨p, κ, .look, nQ, dQ, lQ⟩)
          (flyOffSeg A o κ w v p) =
        cfg2 o ⟨v, !f, .look, !f, v, v⟩
          ⟨p, ncU A κ |w - p|, .em, ncU A κ |w - p|, p + (w - p) * lamU A κ |w - p|,
            p + (w - p) * lamU A κ |w - p|⟩ := by
  simp only [segsimp, flyOffSeg, hwp, hDv]

lemma frames_flyOffSeg (o : Fin 2) (κ : Colour) (w v p : ℝ) (hwp : w ≠ p) :
    ∀ e ∈ flyOffSeg A o κ w v p, UnitFrame (fun _ => 1) e := by
  simp only [flyOffSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ hwp

/-- The escape: the frozen robot `o` takes off for `u`; the other robot, at `p`,
sees it in flight at `q`, takes off for its destination, and then robot `o`
lands. -/
def escapeOffSeg (A : Algorithm) (o : Fin 2) (κ : Colour) (u p q : ℝ) : Seg :=
  [(o, .ew), (o, .bm u), (other o, unitLook κ q p), (other o, .bw), (other o, .ew),
   (other o, .bm (p + (q - p) * lamU A κ |q - p|)), (o, .em)]

lemma escapeOff_ok (o : Fin 2) (w u p q : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ) (hwp : w ≠ p)
    (hqp : q ≠ p) (hmin : min w u ≤ q) (hmax : q ≤ max w u)
    (hDu : p + (q - p) * lamU A (!f) |q - p| ≠ u) :
    SegOK δ A (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨p, !f, .look, nQ, dQ, lQ⟩)
        (escapeOffSeg A o (!f) u p q) ∧
      segEnd A (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨p, !f, .look, nQ, dQ, lQ⟩)
          (escapeOffSeg A o (!f) u p q) =
        cfg2 o ⟨u, !f, .look, !f, u, u⟩
          ⟨p, ncU A (!f) |q - p|, .em, ncU A (!f) |q - p|, p + (q - p) * lamU A (!f) |q - p|,
            p + (q - p) * lamU A (!f) |q - p|⟩ := by
  simp only [segsimp, escapeOffSeg, hwp, hqp, hmin, hmax, hDu]

lemma frames_escapeOffSeg (o : Fin 2) (κ : Colour) (u p q : ℝ) (hqp : q ≠ p) :
    ∀ e ∈ escapeOffSeg A o κ u p q, UnitFrame (fun _ => 1) e := by
  simp only [escapeOffSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, true_and]
  exact unitFrame_unitLook _ _ _ _ hqp

/-- The escape, from any point of the walk where the walker has the colour the
frozen robot writes. -/
lemma escape_stepR (hL : LengthsR A B K) (o : Fin 2) (u w : ℝ) (f : Colour) (lP : ℝ)
    (hu : B u) (_hw : B w) (hwu : w - u ∉ K) {p q : ℝ} (nQ : Colour) (dQ lQ : ℝ)
    (hp : B p) (hpu : p - u ∈ K) (hq : B q) (hq1 : min w u < q) (hq2 : q < max w u)
    (hqp : q - p ∉ K) (hk : ncU A (!f) |q - p| = !f) (hK : lamU A (!f) |q - p| ∈ K) :
    ProgressR δ A B K o (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨p, !f, .look, nQ, dQ, lQ⟩) := by
  have hwp : w - p ∉ K := by
    rw [show w - p = (w - u) + -(p - u) by ring]
    exact add_nmem hwu (K.neg_mem hpu)
  have hqp' : q ≠ p := ne_of_sub_nmem hqp
  have h0 := hL.keep_ne_zero hqp' hq hp hk
  have hDu : p + (q - p) * lamU A (!f) |q - p| - u ∉ K := by
    rw [show p + (q - p) * lamU A (!f) |q - p| - u = (q - p) * lamU A (!f) |q - p| + (p - u) by
      ring]
    exact affine_nmem hqp hK h0 hpu
  obtain ⟨ok, hend⟩ := escapeOff_ok (δ := δ) (A := A) o w u p q f nQ lP dQ lQ
    (ne_of_sub_nmem hwp) hqp' hq1.le hq2.le (ne_of_sub_nmem hDu)
  refine ⟨escapeOffSeg A o (!f) u p q, ok, by simp [escapeOffSeg],
    frames_escapeOffSeg o (!f) u p q hqp', other o, ?_, Or.inl rfl⟩
  rw [hend, hk, cfg2_swap o]
  exact Or.inr ⟨p, _, u, !f, !f, !f, _, u, u, rfl, hp, hL.dest (!f) hqp hq hp, hu,
    ne_add_mul hqp'.symm h0, sub_nmem_comm hDu⟩

/-- A length of `K` read at an offset outside `K`, as a signed move. -/
lemma signed_len {g lam : ℝ} (h : |g| * lam ∈ K) : g * lam ∈ K := by
  rcases abs_choice g with e | e
  · rwa [e] at h
  · rw [e] at h; simpa using K.neg_mem h

/-- **The walk.** Robot `o` is frozen at `w`, leaving colour `f` and owing a move
to `u`; the other robot stands at `p`, at an offset of `K` from `u`, and walks. A
flip in place or a move by a length of `K` keeps it at an offset of `K` from `u`;
the four exits of `WalkR` lead to a flight or a held form. -/
lemma walk_stepR (hL : LengthsR A B K) (o : Fin 2) (u w : ℝ) (f : Colour) (lP : ℝ)
    (hu : B u) (hw : B w) (hwu : w - u ∉ K) {p : ℝ} {c : Colour}
    (hwalk : WalkR A B B K f u w p c) :
    ∀ (nQ : Colour) (dQ lQ : ℝ), B p → p - u ∈ K →
      ProgressR δ A B K o (cfg2 o ⟨w, f, .ew, !f, u, lP⟩ ⟨p, c, .look, nQ, dQ, lQ⟩) := by
  have hwp_of : ∀ {p : ℝ}, p - u ∈ K → w - p ∉ K := fun {p} hp => by
    rw [show w - p = (w - u) + -(p - u) by ring]
    exact add_nmem hwu (K.neg_mem hp)
  have hwu' : w ≠ u := ne_of_sub_nmem hwu
  induction hwalk with
  | fly p hK hn h0 =>
    -- the walker Looks and takes off; the frozen robot lands on `u`: a flight
    intro nQ dQ lQ hp hpu
    have hwp := hwp_of hpu
    have hwp' : w ≠ p := ne_of_sub_nmem hwp
    have hDu : p + (w - p) * lamU A f |w - p| - u ∉ K := by
      rw [show p + (w - p) * lamU A f |w - p| - u = (w - p) * lamU A f |w - p| + (p - u) by ring]
      exact affine_nmem hwp hK h0 hpu
    obtain ⟨ok, hend⟩ := flyOff_ok (δ := δ) (A := A) o w u p f f nQ lP dQ lQ hwp'
      (ne_of_sub_nmem hDu)
    refine ⟨flyOffSeg A o f w u p, ok, by simp [flyOffSeg], frames_flyOffSeg o f w u p hwp',
      other o, ?_, Or.inl rfl⟩
    rw [hend, hn, cfg2_swap o]
    exact Or.inr ⟨p, _, u, !f, !f, !f, _, u, u, rfl, hp, hL.dest f hwp hw hp, hu,
      ne_add_mul hwp'.symm h0, sub_nmem_comm hDu⟩
  | launch p hK hk =>
    -- the walker moves by a fraction of `K`, keeping the frozen robot's new colour
    intro nQ dQ lQ hp hpu
    have hwp := hwp_of hpu
    have hwp' : w ≠ p := ne_of_sub_nmem hwp
    have h0 := hL.keep_ne_zero hwp' hw hp hk
    have h1 := hL.keep_ne_one hwp' hw hp hk
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) o w u p f (!f) nQ lP dQ lQ hwp' h1
    rw [hk] at end1
    refine ProgressR.prepend _ ok1 (frames_cycleU _ _ _ _ hwp') ?_
    rw [end1]
    have huD : u - (p + (w - p) * lamU A (!f) |w - p|) ∉ K := by
      rw [show u - (p + (w - p) * lamU A (!f) |w - p|) =
        (w - p) * (-lamU A (!f) |w - p|) + -(p - u) by ring]
      exact affine_nmem hwp (K.neg_mem hK) (neg_ne_zero.mpr h0) (K.neg_mem hpu)
    exact held_plus_stepR hL o w u _ f (!f) lP _ _ hw hu (hL.dest (!f) hwp hw hp)
      (hL.cycle (!f) hw hp hwp h1) huD hwu'.symm
  | hold p c hK hn h0 h2 h1 hr =>
    -- the walker moves by a fraction of `K` in `(0, 2)` and ends with colour `f`:
    -- its keep-run towards the frozen robot does not come back to `u` modulo `K`
    intro nQ dQ lQ hp hpu
    have hwp := hwp_of hpu
    have hwp' : w ≠ p := ne_of_sub_nmem hwp
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) o w u p f c nQ lP dQ lQ hwp' h1
    rw [hn] at end1
    refine ProgressR.prepend _ ok1 (frames_cycleU _ _ _ _ hwp') ?_
    rw [end1]
    have hD : B (p + (w - p) * lamU A c |w - p|) := hL.dest c hwp hw hp
    have hwD : w - (p + (w - p) * lamU A c |w - p|) ∉ K := hL.cycle c hw hp hwp h1
    refine held_minus_stepR hL o w u _ f f lP _ _ hw hu hD hwD ?_
    set s := lamU A c |w - p|
    obtain ⟨w', hrun⟩ := hL.keepRun f (ne_of_sub_nmem hwD) hw hD
    obtain ⟨hb', hww'⟩ := hL.keepRun_nmem hrun hw hD hwD
    obtain ⟨T, hT, hT1, m, hm, he⟩ := hL.keepRun_factor hrun hw hr hD hwD
    obtain ⟨R, hR, hR1, m₂, hm₂, he₂⟩ := hL.move_factor (κ := f) hw hb' hww' hr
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
    have h1s : 1 - s ∈ K := K.sub_mem K.one_mem hK
    have hm' : m - (p - u) * (1 - s) * T ∈ K := K.sub_mem hm (K.mul_mem (K.mul_mem hpu h1s) hT)
    refine ⟨w', hrun, ?_, ?_⟩
    · rw [show u - w' = (w - u) * ((1 - s) * T - 1) + (m - (p - u) * (1 - s) * T) by
        linear_combination he]
      exact key _ (K.mul_mem h1s hT) hk1 _ hm'
    · rw [show u - (w' + (w - w') * lamU A f |w - w'|) =
        (w - u) * ((1 - s) * T * R - 1) + ((m - (p - u) * (1 - s) * T) * R + m₂) by
        linear_combination he₂ + R * he]
      exact key _ (K.mul_mem (K.mul_mem h1s hT) hR) hk2 _ (K.add_mem (K.mul_mem hm' hR) hm₂)
  | escape p q hqB hq hqp hk hK =>
    -- the frozen robot takes off; the walker reads it in flight and takes off first
    intro nQ dQ lQ hp hpu
    obtain ⟨hq1, hq2⟩ := between_of_mul_neg hq
    exact escape_stepR hL o u w f lP hu hw hwu nQ dQ lQ hp hpu hqB hq1 hq2 hqp hk hK
  | step p c hcont _ ih =>
    intro nQ dQ lQ hp hpu
    have hwp := hwp_of hpu
    have hwp' : w ≠ p := ne_of_sub_nmem hwp
    have h1 : lamU A c |w - p| ≠ 1 := by
      rcases hcont with h | ⟨-, h⟩
      · exact fun h1 => h (h1 ▸ K.one_mem)
      · rw [h]; exact zero_ne_one
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) o w u p f c nQ lP dQ lQ hwp' h1
    refine ProgressR.prepend _ ok1 (frames_cycleU _ _ _ _ hwp') ?_
    rw [end1]
    refine ih _ _ _ (hL.dest c hwp hw hp) ?_
    rw [show p + (w - p) * lamU A c |w - p| - u = (p - u) + (w - p) * lamU A c |w - p| by ring]
    refine K.add_mem hpu ?_
    rcases hcont with h | ⟨-, h⟩
    · rcases hL.entry c hw hp hwp with h' | h'
      · exact absurd h' h
      · exact signed_len h'
    · rw [h, mul_zero]; exact K.zero_mem

/-- The frozen robot owes no move: the idle robot of its colour runs its keep-run.
If that run ends by heading for the frozen robot, the frozen robot's colour flips
in place somewhere (the record of `HeldR`), so, after the handover, the robot
standing on the point walks (`walk_stepR`). -/
lemma held_sminus_stepR (hL : LengthsR A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour)
    (lP dQ lQ : ℝ) (hu : B u) (hw : B w) (huw : u - w ∉ K)
    (hrec : ∃ a b, B a ∧ B b ∧ a - b ∉ K ∧ ncU A f |a - b| = !f ∧ lamU A f |a - b| = 0) :
    ProgressR δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) := by
  obtain ⟨w', hrun⟩ := hL.keepRun f (ne_of_sub_nmem huw) hu hw
  obtain ⟨hbw', huwK⟩ := hL.keepRun_nmem hrun hu hw huw
  obtain ⟨l1, n1, d1, l1', ok1, end1, huw', hw', hn', fr1⟩ :=
    keepRunR_seg (δ := δ) hL i f u hrun f u lP hu nQ dQ lQ huw hw
  refine ProgressR.prepend l1 ok1 fr1 ?_
  rw [end1]
  by_cases h1 : lamU A f |u - w'| = 1
  · -- it heads for the frozen robot, which stays: after the handover, the robot
    -- standing on `u` walks
    obtain ⟨a, b, ha, hb, hab, hna, hla⟩ := hrec
    obtain ⟨ok2, end2⟩ := finalU_ok (δ := δ) (A := A) i u u w' f f n1 lP d1 l1' huw' huw'
    have hD : w' + (u - w') * 1 = u := by ring
    rw [hn', h1, hD] at end2
    replace end2 := end2.trans (cfg2_swap i _ _)
    refine ProgressR.prepend_other _ ok2 (frames_finalU i f u u w' huw') (by simp [finalU]) ?_
    rw [end2]
    exact walk_stepR hL (other i) u w' f l1' hu hw' (sub_nmem_comm huwK)
      (hL.walk f hu hw' ha hb huwK hab hn' h1 hna hla) (!f) u u hu
      (by rw [sub_self]; exact K.zero_mem)
  obtain ⟨ok2, held2⟩ := handoverR (δ := δ) (A := A) (B := B) (K := K) i u u w' f f n1 lP d1
    l1' hu huwK hu hw' (hL.dest f huwK hu hw') hn' (sub_nmem_comm huwK)
    (sub_nmem_comm (hL.cycle f hu hw' huwK h1)) (fun h => absurd h (bool_not_ne f))
  exact ⟨finalU i f u u w', ok2, by simp [finalU], frames_finalU i f u u w' huw', other i,
    Or.inl held2, Or.inl rfl⟩

lemma held_s_stepR (hL : LengthsR A B K) (i : Fin 2) (u w : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ)
    (hu : B u) (hw : B w) (huw : u - w ∉ K)
    (hrec : ∃ a b, B a ∧ B b ∧ a - b ∉ K ∧ ncU A f |a - b| = !f ∧ lamU A f |a - b| = 0) :
    ProgressR δ A B K i (cfg2 i ⟨u, f, .ew, !f, u, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩) := by
  have huw' : u ≠ w := ne_of_sub_nmem huw
  have hDb := hL.dest (!f) huw hu hw
  by_cases hk : ncU A (!f) |u - w| = !f
  · -- it keeps its colour and takes off; the frozen robot lands where it stands
    have h0 := hL.keep_ne_zero huw' hu hw hk
    have huD := hL.cycle (!f) hu hw huw (hL.keep_ne_one huw' hu hw hk)
    obtain ⟨ok, hend⟩ := keepOff_ok (δ := δ) (A := A) i u w f (!f) nQ lP dQ lQ huw'
    refine ⟨keepOffSeg i (!f) u w _, ok, by simp [keepOffSeg],
      frames_keepOffSeg i (!f) u w _ huw', other i, ?_, Or.inl rfl⟩
    rw [hend, hk, cfg2_swap i]
    exact Or.inr ⟨w, _, u, !f, !f, !f, _, u, u, rfl, hw, hDb, hu, ne_add_mul huw'.symm h0, huD⟩
  have hn : ncU A (!f) |u - w| = !(!f) := bool_eq_not_of_ne hk
  by_cases h1 : lamU A (!f) |u - w| = 1
  · -- it heads for the frozen robot: the handover, then the crossing
    obtain ⟨ok1, end1⟩ := finalU_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw' huw'
    have hD : w + (u - w) * 1 = u := by ring
    rw [hn, h1, hD] at end1
    replace end1 := end1.trans (cfg2_swap i _ _)
    obtain ⟨l2, ok2, m2, fr2, live2⟩ := crossing_stepR (δ := δ) hL (other i) w u (!f) (!f)
      lQ u u hw hu (sub_nmem_comm huw) (by rw [abs_sub_comm]; exact hn)
      (by rw [abs_sub_comm]; exact h1)
    refine ⟨finalU i (!f) u u w ++ l2, ?_, List.mem_append_left _ (by simp [finalU]),
      frames_append' (frames_finalU i (!f) u u w huw') fr2, other (other i), ?_,
      Or.inr (List.mem_append_right _ m2)⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact live2
  have huD := hL.cycle (!f) hu hw huw h1
  by_cases hh : lamU A (!f) |u - w| = 1 / 2
  · -- it halves alone, back to the colour the frozen robot is leaving
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u u w f (!f) nQ lP dQ lQ huw' h1
    rw [hn, Bool.not_not] at end1
    refine ProgressR.prepend _ ok1 (frames_cycleU _ _ _ _ huw') ?_
    rw [end1]
    exact held_sminus_stepR hL i u _ f f _ _ _ hu hDb huD hrec
  · -- the handover: the two destinations differ by an offset outside `K`
    have hsym : w + (u - w) * lamU A (!f) |u - w| - (u + (w - u) * lamU A (!f) |w - u|) ∉ K := by
      rcases hL.sym (!f) hw hu (sub_nmem_comm huw) with h | h
      · rw [abs_sub_comm] at h; exact absurd h hh
      · rw [abs_sub_comm w u] at h ⊢
        rwa [show w + (u - w) * lamU A (!f) |u - w| - (u + (w - u) * lamU A (!f) |u - w|) =
          (w - u) * (1 - 2 * lamU A (!f) |u - w|) by ring]
    have hstop : KeepRun A (!f) w u u := KeepRun.stop u (by rw [abs_sub_comm]; exact hk)
    obtain ⟨ok, held⟩ := handoverR (δ := δ) (A := A) (B := B) (K := K) i u u w f (!f) nQ lP
      dQ lQ hu huw hu hw hDb hn (sub_nmem_comm huw) (sub_nmem_comm huD)
      (fun _ _ => ⟨u, hstop, sub_nmem_comm huD, hsym⟩)
    exact ⟨finalU i (!f) u u w, ok, by simp [finalU], frames_finalU i (!f) u u w huw', other i,
      Or.inl held, Or.inl rfl⟩

/-! ## The adversary -/

lemma live_stepR (hL : LengthsR A B K) (i : Fin 2) (c : Config) (hc : LiveR A B K i c) :
    ProgressR δ A B K i c := by
  rcases hc with ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, rfl, hu, hv, hw, huw, hvw, hcond, hrec⟩ |
    ⟨a, l, x, k, nZ, nX, dZ, dX, lX, rfl, ha, hl, hx, hal, hxl⟩
  · obtain rfl | rfl := Bool.eq_or_eq_not κ f
    · by_cases hvu : v = u
      · subst hvu
        exact held_sminus_stepR hL i v w κ nQ lP dQ lQ hv hw huw (hrec rfl)
      · exact held_minus_stepR hL i u v w κ nQ lP dQ lQ hu hv hw huw (hcond rfl hvu)
    · by_cases hvu : v = u
      · subst hvu
        exact held_s_stepR hL i v w f nQ lP dQ lQ hv hw huw (hrec rfl)
      · exact held_plus_stepR hL i u v w f nQ lP dQ lQ hu hv hw huw hvw hvu
  · exact flying_stepR hL i a l x k nZ nX dZ dX lX ha hl hx hal hxl

lemma live_stepsR (hL : LengthsR A B K) (c : Config) (hc : ∃ i, LiveR A B K i c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, LiveR A B K i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, m1, fr1, j, live1, hj⟩ := live_stepR (δ := δ) hL i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨j, live1⟩, m1, fr1⟩
  · by_cases hm : (other i, Event.em) ∈ l1
    · exact ⟨l1, ok1, ⟨j, live1⟩, hm, fr1⟩
    · obtain rfl : j = other i := hj.resolve_right hm
      obtain ⟨l2, ok2, m2, fr2, j2, live2, -⟩ := live_stepR (δ := δ) hL (other i) _ live1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩, List.mem_append_right _ m2,
        frames_append' fr1 fr2⟩
      rw [segEnd_append]; exact live2

/-! ## The start -/

lemma start_liveR (hL : LengthsR A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (hb0 : B 0)
    (hbd : B d) (hdK : d ∉ K) (hnh : ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)) :
    ∃ pre : Seg, SegOK δ A (startAt κ d) pre ∧ (∀ e ∈ pre, UnitFrame (fun _ => 1) e) ∧
      ∃ i, LiveR A B K i (segEnd A (startAt κ d) pre) := by
  have h0d : (0 : ℝ) ≠ d := hd.ne
  have hx : |d - 0| = d := by rw [sub_zero, abs_of_pos hd]
  have hx' : |(0 : ℝ) - d| = d := by rw [zero_sub, abs_neg, abs_of_pos hd]
  have hd0K : d - 0 ∉ K := by rwa [sub_zero]
  have h0dK : 0 - d ∉ K := sub_nmem_comm hd0K
  have hbD : B (d * lamU A κ d) := by
    have h := hL.dest κ hd0K hbd hb0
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
      have h := hL.keep_ne_zero hd.ne' hbd hb0 (by rw [hx]; exact hk); rwa [hx] at h
    have h1 : lamU A κ d ≠ 1 := by
      have h := hL.keep_ne_one hd.ne' hbd hb0 (by rw [hx]; exact hk); rwa [hx] at h
    have hres : d - d * lamU A κ d ∉ K := by
      have h := hL.res κ hbd hb0 hd0K (by rw [hx]; exact h1)
      rwa [hx, show (d - 0) * (1 - lamU A κ d) = d - d * lamU A κ d by ring] at h
    obtain ⟨ok2, end2⟩ := launch_self_ok (δ := δ) (A := A) 0 d 0 (d * lamU A κ d) κ κ κ
      (ncU A κ d) d d 0 hd.ne'
    refine ⟨_ ++ launchSeg 0 (d * lamU A κ d), ?_, frames_append' hfr (frames_launchSeg _ _),
      0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show LiveR A B K 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend, end2, hk]
      refine Or.inr ⟨0, _, d, κ, κ, κ, _, d, d, rfl, hb0, hbD, hbd, fun h => h0 ?_, hres⟩
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' hd.ne'
      · exact h'
  have hn : ncU A κ d = !κ := bool_eq_not_of_ne hk
  rw [hn] at hend
  by_cases h1 : lamU A κ d = 1
  · -- robot `0` heads for robot `1`: the crossing
    rw [h1, mul_one] at hend
    obtain ⟨l2, ok2, -, fr2, live2⟩ := crossing_stepR (δ := δ) hL 0 0 d κ κ 0 d d hb0 hbd
      h0dK (by rw [hx']; exact hn) (by rw [hx']; exact h1)
    refine ⟨_ ++ l2, ?_, frames_append' hfr fr2, other 0, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · show LiveR A B K (other 0) (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend]; exact live2
  have hh : lamU A κ d ≠ 1 / 2 := fun hh => hnh ⟨hn, hh⟩
  have hres : d - d * lamU A κ d ∉ K := by
    have h := hL.res κ hbd hb0 hd0K (by rw [hx]; exact h1)
    rwa [hx, show (d - 0) * (1 - lamU A κ d) = d - d * lamU A κ d by ring] at h
  have hsym : d * lamU A κ d - (d + (0 - d) * lamU A κ |0 - d|) ∉ K := by
    rcases hL.sym κ hb0 hbd h0dK with h | h
    · rw [hx'] at h; exact absurd h hh
    · rw [hx'] at h ⊢
      rwa [show d * lamU A κ d - (d + (0 - d) * lamU A κ d) =
        (0 - d) * (1 - 2 * lamU A κ d) by ring]
  refine ⟨_, ok, hfr, 0, ?_⟩
  show LiveR A B K 0 (segEnd A (cfg2 0 _ _) _)
  rw [hend]
  refine Or.inl ⟨0, _, d, κ, κ, κ, 0, d, d, rfl, hb0, hbD, hbd, h0dK, sub_nmem_comm hres,
    fun _ _ => ⟨d, KeepRun.stop d (by rw [hx', hn]; exact bool_not_ne κ), sub_nmem_comm hres,
      hsym⟩, fun h => ⟨d, 0, hbd, hb0, hd0K, by rw [hx]; exact hn, ?_⟩⟩
  rw [hx]
  rcases mul_eq_zero.1 h with h' | h'
  · exact absurd h' hd.ne'
  · exact h'

lemma start_halveR (_hL : LengthsR A B K) (κ : Colour) {d : ℝ} (hd : 0 < d) (_hb0 : B 0)
    (hbd : B d) (hbm : B (d / 2)) (hb3 : B (3 * d / 4)) (hdK : d ∉ K) (h1 : ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
    (h2 : ncU A (!κ) (d / 2) = !(!κ) ∧ lamU A (!κ) (d / 2) = 1 / 2)
    (h3 : ncU A κ (d / 4) = !κ ∧ lamU A κ (d / 4) = 1 / 2) :
    ∃ pre : Seg, SegOK δ A (startAt κ d) pre ∧ (∀ e ∈ pre, UnitFrame (fun _ => 1) e) ∧
      ∃ i, LiveR A B K i (segEnd A (startAt κ d) pre) := by
  have hx : |d - 0| = d := by rw [sub_zero, abs_of_pos hd]
  have hst : startAt κ d = cfg2 1 ⟨d, κ, .look, κ, d, d⟩ ⟨0, κ, .look, κ, 0, 0⟩ :=
    cfg2_swap 0 _ _
  have hdm : d ≠ d / 2 := by intro h; linarith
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
  rw [hy, h2.1, h2.2, Bool.not_not,
    show d / 2 + (d - d / 2) * (1 / 2 : ℝ) = 3 * d / 4 by ring] at endC
  have hq : ∀ (q : ℚ), q ≠ 0 → ∀ y : ℝ, y = (q : ℝ) * d → y ∉ K := by
    intro q hq y hy'
    rw [hy']
    exact rat_mul_nmem hdK q hq
  have hd4 : |d - 3 * d / 4| = d / 4 := by
    rw [show d - 3 * d / 4 = d / 4 by ring, abs_of_pos (by linarith)]
  refine ⟨formSeg A 1 κ d 0 ++ cycleU A (other 1) (!κ) d (d / 2), ?_,
    frames_append' hfrF (frames_cycleU _ _ _ _ hdm), 1, ?_⟩
  · rw [hst, SegOK_append, endF]; exact ⟨okF, okC⟩
  · rw [hst, segEnd_append, endF, endC]
    refine Or.inl ⟨d, d / 2, 3 * d / 4, κ, κ, κ, d, 3 * d / 4, 3 * d / 4, rfl, hbd, hbm, hb3,
      hq (1 / 4) (by norm_num) _ (by push_cast; ring),
      hq (-1 / 4) (by norm_num) _ (by push_cast; ring), fun _ _ => ?_, fun h => ?_⟩
    · have hstop : KeepRun A κ d (3 * d / 4) (3 * d / 4) :=
        KeepRun.stop _ (by rw [hd4, h3.1]; exact bool_not_ne κ)
      refine ⟨3 * d / 4, hstop, hq (-1 / 4) (by norm_num) _ (by push_cast; ring), ?_⟩
      rw [hd4, h3.2]
      exact hq (-3 / 8) (by norm_num) _ (by push_cast; ring)
    · exact absurd h (by intro h'; linarith)

/-! ## The theorems -/

/-- The adversary from a start: some distance outside `K` between points of `B`,
which is closed under halving and the like. -/
theorem no_rendezvous_of_lengthsR' (h0 : B 0) (hstart : ∃ d, 0 < d ∧ d ∉ K ∧ B d)
    (hscale : ∀ d, B d → B (d / 2) ∧ B (d / 4) ∧ B (3 * d / 4)) (hL : LengthsR A B K) :
    ¬ SolvesRendezvousUnitOne δ A := by
  obtain ⟨d0, hd0', hd0K, hbd0⟩ := hstart
  have run : ∀ (κ : Colour) (d : ℝ), 0 < d → ∀ pre : Seg, SegOK δ A (startAt κ d) pre →
      (∀ e ∈ pre, UnitFrame (fun _ => 1) e) →
      (∃ i, LiveR A B K i (segEnd A (startAt κ d) pre)) → ¬ SolvesRendezvousUnitOne δ A :=
    fun κ d hd pre ok fr live =>
      not_unitOne_of_steps_pre (fun c => ∃ i, LiveR A B K i c) _ (initial_startAt κ hd) pre ok
        fr live (live_stepsR hL)
  by_cases hS : ∃ d κ, 0 < d ∧ B d ∧ d ∉ K ∧ ¬ (ncU A κ d = !κ ∧ lamU A κ d = 1 / 2)
  · obtain ⟨d, κ, hd, hbd, hdK, hnh⟩ := hS
    obtain ⟨pre, ok, fr, live⟩ := start_liveR (δ := δ) hL κ hd h0 hbd hdK hnh
    exact run κ d hd pre ok fr live
  · push_neg at hS
    have h2 : d0 / 2 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 2) (by norm_num)
      rwa [show ((1 / 2 : ℚ) : ℝ) * d0 = d0 / 2 by push_cast; ring] at this
    have h4 : d0 / 4 ∉ K := by
      have := rat_mul_nmem hd0K (1 / 4) (by norm_num)
      rwa [show ((1 / 4 : ℚ) : ℝ) * d0 = d0 / 4 by push_cast; ring] at this
    obtain ⟨hb2, hb4, hb34⟩ := hscale d0 hbd0
    obtain ⟨pre, ok, fr, live⟩ := start_halveR (δ := δ) hL false hd0' h0 hbd0 hb2 hb34 hd0K
      (hS d0 false hd0' hbd0 hd0K) (hS (d0 / 2) (!false) (by linarith) hb2 h2)
      (hS (d0 / 4) false (by linarith) hb4 h4)
    exact run false d0 hd0' pre ok fr live

/-- The same with a convex set of positions containing `[0, X]`. -/
theorem no_rendezvous_of_lengthsR (hX : 0 < X) (h0 : B 0) (hXB : B X)
    (hbet : ∀ {a b p : ℝ}, B a → B b → min a b ≤ p → p ≤ max a b → B p)
    (hL : LengthsR A B K) : ¬ SolvesRendezvousUnitOne δ A := by
  have hB : ∀ d, 0 ≤ d → d ≤ X → B d := fun d h1 h2 =>
    hbet h0 hXB (by rw [min_eq_left hX.le]; exact h1) (by rw [max_eq_right hX.le]; exact h2)
  obtain ⟨d0, hd0, hd0K⟩ : ∃ d, d ∈ Set.Ioo 0 X ∧ d ∉ K := by
    by_contra h
    push_neg at h
    have hc := hL.count.mono (fun d hd => h d hd)
    rw [Cardinal.Real.Ioo_countable_iff] at hc
    linarith
  refine no_rendezvous_of_lengthsR' h0 ⟨d0, hd0.1, hd0K, hB d0 hd0.1.le hd0.2.le⟩ ?_ hL
  intro d hd
  rcases le_total 0 d with h | h
  · have hb : ∀ q, 0 ≤ q → q ≤ d → B q := fun q h1 h2 =>
      hbet h0 hd (by rw [min_eq_left h]; exact h1) (by rw [max_eq_right h]; exact h2)
    exact ⟨hb _ (by linarith) (by linarith), hb _ (by linarith) (by linarith),
      hb _ (by linarith) (by linarith)⟩
  · have hb : ∀ q, d ≤ q → q ≤ 0 → B q := fun q h1 h2 =>
      hbet h0 hd (by rw [min_eq_right h]; exact h1) (by rw [max_eq_left h]; exact h2)
    exact ⟨hb _ (by linarith) (by linarith), hb _ (by linarith) (by linarith),
      hb _ (by linarith) (by linarith)⟩

/-! ## Entries from a countable field -/

lemma glam_of_entryR {g lam : ℝ} (h : lam ∈ K ∨ |g| * lam ∈ K) : lam ∈ K ∨ g * lam ∈ K := by
  rcases h with h | h
  · exact Or.inl h
  · right
    rcases abs_choice g with hg | hg
    · rwa [hg] at h
    · rw [hg] at h
      simpa using K.neg_mem h

lemma res_of_entryR {g lam : ℝ} (hg : g ∉ K) (h : lam ∈ K ∨ |g| * lam ∈ K) (h1 : lam ≠ 1) :
    g * (1 - lam) ∉ K :=
  res_of_entry hg (by
    rcases h with h | h
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr h)

lemma sym_of_entryR {g lam : ℝ} (hg : g ∉ K) (h : lam ∈ K ∨ |g| * lam ∈ K) :
    lam = 1 / 2 ∨ g * (1 - 2 * lam) ∉ K := by
  by_cases h1 : lam = 1
  · right
    rw [h1, show g * (1 - 2 * 1) = -g by ring]
    exact neg_nmem hg
  · exact sym_of_entry hg (by
      rcases h with h | h
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr h)

lemma level_of_entryR (hK : (K : Set ℝ).Countable) {P : ℝ → Prop} {κ : Colour} {ℓ : ℝ}
    (hℓ : ℓ ∉ K) (hent : ∀ x, P x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K) :
    {x | P x ∧ x * lamU A κ x = ℓ}.Countable := by
  refine (hK.union (hK.image (fun s => ℓ / s))).mono ?_
  rintro x ⟨hP, h⟩
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  right
  rcases hent x hP hxK with h1 | h2
  · have h0 : lamU A κ x ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at h
      exact hℓ (by rw [← h]; exact K.zero_mem)
    exact ⟨lamU A κ x, h1, by
      show ℓ / lamU A κ x = x
      rw [← h, mul_div_assoc, div_self h0, mul_one]⟩
  · exact absurd (h ▸ h2) hℓ

/-- Where colour `κ` heads for the other robot, the other colour neither stays
nor heads for it: otherwise each colour stays or reaches at that distance, and
synchronous steps keep it for ever (`no_rendezvous_of_stay_or_reach_at`). So a
step-off by `0` or `1` never needs a hypothesis. -/
lemma stepoff_ne_of_solves (hsolve : SolvesRendezvousUnitOne δ A) {x : ℝ} (hx : 0 < x)
    {κ : Colour} (hr : lamU A κ x = 1) : lamU A (!κ) x ≠ 0 ∧ lamU A (!κ) x ≠ 1 := by
  obtain ⟨κ', h0, h1⟩ := (reach_noSR_of_solves hsolve hx).2
  by_cases h : κ' = κ
  · subst h; exact absurd hr h1
  · have : κ' = !κ := by cases κ <;> cases κ' <;> simp_all
    subst this; exact ⟨h0, h1⟩

/-- **Fixed lengths, `ToOther` and stepping off, near zero.** Let `K` be a
countable subfield of `ℝ`, such as `ℚ`. Suppose that, at every distance `x` up
to some `X`, a robot that reads its own colour heads for a point between itself
and the other robot, and that, at every such distance outside `K`, its fraction
`λ(x)` or its length of move `x * λ(x)` lies in `K`. Suppose finally that, if a
colour `κ`, on flipping, stays where it is at some distance outside `K` (up to
`X`), then at every distance `x` outside `K` (up to `X`) where `κ` flips and
heads exactly for the other robot, the other colour moves by a fraction of `K`.
Then the algorithm does not solve rendezvous with a common known unit. (That
fraction is neither `0` nor `1`, by `stepoff_ne_of_solves`.) -/
theorem no_rendezvous_of_field_stepoff_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hent : ∀ κ x, 0 < x → x ≤ X → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hstep : ∀ κ x y, 0 < x → x ≤ X → x ∉ K → 0 < y → y ≤ X → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      lamU A (!κ) x ∈ K) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have hu : ∀ κ {a b : ℝ}, a ≠ b → Box X a → Box X b →
      0 ≤ lamU A κ |a - b| ∧ lamU A κ |a - b| ≤ 1 :=
    fun κ _ _ hab ha hb => hunit κ _ (pos_dist hab) (ha.dist hb)
  have habs : ∀ {a b : ℝ}, a - b ∉ K → |a - b| ∉ K := by
    intro a b h h'
    apply h
    rcases abs_choice (a - b) with e | e
    · rwa [e] at h'
    · rw [e] at h'; simpa using K.neg_mem h'
  have he : ∀ κ {a b : ℝ}, Box X a → Box X b → a - b ∉ K →
      lamU A κ |a - b| ∈ K ∨ |a - b| * lamU A κ |a - b| ∈ K :=
    fun κ _ _ ha hb h => hent κ _ (pos_dist (ne_of_sub_nmem h)) (ha.dist hb) (habs h)
  have hlev : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
      {x | ∃ a b, a ≠ b ∧ Box X a ∧ Box X b ∧ |a - b| = x ∧ x * lamU A κ x = ℓ}.Countable := by
    intro κ ℓ hℓ
    refine (level_of_entryR hK hℓ (P := fun x => 0 < x ∧ x ≤ X)
      (fun x hx hxK => hent κ x hx.1 hx.2 hxK)).mono ?_
    rintro x ⟨a, b, hab, ha, hb, rfl, h⟩
    exact ⟨⟨pos_dist hab, ha.dist hb⟩, h⟩
  have hbet : ∀ {a b p : ℝ}, Box X a → Box X b → min a b ≤ p → p ≤ max a b → Box X p :=
    fun ha hb h1 h2 => Box.of_between ha hb h1 h2
  refine no_rendezvous_of_lengthsR (B := Box X) (K := K) hX ⟨le_rfl, hX.le⟩ ⟨hX.le, le_rfl⟩ hbet
    ⟨pick_of_between hbet hK hlev,
      fun κ {_ _} huw hu' hw => hw.combo hu' (hu κ (ne_of_sub_nmem huw) hu' hw).1
        (hu κ (ne_of_sub_nmem huw) hu' hw).2,
      hK, hlev,
      fun κ {_ _} ha hb h h1 => res_of_entryR h (he κ ha hb h) h1,
      fun κ {_ _} ha hb h => sym_of_entryR h (he κ ha hb h), he,
      fun κ {a b c d} ha hb hc hd hab hcd hn hr hn' hs => ?_,
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ⟩ hsolve
  · have hab' := ne_of_sub_nmem hab
    have hK' := hstep κ _ _ (pos_dist hab') (ha.dist hb) (habs hab)
      (pos_dist (ne_of_sub_nmem hcd)) (hc.dist hd) (habs hcd) hn hr hn' hs
    have hu1 := hu (!κ) hab' ha hb
    obtain ⟨h0, h1⟩ := stepoff_ne_of_solves hsolve (pos_dist hab') hr
    refine walkR_of_stepOff ⟨hK', fun _ => ?_⟩
    exact ⟨lt_of_le_of_ne hu1.1 (Ne.symm h0), by linarith [hu1.2], h1,
      fun {a b} ha hb hab _ => ⟨(hu κ (ne_of_sub_nmem hab) ha hb).1,
        by linarith [(hu κ (ne_of_sub_nmem hab) ha hb).2]⟩⟩

lemma abs_sub_nmem {a b : ℝ} (h : a - b ∉ K) : |a - b| ∉ K := by
  intro h'
  apply h
  rcases abs_choice (a - b) with e | e
  · rwa [e] at h'
  · rw [e] at h'; simpa using K.neg_mem h'

/-- **Fixed lengths, `ToOther` and the walk.** Let `K` be a countable subfield of
`ℝ`. Suppose that, at every distance outside `K`, a robot that reads its own
colour moves by a fraction `λ(x)` of `K` or by a length `x * λ(x)` of `K`.
Suppose finally that, if a colour `κ`, on flipping, stays where it is at some
distance outside `K`, then at every distance `x` outside `K` where `κ` flips and
heads exactly for the other robot, the walk of a robot of colour `!κ` that reads,
from distance `x`, a robot frozen while it leaves `κ` ends in one of the four
ways of `WalkR`. Then the algorithm does not solve rendezvous with a common
known unit. A step-off by a fraction is a walk of one step, so this contains
`no_rendezvous_of_field_stepoff`. -/
theorem no_rendezvous_of_field_walk (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hwalk : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      WalkR A (fun _ => True) (fun _ => True) K κ 0 x 0 (!κ)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have he : ∀ κ {a b : ℝ}, a - b ∉ K →
      lamU A κ |a - b| ∈ K ∨ |a - b| * lamU A κ |a - b| ∈ K :=
    fun κ _ _ h => hent κ _ (pos_dist (ne_of_sub_nmem h)) (abs_sub_nmem h)
  have hlev : ∀ (κ : Colour) (ℓ : ℝ), ℓ ∉ K →
      {x | ∃ a b, a ≠ b ∧ True ∧ True ∧ |a - b| = x ∧ x * lamU A κ x = ℓ}.Countable := by
    intro κ ℓ hℓ
    refine (level_of_entryR hK hℓ (P := fun x => 0 < x) (fun x hx hxK => hent κ x hx hxK)).mono ?_
    rintro x ⟨a, b, hab, -, -, rfl, h⟩
    exact ⟨pos_dist hab, h⟩
  have hbet : ∀ {a b p : ℝ}, True → True → min a b ≤ p → p ≤ max a b → True :=
    fun _ _ _ _ => trivial
  exact no_rendezvous_of_lengthsR (B := fun _ => True) (K := K) (X := 1) one_pos trivial trivial
    hbet
    ⟨pick_of_between hbet hK hlev, fun _ {_ _} _ _ _ => trivial, hK, hlev,
      fun κ {_ _} _ _ h h1 => res_of_entryR h (he κ h) h1,
      fun κ {_ _} _ _ h => sym_of_entryR h (he κ h), fun κ {_ _} _ _ h => he κ h,
      fun κ {a b c d} _ _ _ _ hab hcd hn hr hn' hs =>
        (hwalk κ _ _ (pos_dist (ne_of_sub_nmem hab)) (abs_sub_nmem hab)
          (pos_dist (ne_of_sub_nmem hcd)) (abs_sub_nmem hcd) hn hr hn' hs).of_dist rfl
          (fun _ _ => ⟨trivial, trivial⟩),
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ⟩ hsolve

theorem no_rendezvous_fixedUnit_of_field_walk (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hwalk : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      WalkR A (fun _ => True) (fun _ => True) K κ 0 x 0 (!κ)) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_walk hK hent hwalk h.unitOne

/-- **Fixed lengths, `ToOther`, stepping off or escaping, at every distance.**
Let `K` be a countable subfield of `ℝ`. Suppose that, at every distance `x`
outside `K`, a robot that reads its own colour moves by a fraction `λ(x)` of `K`
or by a length `x * λ(x)` of `K`. Suppose finally that, if a colour `κ`, on
flipping, stays where it is at some distance outside `K`, then at every distance
`x` outside `K` where `κ` flips and heads exactly for the other robot, either the
other colour moves by a fraction `s` of `K` (and, if it flips, `0 < s < 2` and
the fractions of `K` that `κ` uses at distances outside `K` lie in `[0, 2]`), or
it keeps its colour, with a fraction of `K`, at some distance `z < x` outside `K`.
Then the algorithm does not solve rendezvous with a common known unit. In the
second case the walk escapes at once: the frozen robot takes off, and the robot
of the other colour reads it in flight at distance `z`. -/
theorem no_rendezvous_of_field_escape (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hstep : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      (lamU A (!κ) x ∈ K ∧ (ncU A (!κ) x = κ →
        0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧
        ∀ z, 0 < z → z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2)) ∨
      ∃ z, 0 < z ∧ z < x ∧ z ∉ K ∧ ncU A (!κ) z = !κ ∧ lamU A (!κ) z ∈ K) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  refine no_rendezvous_of_field_walk hK hent (fun κ x y hx hxK hy hyK hn hr hn' hs => ?_) hsolve
  rcases hstep κ x y hx hxK hy hyK hn hr hn' hs with ⟨hK', hfl⟩ | ⟨z, hz0, hzx, hzK, hk, hl⟩
  · refine walkR_of_stepOff (a := 0) (b := x) ?_
    rw [zero_sub, abs_neg, abs_of_pos hx]
    refine ⟨hK', fun hf => ?_⟩
    obtain ⟨h0, h2, hr2⟩ := hfl hf
    exact ⟨h0, h2, (stepoff_ne_of_solves hsolve hx hr).2,
      fun {a b} _ _ hab => hr2 _ (pos_dist (ne_of_sub_nmem hab)) (abs_sub_nmem hab)⟩
  · have hz : |z - 0| = z := by rw [sub_zero, abs_of_pos hz0]
    refine WalkR.escape 0 z trivial ?_ (by rwa [sub_zero]) (by rw [hz]; exact hk) (by rw [hz]; exact hl)
    rw [sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) hz0

theorem no_rendezvous_fixedUnit_of_field_escape (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hstep : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      (lamU A (!κ) x ∈ K ∧ (ncU A (!κ) x = κ →
        0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧
        ∀ z, 0 < z → z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2)) ∨
      ∃ z, 0 < z ∧ z < x ∧ z ∉ K ∧ ncU A (!κ) z = !κ ∧ lamU A (!κ) z ∈ K) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_escape hK hent hstep h.unitOne

/-- **Fixed lengths, `ToOther` and stepping off, at every distance.** Let `K` be
a countable subfield of `ℝ`. Suppose that, at every distance `x` outside `K`, a
robot that reads its own colour moves by a fraction `λ(x)` of `K` or by a length
`x * λ(x)` of `K`. Suppose finally that, if a colour `κ`, on flipping, stays where
it is at some distance outside `K`, then at every distance `x` outside `K` where
`κ` flips and heads exactly for the other robot, the other colour moves by a
fraction `s` of `K`; and, if it flips, `0 < s < 2` and the fractions of `K` that
`κ` uses at distances outside `K` lie in `[0, 2]`. Then the algorithm does not
solve rendezvous with a common known unit. (`s ≠ 1` comes from
`stepoff_ne_of_solves`.) The first case of `no_rendezvous_of_field_escape`. -/
theorem no_rendezvous_of_field_stepoff (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hstep : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      lamU A (!κ) x ∈ K ∧ (ncU A (!κ) x = κ →
        0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧
        ∀ z, 0 < z → z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2)) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_field_escape hK hent
    fun κ x y hx hxK hy hyK hn hr hn' hs => Or.inl (hstep κ x y hx hxK hy hyK hn hr hn' hs)

/-- **Fixed lengths and `ToOther`, near zero.** As
`no_rendezvous_of_field_stepoff_near`, when no colour, on flipping, heads exactly
for the other robot at one distance outside `K` and stays where it is at another
(up to `X`): no step-off is ever needed. -/
theorem no_rendezvous_of_field_reach_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hent : ∀ κ x, 0 < x → x ≤ X → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hnostay : ∀ κ x y, 0 < x → x ≤ X → x ∉ K → 0 < y → y ≤ X → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_field_stepoff_near hX hK hunit hent
    fun κ x y hx hxX hxK hy hyX hyK hn hr hn' h0 =>
      absurd h0 (hnostay κ x y hx hxX hxK hy hyX hyK hn hr hn')

/-- **Fixed lengths and `ToOther`, at every distance**, with no
condition on the range of the fractions. It contains
`no_rendezvous_of_field_lengths`. -/
theorem no_rendezvous_of_field_reach (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hnostay : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_field_stepoff hK hent
    fun κ x y hx hxK hy hyK hn hr hn' h0 => absurd h0 (hnostay κ x y hx hxK hy hyK hn hr hn')

/-! ## Rational fractions or lengths, with `ToOther` -/

lemma not_mem_ratField {x : ℝ} : x ∉ ratField ↔ Irrational x := by
  simp [Irrational, RingHom.mem_fieldRange]

/-- **Rational fractions or lengths, with `ToOther`.** At every irrational
distance, a robot that reads its own colour moves by a rational fraction of the
way, possibly `1`, or by a rational length; and no colour, on flipping, heads
exactly for the other robot at one irrational distance and stays where it is at
another. Then the algorithm does not solve rendezvous with a common known unit.
Nothing is assumed at rational distances, nor on the range of the fractions. -/
theorem no_rendezvous_of_rational_reach
    (hent : ∀ κ x, 0 < x → Irrational x →
      (∃ q : ℚ, lamU A κ x = q) ∨ ∃ q : ℚ, x * lamU A κ x = q)
    (hnostay : ∀ κ x y, 0 < x → Irrational x → 0 < y → Irrational y →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_field_reach (K := ratField) ratField_countable
    (fun κ x hx hxK => ?_) (fun κ x y hx hxK hy hyK hn hr hn' =>
      hnostay κ x y hx (not_mem_ratField.1 hxK) hy (not_mem_ratField.1 hyK) hn hr hn')
  rcases hent κ x hx (not_mem_ratField.1 hxK) with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)
  · exact Or.inr (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)

/-- **Quantized moves with `ToOther`.** A robot that reads its own colour stays,
heads for the midpoint, heads for the other robot, or moves towards it by
`2^⌊log₂ x⌋` or half of it, in any combination depending on the colour and the
distance, except that no colour, on flipping, heads for the other robot at one
irrational distance and stays where it is at another. Then the algorithm
fails. -/
theorem no_rendezvous_of_quantized_reach
    (hent : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1 ∨
      x * lamU A κ x = 2 ^ Int.log 2 x ∨ x * lamU A κ x = 2 ^ (Int.log 2 x - 1))
    (hnostay : ∀ κ x y, 0 < x → Irrational x → 0 < y → Irrational y →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_rational_reach (fun κ x hx _ => ?_) hnostay
  · rcases hent κ x hx with h | h | h | h | h
    · exact Or.inl ⟨0, by rw [h]; norm_num⟩
    · exact Or.inl ⟨1 / 2, by rw [h]; norm_num⟩
    · exact Or.inl ⟨1, by rw [h]; norm_num⟩
    · exact Or.inr ⟨2 ^ Int.log 2 x, by rw [h]; push_cast; rfl⟩
    · exact Or.inr ⟨2 ^ (Int.log 2 x - 1), by rw [h]; push_cast; rfl⟩

theorem no_rendezvous_fixedUnit_of_field_reach (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hnostay : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_reach hK hent hnostay h.unitOne

/-- **Rational fractions or lengths, with `ToOther` and stepping off.** As
`no_rendezvous_of_rational_reach`, but a colour may flip both in place and with
`ToOther`, provided the other colour steps off by a rational fraction where it
heads for the other robot (with the conditions of
`no_rendezvous_of_field_stepoff` if it flips). -/
theorem no_rendezvous_of_rational_stepoff
    (hent : ∀ κ x, 0 < x → Irrational x →
      (∃ q : ℚ, lamU A κ x = q) ∨ ∃ q : ℚ, x * lamU A κ x = q)
    (hstep : ∀ κ x y, 0 < x → Irrational x → 0 < y → Irrational y →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      (∃ q : ℚ, lamU A (!κ) x = q) ∧ (ncU A (!κ) x = κ →
        0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧
        ∀ z, 0 < z → Irrational z → (∃ q : ℚ, lamU A κ z = q) →
          0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_field_stepoff (K := ratField) ratField_countable
    (fun κ x hx hxK => ?_) (fun κ x y hx hxK hy hyK hn hr hn' h0 => ?_)
  · rcases hent κ x hx (not_mem_ratField.1 hxK) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)
    · exact Or.inr (RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩)
  · obtain ⟨⟨q, hq⟩, hfl⟩ := hstep κ x y hx (not_mem_ratField.1 hxK) hy
      (not_mem_ratField.1 hyK) hn hr hn' h0
    refine ⟨RingHom.mem_fieldRange.2 ⟨q, hq.symm⟩, fun hf => ?_⟩
    obtain ⟨h0', h2, hr2⟩ := hfl hf
    refine ⟨h0', h2, fun z hz hzK hzm => hr2 z hz (not_mem_ratField.1 hzK) ?_⟩
    obtain ⟨q', hq'⟩ := RingHom.mem_fieldRange.1 hzm
    exact ⟨q', hq'.symm⟩

/-- **Quantized moves with `ToOther` and stepping off.** A robot that reads its
own colour stays, heads for the midpoint, heads for the other robot, or moves
towards it by `2^⌊log₂ x⌋` or half of it, in any combination depending on the
colour and the distance, except that, if a colour flips in place at some
irrational distance, the other colour takes no quantized step (it stays, heads
for the midpoint or heads for the other robot) at every irrational distance where
the first one flips and heads for the other robot. Then the algorithm fails. It
contains `no_rendezvous_of_quantized_reach`. Staying or heading for the other
robot there is refuted by `stepoff_ne_of_solves`, so the other colour in fact
heads for the midpoint. -/
theorem no_rendezvous_of_quantized_stepoff
    (hent : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1 ∨
      x * lamU A κ x = 2 ^ Int.log 2 x ∨ x * lamU A κ x = 2 ^ (Int.log 2 x - 1))
    (hstep : ∀ κ x y, 0 < x → Irrational x → 0 < y → Irrational y →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      lamU A (!κ) x = 0 ∨ lamU A (!κ) x = 1 / 2 ∨ lamU A (!κ) x = 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  refine no_rendezvous_of_rational_stepoff (fun κ x hx _ => ?_)
    (fun κ x y hx hxi hy hyi hn hr hn' h0 => ?_) hsolve
  · rcases hent κ x hx with h | h | h | h | h
    · exact Or.inl ⟨0, by rw [h]; norm_num⟩
    · exact Or.inl ⟨1 / 2, by rw [h]; norm_num⟩
    · exact Or.inl ⟨1, by rw [h]; norm_num⟩
    · exact Or.inr ⟨2 ^ Int.log 2 x, by rw [h]; push_cast; rfl⟩
    · exact Or.inr ⟨2 ^ (Int.log 2 x - 1), by rw [h]; push_cast; rfl⟩
  have hh : lamU A (!κ) x = 1 / 2 := by
    obtain ⟨hs0, hs1⟩ := stepoff_ne_of_solves hsolve hx hr
    rcases hstep κ x y hx hxi hy hyi hn hr hn' h0 with h | h | h
    · exact absurd h hs0
    · exact h
    · exact absurd h hs1
  refine ⟨⟨1 / 2, by rw [hh]; norm_num⟩, fun _ => ⟨by rw [hh]; norm_num, by rw [hh]; norm_num,
    fun z hz hzi ⟨q, hq⟩ => ?_⟩⟩
  -- a rational fraction at an irrational distance is not a quantized length
  have hlen : ∀ k : ℤ, z * lamU A κ z ≠ 2 ^ k := by
    intro k hk
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [hq, Rat.cast_zero, mul_zero] at hk
      have : (0 : ℝ) < 2 ^ k := by positivity
      linarith
    have := Irrational.mul_ratCast hzi hq0
    rw [← hq, hk] at this
    exact this ⟨2 ^ k, by push_cast; rfl⟩
  rcases hent κ z hz with h | h | h | h | h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · exact absurd h (hlen _)
  · exact absurd h (hlen _)

theorem no_rendezvous_fixedUnit_of_field_stepoff (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hstep : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      lamU A (!κ) x ∈ K ∧ (ncU A (!κ) x = κ →
        0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧
        ∀ z, 0 < z → z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2)) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_stepoff hK hent hstep h.unitOne

end

end RegularLights
