import RegularLights.Lattice

/-!
# Fixed units: the dyadic lattice, with rounds of any length

The rounds of `Lattice.lean`, `LatticeHalve.lean` and `LatticeCycles.lean` read
the entries at a bounded number of consecutive distances `d / 2 ^ n`. Some
periodic patterns escape every such bound. This file adds a round whose length
grows with the pattern: the **double relay**.

## The walk

A robot idle at distance `d / 2 ^ t` from a robot frozen in its write window
reads its own colour there, whatever it is. If its entry halves it moves to
distance `d / 2 ^ (t + 1)`; if it stays it only flips; if it reaches it lands on
the frozen robot. Every entry flips, so this *walk* is determined by the pattern
of moves: `Walk M b t c e` says that from colour `b` at distance `d / 2 ^ t` it
ends with colour `c` reaching at distance `d / 2 ^ e`.

## The double relay

Both robots idle with colour `c` at distance `x = d / 2 ^ n`, where `c` halves:

1. both Look and head for the midpoint; robot `0` lands there, robot `1` stays
   frozen in its write window;
2. robot `0` walks down to robot `1`, from colour `!c` at `x / 2`, and lands on
   it, having reached with colour `c` at `d / 2 ^ e`;
3. robot `1` takes off for the midpoint, and robot `0` reads it in flight at
   `d / 2 ^ (e + 1)` if `!c` reaches there, or at `d / 2 ^ e` if `!c` halves
   there: either way it heads for the point at `d / 2 ^ (e + 1)` from where it
   stands, and stays frozen in its write window;
4. robot `1` lands on the midpoint and walks down the same chain, stopping just
   before its last step, idle with colour `c` at `d / 2 ^ e`;
5. robot `0` completes its move.

Both robots end idle with colour `c` at distance `d / 2 ^ (e + 1)`
(`roundDR_ok`). A set of pairs `(c, n)` closed under double relays refutes the
algorithm (`no_rendezvous_of_lattice_relay`), and the patterns `P k` of period
`2 k + 1` have one (`no_rendezvous_of_lattice_Pk`); for `k = 2, …, 5`, windows of
`2 k + 1` scales do not refute them (`proof/lattice_relay.py --family`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Moves and walks -/

/-- The three moves on the lattice: stay, head for the midpoint, head for the
other robot. -/
inductive Mv
  | S | H | O
  deriving DecidableEq

/-- The fraction of the way to the other robot. -/
def lamOf : Mv → ℝ
  | .S => 0
  | .H => 1 / 2
  | .O => 1

/-- `Walk M b t c e`: a robot of colour `b` at distance `d / 2 ^ t` from a frozen
robot, moving as `M` says and flipping at every step, ends by reaching with
colour `c` at distance `d / 2 ^ e`. -/
inductive Walk (M : Colour → ℕ → Mv) : Colour → ℕ → Colour → ℕ → Prop
  | reach {b : Colour} {t : ℕ} : M b t = .O → Walk M b t b t
  | half {b : Colour} {t : ℕ} {c : Colour} {e : ℕ} :
      M b t = .H → Walk M (!b) (t + 1) c e → Walk M b t c e
  | stay {b : Colour} {t : ℕ} {c : Colour} {e : ℕ} :
      M b t = .S → Walk M (!b) t c e → Walk M b t c e

lemma Walk.le {M : Colour → ℕ → Mv} {b : Colour} {t : ℕ} {c : Colour} {e : ℕ}
    (h : Walk M b t c e) : t ≤ e := by
  induction h with
  | reach => exact le_rfl
  | half _ _ ih => omega
  | stay _ _ ih => exact ih

lemma Walk.last {M : Colour → ℕ → Mv} {b : Colour} {t : ℕ} {c : Colour} {e : ℕ}
    (h : Walk M b t c e) : M c e = .O := by
  induction h with
  | reach h => exact h
  | half _ _ ih => exact ih
  | stay _ _ ih => exact ih

/-! ## One cycle next to a frozen robot -/

/-- Robot `i`, idle at `p` with colour `b`, reads colour `b` and position `q` and
moves rigidly to `p'`. -/
def cyc (i : Fin 2) (b : Colour) (q p p' : ℝ) : Seg :=
  [(i, unitLook b q p), (i, .bw), (i, .ew), (i, .bm p'), (i, .em)]

lemma not_gathered_frozen (i : Fin 2) (rP : Robot) {ro : Robot} {q : ℝ} (hq : ro.pos = q)
    (hew : ro.phase = .ew) (hd : ro.dest ≠ q) : ¬ Gathered (cfg2 i rP ro) := by
  rw [gathered_cfg2]
  rintro ⟨h1, -, h3⟩
  unfold Settled at h3
  rw [hew] at h3
  exact hd (by rw [h3, h1, hq])

lemma cyc_ok (i : Fin 2) {b : Colour} {q p : ℝ} {ro : Robot} (hq : ro.pos = q)
    (hew : ro.phase = .ew) (hcol : ro.ncol = !ro.col) (hd : ro.dest ≠ q) (hpq : p ≠ q)
    (n0 : Colour) (d0 l0 : ℝ) :
    SegOK δ A (cfg2 i ⟨p, b, .look, n0, d0, l0⟩ ro)
        (cyc i b q p (p + (q - p) * lamU A b |q - p|)) ∧
      segEnd A (cfg2 i ⟨p, b, .look, n0, d0, l0⟩ ro)
          (cyc i b q p (p + (q - p) * lamU A b |q - p|)) =
        cfg2 i ⟨p + (q - p) * lamU A b |q - p|, ncU A b |q - p|, .look, ncU A b |q - p|,
          p + (q - p) * lamU A b |q - p|, p + (q - p) * lamU A b |q - p|⟩ ro := by
  have hqp : q ≠ p := hpq.symm
  have hrc : ReadableCol ro b := by
    unfold ReadableCol
    rw [hew, hcol]
    cases b <;> cases ro.col <;> simp
  have hrp : ReadablePos ro q := Or.inl hq.symm
  have ng := fun rP => not_gathered_frozen i rP hq hew hd
  refine ⟨?_, ?_⟩
  · simp only [cyc, SegOK_cons, SegOK_nil, exec_cfg2_self, cfg2_self, cfg2_other,
      enabled_unitLook, enabled_bw, enabled_ew, enabled_bm, enabled_em,
      after_unitLook (A := A) p b .look n0 d0 l0 b q hqp, ruleU_self, after_bw_mk, after_ew_mk,
      after_bm_mk, after_em_mk, hrc, hrp, ng, not_false_eq_true, and_true,
      true_and, min_le_right, le_max_right]
    exact sub_ne_zero.2 hqp
  · simp only [cyc, segEnd_cons, segEnd_nil, exec_cfg2_self,
      after_unitLook (A := A) p b .look n0 d0 l0 b q hqp, ruleU_self, after_bw_mk, after_ew_mk,
      after_bm_mk, after_em_mk]

/-! ## Walks next to a frozen robot -/

/-- Every entry flips on the lattice, with the move `M γ n` at `d / 2 ^ n`. -/
def OnLattice (A : Algorithm) (d : ℝ) (M : Colour → ℕ → Mv) : Prop :=
  ∀ (γ : Colour) (n : ℕ), ncU A γ (d / 2 ^ n) = !γ ∧ lamU A γ (d / 2 ^ n) = lamOf (M γ n)

lemma lat_abs {q u s : ℝ} (hu : |u| = 1) (hs : 0 ≤ s) : |q - (q + u * s)| = s := by
  rw [show q - (q + u * s) = -(u * s) by ring, abs_neg, abs_mul, hu, one_mul, abs_of_nonneg hs]

lemma lat_abs' {q u s s' : ℝ} (hu : |u| = 1) (h : s' ≤ s) : |q + u * s - (q + u * s')| = s - s' := by
  rw [show q + u * s - (q + u * s') = u * (s - s') by ring, abs_mul, hu, one_mul,
    abs_of_nonneg (by linarith)]

lemma lat_ne {q u s s' : ℝ} (hu : |u| = 1) (h : s ≠ s') : q + u * s ≠ q + u * s' := by
  intro h'
  apply h
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hu
    exact zero_ne_one hu
  exact mul_left_cancel₀ hu0 (by linarith)

lemma lat_ne_self {q u s : ℝ} (hu : |u| = 1) (hs : s ≠ 0) : q + u * s ≠ q := by
  have := lat_ne (q := q) hu hs
  rwa [mul_zero, add_zero] at this

lemma half_pow (d : ℝ) (t : ℕ) : d / 2 ^ t / 2 = d / 2 ^ (t + 1) := by
  rw [pow_succ]; ring

lemma pow_lt_pow_dist {d : ℝ} (hd : 0 < d) {s t : ℕ} (h : s < t) : d / 2 ^ t < d / 2 ^ s :=
  div_lt_div_of_pos_left hd (by positivity) (pow_lt_pow_right₀ (by norm_num) h)

lemma pow_le_pow_dist {d : ℝ} (hd : 0 < d) {s t : ℕ} (h : s ≤ t) : d / 2 ^ t ≤ d / 2 ^ s :=
  div_le_div_of_nonneg_left hd.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma cyc_frames (i : Fin 2) (b : Colour) {q p : ℝ} (p' : ℝ) (hqp : q ≠ p) :
    ∀ x ∈ cyc i b q p p', UnitFrame (fun _ => 1) x := by
  simp only [cyc, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, unitFrame_unitLook_iff,
    ne_eq, hqp, not_false_eq_true]

/-- The walk, but its last step: the walker ends idle with colour `c` at distance
`d / 2 ^ e`. -/
lemma walk_pre {d : ℝ} (hd : 0 < d) {M : Colour → ℕ → Mv} (hP : OnLattice A d M) (i : Fin 2)
    {q u : ℝ} (hu : |u| = 1) {ro : Robot} (hq : ro.pos = q) (hew : ro.phase = .ew)
    (hcol : ro.ncol = !ro.col) (hdst : ro.dest ≠ q) {b : Colour} {t : ℕ} {c : Colour} {e : ℕ}
    (hw : Walk M b t c e) :
    ∀ (n0 : Colour) (d0 l0 : ℝ), ∃ (l : Seg) (n1 : Colour) (d1 l1 : ℝ),
      SegOK δ A (cfg2 i ⟨q + u * (d / 2 ^ t), b, .look, n0, d0, l0⟩ ro) l ∧
      segEnd A (cfg2 i ⟨q + u * (d / 2 ^ t), b, .look, n0, d0, l0⟩ ro) l =
        cfg2 i ⟨q + u * (d / 2 ^ e), c, .look, n1, d1, l1⟩ ro ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  induction hw with
  | reach _ =>
    intro n0 d0 l0
    exact ⟨[], n0, d0, l0, trivial, rfl, by simp⟩
  | @half b t c e hm _ ih =>
    intro n0 d0 l0
    have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu (by positivity)
    have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (by positivity)
    obtain ⟨ok, en⟩ := cyc_ok (δ := δ) (A := A) i (b := b) hq hew hcol hdst hpq n0 d0 l0
    have hn : ncU A b (d / 2 ^ t) = !b := (hP b t).1
    have hl : lamU A b (d / 2 ^ t) = 1 / 2 := by rw [(hP b t).2, hm]; rfl
    have hp' : q + u * (d / 2 ^ t) + (q - (q + u * (d / 2 ^ t))) * (1 / 2) =
        q + u * (d / 2 ^ (t + 1)) := by rw [← half_pow]; ring
    rw [hx, hl, hp'] at ok en
    rw [hn] at en
    obtain ⟨l, n1, d1, l1, ok2, en2, fr⟩ :=
      ih (!b) (q + u * (d / 2 ^ (t + 1))) (q + u * (d / 2 ^ (t + 1)))
    refine ⟨cyc i b q (q + u * (d / 2 ^ t)) (q + u * (d / 2 ^ (t + 1))) ++ l, n1, d1, l1, ?_, ?_,
      ?_⟩
    · rw [SegOK_append, en]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, en]; exact en2
    · intro x hx'
      rcases List.mem_append.1 hx' with h | h
      · exact cyc_frames i b _ hpq.symm x h
      · exact fr x h
  | @stay b t c e hm _ ih =>
    intro n0 d0 l0
    have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu (by positivity)
    have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (by positivity)
    obtain ⟨ok, en⟩ := cyc_ok (δ := δ) (A := A) i (b := b) hq hew hcol hdst hpq n0 d0 l0
    have hn : ncU A b (d / 2 ^ t) = !b := (hP b t).1
    have hl : lamU A b (d / 2 ^ t) = 0 := by rw [(hP b t).2, hm]; rfl
    have hp' : q + u * (d / 2 ^ t) + (q - (q + u * (d / 2 ^ t))) * 0 = q + u * (d / 2 ^ t) := by
      ring
    rw [hx, hl, hp'] at ok en
    rw [hn] at en
    obtain ⟨l, n1, d1, l1, ok2, en2, fr⟩ :=
      ih (!b) (q + u * (d / 2 ^ t)) (q + u * (d / 2 ^ t))
    refine ⟨cyc i b q (q + u * (d / 2 ^ t)) (q + u * (d / 2 ^ t)) ++ l, n1, d1, l1, ?_, ?_, ?_⟩
    · rw [SegOK_append, en]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, en]; exact en2
    · intro x hx'
      rcases List.mem_append.1 hx' with h | h
      · exact cyc_frames i b _ hpq.symm x h
      · exact fr x h

/-- The whole walk: the walker lands on the frozen robot with colour `!c`. -/
lemma walk_full {d : ℝ} (hd : 0 < d) {M : Colour → ℕ → Mv} (hP : OnLattice A d M) (i : Fin 2)
    {q u : ℝ} (hu : |u| = 1) {ro : Robot} (hq : ro.pos = q) (hew : ro.phase = .ew)
    (hcol : ro.ncol = !ro.col) (hdst : ro.dest ≠ q) {b : Colour} {t : ℕ} {c : Colour} {e : ℕ}
    (hw : Walk M b t c e) (n0 : Colour) (d0 l0 : ℝ) :
    ∃ l : Seg,
      SegOK δ A (cfg2 i ⟨q + u * (d / 2 ^ t), b, .look, n0, d0, l0⟩ ro) l ∧
      segEnd A (cfg2 i ⟨q + u * (d / 2 ^ t), b, .look, n0, d0, l0⟩ ro) l =
        cfg2 i ⟨q, !c, .look, !c, q, q⟩ ro ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨l, n1, d1, l1, ok, en, fr⟩ := walk_pre (δ := δ) hd hP i hu hq hew hcol hdst hw n0 d0 l0
  have hx : |q - (q + u * (d / 2 ^ e))| = d / 2 ^ e := lat_abs hu (by positivity)
  have hpq : q + u * (d / 2 ^ e) ≠ q := lat_ne_self hu (by positivity)
  obtain ⟨ok2, en2⟩ := cyc_ok (δ := δ) (A := A) i (b := c) hq hew hcol hdst hpq n1 d1 l1
  have hn : ncU A c (d / 2 ^ e) = !c := (hP c e).1
  have hl : lamU A c (d / 2 ^ e) = 1 := by rw [(hP c e).2, hw.last]; rfl
  have hp' : q + u * (d / 2 ^ e) + (q - (q + u * (d / 2 ^ e))) * 1 = q := by ring
  rw [hx, hl, hp'] at ok2 en2
  rw [hn] at en2
  refine ⟨l ++ cyc i c q (q + u * (d / 2 ^ e)) q, ?_, ?_, ?_⟩
  · rw [SegOK_append, en]; exact ⟨ok, ok2⟩
  · rw [segEnd_append, en]; exact en2
  · intro x hx'
    rcases List.mem_append.1 hx' with h | h
    · exact fr x h
    · exact cyc_frames i c _ hpq.symm x h

/-! ## The double relay -/

/-- A double relay from both robots idle with colour `c` at `d / 2 ^ n` to the
same at `d / 2 ^ (e + 1)`: `c` halves at `d / 2 ^ n`, the walk from `!c` at
`d / 2 ^ (n + 1)` reaches with colour `c` at `d / 2 ^ e`, and `!c` reaches at
`d / 2 ^ (e + 1)` or halves at `d / 2 ^ e`. -/
def DRel (M : Colour → ℕ → Mv) (c : Colour) (n e : ℕ) : Prop :=
  M c n = .H ∧ Walk M (!c) (n + 1) c e ∧ (M (!c) (e + 1) = .O ∨ M (!c) e = .H)

lemma lat_between {q u s s' : ℝ} (hu : |u| = 1) (h0 : 0 ≤ s) (h1 : s ≤ s') :
    min q (q + u * s') ≤ q + u * s ∧ q + u * s ≤ max q (q + u * s') := by
  rcases abs_eq (zero_le_one) |>.1 hu with h | h <;> subst h
  · constructor
    · exact (min_le_left _ _).trans (by linarith)
    · exact (by linarith : q + 1 * s ≤ q + 1 * s').trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (by linarith)
    · exact (by linarith : q + -1 * s ≤ q).trans (le_max_left _ _)

/-- The read of robot `1` in flight: at `d / 2 ^ (e + 1)` if `!c` reaches there,
at `d / 2 ^ e` if it halves there; either way robot `0` heads for the point at
`d / 2 ^ (e + 1)`. -/
lemma dr_read {d : ℝ} {M : Colour → ℕ → Mv} (hP : OnLattice A d M) {c : Colour} {n e : ℕ}
    (hle : n + 1 ≤ e) (h : M (!c) (e + 1) = .O ∨ M (!c) e = .H) (b u : ℝ) :
    ∃ f : ℕ, n + 1 ≤ f ∧ ncU A (!c) (d / 2 ^ f) = c ∧
      b + (b + u * (d / 2 ^ f) - b) * lamU A (!c) (d / 2 ^ f) = b + u * (d / 2 ^ (e + 1)) := by
  rcases h with h | h
  · refine ⟨e + 1, by omega, by rw [(hP _ _).1, Bool.not_not], ?_⟩
    rw [(hP _ _).2, h]; simp only [lamOf]; ring
  · refine ⟨e, hle, by rw [(hP _ _).1, Bool.not_not], ?_⟩
    rw [(hP _ _).2, h, ← half_pow]; simp only [lamOf]; ring

lemma roundDR_ok {d : ℝ} (hd : 0 < d) {M : Colour → ℕ → Mv} (hP : OnLattice A d M) {c : Colour}
    {n e : ℕ} (hDR : DRel M c n e) (b u : ℝ) (hu : |u| = 1) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ) :
    ∃ (l : Seg) (p0 p1 : ℝ) (m0 m1 : Colour) (e0 f0 e1 f1 : ℝ),
      SegOK δ A (cfg2 0 ⟨b + u * (d / 2 ^ n), c, .look, n0, d0, l0⟩ ⟨b, c, .look, n1, d1, l1⟩) l ∧
      segEnd A (cfg2 0 ⟨b + u * (d / 2 ^ n), c, .look, n0, d0, l0⟩ ⟨b, c, .look, n1, d1, l1⟩) l =
        cfg2 0 ⟨p0, c, .look, m0, e0, f0⟩ ⟨p1, c, .look, m1, e1, f1⟩ ∧
      |p1 - p0| = d / 2 ^ (e + 1) ∧
      (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l ∧ ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨hH, hw, hend⟩ := hDR
  have hle : n + 1 ≤ e := hw.le
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  have Xlt : ∀ {s t : ℕ}, s < t → d / 2 ^ t < d / 2 ^ s := fun h => pow_lt_pow_dist hd h
  obtain ⟨f, hf, hfn, hfl⟩ := dr_read hP hle hend b u
  -- the points
  set a := b + u * (d / 2 ^ n) with ha
  set m := b + u * (d / 2 ^ (n + 1)) with hm
  set r := b + u * (d / 2 ^ f) with hr
  set r' := b + u * (d / 2 ^ (e + 1)) with hr'
  set p1 := b + u * (d / 2 ^ e) with hp1
  have hab : a ≠ b := lat_ne_self hu (X n).ne'
  have hmb : m ≠ b := lat_ne_self hu (X _).ne'
  have hma : m ≠ a := lat_ne hu (Xlt (Nat.lt_succ_self n)).ne
  have hrb : r ≠ b := lat_ne_self hu (X f).ne'
  have hr'b : r' ≠ b := lat_ne_self hu (X _).ne'
  have hp1b : p1 ≠ b := lat_ne_self hu (X e).ne'
  have hr'p1 : r' ≠ p1 := lat_ne hu (Xlt (Nat.lt_succ_self e)).ne
  have xab : |b - a| = d / 2 ^ n := by rw [ha]; exact lat_abs hu (X n).le
  have xba : |a - b| = d / 2 ^ n := by rw [abs_sub_comm]; exact xab
  have xrb : |r - b| = d / 2 ^ f := by rw [abs_sub_comm, hr]; exact lat_abs hu (X f).le
  have hn0 : ncU A c (d / 2 ^ n) = !c := (hP c n).1
  have hl0 : lamU A c (d / 2 ^ n) = 1 / 2 := by rw [(hP c n).2, hH]; rfl
  have mA : a + (b - a) * (1 / 2) = m := by rw [ha, hm, ← half_pow]; ring
  have mB : b + (a - b) * (1 / 2) = m := by rw [ha, hm, ← half_pow]; ring
  have bet := lat_between (q := b) hu (X f).le (pow_le_pow_dist hd hf)
  rw [← hr, ← hm] at bet
  -- 1. both Look; robot 0 lands on the midpoint, robot 1 stays in its write window
  let pre : Seg := [(0, unitLook c b a), (1, unitLook c a b), (0, .bw), (0, .ew), (0, .bm m),
    (0, .em), (1, .bw)]
  have pre_ok : SegOK δ A (cfg2 0 ⟨a, c, .look, n0, d0, l0⟩ ⟨b, c, .look, n1, d1, l1⟩) pre ∧
      segEnd A (cfg2 0 ⟨a, c, .look, n0, d0, l0⟩ ⟨b, c, .look, n1, d1, l1⟩) pre =
        cfg2 0 ⟨m, !c, .look, !c, m, m⟩ ⟨b, c, .ew, !c, m, l1⟩ := by
    constructor
    · simp only [pre, segsimp, hab, hab.symm, xab, xba, hn0, hl0, mA, mB, hma, hmb]
    · simp only [pre, segsimp, hab, hab.symm, xab, xba, hn0, hl0, mA, mB]
  -- 2. robot 0 walks down to robot 1 and lands on it
  obtain ⟨W0, w0ok, w0end, w0fr⟩ := walk_full (δ := δ) (A := A) hd hP 0 (q := b) hu
    (ro := ⟨b, c, .ew, !c, m, l1⟩) rfl rfl rfl hmb hw (!c) m m
  rw [← hm] at w0ok w0end
  -- 3. robot 1 takes off, robot 0 reads it in flight and freezes
  let mid : Seg := [(1, .ew), (1, .bm m), (0, unitLook (!c) r b), (0, .bw), (1, .em)]
  have mid_ok : SegOK δ A (cfg2 0 ⟨b, !c, .look, !c, b, b⟩ ⟨b, c, .ew, !c, m, l1⟩) mid ∧
      segEnd A (cfg2 0 ⟨b, !c, .look, !c, b, b⟩ ⟨b, c, .ew, !c, m, l1⟩) mid =
        cfg2 0 ⟨b, !c, .ew, c, r', b⟩ ⟨m, !c, .look, !c, m, m⟩ := by
    constructor
    · simp only [mid, segsimp, hrb, xrb, hfn, hfl, hmb, hmb.symm, hr'b, bet.1, bet.2]
    · simp only [mid, segsimp, hrb, xrb, hfn, hfl]
  -- 4. robot 1 lands on the midpoint and walks down the same chain, but its last step
  have hcc : c = !!c := (Bool.not_not c).symm
  obtain ⟨W1, n2, d2, l2, w1ok, w1end, w1fr⟩ := walk_pre (δ := δ) (A := A) hd hP 1 (q := b) hu
    (ro := ⟨b, !c, .ew, c, r', b⟩) rfl rfl hcc hr'b hw (!c) m m
  rw [← hm] at w1ok
  rw [← hm, ← hp1] at w1end
  have sw0 : cfg2 0 ⟨b, !c, .ew, c, r', b⟩ ⟨m, !c, .look, !c, m, m⟩ =
      cfg2 1 ⟨m, !c, .look, !c, m, m⟩ ⟨b, !c, .ew, c, r', b⟩ := by
    rw [cfg2_swap]; rfl
  have sw1 : cfg2 1 ⟨p1, c, .look, n2, d2, l2⟩ ⟨b, !c, .ew, c, r', b⟩ =
      cfg2 0 ⟨b, !c, .ew, c, r', b⟩ ⟨p1, c, .look, n2, d2, l2⟩ := by
    rw [cfg2_swap]; rfl
  -- 5. robot 0 completes its move
  let post : Seg := [(0, .ew), (0, .bm r'), (0, .em)]
  have post_ok : SegOK δ A (cfg2 0 ⟨b, !c, .ew, c, r', b⟩ ⟨p1, c, .look, n2, d2, l2⟩) post ∧
      segEnd A (cfg2 0 ⟨b, !c, .ew, c, r', b⟩ ⟨p1, c, .look, n2, d2, l2⟩) post =
        cfg2 0 ⟨r', c, .look, c, r', r'⟩ ⟨p1, c, .look, n2, d2, l2⟩ := by
    constructor
    · simp only [post, segsimp, hp1b.symm, hr'p1]
    · simp only [post, segsimp]
  set C0 := cfg2 0 (⟨a, c, .look, n0, d0, l0⟩ : Robot) ⟨b, c, .look, n1, d1, l1⟩ with hC0
  have e2 : segEnd A C0 (pre ++ W0) = cfg2 0 ⟨b, !c, .look, !c, b, b⟩ ⟨b, c, .ew, !c, m, l1⟩ := by
    rw [segEnd_append, pre_ok.2, w0end]
  have e3 : segEnd A C0 (pre ++ W0 ++ mid) =
      cfg2 1 ⟨m, !c, .look, !c, m, m⟩ ⟨b, !c, .ew, c, r', b⟩ := by
    rw [segEnd_append, e2, mid_ok.2, sw0]
  have e4 : segEnd A C0 (pre ++ W0 ++ mid ++ W1) =
      cfg2 0 ⟨b, !c, .ew, c, r', b⟩ ⟨p1, c, .look, n2, d2, l2⟩ := by
    rw [segEnd_append, e3, w1end, sw1]
  have o2 : SegOK δ A C0 (pre ++ W0) := by
    rw [SegOK_append, pre_ok.2]; exact ⟨pre_ok.1, w0ok⟩
  have o3 : SegOK δ A C0 (pre ++ W0 ++ mid) := by
    rw [SegOK_append, e2]; exact ⟨o2, mid_ok.1⟩
  have o4 : SegOK δ A C0 (pre ++ W0 ++ mid ++ W1) := by
    rw [SegOK_append, e3]; exact ⟨o3, w1ok⟩
  refine ⟨pre ++ W0 ++ mid ++ W1 ++ post, r', p1, c, n2, r', r', d2, l2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SegOK_append, e4]; exact ⟨o4, post_ok.1⟩
  · rw [segEnd_append, e4, post_ok.2]
  · rw [hp1, hr', lat_abs' hu (pow_le_pow_dist hd (Nat.le_succ e)), ← half_pow]; ring
  · simp [pre]
  · simp [mid]
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [unitFrame_unitLook_iff, hab, hab.symm]
    · exact w0fr x hx
    · simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [unitFrame_unitLook_iff, hrb]
    · exact w1fr x hx
    · simp only [post, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp


/-! ## The adversary -/

/-- Both robots idle with colour `c` at a distance `d / 2 ^ n`, for some `(c, n)`
in `N`. -/
def RelIdle (N : Colour → ℕ → Prop) (d : ℝ) (cf : Config) : Prop :=
  ∃ (c : Colour) (n : ℕ) (a b : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), N c n ∧
    |b - a| = d / 2 ^ n ∧ cf = cfg2 0 ⟨a, c, .look, n0, d0, l0⟩ ⟨b, c, .look, n1, d1, l1⟩

/-- **Double relays on the lattice.** Suppose that every entry flips at the
distances `d / 2 ^ n`, with moves `M` among stay, midpoint and other robot, and
that some nonempty set `N` of pairs `(c, n)` has, from each of its pairs, a
double relay to a pair of `N`. Then the algorithm does not solve rendezvous with
a common known unit. Nothing is assumed at other distances. -/
theorem no_rendezvous_of_lattice_relay {d : ℝ} (hd : 0 < d) {M : Colour → ℕ → Mv}
    (hP : OnLattice A d M) (N : Colour → ℕ → Prop) {c₀ : Colour} {n₀ : ℕ} (h₀ : N c₀ n₀)
    (hN : ∀ c n, N c n → ∃ e, DRel M c n e ∧ N c (e + 1)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (RelIdle N d) (startAt c₀ (d / 2 ^ n₀))
    (initial_startAt c₀ (by positivity))
    ⟨c₀, n₀, 0, d / 2 ^ n₀, c₀, c₀, 0, 0, d / 2 ^ n₀, d / 2 ^ n₀, h₀,
      by rw [sub_zero, abs_of_pos (by positivity)], rfl⟩ ?_
  rintro cf ⟨c, n, a, b, n0, n1, d0, l0, d1, l1, hcn, hx, rfl⟩ r
  obtain ⟨e, hDR, hNe⟩ := hN c n hcn
  have hx0 : 0 < d / 2 ^ n := by positivity
  have hab : |a - b| ≠ 0 := by rw [abs_sub_comm, hx]; exact hx0.ne'
  set u := (a - b) / |a - b| with hu_def
  have hu : |u| = 1 := by rw [hu_def, abs_div, abs_abs, div_self hab]
  have ha : a = b + u * (d / 2 ^ n) := by
    rw [hu_def, ← hx, abs_sub_comm b a, div_mul_cancel₀ _ hab]; ring
  obtain ⟨l, p0, p1, m0, m1, e0, f0, e1, f1, ok, hend, hdist, h0, h1, fr⟩ :=
    roundDR_ok (δ := δ) (A := A) hd hP hDR b u hu n0 n1 d0 l0 d1 l1
  rw [← ha] at ok hend
  refine ⟨l, ok, ⟨c, e + 1, p0, p1, m0, m1, e0, f0, e1, f1, hNe, hdist, hend⟩, ?_, fr⟩
  fin_cases r
  · exact h0
  · exact h1

theorem no_rendezvous_fixedUnit_of_lattice_relay {d : ℝ} (hd : 0 < d) {M : Colour → ℕ → Mv}
    (hP : OnLattice A d M) (N : Colour → ℕ → Prop) {c₀ : Colour} {n₀ : ℕ} (h₀ : N c₀ n₀)
    (hN : ∀ c n, N c n → ∃ e, DRel M c n e ∧ N c (e + 1)) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_lattice_relay hd hP N h₀ hN h.unitOne

/-! ## The patterns `P k` -/

/-- The move of colour `γ` at the scales `n ≡ r (mod 2 k + 1)` in the pattern
`P k`, whose moves of `κ` and `!κ` are, scale by scale,
`(S, H) (H, O) [(O, H) (H, O)]^(k-2) (O, H) (O, H) (H, O)`: colour `!κ`
alternates halving and reaching, and `κ` stays once and otherwise reaches
where `!κ` halves, except for the two consecutive scales where both `(O, H)`. -/
def pkMove (k : ℕ) (κ γ : Colour) (r : ℕ) : Mv :=
  if r = 0 then (if γ = κ then .S else .H)
  else if r = 2 * k then (if γ = κ then .H else .O)
  else if r = 2 * k - 1 then (if γ = κ then .O else .H)
  else if r % 2 = 1 then (if γ = κ then .H else .O)
  else (if γ = κ then .O else .H)

lemma Walk.half' {M : Colour → ℕ → Mv} {b : Colour} {t : ℕ} {c : Colour} {e : ℕ} {b' : Colour}
    {t' : ℕ} (h : M b t = .H) (hw : Walk M b' t' c e) (hb : b' = !b) (ht : t' = t + 1) :
    Walk M b t c e := by
  subst hb ht; exact .half h hw

lemma mod_res (m q j : ℕ) (hj : j < m) : (m * q + j) % m = j := by
  rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj

/-- In `P k`, the walk from `!κ` at the first scale of a period runs down the
whole alternation and reaches with colour `κ` at the scale `2 k - 1` of the
period. -/
lemma pk_walk {k : ℕ} (hk : 2 ≤ k) (κ : Colour) (q : ℕ) :
    Walk (fun γ n => pkMove k κ γ (n % (2 * k + 1))) (!κ) ((2 * k + 1) * q) κ
      ((2 * k + 1) * q + (2 * k - 1)) := by
  set m := 2 * k + 1 with hm
  have nk : (!κ) ≠ κ := Bool.not_ne_self κ
  have key : ∀ i, i ≤ k - 1 → Walk (fun γ n => pkMove k κ γ (n % m)) (!κ)
      (m * q + 2 * (k - 1 - i)) κ (m * q + (2 * k - 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Walk.half' (b' := κ) (t' := m * q + (2 * k - 1)) ?_ (.reach ?_) (Bool.not_not κ).symm
        (by omega)
      · simp only [mod_res m q (2 * (k - 1 - 0)) (by omega), pkMove, nk, if_false]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · simp only [mod_res m q (2 * k - 1) (by omega), pkMove, if_true]
        rw [if_neg (by omega), if_neg (by omega)]
    | succ i ih =>
      intro hi
      have hw := ih (by omega)
      refine Walk.half' (b' := κ) (t' := m * q + 2 * (k - 1 - (i + 1)) + 1) ?_ ?_
        (Bool.not_not κ).symm rfl
      · simp only [mod_res m q (2 * (k - 1 - (i + 1))) (by omega), pkMove, nk, if_false]
        by_cases h0 : 2 * (k - 1 - (i + 1)) = 0
        · rw [if_pos h0]
        · rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · refine Walk.half' (b' := !κ) (t' := m * q + 2 * (k - 1 - i)) ?_ hw rfl (by omega)
        show pkMove k κ κ ((m * q + 2 * (k - 1 - (i + 1)) + 1) % m) = .H
        rw [add_assoc, mod_res m q _ (by omega)]
        simp only [pkMove, if_true]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have := key (k - 1) le_rfl
  rwa [show k - 1 - (k - 1) = 0 by omega, mul_zero, add_zero] at this

/-- **The patterns `P k`.** If, at every distance `d / 2 ^ n`, every entry flips
and the moves of `κ` and `!κ` are those of `P k` at `n mod (2 k + 1)`, with
`k ≥ 2`, the algorithm fails: one double relay per period, from both robots idle
with colour `κ` at the last scale of a period to the same one period below.
For `k = 2, …, 5`, windows of `2 k + 1` scales do not refute these patterns
(`proof/lattice_relay.py --family`). -/
theorem no_rendezvous_of_lattice_Pk {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k) {κ : Colour}
    (hP : OnLattice A d (fun γ n => pkMove k κ γ (n % (2 * k + 1)))) :
    ¬ SolvesRendezvousUnitOne δ A := by
  set m := 2 * k + 1 with hm
  have nk : (!κ) ≠ κ := Bool.not_ne_self κ
  refine no_rendezvous_of_lattice_relay hd hP (fun c n => c = κ ∧ n % m = 2 * k)
    (c₀ := κ) (n₀ := 2 * k) ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩ ?_
  rintro c n ⟨rfl, hn⟩
  -- the period starts at `n + 1 = m * q`
  obtain ⟨q, hq⟩ : ∃ q, n + 1 = m * q := ⟨(n + 1) / m, by
    have := Nat.div_add_mod (n + 1) m
    rw [Nat.add_mod, hn, Nat.mod_eq_of_lt (show 1 < m by omega),
      show 2 * k + 1 = m by omega, Nat.mod_self] at this
    omega⟩
  refine ⟨n + 2 * k, ⟨?_, ?_, Or.inl ?_⟩, rfl, ?_⟩
  · show pkMove k c c (n % m) = .H
    rw [hn]; simp only [pkMove, if_true]; rw [if_neg (by omega)]
  · have := pk_walk hk c q
    rwa [← hq, show n + 1 + (2 * k - 1) = n + 2 * k by omega] at this
  · show pkMove k c (!c) ((n + 2 * k + 1) % m) = .O
    rw [show n + 2 * k + 1 = m * q + 2 * k by omega, mod_res m q (2 * k) (by omega)]
    simp only [pkMove, nk, if_false]; rw [if_neg (by omega), if_pos trivial]
  · rw [show n + 2 * k + 1 = m * q + 2 * k by omega, mod_res m q (2 * k) (by omega)]

theorem no_rendezvous_fixedUnit_of_lattice_Pk {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    {κ : Colour} (hP : OnLattice A d (fun γ n => pkMove k κ γ (n % (2 * k + 1)))) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_lattice_Pk hd hk hP h.unitOne

end

end RegularLights
