import RegularLights.LengthsReach
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fixed units: walks that end well outside a null set

`no_rendezvous_of_field_walk` (`LengthsReach.lean`, Theorem 30(3) of the note)
asks the walk of the colour that steps off to end well at every distance outside
the countable field `K`. Here it may fail on a set of distances `N` of Lebesgue
measure zero, for instance where the walk never ends, as in the quantized
tables, where such walks exist only on null sets.

The adversary is that of `LengthsReach.lean`, run on the points of a countable
`K`-subspace `V` of `ℝ` that meets `N` only inside `K`
(`no_rendezvous_of_lengthsR'` with `B := (· ∈ V)`). Every distance outside `K`
between points of `V` lies outside `N`, so every step-off happens at a distance
where the walk ends well. `V` is spanned over `K` by points `t₀, t₁, …` chosen
one by one: `tₙ` lies in the `n`-th interval of an enumeration in which every
interval with rational ends comes up infinitely often, and `α tₙ + v` avoids
`N ∪ K` for every `α ≠ 0` in `K` and every `v` in the span of the earlier
points, a null set of exceptions (`exists_avoid`). A point `tₙ` with `n` large
then serves as a point read in flight (the `pick` field of `LengthsR`): any
`K`-affine combination in which it occurs lies outside `K`.

The walk may end with an escape whose point lies in `K + K x`, where `x` is the
distance at the step-off: a walk whose moves are `K`-affine in `x` reaches only
such points, and they lie in `V`.
-/

namespace RegularLights

open MeasureTheory

variable {δ : ℝ} {A : Algorithm} {K : Subfield ℝ}

/-! ## A countable subspace that misses a null set -/

/-- `S + K t`. -/
def addLine (K : Subfield ℝ) (S : Set ℝ) (t : ℝ) : Set ℝ :=
  {x | ∃ v ∈ S, ∃ α ∈ K, x = v + α * t}

lemma addLine_countable (hK : (K : Set ℝ).Countable) {S : Set ℝ} (hS : S.Countable) (t : ℝ) :
    (addLine K S t).Countable :=
  ((hS.prod hK).image (fun p : ℝ × ℝ => p.1 + p.2 * t)).mono (by
    rintro x ⟨v, hv, α, hα, rfl⟩
    exact ⟨(v, α), ⟨hv, hα⟩, rfl⟩)

/-- In an interval, a point `t` such that `α t + v` avoids `N ∪ K` for all
`α ≠ 0` in `K` and `v` in a countable set. -/
lemma exists_avoid (hK : (K : Set ℝ).Countable) {N : Set ℝ} (hN : volume N = 0) {S : Set ℝ}
    (hS : S.Countable) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ α ∈ K, α ≠ 0 → ∀ v ∈ S, α * t + v ∉ N ∪ (K : Set ℝ) := by
  set M := N ∪ (K : Set ℝ) with hMdef
  have hM : volume M = 0 := measure_union_null hN (hK.measure_zero _)
  set I : Set (ℝ × ℝ) := ((K : Set ℝ) \ {0}) ×ˢ S with hIdef
  have hI : I.Countable := (hK.mono Set.diff_subset).prod hS
  set Z := ⋃ i ∈ I, (fun t => i.1 * t + i.2) ⁻¹' M with hZdef
  have hZ : volume Z = 0 := by
    refine (measure_biUnion_null_iff hI).2 ?_
    rintro ⟨α, v⟩ ⟨⟨_, hα0⟩, _⟩
    have hα0' : α ≠ 0 := fun h => hα0 (Set.mem_singleton_iff.2 h)
    have e : (fun t => α * t + v) ⁻¹' M = (fun t => α * t) ⁻¹' ((fun s => s + v) ⁻¹' M) := rfl
    simp only
    rw [e, Real.volume_preimage_mul_left hα0', measure_preimage_add_right, hM, mul_zero]
  have hpos : volume (Set.Ioo a b \ Z) ≠ 0 := by
    rw [measure_diff_null hZ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨t, ht, htZ⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨t, ht, fun α hα hα0 v hv hm => htZ ?_⟩
  exact Set.mem_biUnion (x := (α, v)) ⟨⟨hα, fun h => hα0 (Set.mem_singleton_iff.1 h)⟩, hv⟩ hm

/-- The `n`-th interval: the `(unpair n).1`-th pair of rationals, if in order. -/
noncomputable def ivl (e : ℕ → ℚ × ℚ) (n : ℕ) : ℝ × ℝ :=
  if ((e n.unpair.1).1 : ℝ) < (e n.unpair.1).2 then (((e n.unpair.1).1 : ℝ), (e n.unpair.1).2)
  else (0, 1)

lemma ivl_lt (e : ℕ → ℚ × ℚ) (n : ℕ) : (ivl e n).1 < (ivl e n).2 := by
  unfold ivl
  split_ifs with h
  · exact h
  · norm_num

section Construction

variable (hK : (K : Set ℝ).Countable) {N : Set ℝ} (hN : volume N = 0) (e : ℕ → ℚ × ℚ)

/-- The span of `K` and the first `n` chosen points. -/
noncomputable def stage : ℕ → {S : Set ℝ // S.Countable}
  | 0 => ⟨K, hK⟩
  | n + 1 =>
    ⟨addLine K (stage n).1 (Classical.choose (exists_avoid hK hN (stage n).2 (ivl_lt e n))),
      addLine_countable hK (stage n).2 _⟩

/-- The `n`-th chosen point. -/
noncomputable def gen (n : ℕ) : ℝ :=
  Classical.choose (exists_avoid hK hN (stage hK hN e n).2 (ivl_lt e n))

lemma gen_spec (n : ℕ) :
    gen hK hN e n ∈ Set.Ioo (ivl e n).1 (ivl e n).2 ∧
      ∀ α ∈ K, α ≠ 0 → ∀ v ∈ (stage hK hN e n).1, α * gen hK hN e n + v ∉ N ∪ (K : Set ℝ) :=
  Classical.choose_spec (exists_avoid hK hN (stage hK hN e n).2 (ivl_lt e n))

lemma stage_succ (n : ℕ) :
    (stage hK hN e (n + 1)).1 = addLine K (stage hK hN e n).1 (gen hK hN e n) := rfl

/-- Each stage contains `K`, is closed under sums and under products by `K`,
and meets `N` only inside `K`. -/
lemma stage_props (n : ℕ) :
    (∀ k ∈ K, k ∈ (stage hK hN e n).1) ∧
      (∀ x ∈ (stage hK hN e n).1, ∀ y ∈ (stage hK hN e n).1, x + y ∈ (stage hK hN e n).1) ∧
      (∀ α ∈ K, ∀ x ∈ (stage hK hN e n).1, α * x ∈ (stage hK hN e n).1) ∧
      (∀ x ∈ (stage hK hN e n).1, x ∉ K → x ∉ N) := by
  induction n with
  | zero =>
    refine ⟨fun k hk => hk, fun x hx y hy => K.add_mem hx hy, fun α hα x hx => K.mul_mem hα hx,
      fun x hx hxK => absurd hx hxK⟩
  | succ n ih =>
    obtain ⟨hK0, hadd, hmul, hN0⟩ := ih
    rw [stage_succ]
    refine ⟨fun k hk => ⟨k, hK0 k hk, 0, K.zero_mem, by ring⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, α, hα, rfl⟩ _ ⟨v', hv', α', hα', rfl⟩
      exact ⟨v + v', hadd v hv v' hv', α + α', K.add_mem hα hα', by ring⟩
    · rintro β hβ _ ⟨v, hv, α, hα, rfl⟩
      exact ⟨β * v, hmul β hβ v hv, β * α, K.mul_mem hβ hα, by ring⟩
    · rintro _ ⟨v, hv, α, hα, rfl⟩ hxK
      by_cases hα0 : α = 0
      · subst hα0
        rw [zero_mul, add_zero] at hxK ⊢
        exact hN0 v hv hxK
      · have := (gen_spec hK hN e n).2 α hα hα0 v hv
        rw [show v + α * gen hK hN e n = α * gen hK hN e n + v by ring]
        exact fun h => this (Or.inl h)

lemma stage_mono : Monotone (fun n => (stage hK hN e n).1) := by
  refine monotone_nat_of_le_succ fun n x hx => ?_
  simp only [stage_succ]
  exact ⟨x, hx, 0, K.zero_mem, by ring⟩

lemma gen_mem (n : ℕ) : gen hK hN e n ∈ (stage hK hN e (n + 1)).1 := by
  rw [stage_succ]
  exact ⟨0, (stage_props hK hN e n).1 0 K.zero_mem, 1, K.one_mem, by ring⟩

/-- The union of the stages. -/
def spanV : Set ℝ := ⋃ n, (stage hK hN e n).1

lemma spanV_countable : (spanV hK hN e).Countable :=
  Set.countable_iUnion fun n => (stage hK hN e n).2

lemma mem_spanV {n : ℕ} {x : ℝ} (h : x ∈ (stage hK hN e n).1) : x ∈ spanV hK hN e :=
  Set.mem_iUnion.2 ⟨n, h⟩

lemma spanV_two {x y : ℝ} (hx : x ∈ spanV hK hN e) (hy : y ∈ spanV hK hN e) :
    ∃ n, x ∈ (stage hK hN e n).1 ∧ y ∈ (stage hK hN e n).1 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
  exact ⟨max i j, stage_mono hK hN e (le_max_left i j) hi,
    stage_mono hK hN e (le_max_right i j) hj⟩

lemma spanV_K {k : ℝ} (hk : k ∈ K) : k ∈ spanV hK hN e :=
  mem_spanV hK hN e ((stage_props hK hN e 0).1 k hk)

lemma spanV_add {x y : ℝ} (hx : x ∈ spanV hK hN e) (hy : y ∈ spanV hK hN e) :
    x + y ∈ spanV hK hN e := by
  obtain ⟨n, hx', hy'⟩ := spanV_two hK hN e hx hy
  exact mem_spanV hK hN e ((stage_props hK hN e n).2.1 x hx' y hy')

lemma spanV_mul {α x : ℝ} (hα : α ∈ K) (hx : x ∈ spanV hK hN e) : α * x ∈ spanV hK hN e := by
  obtain ⟨n, hx'⟩ := Set.mem_iUnion.1 hx
  exact mem_spanV hK hN e ((stage_props hK hN e n).2.2.1 α hα x hx')

lemma spanV_sub {x y : ℝ} (hx : x ∈ spanV hK hN e) (hy : y ∈ spanV hK hN e) :
    x - y ∈ spanV hK hN e := by
  have := spanV_add hK hN e hx (spanV_mul hK hN e (K.neg_mem K.one_mem) hy)
  rwa [show x + -1 * y = x - y by ring] at this

lemma spanV_abs_sub {x y : ℝ} (hx : x ∈ spanV hK hN e) (hy : y ∈ spanV hK hN e) :
    |x - y| ∈ spanV hK hN e := by
  rcases abs_choice (x - y) with h | h <;> rw [h]
  · exact spanV_sub hK hN e hx hy
  · rw [neg_sub]; exact spanV_sub hK hN e hy hx

lemma spanV_null {x : ℝ} (hx : x ∈ spanV hK hN e) (hxK : x ∉ K) : x ∉ N := by
  obtain ⟨n, hx'⟩ := Set.mem_iUnion.1 hx
  exact (stage_props hK hN e n).2.2.2 x hx' hxK

/-- Points `tₙ`, with `n` as large as wanted, in every open interval. -/
lemma gen_dense (he : Function.Surjective e) {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∃ n, m ≤ n ∧ gen hK hN e n ∈ Set.Ioo a b := by
  obtain ⟨r₁, ha, h₁⟩ := exists_rat_btwn hab
  obtain ⟨r₂, h₁₂, hb⟩ := exists_rat_btwn h₁
  obtain ⟨i, hi⟩ := he (r₁, r₂)
  refine ⟨Nat.pair i m, Nat.right_le_pair i m, ?_⟩
  have hiv : ivl e (Nat.pair i m) = ((r₁ : ℝ), (r₂ : ℝ)) := by
    unfold ivl
    rw [Nat.unpair_pair, hi]
    exact if_pos h₁₂
  have hs := (gen_spec hK hN e (Nat.pair i m)).1
  rw [hiv] at hs
  exact ⟨lt_trans ha hs.1, lt_trans hs.2 hb⟩

/-- A generator beyond the stage of `v` keeps any combination with a nonzero
coefficient on it outside `K`. -/
lemma gen_nmem {n : ℕ} {α v : ℝ} (hα : α ∈ K) (hα0 : α ≠ 0) (hv : v ∈ (stage hK hN e n).1) :
    α * gen hK hN e n + v ∉ K :=
  fun h => (gen_spec hK hN e n).2 α hα hα0 v hv (Or.inr h)

end Construction

/-! ## The theorem -/

/-- **Walks that end well outside a null set.** As
`no_rendezvous_of_field_walk`, but the walk of the colour that steps off need only
end well at the distances `x` outside `K ∪ N`, where `N` is a null set, and an
escape must end at a point of `K + K x`. -/
theorem no_rendezvous_of_field_walk_null (hK : (K : Set ℝ).Countable) {N : Set ℝ}
    (hN : volume N = 0)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hwalk : ∀ κ x y, 0 < x → x ∉ K → x ∉ N → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      WalkR A (fun _ => True) (fun q => ∃ α ∈ K, ∃ β ∈ K, q = α + β * x) K κ 0 x 0 (!κ)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  set V := spanV hK hN e with hVdef
  have he' : ∀ κ {a b : ℝ}, a - b ∉ K →
      lamU A κ |a - b| ∈ K ∨ |a - b| * lamU A κ |a - b| ∈ K :=
    fun κ _ _ h => hent κ _ (pos_dist (ne_of_sub_nmem h)) (abs_sub_nmem h)
  -- a point read in flight
  have hdest : ∀ (κ : Colour) {n : ℕ} {w c : ℝ}, w ∈ (stage hK hN e n).1 →
      c ∈ (stage hK hN e n).1 → c - w ∉ K →
      w + (gen hK hN e n - w) * lamU A κ |gen hK hN e n - w| - c ∉ K := by
    intro κ n w c hw hc hcw
    set t := gen hK hN e n
    have hP := stage_props hK hN e n
    have hneg : ∀ {x}, x ∈ (stage hK hN e n).1 → -x ∈ (stage hK hN e n).1 := fun {x} hx => by
      have := hP.2.2.1 (-1) (K.neg_mem K.one_mem) x hx; rwa [neg_one_mul] at this
    have htw : t - w ∉ K := by
      have := gen_nmem hK hN e K.one_mem one_ne_zero (hneg hw)
      rwa [one_mul, ← sub_eq_add_neg] at this
    rcases he' κ htw with hl | hl
    · by_cases hl0 : lamU A κ |t - w| = 0
      · rw [hl0, mul_zero, add_zero]; exact sub_nmem_comm hcw
      · have hv : w + -lamU A κ |t - w| * w + -c ∈ (stage hK hN e n).1 :=
          hP.2.1 _ (hP.2.1 _ hw _ (hP.2.2.1 _ (K.neg_mem hl) _ hw)) _ (hneg hc)
        have := gen_nmem hK hN e hl hl0 hv
        rwa [show lamU A κ |t - w| * t + (w + -lamU A κ |t - w| * w + -c) =
          w + (t - w) * lamU A κ |t - w| - c by ring] at this
    · rw [show w + (t - w) * lamU A κ |t - w| - c = (w - c) + (t - w) * lamU A κ |t - w| by
        ring]
      exact add_nmem (sub_nmem_comm hcw) (signed_len hl)
  have hL : LengthsR A (· ∈ V) K := by
    refine ⟨?_, ?_, hK, ?_, fun κ {_ _} _ _ h h1 => res_of_entryR h (he' κ h) h1,
      fun κ {_ _} _ _ h => sym_of_entryR h (he' κ h), fun κ {_ _} _ _ h => he' κ h, ?_,
      fun κ {_ _} hab _ _ => (reach_noSR_of_solves hsolve (pos_dist hab)).1 κ⟩
    · -- pick
      intro κ a b w c₁ c₂ c₃ hab ha hb hw h₁ h₂ h₃ g₁ g₂ g₃
      obtain ⟨m₁, ha', hb'⟩ := spanV_two hK hN e ha hb
      obtain ⟨m₂, hw', h₁'⟩ := spanV_two hK hN e hw h₁
      obtain ⟨m₃, h₂', h₃'⟩ := spanV_two hK hN e h₂ h₃
      set m := max m₁ (max m₂ m₃)
      have hmono := stage_mono hK hN e
      obtain ⟨n, hmn, hn⟩ := gen_dense hK hN e he (min_lt_max.mpr hab) m
      have hm₂ : m₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmn
      have hm₃ : m₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmn
      have hwn := hmono hm₂ hw'
      have hP := stage_props hK hN e n
      refine ⟨gen hK hN e n, hn.1, hn.2, mem_spanV hK hN e (gen_mem hK hN e n), ?_,
        hdest κ hwn (hmono hm₂ h₁') g₁, hdest κ hwn (hmono hm₃ h₂') g₂,
        hdest κ hwn (hmono hm₃ h₃') g₃⟩
      have := gen_nmem hK hN e K.one_mem one_ne_zero
        (by have := hP.2.2.1 (-1) (K.neg_mem K.one_mem) w hwn; rwa [neg_one_mul] at this)
      rwa [one_mul, ← sub_eq_add_neg] at this
    · -- dest
      intro κ u w huw hu hw
      rcases he' κ huw with hl | hl
      · exact spanV_add hK hN e hw (by
          rw [mul_comm]; exact spanV_mul hK hN e hl (spanV_sub hK hN e hu hw))
      · exact spanV_add hK hN e hw (spanV_K hK hN e (signed_len hl))
    · -- level
      intro κ ℓ _
      refine (((spanV_countable hK hN e).prod (spanV_countable hK hN e)).image
        (fun p : ℝ × ℝ => |p.1 - p.2|)).mono ?_
      rintro x ⟨a, b, -, ha, hb, rfl, -⟩
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · -- walk
      intro κ a b c d ha hb _ _ hab hcd hn hr hn' hs
      have hxN : |a - b| ∉ N :=
        spanV_null hK hN e (spanV_abs_sub hK hN e ha hb) (abs_sub_nmem hab)
      have hxV := spanV_abs_sub hK hN e ha hb
      refine ((hwalk κ _ _ (pos_dist (ne_of_sub_nmem hab)) (abs_sub_nmem hab) hxN
        (pos_dist (ne_of_sub_nmem hcd)) (abs_sub_nmem hcd) hn hr hn' hs).mono
        (fun _ _ => trivial) ?_).of_dist rfl fun q hq => ⟨spanV_add hK hN e hq ha, ?_⟩
      · rintro q ⟨α, hα, β, hβ, rfl⟩
        exact spanV_add hK hN e (spanV_K hK hN e hα) (spanV_mul hK hN e hβ hxV)
      · rw [neg_add_eq_sub]; exact spanV_sub hK hN e ha hq
  have hhalf : ∀ (q : ℚ) {d : ℝ}, d ∈ V → (q : ℝ) * d ∈ V :=
    fun q _ hd => spanV_mul hK hN e (SubfieldClass.ratCast_mem K q) hd
  refine no_rendezvous_of_lengthsR' (B := (· ∈ V)) (spanV_K hK hN e K.zero_mem) ?_ ?_ hL hsolve
  · obtain ⟨n, -, hn⟩ := gen_dense hK hN e he zero_lt_one 0
    refine ⟨gen hK hN e n, hn.1, ?_, mem_spanV hK hN e (gen_mem hK hN e n)⟩
    have := gen_nmem hK hN e K.one_mem one_ne_zero ((stage_props hK hN e n).1 0 K.zero_mem)
    rwa [one_mul, add_zero] at this
  · intro d hd
    refine ⟨?_, ?_, ?_⟩
    · have := hhalf (1 / 2) hd; rwa [show ((1 / 2 : ℚ) : ℝ) * d = d / 2 by push_cast; ring] at this
    · have := hhalf (1 / 4) hd; rwa [show ((1 / 4 : ℚ) : ℝ) * d = d / 4 by push_cast; ring] at this
    · have := hhalf (3 / 4) hd
      rwa [show ((3 / 4 : ℚ) : ℝ) * d = 3 * d / 4 by push_cast; ring] at this

theorem no_rendezvous_fixedUnit_of_field_walk_null (hK : (K : Set ℝ).Countable) {N : Set ℝ}
    (hN : volume N = 0)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hwalk : ∀ κ x y, 0 < x → x ∉ K → x ∉ N → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      WalkR A (fun _ => True) (fun q => ∃ α ∈ K, ∃ β ∈ K, q = α + β * x) K κ 0 x 0 (!κ)) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_field_walk_null hK hN hent hwalk h.unitOne

end RegularLights
