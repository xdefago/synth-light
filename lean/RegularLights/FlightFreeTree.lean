import RegularLights.FlightFreeSound

/-!
# The flight game with every fraction: a tree that the checker accepts is a proof

`FF.tree_sound`: if `FF.checkTree` accepts a tree, then for every context that
satisfies the region, the facts and the avoidances, the adversary reaches the
outcome `FF.GameStep`. The proof is an induction on the tree.

* `ask`: the entry of the table is one of the five cases; a displacement
  strictly between `0` and the coordinate becomes the value of a new variable.
* `cut`: a form is positive, negative, or zero, and then a variable has the
  value of a form.
* `cutA`: the form cannot vanish, by an avoidance.
* `gen`: an open interval is not countable, and the values to avoid are
  countably many; this is where the hypothesis on the displacements is used.
* `witK`, `witD`: the hypotheses on the side of the landing coordinate, and
  that the flight is not doomed.
-/

namespace RegularLights

namespace FF

noncomputable section

namespace Ctx

variable (c : Ctx)

/-- The facts that a doomed flight adds. -/
lemma flyFacts_hold {col : Bool} {s t : Aff} (ht0 : c.cd t ≠ 0) (hs : |c.cd s| ≤ c.ε)
    (ht : |c.cd t| ≤ c.ε) (hD : Doomed c.A (c.rc col) (c.cd s) (c.cd t)) :
    ∀ φ ∈ flyFacts col s t, c.holds φ := by
  obtain ⟨⟨⟨hn1, hl1, hn2, hl2⟩, hr1, hr2, ray1, ray2⟩, hseg⟩ := hD
  have hh0 : c.cd (Aff.smul (1 / 2) t) ≠ 0 := by
    rw [c.cd_half]; exact div_ne_zero ht0 two_ne_zero
  have hhε : |c.cd (Aff.smul (1 / 2) t)| ≤ c.ε := by
    rw [c.cd_half, abs_div]
    have : |c.cd t| / |(2 : ℝ)| ≤ |c.cd t| := by
      rw [abs_two]; linarith [abs_nonneg (c.cd t)]
    linarith
  have f1 : ncU c.A (c.rc col) (c.cd t / 2) = !(c.rc col) := by
    have := ray1 1 one_pos le_rfl
    rw [one_mul] at this
    exact bool_eq_not_of_ne this
  have f2 : ncU c.A (!(c.rc col)) (c.cd t / 2) = !(!(c.rc col)) := by
    have := ray2 1 one_pos le_rfl
    rw [one_mul] at this
    exact bool_eq_not_of_ne this
  intro φ hφ
  simp only [flyFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hs, ht, hseg⟩
  · show FlipRay c.A (c.rc (!col)) (c.cd (Aff.smul (1 / 2) t))
    rw [c.rc_not, c.cd_half]; exact ray2
  · show FlipRay c.A (c.rc col) (c.cd (Aff.smul (1 / 2) t))
    rw [c.cd_half]; exact ray1
  · refine ⟨hh0, hhε, ?_, ?_⟩
    · rw [c.rc_not, c.cd_half, f2]; simp
    · rw [c.rc_not, c.cd_half, hr2, one_mul]
  · refine ⟨hh0, hhε, ?_, ?_⟩
    · rw [c.cd_half, f1]; simp
    · rw [c.cd_half, hr1, one_mul]
  · refine ⟨ht0, ht, ?_, ?_⟩
    · rw [c.rc_not, hn2]; simp
    · rw [c.rc_not, hl2, c.cd_half]; ring
  · refine ⟨ht0, ht, ?_, ?_⟩
    · rw [hn1]; simp
    · rw [hl1, zero_mul, cd_nil]

lemma launch_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) {col : Bool} {y : Aff}
    (h : launch Φ col y = true) : Launch c.A (c.rc col) (c.cd y) := by
  unfold launch at h
  cases hk : lookup Φ col y with
  | none => simp [hk] at h
  | some e =>
    obtain ⟨fl, d⟩ := e
    obtain ⟨hy0, -, hn, hl⟩ := c.lookup_sound hΦ hk
    simp only [hk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · left; rw [hn]; simp
    · right; exact mul_right_cancel₀ hy0 (by rw [hl, one_mul])

/-- Both robots idle at an entry from which a flight starts. -/
lemma idleGood_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) {col : Bool} {y : Aff}
    (h : idleGood Φ col y = true) : GoodIdle c.A (c.rc col) (c.cd y) := by
  unfold idleGood at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (c.launch_sound hΦ h)
  · cases hk : lookup Φ col y with
    | none => simp [hk] at h
    | some e =>
      obtain ⟨fl, d⟩ := e
      obtain ⟨hy0, -, hn, hl⟩ := c.lookup_sound hΦ hk
      simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
      refine Or.inr ⟨by rw [hn]; simp, c.lam_zero hy0 (by rw [hl, cd_nil]), ?_⟩
      have := c.launch_sound hΦ h2
      rwa [c.rc_not] at this

lemma flight_co (σ : St) (b : Bool) :
    co (other (c.ri b)) (c.pt (σ.get b).pos) (c.pt (σ.get (!b)).pos) =
        c.cd (if b then Aff.sub (σ.get b).pos (σ.get (!b)).pos
          else Aff.sub (σ.get (!b)).pos (σ.get b).pos) ∧
      co (other (c.ri b)) (c.pt (σ.get b).dest) (c.pt (σ.get (!b)).pos) =
        c.cd (if b then Aff.sub (σ.get b).dest (σ.get (!b)).pos
          else Aff.sub (σ.get (!b)).pos (σ.get b).dest) := by
  rw [← c.ri_not, c.co_ri, c.co_ri]
  cases b <;> simp

/-- A form that `howOK` accepts does not vanish. -/
lemma how_sound {Γ : List Aff} {Φ : List Fact} {Ψ : List Avoid} (hΓ : Pos Γ c.u)
    (hΦ : ∀ φ ∈ Φ, c.holds φ) (hΨ : ∀ ω ∈ Ψ, c.avoids ω) {f : Aff} {how : How}
    (h : howOK Γ Φ Ψ f how = true) : f.ev c.u ≠ 0 := by
  intro h0
  cases how with
  | pure i =>
    simp only [howOK] at h
    cases hi : Ψ[i]? with
    | none => simp [hi] at h
    | some ω =>
      cases ω with
      | pure k v =>
        simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨ha, hf⟩ := h
        have hav := hΨ _ (List.mem_of_getElem? hi)
        rw [hf, ev_smul, ev_sub, ev_var] at h0
        have ha' : (Aff.coef k f : ℝ) ≠ 0 := by exact_mod_cast ha
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact ha' h1
        · exact hav (sub_eq_zero.1 h1)
      | disp col y v => simp [hi] at h
  | disp i q cert =>
    simp only [howOK] at h
    cases hi : Ψ[i]? with
    | none => simp [hi] at h
    | some ω =>
      cases hq : Φ[q]? with
      | none =>
        rw [hi, hq] at h
        cases ω <;> simp at h
      | some φ =>
        rw [hi, hq] at h
        cases ω with
        | pure k v => simp at h
        | disp col y v =>
          cases φ with
          | ent col' y' fl d =>
            match d, h with
            | [(m, a)], h =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨rfl, rfl, rfl, ha⟩, hf⟩, hcert⟩ := h
              obtain ⟨hy0, hyε, -, hl⟩ := hΦ _ (List.mem_of_getElem? hq)
              have hav := hΨ _ (List.mem_of_getElem? hi)
              have hm : c.u m ≠ 0 := by
                have := NeCert.sound c.hu hΓ hcert
                simpa using this
              rw [hf, ev_smul, ev_sub, ev_var] at h0
              have ha' : (Aff.coef m f : ℝ) ≠ 0 := by exact_mod_cast ha
              have hmv : c.u m = v.ev c.u := by
                rcases mul_eq_zero.1 h0 with h1 | h1
                · exact absurd h1 ha'
                · exact sub_eq_zero.1 h1
              refine hav (by rw [← hmv]; exact hm) hy0 hyε ?_
              rw [hl]
              simp [cd, hmv]
            | [], h => simp at h
            | _ :: _ :: _, h => simp at h
          | ray _ _ => simp at h
          | seg _ _ _ => simp at h
          | pos _ => simp at h
          | neg _ => simp at h

/-- The four entries of a trap at the landing coordinate. -/
lemma trapEnts_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) (h : trapEnts Φ = true) :
    BadPair c.A c.κ c.t ∧ lamU c.A c.κ (c.t / 2) = 1 ∧ lamU c.A (!c.κ) (c.t / 2) = 1 ∧
      ncU c.A c.κ (c.t / 2) = !c.κ ∧ ncU c.A (!c.κ) (c.t / 2) = c.κ := by
  simp only [trapEnts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨-, -, a1, b1⟩ := c.lookup_sound hΦ h1
  obtain ⟨-, -, a2, b2⟩ := c.lookup_sound hΦ h2
  obtain ⟨-, -, a3, b3⟩ := c.lookup_sound hΦ h3
  obtain ⟨-, -, a4, b4⟩ := c.lookup_sound hΦ h4
  rw [c.cd_one, c.rc_false] at a1 b1
  rw [c.cd_one, c.rc_true] at a2 b2
  rw [c.cd_halfc, c.rc_false] at a3 b3
  rw [c.cd_halfc, c.rc_true] at a4 b4
  rw [cd_nil] at b1
  rw [c.cd_halfc] at b2
  have ht := c.ht
  have ht2 : c.t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
  refine ⟨⟨by simpa using a1, c.lam_zero ht b1, by simpa using a2, ?_⟩, ?_, ?_, by simpa using a3,
    by simpa using a4⟩
  · have : lamU c.A (!c.κ) c.t * c.t = (1 / 2) * c.t := by rw [b2]; ring
    exact mul_right_cancel₀ ht this
  · exact mul_right_cancel₀ ht2 (by rw [b3, one_mul])
  · exact mul_right_cancel₀ ht2 (by rw [b4, one_mul])

lemma hasPos_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) {col : Bool}
    (h : hasPos col Φ = true) : c.holds (.pos col) := by
  induction Φ with
  | nil => simp [hasPos] at h
  | cons φ Φ ih =>
    have hΦ' : ∀ φ ∈ Φ, c.holds φ := fun φ' h' => hΦ φ' (List.mem_cons_of_mem _ h')
    cases φ with
    | pos c' =>
      simp only [hasPos, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact hΦ _ List.mem_cons_self
      · exact ih hΦ' h
    | ent _ _ _ _ => exact ih hΦ' (by simpa [hasPos] using h)
    | ray _ _ => exact ih hΦ' (by simpa [hasPos] using h)
    | seg _ _ _ => exact ih hΦ' (by simpa [hasPos] using h)
    | neg _ => exact ih hΦ' (by simpa [hasPos] using h)

/-- Where there is no trap, a bad pair above two entries that reach has an
entry that keeps below: at the coordinate `t * w`, with `0 < w < 1/2`. -/
lemma exists_keep {nt : Bool × Bool} (hyp : c.Hyp nt) (hnt : nt.1 = true) (hr : |c.t| ≤ c.ε)
    {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) (h : trapEnts Φ = true) :
    ∃ (b : Bool) (w : ℝ), 0 < w ∧ w < 1 / 2 ∧ ncU c.A (c.rc b) (c.t * w) = c.rc b := by
  obtain ⟨hbad, hl1, hl2, hn1, hn2⟩ := c.trapEnts_sound hΦ h
  have hno : ¬ Trap c.A c.κ c.t := hyp.ntp hnt c.κ c.t (mul_self_pos.2 c.ht) hr
  have hray : ¬ (FlipRay c.A c.κ (c.t / 2) ∧ FlipRay c.A (!c.κ) (c.t / 2)) :=
    fun hh => hno ⟨hbad, hl1, hl2, hh.1, hh.2⟩
  have key : ∀ (b : Bool), ncU c.A (c.rc b) (c.t / 2) = !(c.rc b) →
      ¬ FlipRay c.A (c.rc b) (c.t / 2) →
      ∃ w : ℝ, 0 < w ∧ w < 1 / 2 ∧ ncU c.A (c.rc b) (c.t * w) = c.rc b := by
    intro b hflip hnr
    unfold FlipRay at hnr
    push_neg at hnr
    obtain ⟨θ, h0, h1, hk⟩ := hnr
    have hθ1 : θ ≠ 1 := by
      rintro rfl
      rw [one_mul, hflip] at hk
      revert hk
      cases c.rc b <;> simp
    refine ⟨θ / 2, by positivity, ?_, ?_⟩
    · have := lt_of_le_of_ne h1 hθ1
      linarith
    · rw [show c.t * (θ / 2) = θ * (c.t / 2) by ring]
      exact hk
  by_cases h1 : FlipRay c.A c.κ (c.t / 2)
  · have h2 : ¬ FlipRay c.A (!c.κ) (c.t / 2) := fun hh => hray ⟨h1, hh⟩
    obtain ⟨w, hw⟩ := key true (by rw [c.rc_true]; simpa using hn2) (by rw [c.rc_true]; exact h2)
    exact ⟨true, w, hw⟩
  · obtain ⟨w, hw⟩ := key false (by rw [c.rc_false]; exact hn1) (by rw [c.rc_false]; exact h1)
    exact ⟨false, w, hw⟩

lemma between_of_min_max {a p b : ℝ} (h1 : min a b ≤ p) (h2 : p ≤ max a b) : Between a p b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2; exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2; exact Or.inr ⟨h1, h2⟩

/-- A trap at the landing coordinate, on a side where both colours flip, and a
flight that is not doomed, from a positive start `s`: at some coordinate
`t * w` of the path, other than `t`, the colour flips and moves. -/
lemma exists_not_fs {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) (h : trapEnts Φ = true)
    (hp1 : hasPos false Φ = true) (hp2 : hasPos true Φ = true) {s : ℝ} (hr : c.RangeOK s)
    (hs : 0 < s) (hnd : ¬ Doomed c.A c.κ (c.t * s) c.t) :
    ∃ w : ℝ, 0 < w ∧ Between s w 1 ∧ w ≠ 1 ∧ |c.t * w| ≤ c.ε ∧
      ncU c.A c.κ (c.t * w) = !c.κ ∧ lamU c.A c.κ (c.t * w) ≠ 0 := by
  obtain ⟨hbad, hl1, hl2, hn1, hn2⟩ := c.trapEnts_sound hΦ h
  have q1 := c.hasPos_sound hΦ hp1
  have q2 := c.hasPos_sound hΦ hp2
  simp only [holds, c.rc_false, c.rc_true] at q1 q2
  have ht := c.ht
  have htt : 0 < c.t * c.t := mul_self_pos.2 ht
  have ray : ∀ (κ' : Colour), (∀ y, 0 < y * c.t → |y| ≤ c.ε → ncU c.A κ' y ≠ κ') →
      FlipRay c.A κ' (c.t / 2) := by
    intro κ' q θ h0 h1
    apply q
    · have : θ * (c.t / 2) * c.t = θ / 2 * (c.t * c.t) := by ring
      rw [this]; positivity
    · rw [abs_mul, abs_of_pos h0, abs_div, abs_two]
      have := abs_nonneg c.t
      nlinarith [hr.1]
  have htrap : Trap c.A c.κ c.t := ⟨hbad, hl1, hl2, ray _ q1, ray _ q2⟩
  have hex : ∃ z : ℝ, z ≠ 0 ∧ min (c.t * s) c.t ≤ z ∧ z ≤ max (c.t * s) c.t ∧
      ¬ (ncU c.A c.κ z = !c.κ ∧ lamU c.A c.κ z = 0) := by
    by_contra hcon
    push_neg at hcon
    exact hnd ⟨htrap, fun z hz h1 h2 => hcon z hz h1 h2⟩
  obtain ⟨z, hz0, hz1, hz2, hz3⟩ := hex
  have hbz : Between (c.t * s) z c.t := between_of_min_max hz1 hz2
  have hbw : Between s (z / c.t) 1 := by
    have := hbz.affine 0 (1 / c.t)
    have e1 : 0 + 1 / c.t * (c.t * s) = s := by rw [zero_add]; field_simp
    have e2 : 0 + 1 / c.t * z = z / c.t := by ring
    have e3 : 0 + 1 / c.t * c.t = 1 := by rw [zero_add]; field_simp
    rwa [e1, e2, e3] at this
  have hzt : c.t * (z / c.t) = z := by field_simp
  have hw0 : 0 < z / c.t := by
    rcases hbw with ⟨h1, -⟩ | ⟨h1, -⟩
    · linarith
    · linarith
  have hzε : |z| ≤ c.ε := abs_le_of_between hbz hr.2.1 hr.1
  have hflip : ncU c.A c.κ z = !c.κ := by
    apply bool_eq_not_of_ne
    apply q1 z _ hzε
    have : z * c.t = z / c.t * (c.t * c.t) := by field_simp
    rw [this]; positivity
  refine ⟨z / c.t, hw0, hbw, ?_, by rw [hzt]; exact hzε, by rw [hzt]; exact hflip, ?_⟩
  · intro h1
    rw [h1, mul_one] at hzt
    apply hz3
    rw [← hzt]
    exact ⟨hbad.1, hbad.2.1⟩
  · rw [hzt]
    exact fun hl => hz3 ⟨hflip, hl⟩

lemma spec_bdd {n : ℕ} {sp : Spec} (h : sp.ok n = true) : (sp.avoid n).bdd (n + 1) = true := by
  cases sp with
  | pure v =>
    simp only [Spec.ok] at h
    simp [Spec.avoid, Avoid.bdd, bdd_mono (Nat.le_succ n) h]
  | disp col y v =>
    simp only [Spec.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Spec.avoid, Avoid.bdd, h.1.2, bdd_mono (Nat.le_succ n) h.1.1]

end Ctx

lemma flyFacts_bdd {n : ℕ} {col : Bool} {s t : Aff} (hs : s.bdd n = true) (ht : t.bdd n = true) :
    ∀ φ ∈ flyFacts col s t, φ.bdd n = true := by
  have hh : (Aff.smul (1 / 2) t).bdd n = true := bdd_smul _ ht
  intro φ hφ
  simp only [flyFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fact.bdd, Bool.and_eq_true, hs, ht, hh, bdd_nil, and_self]

/-! ## The induction -/

/-- A tree that the checker accepts is a proof. -/
theorem tree_sound (nt : Bool × Bool) {lo hi : ℝ} (tr : Tree) :
    ∀ (n : ℕ) (S : Aff) (Γ : List Aff) (Φ : List Fact) (Ψ : List Avoid),
      checkTree nt n S Γ Φ Ψ tr = true → CB n S Γ Φ Ψ →
      ∀ c : Ctx, c.Sat nt lo hi S Γ Φ Ψ →
        GameStep c.δ c.A c.i lo hi (c.startCfg (S.ev c.u)) := by
  induction tr with
  | ask col y cc r tf tfs tfo tk tko ih1 ih2 ih3 ih4 ih5 =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hyb⟩, hc⟩, hrg⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
    obtain ⟨sp, sn⟩ := NeCert.sign c.hu hs.pos hc
    have hy0 : y.ev c.u ≠ 0 := NeCert.sound c.hu hs.pos hc
    have hcd0 : c.cd y ≠ 0 := c.cd_ne hy0
    have hyε : |c.cd y| ≤ c.ε := c.rng_sound hs.pos hrg hs.rng
    have hup : if cc.isPos = true then 0 < y.ev c.u else y.ev c.u < 0 := by
      cases hp : cc.isPos
      · simpa using sn hp
      · simpa using sp hp
    have hyb' : y.bdd (n + 1) = true := bdd_mono (Nat.le_succ n) hyb
    have hb' : CB (n + 1) S (Γ ++ strictly cc.isPos n [] y) Φ Ψ :=
      (hb.mono (Nat.le_succ n)).appΓ (bdd_strictly (Nat.lt_succ_self n) (bdd_nil _) hyb')
    have hvar : (Aff.var n).bdd (n + 1) = true := bdd_var (Nat.lt_succ_self n)
    by_cases hk : ncU c.A (c.rc col) (c.cd y) = c.rc col
    · have hnc : ncU c.A (c.rc col) (c.cd y) = xor (c.rc col) false := by rw [hk]; simp
      rcases c.lam_cases (c.rc col) hcd0 hyε with hl | hl | ⟨hl0, hl1⟩
      · exact absurd hl (c.hz.keep _ _ hcd0 hyε hk)
      · exact ih5 n S Γ _ Ψ h5 (hb.consFact (by simp [Fact.bdd, hyb])) c
          (hs.consFact ⟨hcd0, hyε, hnc, by rw [hl, one_mul]⟩)
      · exact c.goal_upd hb.s _ hn0 (ih4 (n + 1) S _ _ Ψ h4
          (hb'.consFact (by simp [Fact.bdd, hyb', hvar])) _
          (Ctx.sat_generic hs hb hn0 hyb hup hyε hnc hl0 hl1))
    · have hnc : ncU c.A (c.rc col) (c.cd y) = xor (c.rc col) true := by
        rw [bool_eq_not_of_ne hk]; simp
      rcases c.lam_cases (c.rc col) hcd0 hyε with hl | hl | ⟨hl0, hl1⟩
      · exact ih2 n S Γ _ Ψ h2 (hb.consFact (by simp [Fact.bdd, hyb, bdd_nil])) c
          (hs.consFact ⟨hcd0, hyε, hnc, by rw [hl, zero_mul, Ctx.cd_nil]⟩)
      · exact ih3 n S Γ _ Ψ h3 (hb.consFact (by simp [Fact.bdd, hyb])) c
          (hs.consFact ⟨hcd0, hyε, hnc, by rw [hl, one_mul]⟩)
      · exact c.goal_upd hb.s _ hn0 (ih1 (n + 1) S _ _ Ψ h1
          (hb'.consFact (by simp [Fact.bdd, hyb', hvar])) _
          (Ctx.sat_generic hs hb hn0 hyb hup hyε hnc hl0 hl1))
  | cut f j p ng z ihp ihn ihz =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hfb, ha⟩, hp⟩, hng⟩, hz⟩ := h
    rcases lt_trichotomy 0 (f.ev c.u) with h0 | h0 | h0
    · exact ihp n S _ Φ Ψ hp (hb.appΓ (by simpa using hfb)) c (hs.appΓ (pos_single h0))
    · have ha' : (Aff.coef j f : ℝ) ≠ 0 := by exact_mod_cast ha
      have hu : c.u j = (Aff.smul (-1 / Aff.coef j f) (Aff.erase j f)).ev c.u := by
        rw [ev_smul]
        have := ev_coef_erase j f c.u
        rw [← h0] at this
        push_cast
        field_simp
        linarith
      have hrb : (Aff.smul (-1 / Aff.coef j f) (Aff.erase j f)).bdd n = true :=
        bdd_smul _ (bdd_erase j hfb)
      have hcb : CB n (Aff.subst j (Aff.smul (-1 / Aff.coef j f) (Aff.erase j f)) S)
          (nonConst (Γ.map (Aff.subst j (Aff.smul (-1 / Aff.coef j f) (Aff.erase j f)))))
          (Φ.map (Fact.subst j (Aff.smul (-1 / Aff.coef j f) (Aff.erase j f))))
          (Ψ.map (Avoid.subst j (Aff.smul (-1 / Aff.coef j f) (Aff.erase j f)))) := by
        refine ⟨bdd_subst j hrb hb.s, ?_, ?_, ?_⟩
        · intro g hg
          obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hg).1
          exact bdd_subst j hrb (hb.g g0 hg0)
        · intro φ hφ
          obtain ⟨φ0, hφ0, rfl⟩ := List.mem_map.1 hφ
          exact fact_bdd_subst j hrb (hb.f φ0 hφ0)
        · intro ω hω
          obtain ⟨ω0, hω0, rfl⟩ := List.mem_map.1 hω
          exact avoid_bdd_subst j hrb (hb.a ω0 hω0)
      have := ihz n _ _ _ _ hz hcb c
        ⟨hs.hyp, pos_nonConst_map hs.pos _ (ev_subst hu), by rw [ev_subst hu]; exact hs.rng,
          by rw [ev_subst hu]; exact hs.box, by rw [ev_subst hu]; exact hs.nd,
          fun φ hφ => by
            obtain ⟨φ0, hφ0, rfl⟩ := List.mem_map.1 hφ
            exact (c.holds_subst hu φ0).2 (hs.facts φ0 hφ0),
          fun ω hω => by
            obtain ⟨ω0, hω0, rfl⟩ := List.mem_map.1 hω
            exact (c.avoids_subst hu ω0).2 (hs.av ω0 hω0)⟩
      rwa [ev_subst hu] at this
    · exact ihn n S _ Φ Ψ hng (hb.appΓ (by simpa using bdd_neg hfb)) c
        (hs.appΓ (pos_single (by rw [ev_neg]; linarith)))
  | cutA f how p ng ihp ihn =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hfb, hhow⟩, hp⟩, hng⟩ := h
    have hne := c.how_sound hs.pos hs.facts hs.av hhow
    rcases lt_or_gt_of_ne hne with h0 | h0
    · exact ihn n S _ Φ Ψ hng (hb.appΓ (by simpa using bdd_neg hfb)) c
        (hs.appΓ (pos_single (by rw [ev_neg]; linarith)))
    · exact ihp n S _ Φ Ψ hp (hb.appΓ (by simpa using hfb)) c (hs.appΓ (pos_single h0))
  | gen ya yb cc r1 r2 av child ih =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hn, hab⟩, hbb⟩, hc⟩, -⟩, -⟩, hav⟩, hch⟩ := h
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
    obtain ⟨sp, sn⟩ := NeCert.sign c.hu hs.pos hc
    have key : ∃ θ : ℝ, (if cc.isPos = true then ya.ev c.u < θ ∧ θ < yb.ev c.u
          else yb.ev c.u < θ ∧ θ < ya.ev c.u) ∧
        ∀ ω ∈ av.map (Spec.avoid n), (c.upd n θ hn0).avoids ω := by
      cases hp : cc.isPos
      · have := sn hp
        rw [ev_sub] at this
        obtain ⟨θ, h1, h2, h3⟩ := Ctx.exists_generic hs.hyp hn0 av hav
          (show yb.ev c.u < ya.ev c.u by linarith)
        exact ⟨θ, by simpa using ⟨h1, h2⟩, h3⟩
      · have := sp hp
        rw [ev_sub] at this
        obtain ⟨θ, h1, h2, h3⟩ := Ctx.exists_generic hs.hyp hn0 av hav
          (show ya.ev c.u < yb.ev c.u by linarith)
        exact ⟨θ, by simpa using ⟨h1, h2⟩, h3⟩
    obtain ⟨θ, hθ, havd⟩ := key
    refine c.goal_upd hb.s θ hn0 (ih (n + 1) S _ Φ _ hch ?_ _ ?_)
    · refine ((hb.mono (Nat.le_succ n)).appΓ (bdd_strictly (Nat.lt_succ_self n)
        (bdd_mono (Nat.le_succ n) hab) (bdd_mono (Nat.le_succ n) hbb))).appΨ ?_
      intro ω hω
      obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hω
      exact Ctx.spec_bdd (List.all_eq_true.1 hav sp hsp)
    · refine ((hs.upd hb θ hn0).appΓ (pos_strictly ?_)).appΨ havd
      rw [c.upd_self, c.ev_upd hab, c.ev_upd hbb]
      exact hθ
  | fly path b c1 c2 r1 r2 child ih =>
    intro n S Γ Φ Ψ h hb c hs
    have hinv := c.inv_start hs.box
    simp only [checkTree] at h
    cases hrun : run Γ Φ (start S) path with
    | none => simp [hrun] at h
    | some σ =>
      simp only [hrun, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, hM⟩, hcol⟩, hdz⟩, hdx⟩, hc1⟩, hc2⟩, hr1⟩, hr2⟩, hsb⟩, htb⟩,
        hchild⟩ := h
      obtain ⟨l, ok, e, fr, fx, fz, inv⟩ := c.run_sound hs.pos hs.facts path _ _ hinv hrun
      rw [c.cfg_start] at ok e
      obtain ⟨hco1, hco2⟩ := c.flight_co σ b
      have ht0 := c.cd_ne (NeCert.sound c.hu hs.pos hc1)
      have hsε := c.rng_sound hs.pos hr1 hs.rng
      have htε := c.rng_sound hs.pos hr2 hs.rng
      have hemz : (c.i, Event.em) ∈ l := by
        rcases fz hdz with h | h
        · simp [start] at h
        · exact h
      by_cases hD : Doomed c.A (c.rc (σ.get (!b)).col)
          (c.cd (if b then Aff.sub (σ.get b).pos (σ.get (!b)).pos
            else Aff.sub (σ.get (!b)).pos (σ.get b).pos))
          (c.cd (if b then Aff.sub (σ.get b).dest (σ.get (!b)).pos
            else Aff.sub (σ.get (!b)).pos (σ.get b).dest))
      · rcases hchild with hnt | hchild
        · exfalso
          obtain ⟨sp, sn⟩ := NeCert.sign c.hu hs.pos hc1
          have htt : 0 < c.t * c.t := mul_self_pos.2 c.ht
          cases hp : c1.isPos
          · rw [hp] at hnt
            simp only [Bool.false_eq_true, if_false] at hnt
            refine hs.hyp.ntn hnt _ _ ?_ htε hD.1
            have := sn hp
            unfold Ctx.cd
            nlinarith
          · rw [hp] at hnt
            simp only [if_true] at hnt
            refine hs.hyp.ntp hnt _ _ ?_ htε hD.1
            have := sp hp
            unfold Ctx.cd
            nlinarith
        · exact ih n S Γ _ Ψ hchild (hb.appFacts (flyFacts_bdd hsb htb)) c
            (hs.appFacts (c.flyFacts_hold ht0 hsε htε hD))
      · refine ⟨l, ok, fr, hemz, Or.inr ⟨c.ri b, c.rc (σ.get (!b)).col, c.pt (σ.get b).pos,
          c.pt (σ.get b).dest, c.pt (σ.get (!b)).pos, ?_, ?_, ?_, (inv b).1, (inv b).2.1,
          (inv (!b)).1, ?_, ?_⟩⟩
        · rw [e, c.cfg_eq σ b]
          unfold Ctx.rob flightCfg
          rw [hI, hM, hcol]
        · have := NeCert.sound c.hu hs.pos hc2
          apply c.pt_ne
          intro h0
          apply this
          cases b <;> simp only [ev_sub, Bool.false_eq_true, if_false, if_true] at h0 ⊢ <;>
            linarith
        · have := NeCert.sound c.hu hs.pos hc1
          apply c.pt_ne
          intro h0
          apply this
          cases b <;> simp only [ev_sub, Bool.false_eq_true, if_false, if_true] at h0 ⊢ <;>
            linarith
        · rw [hco1, hco2]; exact hD
        · rw [← c.ri_not]
          cases b
          · simpa [Ctx.ri] using hemz
          · have hx : σ.dx = true := by simpa using hdx
            rcases fx hx with h | h
            · simp [start] at h
            · simpa [Ctx.ri] using h
  | idle path cc =>
    intro n S Γ Φ Ψ h hb c hs
    have hinv := c.inv_start hs.box
    simp only [checkTree] at h
    cases hrun : run Γ Φ (start S) path with
    | none => simp [hrun] at h
    | some σ =>
      simp only [hrun, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hIx, hIz⟩, hcol⟩, hdz⟩, hcc⟩, hgood⟩ := h
      obtain ⟨l, ok, e, fr, fx, fz, inv⟩ := c.run_sound hs.pos hs.facts path _ _ hinv hrun
      rw [c.cfg_start] at ok e
      have hemz : (c.i, Event.em) ∈ l := by
        rcases fz hdz with h | h
        · simp [start] at h
        · exact h
      have hco := c.co_ri false σ.z.pos σ.x.pos
      simp only [Ctx.ri, Bool.false_eq_true, if_false] at hco
      refine ⟨l, ok, fr, hemz, Or.inl ⟨c.rc σ.x.col, c.pt σ.z.pos, c.pt σ.x.pos, ?_, ?_,
        (inv true).1, (inv false).1, ?_⟩⟩
      · rw [e]
        unfold Ctx.cfg Ctx.rob
        rw [hIx, hIz, hcol]
      · exact c.pt_ne (NeCert.sound c.hu hs.pos hcc)
      · rw [hco]
        exact c.idleGood_sound hs.facts hgood
  | contra a b cl =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree] at h
    cases ha : Φ[a]? with
    | none => simp [ha] at h
    | some fa =>
      cases hb' : Φ[b]? with
      | none => simp [ha, hb'] at h
      | some fb =>
        simp only [ha, hb'] at h
        exact (c.clash_sound hs.pos h (hs.facts _ (List.mem_of_getElem? ha))
          (hs.facts _ (List.mem_of_getElem? hb'))).elim
  | witK wk wko bk bko ih1 ih2 ih3 ih4 =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hn, hnt⟩, htr⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
    obtain ⟨b, w, hw0, hw1, hkeep⟩ := c.exists_keep hs.hyp hnt hs.rng.1 hs.facts htr
    have hvar : (Aff.var n).bdd (n + 1) = true := bdd_var (Nat.lt_succ_self n)
    have hb1 : CB (n + 1) S (Γ ++ strictly true n [] (Aff.const (1 / 2))) Φ Ψ :=
      (hb.mono (Nat.le_succ n)).appΓ (bdd_strictly (Nat.lt_succ_self n) (bdd_nil _)
        (bdd_const (Nat.succ_pos n) _))
    have hs1 : (c.upd n w hn0).Sat nt lo hi S (Γ ++ strictly true n [] (Aff.const (1 / 2))) Φ Ψ := by
      refine (hs.upd hb w hn0).appΓ (pos_strictly ?_)
      simp only [if_true, c.upd_self, ev_nil, Ctx.evc]
      push_cast
      exact ⟨hw0, hw1⟩
    have hcd : (c.upd n w hn0).cd (Aff.var n) = c.t * w := c.cd_var_upd n w hn0
    have hy0 : (c.upd n w hn0).cd (Aff.var n) ≠ 0 := by
      rw [hcd]; exact mul_ne_zero c.ht hw0.ne'
    have hyε : |(c.upd n w hn0).cd (Aff.var n)| ≤ c.ε := by
      rw [hcd, abs_mul, abs_of_pos hw0]
      have := abs_nonneg c.t
      nlinarith [hs.rng.1]
    have hk' : ncU c.A (c.rc b) ((c.upd n w hn0).cd (Aff.var n)) = c.rc b := by
      rw [hcd]; exact hkeep
    have hnc : ncU (c.upd n w hn0).A ((c.upd n w hn0).rc b) ((c.upd n w hn0).cd (Aff.var n)) =
        xor ((c.upd n w hn0).rc b) false := by
      show ncU c.A (c.rc b) ((c.upd n w hn0).cd (Aff.var n)) = xor (c.rc b) false
      rw [hk']; simp
    refine c.goal_upd hb.s w hn0 ?_
    rcases (c.upd n w hn0).lam_cases ((c.upd n w hn0).rc b) hy0 hyε with hl | hl | ⟨hl0, hl1⟩
    · exact absurd hl ((c.upd n w hn0).hz.keep _ _ hy0 hyε hk')
    · have hs2 := hs1.consFact (φ := .ent b (Aff.var n) false (Aff.var n))
        ⟨hy0, hyε, hnc, by rw [hl, one_mul]⟩
      have hb2 : CB (n + 1) S (Γ ++ strictly true n [] (Aff.const (1 / 2)))
          (.ent b (Aff.var n) false (Aff.var n) :: Φ) Ψ := hb1.consFact (by simp [Fact.bdd, hvar])
      cases b
      · exact ih2 (n + 1) S _ _ Ψ h2 hb2 _ hs2
      · exact ih4 (n + 1) S _ _ Ψ h4 hb2 _ hs2
    · have hup : if true = true then 0 < (Aff.var n).ev (c.upd n w hn0).u
          else (Aff.var n).ev (c.upd n w hn0).u < 0 := by
        simp only [if_true, ev_var, c.upd_self]; exact hw0
      have hs2 := Ctx.sat_generic hs1 hb1 (Nat.succ_ne_zero n) hvar hup hyε hnc hl0 hl1
      have hb2 : CB (n + 1 + 1) S
          (Γ ++ strictly true n [] (Aff.const (1 / 2)) ++ strictly true (n + 1) [] (Aff.var n))
          (.ent b (Aff.var n) false (Aff.var (n + 1)) :: Φ) Ψ :=
        ((hb1.mono (Nat.le_succ _)).appΓ (bdd_strictly (Nat.lt_succ_self _) (bdd_nil _)
          (bdd_mono (Nat.le_succ _) hvar))).consFact
          (by simp [Fact.bdd, bdd_mono (Nat.le_succ _) hvar, bdd_var (Nat.lt_succ_self (n + 1))])
      cases b
      · exact (c.upd n w hn0).goal_upd (bdd_mono (Nat.le_succ n) hb.s) _ (Nat.succ_ne_zero n)
          (ih1 (n + 2) S _ _ Ψ h1 hb2 _ hs2)
      · exact (c.upd n w hn0).goal_upd (bdd_mono (Nat.le_succ n) hb.s) _ (Nat.succ_ne_zero n)
          (ih3 (n + 2) S _ _ Ψ h3 hb2 _ hs2)
  | witD cs c1 sf sfo cf cfo ih1 ih2 ih3 ih4 =>
    intro n S Γ Φ Ψ h hb c hs
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hSb⟩, htr⟩, hp1⟩, hp2⟩, hcs⟩, hc1⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
    have hs0 : 0 < S.ev c.u := PosCert.sound c.hu hs.pos hcs
    obtain ⟨sp, sn⟩ := NeCert.sign c.hu hs.pos hc1
    obtain ⟨w, hw0, hbw, hw1, hwε, hflip, hlam⟩ :=
      c.exists_not_fs hs.facts htr hp1 hp2 hs.rng hs0 hs.nd
    have hvar : (Aff.var n).bdd (n + 1) = true := bdd_var (Nat.lt_succ_self n)
    have hSb' : S.bdd (n + 1) = true := bdd_mono (Nat.le_succ n) hSb
    by_cases hws : w = S.ev c.u
    · -- the witness is the start of the flight
      have hcd : c.cd S = c.t * w := by rw [hws]; rfl
      have hy0 : c.cd S ≠ 0 := by rw [hcd]; exact mul_ne_zero c.ht hw0.ne'
      have hyε : |c.cd S| ≤ c.ε := by rw [hcd]; exact hwε
      have hnc : ncU c.A (c.rc false) (c.cd S) = xor (c.rc false) true := by
        rw [hcd, c.rc_false, hflip]; simp
      have hup : if true = true then 0 < S.ev c.u else S.ev c.u < 0 := by simpa using hs0
      rcases c.lam_cases (c.rc false) hy0 hyε with hl | hl | ⟨hl0, hl1⟩
      · rw [hcd, c.rc_false] at hl
        exact absurd hl hlam
      · exact ih2 n S Γ _ Ψ h2 (hb.consFact (by simp [Fact.bdd, hSb])) c
          (hs.consFact ⟨hy0, hyε, hnc, by rw [hl, one_mul]⟩)
      · exact c.goal_upd hb.s _ hn0 (ih1 (n + 1) S _ _ Ψ h1
          (((hb.mono (Nat.le_succ n)).appΓ (bdd_strictly (Nat.lt_succ_self n) (bdd_nil _)
            hSb')).consFact (by simp [Fact.bdd, hSb', hvar])) _
          (Ctx.sat_generic hs hb hn0 hSb hup hyε hnc hl0 hl1))
    · -- the witness is strictly inside the path
      have hb1 : CB (n + 1) S (Γ ++ strictly c1.isPos n S (Aff.const 1)) Φ Ψ :=
        (hb.mono (Nat.le_succ n)).appΓ (bdd_strictly (Nat.lt_succ_self n) hSb'
          (bdd_const (Nat.succ_pos n) _))
      have hs1 : (c.upd n w hn0).Sat nt lo hi S (Γ ++ strictly c1.isPos n S (Aff.const 1)) Φ Ψ := by
        refine (hs.upd hb w hn0).appΓ (pos_strictly ?_)
        rw [c.upd_self, c.ev_upd hSb]
        simp only [Ctx.evc]
        push_cast
        cases hp : c1.isPos
        · have := sn hp
          rw [ev_sub, c.evc] at this
          push_cast at this
          simp only [Bool.false_eq_true, if_false]
          rcases hbw with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · exact absurd (lt_of_le_of_lt (le_trans q1 q2) (by linarith)) (lt_irrefl _)
          · exact ⟨lt_of_le_of_ne q1 (Ne.symm hw1), lt_of_le_of_ne q2 hws⟩
        · have := sp hp
          rw [ev_sub, c.evc] at this
          push_cast at this
          simp only [if_true]
          rcases hbw with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · exact ⟨lt_of_le_of_ne q1 (Ne.symm hws), lt_of_le_of_ne q2 hw1⟩
          · exact absurd (lt_of_le_of_lt (le_trans q1 q2) (by linarith)) (lt_irrefl _)
      have hcd : (c.upd n w hn0).cd (Aff.var n) = c.t * w := c.cd_var_upd n w hn0
      have hy0 : (c.upd n w hn0).cd (Aff.var n) ≠ 0 := by
        rw [hcd]; exact mul_ne_zero c.ht hw0.ne'
      have hyε : |(c.upd n w hn0).cd (Aff.var n)| ≤ c.ε := by rw [hcd]; exact hwε
      have hnc : ncU (c.upd n w hn0).A ((c.upd n w hn0).rc false)
          ((c.upd n w hn0).cd (Aff.var n)) = xor ((c.upd n w hn0).rc false) true := by
        show ncU c.A (c.rc false) ((c.upd n w hn0).cd (Aff.var n)) = xor (c.rc false) true
        rw [hcd, c.rc_false, hflip]; simp
      refine c.goal_upd hb.s w hn0 ?_
      rcases (c.upd n w hn0).lam_cases ((c.upd n w hn0).rc false) hy0 hyε with
        hl | hl | ⟨hl0, hl1⟩
      · have hl' : lamU c.A (c.rc false) ((c.upd n w hn0).cd (Aff.var n)) = 0 := hl
        rw [hcd, c.rc_false] at hl'
        exact absurd hl' hlam
      · exact ih4 (n + 1) S _ _ Ψ h4 (hb1.consFact (by simp [Fact.bdd, hvar])) _
          (hs1.consFact ⟨hy0, hyε, hnc, by rw [hl, one_mul]⟩)
      · have hup : if true = true then 0 < (Aff.var n).ev (c.upd n w hn0).u
            else (Aff.var n).ev (c.upd n w hn0).u < 0 := by
          simp only [if_true, ev_var, c.upd_self]; exact hw0
        have hs2 := Ctx.sat_generic hs1 hb1 (Nat.succ_ne_zero n) hvar hup hyε hnc hl0 hl1
        have hb2 : CB (n + 1 + 1) S
            (Γ ++ strictly c1.isPos n S (Aff.const 1) ++ strictly true (n + 1) [] (Aff.var n))
            (.ent false (Aff.var n) true (Aff.var (n + 1)) :: Φ) Ψ :=
          ((hb1.mono (Nat.le_succ _)).appΓ (bdd_strictly (Nat.lt_succ_self _) (bdd_nil _)
            (bdd_mono (Nat.le_succ _) hvar))).consFact
            (by simp [Fact.bdd, bdd_mono (Nat.le_succ _) hvar, bdd_var (Nat.lt_succ_self (n + 1))])
        exact (c.upd n w hn0).goal_upd hSb' _ (Nat.succ_ne_zero n)
          (ih3 (n + 2) S _ _ Ψ h3 hb2 _ hs2)

end

end FF

end RegularLights
