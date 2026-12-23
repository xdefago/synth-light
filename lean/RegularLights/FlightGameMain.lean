import RegularLights.FlightGameSound
import RegularLights.FlightGameCert

/-!
# The flight game: the statement

`flight_game`: from a flight that is not doomed, the adversary reaches another
one, or both robots idle at an entry from which a flight starts.

The proof splits the flights into eight families, by the entries of the
algorithm at the landing coordinate `t` and at `t / 2`. For each family
`FlightGameCert.lean` gives covers of the values of the parameters, which the
kernel has checked, and `FG.cover_sound` turns them into the statement.

`no_mirror_threeMoves`: no algorithm with the three moves solves rendezvous
with fixed frames.
-/

namespace RegularLights
namespace FG
noncomputable section

/-! ## The families -/

/-- A family with one parameter: the start of the flight. -/
lemma game_one {fam : ℕ} {cov0 cov1 : Cover}
    (h0 : checkCover fam ⟨0, 1, 0⟩ ⟨0, 0, 0⟩ [⟨1, -1, 0⟩] cov0 = true)
    (h1 : checkCover fam ⟨0, 1, 0⟩ ⟨0, 0, 0⟩ [⟨-1, 1, 0⟩] cov1 = true)
    (c : Ctx) {lo hi : ℝ} (hs : c.u.1 ≠ 1) (hr : c.RangeOK c.u.1) (hbox : c.BoxOK lo hi c.u.1)
    (hfam : c.FamHyp fam 0) : GameStep c.δ c.A c.i lo hi (c.startCfg c.u.1) := by
  have eS : (Aff.mk 0 1 0).ev c.u = c.u.1 := by simp [Aff.ev]
  have eC : (Aff.mk 0 0 0).ev c.u = 0 := by simp [Aff.ev]
  rcases lt_or_gt_of_ne hs with h | h
  · have hΓ : Pos [(⟨1, -1, 0⟩ : Aff)] c.u := by
      intro g hg
      rw [List.mem_singleton.1 hg]
      simp [Aff.ev]; linarith
    have := cover_sound fam cov0 _ _ _ h0 c hΓ (by rw [eS]; exact hr) (by rw [eS]; exact hbox)
      (by rw [eC]; exact hfam)
    rwa [eS] at this
  · have hΓ : Pos [(⟨-1, 1, 0⟩ : Aff)] c.u := by
      intro g hg
      rw [List.mem_singleton.1 hg]
      simp [Aff.ev]; linarith
    have := cover_sound fam cov1 _ _ _ h1 c hΓ (by rw [eS]; exact hr) (by rw [eS]; exact hbox)
      (by rw [eC]; exact hfam)
    rwa [eS] at this

/-- A family with a second parameter between `0` and `1 / 2`. -/
lemma game_keep {fam : ℕ} {cov0 cov1 : Cover}
    (h0 : checkCover fam ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ [⟨1, -1, 0⟩, ⟨0, 0, 1⟩, ⟨1/2, 0, -1⟩] cov0 = true)
    (h1 : checkCover fam ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ [⟨-1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1/2, 0, -1⟩] cov1 = true)
    (c : Ctx) {lo hi : ℝ} (hs : c.u.1 ≠ 1) (hc0 : 0 < c.u.2) (hc1 : c.u.2 < 1 / 2)
    (hr : c.RangeOK c.u.1) (hbox : c.BoxOK lo hi c.u.1) (hfam : c.FamHyp fam c.u.2) :
    GameStep c.δ c.A c.i lo hi (c.startCfg c.u.1) := by
  have eS : (Aff.mk 0 1 0).ev c.u = c.u.1 := by simp [Aff.ev]
  have eC : (Aff.mk 0 0 1).ev c.u = c.u.2 := by simp [Aff.ev]
  rcases lt_or_gt_of_ne hs with h | h
  · have hΓ : Pos [(⟨1, -1, 0⟩ : Aff), ⟨0, 0, 1⟩, ⟨1/2, 0, -1⟩] c.u := by
      intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [Aff.ev] <;> linarith
    have := cover_sound fam cov0 _ _ _ h0 c hΓ (by rw [eS]; exact hr) (by rw [eS]; exact hbox)
      (by rw [eC]; exact hfam)
    rwa [eS] at this
  · have hΓ : Pos [(⟨-1, 1, 0⟩ : Aff), ⟨0, 0, 1⟩, ⟨1/2, 0, -1⟩] c.u := by
      intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [Aff.ev] <;> linarith
    have := cover_sound fam cov1 _ _ _ h1 c hΓ (by rw [eS]; exact hr) (by rw [eS]; exact hbox)
      (by rw [eC]; exact hfam)
    rwa [eS] at this

/-- The family of the traps: the second parameter is a coordinate of the path. -/
lemma game_trap (c : Ctx) {lo hi : ℝ} (hw0 : c.u.2 ≠ 0) (hw1 : c.u.2 ≠ 1)
    (hbt : Between c.u.1 c.u.2 1) (hr : c.RangeOK c.u.1) (hbox : c.BoxOK lo hi c.u.1)
    (hfam : c.FamHyp 7 c.u.2) : GameStep c.δ c.A c.i lo hi (c.startCfg c.u.1) := by
  have eS : (Aff.mk 0 1 0).ev c.u = c.u.1 := by simp [Aff.ev]
  have eC : (Aff.mk 0 0 1).ev c.u = c.u.2 := by simp [Aff.ev]
  have fin : ∀ {C : Aff} {Γ : List Aff} {cov : Cover}, checkCover 7 ⟨0, 1, 0⟩ C Γ cov = true →
      C.ev c.u = c.u.2 → Pos Γ c.u → GameStep c.δ c.A c.i lo hi (c.startCfg c.u.1) := by
    intro C Γ cov h hC hΓ
    have := cover_sound 7 cov _ _ _ h c hΓ (by rw [eS]; exact hr) (by rw [eS]; exact hbox)
      (by rw [hC]; exact hfam)
    rwa [eS] at this
  rcases hbt with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · -- s ≤ c ≤ 1
    have hc1 : c.u.2 < 1 := lt_of_le_of_ne b2 hw1
    rcases eq_or_lt_of_le b1 with he | hlt
    · rcases lt_or_gt_of_ne (he ▸ hw0) with hneg | hpos
      · refine fin Cert.cov7_4_ok (by rw [eS, he]) ?_
        intro g hg
        rw [List.mem_singleton.1 hg]
        simp [Aff.ev]; linarith
      · refine fin Cert.cov7_5_ok (by rw [eS, he]) ?_
        intro g hg
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
        rcases hg with rfl | rfl <;> simp [Aff.ev] <;> linarith
    · rcases lt_or_gt_of_ne hw0 with hneg | hpos
      · refine fin Cert.cov7_3_ok eC ?_
        intro g hg
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
        rcases hg with rfl | rfl <;> simp [Aff.ev] <;> linarith
      · refine fin Cert.cov7_2_ok eC ?_
        intro g hg
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> simp [Aff.ev] <;> linarith
  · -- 1 ≤ c ≤ s
    have hc1 : 1 < c.u.2 := lt_of_le_of_ne b1 (Ne.symm hw1)
    rcases eq_or_lt_of_le b2 with he | hlt
    · refine fin Cert.cov7_1_ok (by rw [eS, he]) ?_
      intro g hg
      rw [List.mem_singleton.1 hg]
      simp [Aff.ev]; linarith
    · refine fin Cert.cov7_0_ok eC ?_
      intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [Aff.ev] <;> linarith

/-! ## The statement -/

namespace Ctx

variable (c : Ctx)

lemma cd_one : c.cd (Aff.const 1) = c.t := by simp [cd]

lemma cd_half1 : c.cd (Aff.const (1 / 2)) = c.t / 2 := by
  simp [cd]; ring

lemma rc_false : c.rc false = c.κ := by simp [rc]

lemma rc_true : c.rc true = !c.κ := by simp [rc]

lemma holds_ent {col : Bool} {y : Aff} {k : Kind} {yr : ℝ} {κ' : Colour} (hy : c.cd y = yr)
    (hκ : c.rc col = κ') (h0 : yr ≠ 0) (hε : |yr| ≤ c.ε) (hk : IsKind c.A κ' yr k) :
    c.holds (.ent col y k) := by
  subst hy hκ
  exact ⟨h0, hε, hk⟩

lemma holds_nt {col : Bool} {y : Aff} {k : Kind} {yr : ℝ} {κ' : Colour} (hy : c.cd y = yr)
    (hκ : c.rc col = κ') (h0 : yr ≠ 0) (hε : |yr| ≤ c.ε) (hk : ¬ IsKind c.A κ' yr k) :
    c.holds (.nt col y k) := by
  subst hy hκ
  exact ⟨h0, hε, hk⟩

end Ctx

lemma between_of_min_max {a p b : ℝ} (h1 : min a b ≤ p) (h2 : p ≤ max a b) : Between a p b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2; exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2; exact Or.inr ⟨h1, h2⟩

lemma not_isKind_of_keep {A : Algorithm} {κ : Colour} {y : ℝ} (h : ncU A κ y = κ) {k : Kind}
    (hk : k.flips = true) : ¬ IsKind A κ y k := by
  rintro ⟨h1, -⟩
  rw [h, hk] at h1
  revert h1
  cases κ <;> simp

end

end FG

open FG in
/-- **From a flight that is not doomed.** Robot `i` is in flight from `a` to
`ℓ` and the other robot is idle at `x`, both with colour `κ`; the three places
lie in a segment of length at most `ε`, up to which the algorithm has the
three moves, no entry that keeps and stays, and no coordinate where both
colours stay. If the flight is not doomed, and if every entry on the side of
its landing coordinate flips when that coordinate carries a trap with toggling
colour `κ`, then the adversary reaches both robots idle at an entry from which
a flight starts, or another flight that is not doomed (`GameStep`).

The proof is a case analysis that the kernel checks: see
`FlightGameCert.lean`. -/
theorem flight_game {δ ε : ℝ} {A : Algorithm} (hz : ThreeZone A ε) (i : Fin 2) (κ : Colour)
    {a ℓ x lo hi : ℝ} (hal : a ≠ ℓ) (hxl : x ≠ ℓ) (hw : hi - lo ≤ ε)
    (ha : lo ≤ a ∧ a ≤ hi) (hl : lo ≤ ℓ ∧ ℓ ≤ hi) (hx : lo ≤ x ∧ x ≤ hi)
    (hnd : ¬ Doomed A κ (co (other i) a x) (co (other i) ℓ x))
    (hside : Trap A κ (co (other i) ℓ x) →
      ∀ κ' y, 0 < y * co (other i) ℓ x → |y| ≤ ε → ncU A κ' y ≠ κ') :
    GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
  obtain ⟨t, ht⟩ : ∃ t, t = co (other i) ℓ x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = co (other i) a x := ⟨_, rfl⟩
  rw [← ht, ← hs] at hnd
  rw [← ht] at hside
  have hσ : sg (other i) * sg (other i) = 1 := sg_mul_sg _
  have ht0 : t ≠ 0 := by rw [ht]; exact co_ne_zero _ hxl.symm
  have htε : |t| ≤ ε := by rw [ht, abs_co]; exact box_dist hl hx hw
  have hsε : |s| ≤ ε := by rw [hs, abs_co]; exact box_dist ha hx hw
  have hstε : |s - t| ≤ ε := by
    have : s - t = co (other i) a ℓ := by rw [hs, ht]; simp only [co]; ring
    rw [this, abs_co]; exact box_dist ha hl hw
  have hst : s ≠ t := by
    intro h
    apply hal
    have h0 : sg (other i) * (a - ℓ) = 0 := by
      rw [hs, ht] at h; simp only [co] at h; linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (sg_ne_zero _)
    · linarith
  have e0 : t * (s / t) = s := by field_simp
  have e1 : x + sg (other i) * (t * (s / t)) = a := by
    rw [e0, hs, co]; linear_combination (a - x) * hσ
  have e2 : x + sg (other i) * t = ℓ := by
    rw [ht, co]; linear_combination (ℓ - x) * hσ
  -- the contexts: the second parameter is chosen later
  let C : ℝ → Ctx := fun cc => ⟨δ, A, ε, i, κ, x, t, (s / t, cc), ht0, hz⟩
  have hstart : ∀ cc, (C cc).startCfg (s / t) = flightCfg i κ a ℓ x := by
    intro cc
    show flightCfg i κ (x + sg (other i) * (t * (s / t))) (x + sg (other i) * t) x = _
    rw [e1, e2]
  have hrange : ∀ cc, (C cc).RangeOK (s / t) := by
    intro cc
    refine ⟨htε, ?_, ?_⟩
    · show |t * (s / t)| ≤ ε
      rw [e0]; exact hsε
    · show |t * (s / t - 1)| ≤ ε
      have : t * (s / t - 1) = s - t := by field_simp
      rw [this]; exact hstε
  have hbox : ∀ cc, (C cc).BoxOK lo hi (s / t) := by
    intro cc
    refine ⟨hx, ?_, ?_⟩
    · show lo ≤ x + sg (other i) * (t * (s / t)) ∧ x + sg (other i) * (t * (s / t)) ≤ hi
      rw [e1]; exact ha
    · show lo ≤ x + sg (other i) * t ∧ x + sg (other i) * t ≤ hi
      rw [e2]; exact hl
  have hs1 : s / t ≠ 1 := fun h => hst ((div_eq_one_iff_eq ht0).1 h)
  have fin1 : ∀ {fam : ℕ} {cov0 cov1 : Cover},
      checkCover fam ⟨0, 1, 0⟩ ⟨0, 0, 0⟩ [⟨1, -1, 0⟩] cov0 = true →
      checkCover fam ⟨0, 1, 0⟩ ⟨0, 0, 0⟩ [⟨-1, 1, 0⟩] cov1 = true →
      (C 0).FamHyp fam 0 → GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
    intro fam cov0 cov1 h0 h1 hf
    have := game_one h0 h1 (C 0) hs1 (hrange 0) (hbox 0) hf
    rwa [hstart] at this
  have nk : ∀ {κ' : Colour} {y : ℝ} {k k' : Kind}, IsKind A κ' y k → k ≠ k' →
      ¬ IsKind A κ' y k' := fun h hne h' => hne (h.unique h')
  have h20 : t / 2 ≠ 0 := div_ne_zero ht0 two_ne_zero
  have h2ε : |t / 2| ≤ ε := by
    rw [abs_div, abs_two]; linarith [abs_nonneg t]
  -- the facts about the entries at `t` and `t / 2`, for every context
  have ent1 : ∀ cc (col : Bool) (k : Kind), IsKind A (xor κ col) t k →
      (C cc).holds (.ent col (Aff.const 1) k) := fun cc col k h =>
    (C cc).holds_ent (C cc).cd_one rfl ht0 htε h
  have nt1 : ∀ cc (col : Bool) (k : Kind), ¬ IsKind A (xor κ col) t k →
      (C cc).holds (.nt col (Aff.const 1) k) := fun cc col k h =>
    (C cc).holds_nt (C cc).cd_one rfl ht0 htε h
  have ent2 : ∀ cc (col : Bool) (k : Kind), IsKind A (xor κ col) (t / 2) k →
      (C cc).holds (.ent col (Aff.const (1 / 2)) k) := fun cc col k h =>
    (C cc).holds_ent (C cc).cd_half1 rfl h20 h2ε h
  have nt2 : ∀ cc (col : Bool) (k : Kind), ¬ IsKind A (xor κ col) (t / 2) k →
      (C cc).holds (.nt col (Aff.const (1 / 2)) k) := fun cc col k h =>
    (C cc).holds_nt (C cc).cd_half1 rfl h20 h2ε h
  obtain ⟨k1, hk1⟩ := (C 0).kind_cases κ ht0 htε
  -- the landing entry keeps, or reaches
  have f0 : ¬ IsKind A κ t .FH → ¬ IsKind A κ t .FS →
      GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
    intro h1 h2
    refine fin1 Cert.cov0_0_ok Cert.cov0_1_ok ?_
    intro Cf _ φ hφ
    simp only [facts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl
    · exact nt1 0 false _ (by simpa using h1)
    · exact nt1 0 false _ (by simpa using h2)
  cases k1 with
  | KH => exact f0 (nk hk1 (by decide)) (nk hk1 (by decide))
  | KO => exact f0 (nk hk1 (by decide)) (nk hk1 (by decide))
  | FO => exact f0 (nk hk1 (by decide)) (nk hk1 (by decide))
  | FH =>
    refine fin1 Cert.cov2_0_ok Cert.cov2_1_ok ?_
    intro Cf _ φ hφ
    simp only [facts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
    subst hφ
    exact ent1 0 false _ (by simpa using hk1)
  | FS =>
    obtain ⟨k2, hk2⟩ := (C 0).kind_cases (!κ) ht0 htε
    have f1 : ¬ IsKind A (!κ) t .FH → ¬ IsKind A (!κ) t .FS →
        GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
      intro h1 h2
      refine fin1 Cert.cov1_0_ok Cert.cov1_1_ok ?_
      intro Cf _ φ hφ
      simp only [facts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact nt1 0 true _ (by simpa using h1)
      · exact nt1 0 true _ (by simpa using h2)
      · exact ent1 0 false _ (by simpa using hk1)
    cases k2 with
    | KH => exact f1 (nk hk2 (by decide)) (nk hk2 (by decide))
    | KO => exact f1 (nk hk2 (by decide)) (nk hk2 (by decide))
    | FO => exact f1 (nk hk2 (by decide)) (nk hk2 (by decide))
    | FS =>
      exact absurd (by simpa [Kind.lamQ] using hk2.2)
        (hz.stay κ t ht0 htε (by simpa [Kind.lamQ] using hk1.2))
    | FH =>
      -- a bad pair at `t`
      have hb1 : ∀ cc, (C cc).holds (.ent true (Aff.const 1) .FH) :=
        fun cc => ent1 cc true _ (by simpa using hk2)
      have hb2 : ∀ cc, (C cc).holds (.ent false (Aff.const 1) .FS) :=
        fun cc => ent1 cc false _ (by simpa using hk1)
      obtain ⟨k3, hk3⟩ := (C 0).kind_cases κ h20 h2ε
      by_cases h3 : k3 = .FO
      swap
      · refine fin1 Cert.cov3_0_ok Cert.cov3_1_ok ?_
        intro Cf _ φ hφ
        simp only [facts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
        rcases hφ with rfl | rfl | rfl
        · exact nt2 0 false _ (by simpa using nk hk3 h3)
        · exact hb1 0
        · exact hb2 0
      subst h3
      obtain ⟨k4, hk4⟩ := (C 0).kind_cases (!κ) h20 h2ε
      by_cases h4 : k4 = .FO
      swap
      · refine fin1 Cert.cov4_0_ok Cert.cov4_1_ok ?_
        intro Cf _ φ hφ
        simp only [facts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl
        · exact nt2 0 true _ (by simpa using nk hk4 h4)
        · exact ent2 0 false _ (by simpa using hk3)
        · exact hb1 0
        · exact hb2 0
      subst h4
      have hr1 : ∀ cc, (C cc).holds (.ent true (Aff.const (1 / 2)) .FO) :=
        fun cc => ent2 cc true _ (by simpa using hk4)
      have hr2 : ∀ cc, (C cc).holds (.ent false (Aff.const (1 / 2)) .FO) :=
        fun cc => ent2 cc false _ (by simpa using hk3)
      by_cases hray : FlipRay A κ (t / 2) ∧ FlipRay A (!κ) (t / 2)
      · -- a trap at `t`
        have htrap : Trap A κ t := by
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hray.1, hray.2⟩
          · simpa [Kind.flips] using hk1.1
          · simpa [Kind.lamQ] using hk1.2
          · simpa [Kind.flips] using hk2.1
          · simpa [Kind.lamQ] using hk2.2
          · simpa [Kind.lamQ] using hk3.2
          · simpa [Kind.lamQ] using hk4.2
        have hw : ∃ c0, c0 ≠ 0 ∧ min s t ≤ c0 ∧ c0 ≤ max s t ∧
            ¬ (ncU A κ c0 = !κ ∧ lamU A κ c0 = 0) := by
          by_contra hcon
          push_neg at hcon
          exact hnd ⟨htrap, fun c0 h0 h1 h2 => ⟨(hcon c0 h0 h1 h2).1, (hcon c0 h0 h1 h2).2⟩⟩
        obtain ⟨c0, hc0, hmin, hmax, hnfs⟩ := hw
        have hbt := between_of_min_max hmin hmax
        have hc0ε : |c0| ≤ ε := Ctx.abs_le_of_between hbt hsε htε
        have hc0t : c0 ≠ t := by
          rintro rfl
          exact hnfs ⟨by simpa [Kind.flips] using hk1.1, by simpa [Kind.lamQ] using hk1.2⟩
        have ecc : t * (c0 / t) = c0 := by field_simp
        have hbt' : Between (s / t) (c0 / t) 1 := by
          have := hbt.affine 0 (1 / t)
          simpa [div_eq_inv_mul, ht0] using this
        have := game_trap (C (c0 / t)) (div_ne_zero hc0 ht0)
          (fun h => hc0t ((div_eq_one_iff_eq ht0).1 h)) hbt' (hrange _) (hbox _) ?_
        · rwa [hstart] at this
        · intro Cf hC φ hφ
          simp only [facts, List.mem_cons, List.cons_append, List.nil_append, List.mem_nil_iff,
            or_false] at hφ
          rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · refine (C (c0 / t)).holds_nt (yr := c0) ?_ (C (c0 / t)).rc_false hc0 hc0ε ?_
            · show t * Cf.ev (s / t, c0 / t) = c0
              rw [hC]; exact ecc
            · rintro ⟨h1, h2⟩
              exact hnfs ⟨by simpa [Kind.flips] using h1, by simpa [Kind.lamQ] using h2⟩
          · exact fun y hy hyε => hside htrap _ y hy hyε
          · exact fun y hy hyε => hside htrap _ y hy hyε
          · exact hr1 _
          · exact hr2 _
          · exact hb1 _
          · exact hb2 _
      · -- some colour keeps below `t / 2`
        have hw : ∃ (col : Bool) (θ : ℝ), 0 < θ ∧ θ ≤ 1 ∧
            ncU A (xor κ col) (θ * (t / 2)) = xor κ col := by
          by_contra hcon
          push_neg at hcon
          exact hray ⟨fun θ h0 h1 => by simpa using hcon false θ h0 h1,
            fun θ h0 h1 => by simpa using hcon true θ h0 h1⟩
        obtain ⟨col, θ, hθ0, hθ1, hkeep⟩ := hw
        have hθ : θ ≠ 1 := by
          rintro rfl
          rw [one_mul] at hkeep
          cases col
          · have := hk3.1; rw [show xor κ false = κ by simp] at hkeep
            rw [hkeep] at this; revert this; cases κ <;> simp [Kind.flips]
          · have := hk4.1; rw [show xor κ true = !κ by simp] at hkeep
            rw [hkeep] at this; revert this; cases κ <;> simp [Kind.flips]
        have hθ' : θ < 1 := lt_of_le_of_ne hθ1 hθ
        have ecc : t * (θ / 2) = θ * (t / 2) := by ring
        have hy0 : θ * (t / 2) ≠ 0 := mul_ne_zero hθ0.ne' h20
        have hyε : |θ * (t / 2)| ≤ ε := by
          rw [abs_mul, abs_of_pos hθ0]
          nlinarith [abs_nonneg (t / 2)]
        have hfam : ∀ fam : ℕ, (facts fam = fun Cf => [Fact.nt col Cf .FO, .nt col Cf .FH,
            .nt col Cf .FS] ++ [Fact.ent true (Aff.const (1 / 2)) .FO,
            .ent false (Aff.const (1 / 2)) .FO] ++ [Fact.ent true (Aff.const 1) .FH,
            .ent false (Aff.const 1) .FS]) → (C (θ / 2)).FamHyp fam (θ / 2) := by
          intro fam hfacts Cf hC φ hφ
          rw [hfacts] at hφ
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hφ
          have hcd : (C (θ / 2)).cd Cf = θ * (t / 2) := by
            show t * Cf.ev (s / t, θ / 2) = _
            rw [hC]; exact ecc
          rcases hφ with ((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
          · exact (C (θ / 2)).holds_nt hcd rfl hy0 hyε (not_isKind_of_keep hkeep rfl)
          · exact (C (θ / 2)).holds_nt hcd rfl hy0 hyε (not_isKind_of_keep hkeep rfl)
          · exact (C (θ / 2)).holds_nt hcd rfl hy0 hyε (not_isKind_of_keep hkeep rfl)
          · exact hr1 _
          · exact hr2 _
          · exact hb1 _
          · exact hb2 _
        cases col
        · have := game_keep Cert.cov5_0_ok Cert.cov5_1_ok (C (θ / 2)) hs1
            (by show 0 < θ / 2; linarith) (by show θ / 2 < 1 / 2; linarith) (hrange _) (hbox _)
            (hfam 5 (by funext Cf; simp [facts]))
          rwa [hstart] at this
        · have := game_keep Cert.cov6_0_ok Cert.cov6_1_ok (C (θ / 2)) hs1
            (by show 0 < θ / 2; linarith) (by show θ / 2 < 1 / 2; linarith) (hrange _) (hbox _)
            (hfam 6 (by funext Cf; simp [facts]))
          rwa [hstart] at this

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Three moves with fixed frames -/

/-- A flight that starts on the idle robot's place is not doomed: the trap at
its landing coordinate `t` has an entry that reaches at `t / 2`. -/
lemma not_doomed_launch (κ : Colour) {t : ℝ} (ht : t ≠ 0) : ¬ Doomed A κ 0 t := by
  rintro ⟨⟨-, h1, -, -, -⟩, hseg⟩
  have hb : min 0 t ≤ t / 2 ∧ t / 2 ≤ max 0 t := by
    rcases le_total 0 t with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> linarith
    · rw [min_eq_right h, max_eq_left h]; constructor <;> linarith
  have := (hseg (t / 2) (div_ne_zero ht two_ne_zero) hb.1 hb.2).2
  rw [h1] at this
  exact one_ne_zero this

/-- A flight whose colour keeps at its first coordinate is not doomed. -/
lemma not_doomed_keep {κ : Colour} {s t : ℝ} (hs : s ≠ 0) (hk : ncU A κ s = κ) :
    ¬ Doomed A κ s t := by
  rintro ⟨-, hseg⟩
  have := (hseg s hs (min_le_left _ _) (le_max_left _ _)).1
  rw [hk] at this
  revert this
  cases κ <;> simp

lemma ThreeZone.mono {ε R : ℝ} (hz : ThreeZone A ε) (h : R ≤ ε) : ThreeZone A R :=
  ⟨fun κ y hy hyR => hz.move κ y hy (le_trans hyR h),
    fun κ y hy hyR => hz.keep κ y hy (le_trans hyR h),
    fun κ y hy hyR => hz.stay κ y hy (le_trans hyR h)⟩

/-- A flight of robot `j` that is not doomed, between `lo` and `hi`. -/
def GoodFlight (A : Algorithm) (lo hi : ℝ) (j : Fin 2) (c : Config) : Prop :=
  ∃ (κ : Colour) (a ℓ x : ℝ), c = flightCfg j κ a ℓ x ∧ a ≠ ℓ ∧ x ≠ ℓ ∧ (lo ≤ a ∧ a ≤ hi) ∧
    (lo ≤ ℓ ∧ ℓ ≤ hi) ∧ (lo ≤ x ∧ x ≤ hi) ∧
    ¬ Doomed A κ (co (other j) a x) (co (other j) ℓ x)

/-- Both robots idle at an entry that moves and does not flip and halve: a
flight starts. Either the robot that is idle at the end has completed a cycle,
or the robot in flight is the prescribed one. -/
lemma idle_take_off {ε : ℝ} (hz : ThreeZone A ε) {κ : Colour} {a b lo hi : ℝ} (hab : a ≠ b)
    (hw : hi - lo ≤ ε) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (h1 : ¬ (ncU A κ (b - a) = !κ ∧ lamU A κ (b - a) = 1 / 2)) (h2 : lamU A κ (b - a) ≠ 0)
    (want : Fin 2) :
    ∃ (l : Seg) (j' : Fin 2), SegOK δ A (cfg2 0 (rIdle a κ) (rIdle b κ)) l ∧
      GoodFlight A lo hi j' (segEnd A (cfg2 0 (rIdle a κ) (rIdle b κ)) l) ∧
      (∀ e ∈ l, FixedFrame sg e) ∧ ((other j', Event.em) ∈ l ∨ j' = want) := by
  have hy0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hyε : |b - a| ≤ ε := box_dist hb ha hw
  rcases hz.move κ (b - a) hy0 hyε with h | h | h
  · exact absurd h h2
  · -- the entry keeps and halves: the prescribed robot takes off
    have hk : ncU A κ (b - a) = κ := by
      by_contra hk
      exact h1 ⟨bool_eq_not_of_ne hk, h⟩
    rcases fin2_cases want with rfl | rfl
    · obtain ⟨ok, e⟩ := runSolo_ok (δ := δ) (A := A) 0 κ κ κ a b (a + (b - a) * (1 / 2)) a a b b
        hab (by rw [co_zero]; exact hk) (by rw [co_zero, h])
      refine ⟨_, 0, ok, ?_, frames_runSolo 0 κ a b _, Or.inr rfl⟩
      rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
        cfg2 0 ⟨a, κ, .look, κ, a, a⟩ ⟨b, κ, .look, κ, b, b⟩ from rfl, e]
      refine ⟨κ, a, a + (b - a) * (1 / 2), b, rfl, ?_, ?_, ha,
        box_combo ha hb (by norm_num) (by norm_num), hb, ?_⟩
      · intro h0; exact hy0 (by linarith)
      · intro h0; exact hy0 (by linarith)
      · have : co (other 0) a b = b - a := by simp
        rw [this]
        exact not_doomed_keep hy0 hk
    · obtain ⟨ok, e⟩ := runSolo_ok (δ := δ) (A := A) 1 κ κ κ b a (b + (a - b) * (1 / 2)) b b a a
        hab.symm (by rw [co_one]; exact hk) (by rw [co_one, h])
      refine ⟨runSolo 1 κ b a (b + (a - b) * (1 / 2)), 1, ?_, ?_, frames_runSolo 1 κ b a _,
        Or.inr rfl⟩
      · rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
          cfg2 1 ⟨b, κ, .look, κ, b, b⟩ ⟨a, κ, .look, κ, a, a⟩ from cfg2_swap 0 _ _]
        exact ok
      · rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
          cfg2 1 ⟨b, κ, .look, κ, b, b⟩ ⟨a, κ, .look, κ, a, a⟩ from cfg2_swap 0 _ _, e]
        refine ⟨κ, b, b + (a - b) * (1 / 2), a, rfl, ?_, ?_, hb,
          box_combo hb ha (by norm_num) (by norm_num), ha, ?_⟩
        · intro h0; exact hy0 (by linarith)
        · intro h0; exact hy0 (by linarith)
        · have : co (other 1) b a = b - a := by simp
          rw [this]
          exact not_doomed_keep hy0 hk
  · -- the entry reaches: both Look, robot `0` lands on the place of robot `1`, which takes off
    obtain ⟨ok, e⟩ := runSync_ok (δ := δ) (A := A) κ (ncU A κ (b - a)) κ κ a b b a a a b b hab rfl
      (by rw [h]; ring) (by rw [h]; ring)
    refine ⟨_, 1, ok, ?_, frames_runSync κ a b b a, Or.inl (by simp [runSync])⟩
    rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
      cfg2 0 ⟨a, κ, .look, κ, a, a⟩ ⟨b, κ, .look, κ, b, b⟩ from rfl, e]
    refine ⟨ncU A κ (b - a), b, a, b, cfg2_swap 0 _ _, hab.symm, hab.symm, hb, ha, hb, ?_⟩
    have e1 : co (other 1) b b = 0 := by simp
    have e2 : co (other 1) a b = a - b := by simp
    rw [e1, e2]
    exact not_doomed_launch _ (sub_ne_zero.mpr hab)

/-- Below `R`, a side that has a trap has only entries that flip. -/
def TrapSide (A : Algorithm) (R : ℝ) : Prop :=
  ∀ t y, y ≠ 0 → |y| ≤ R → Trap A t y → ∀ κ' y', 0 < y' * y → |y'| ≤ R → ncU A κ' y' ≠ κ'

/-- From a flight that is not doomed to the next one. The robot that was in
flight lands, and the robot that is idle at the end has completed a cycle. -/
lemma flight_next {R : ℝ} (hz : ThreeZone A R) (hH : TrapSide A R) {lo hi : ℝ}
    (hw : hi - lo ≤ R) {j : Fin 2} {c : Config} (hc : GoodFlight A lo hi j c) :
    ∃ (l : Seg) (j' : Fin 2), SegOK δ A c l ∧ GoodFlight A lo hi j' (segEnd A c l) ∧
      (j, Event.em) ∈ l ∧ (other j', Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨κ, a, ℓ, x, rfl, hal, hxl, ha, hl, hx, hnd⟩ := hc
  have htR : |co (other j) ℓ x| ≤ R := by rw [abs_co]; exact box_dist hl hx hw
  obtain ⟨l1, ok1, fr1, em1, hout⟩ := flight_game (δ := δ) hz j κ hal hxl hw ha hl hx hnd
    (fun htr κ' y hy hyR => hH _ _ (co_ne_zero _ hxl.symm) htR htr κ' y hy hyR)
  rcases hout with ⟨κ', pz, px, e1, hpq, hpz, hpx, hgood⟩ |
    ⟨j', κ', a', ℓ', x', e1, h1, h2, b1, b2, b3, hnd', em'⟩
  · -- both robots idle: write the configuration with robots `0` and `1`
    obtain ⟨p0, p1, hcfg, hp01, hb0, hb1, hy⟩ : ∃ p0 p1 : ℝ,
        cfg2 j (rIdle pz κ') (rIdle px κ') = cfg2 0 (rIdle p0 κ') (rIdle p1 κ') ∧ p0 ≠ p1 ∧
        (lo ≤ p0 ∧ p0 ≤ hi) ∧ (lo ≤ p1 ∧ p1 ≤ hi) ∧ co (other j) pz px = p1 - p0 := by
      rcases fin2_cases j with rfl | rfl
      · exact ⟨pz, px, rfl, hpq, hpz, hpx, by simp⟩
      · exact ⟨px, pz, cfg2_swap 1 _ _, hpq.symm, hpx, hpz, by simp⟩
    rw [hy] at hgood
    rw [hcfg] at e1
    obtain ⟨g1, g2⟩ := hgood
    have hy0 : p1 - p0 ≠ 0 := sub_ne_zero.mpr hp01.symm
    have hyR : |p1 - p0| ≤ R := box_dist hb1 hb0 hw
    by_cases hfs : lamU A κ' (p1 - p0) = 0
    · -- the entry flips in place: both robots flip, and the other colour decides
      have hn : ncU A κ' (p1 - p0) = !κ' :=
        bool_eq_not_of_ne (fun hk => hz.keep κ' _ hy0 hyR hk hfs)
      have hl2 : lamU A (!κ') (p1 - p0) ≠ 0 := hz.stay κ' _ hy0 hyR hfs
      have hnh : ¬ (ncU A (!κ') (p1 - p0) = !(!κ') ∧ lamU A (!κ') (p1 - p0) = 1 / 2) := by
        rintro ⟨q1, q2⟩
        exact g2 ⟨hn, hfs, by simpa using q1, q2⟩
      obtain ⟨ok2, e2⟩ := syncO_ok (δ := δ) (A := A) κ' κ' κ' p0 p1 p0 p0 p1 p1 hp01
        (by rw [hfs]; norm_num)
      rw [hfs, hn] at e2
      simp only [mul_zero, add_zero] at e2
      obtain ⟨l3, j'', ok3, gf3, fr3, -⟩ := idle_take_off (δ := δ) hz hp01 hw hb0 hb1 hnh hl2
        (other j)
      have e2' : segEnd A (cfg2 0 (rIdle p0 κ') (rIdle p1 κ')) (syncO A κ' p0 p1) =
          cfg2 0 (rIdle p0 (!κ')) (rIdle p1 (!κ')) := e2
      refine ⟨l1 ++ (syncO A κ' p0 p1 ++ l3), j'', ?_, ?_, List.mem_append_left _ em1, ?_,
        frames_append fr1 (frames_append (frames_syncO κ' p0 p1) fr3)⟩
      · rw [SegOK_append, e1, SegOK_append, e2']
        exact ⟨ok1, ok2, ok3⟩
      · rw [segEnd_append, e1, segEnd_append, e2']
        exact gf3
      · apply List.mem_append_right
        apply List.mem_append_left
        rcases fin2_cases (other j'') with h | h <;> rw [h] <;> simp [syncO]
    · -- the entry moves: a robot takes off, the other one if the entry halves
      obtain ⟨l2, j'', ok2, gf2, fr2, alt⟩ := idle_take_off (δ := δ) hz hp01 hw hb0 hb1 g1 hfs
        (other j)
      refine ⟨l1 ++ l2, j'', ?_, ?_, List.mem_append_left _ em1, ?_, frames_append fr1 fr2⟩
      · rw [SegOK_append, e1]
        exact ⟨ok1, ok2⟩
      · rw [segEnd_append, e1]
        exact gf2
      · rcases alt with h | h
        · exact List.mem_append_right _ h
        · rw [h, other_other]
          exact List.mem_append_left _ em1
  · exact ⟨l1, j', ok1, ⟨κ', a', ℓ', x', e1, h1, h2, b1, b2, b3, hnd'⟩, em1, em', fr1⟩

/-- From a flight that is not doomed, any prescribed robot completes a cycle
and the adversary reaches another such flight. -/
lemma flight_steps {R : ℝ} (hz : ThreeZone A R) (hH : TrapSide A R) {lo hi : ℝ}
    (hw : hi - lo ≤ R) (c : Config) (hc : ∃ j, GoodFlight A lo hi j c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ j, GoodFlight A lo hi j (segEnd A c l)) ∧
      (r, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨l1, j1, ok1, g1, em1, em1', fr1⟩ := flight_next (δ := δ) hz hH hw hj
  by_cases hr : r = j
  · subst hr
    exact ⟨l1, ok1, ⟨j1, g1⟩, em1, fr1⟩
  · have hro : r = other j := eq_other_of_ne hr
    by_cases hj1 : j1 = j
    · subst hj1
      subst hro
      exact ⟨l1, ok1, ⟨_, g1⟩, em1', fr1⟩
    · have hj1' : j1 = other j := eq_other_of_ne hj1
      obtain ⟨l2, j2, ok2, g2, em2, -, fr2⟩ := flight_next (δ := δ) hz hH hw g1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩,
        List.mem_append_right _ ?_, frames_append fr1 fr2⟩
      · rw [segEnd_append]; exact g2
      · rw [hro, ← hj1']; exact em2

/-- On the side of a trap at `y`, every entry flips up to `|y| / 2`. -/
lemma trap_side {t : Colour} {y : ℝ} (htr : Trap A t y) (hy : y ≠ 0) (κ' : Colour) {y' : ℝ}
    (h1 : 0 < y' * y) (h2 : |y'| ≤ |y| / 2) : ncU A κ' y' ≠ κ' := by
  obtain ⟨-, -, -, r1, r2⟩ := htr
  have hray : FlipRay A κ' (y / 2) := by
    rcases col_or κ' t with rfl | rfl
    · exact r1
    · exact r2
  obtain ⟨θ, h0, h1', he⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * (y / 2) = y' := by
    have key : (0 < y' ∧ y' ≤ y / 2) ∨ (y' < 0 ∧ y / 2 ≤ y') := by
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · right
        have hy' : y' < 0 := by
          by_contra hh
          push_neg at hh
          nlinarith
        rw [abs_of_neg hneg, abs_of_neg hy'] at h2
        exact ⟨hy', by linarith⟩
      · left
        have hy' : 0 < y' := by
          by_contra hh
          push_neg at hh
          nlinarith
        rw [abs_of_pos hpos, abs_of_pos hy'] at h2
        exact ⟨hy', by linarith⟩
    obtain ⟨θ, a1, a2, a3⟩ := FG.Ctx.ray_at (t := 1) key
    exact ⟨θ, a1, a2, by simpa using a3⟩
  rw [← he]
  exact hray θ h0 h1'

lemma same_side {p q r : ℝ} (h1 : 0 < p * q) (h2 : 0 < q * r) : 0 < p * r := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h1
  have hq2 : 0 < q * q := mul_self_pos.mpr hq
  have h3 : 0 < (p * q) * (q * r) := mul_pos h1 h2
  by_contra hh
  push_neg at hh
  have := mul_nonpos_of_nonpos_of_nonneg hh hq2.le
  nlinarith

/-- **Three moves, fixed frames.** If at every signed coordinate up to `ε` a
robot that reads its own colour stays, heads for the midpoint or heads for the
other robot, the algorithm does not solve rendezvous, even when each robot
keeps its unit and its orientation. The next colour and the choice among the
three moves may depend in any way on the colour, the distance and the side. -/
theorem no_mirror_threeMoves {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousMirror δ A := by
  by_cases hK0 : ∃ κ y, y ≠ 0 ∧ |y| ≤ ε ∧ ncU A κ y = κ ∧ lamU A κ y = 0
  · obtain ⟨κ, y, hy, -, hk, h0⟩ := hK0
    exact no_mirror_of_keep_stay hy hk h0
  by_cases hBS : ∃ y, y ≠ 0 ∧ |y| ≤ ε ∧ ∀ κ, lamU A κ y = 0
  · obtain ⟨y, hy, -, h⟩ := hBS
    exact no_mirror_of_both_stay hy h
  push_neg at hK0 hBS
  have hz : ThreeZone A ε := by
    refine ⟨hL, hK0, fun κ y hy hyε h0 h1 => ?_⟩
    obtain ⟨c, hc⟩ := hBS y hy hyε
    rcases Bool.eq_or_eq_not c κ with rfl | rfl
    · exact hc h0
    · exact hc h1
  intro hsolve
  -- a solution has traps at every scale
  have htraps : ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∃ t y, y ≠ 0 ∧ |y| ≤ ε' ∧ Trap A t y := by
    intro ε' h0 h1
    by_contra hcon
    push_neg at hcon
    exact no_mirror_of_no_trap h0 (fun κ y hy hyε => hL κ y hy (le_trans hyε h1)) hcon hsolve
  obtain ⟨t1, y1, hy1, hy1ε, htr1⟩ := htraps ε hε le_rfl
  have hy1a : 0 < |y1| := abs_pos.mpr hy1
  -- below `R`, a side with a trap has only entries that flip
  obtain ⟨R, hR0, hRε, hH⟩ : ∃ R, 0 < R ∧ R ≤ ε ∧ TrapSide A R := by
    by_cases h2 : ∃ t2 y2, y2 ≠ 0 ∧ |y2| ≤ ε ∧ y2 * y1 < 0 ∧ Trap A t2 y2
    · obtain ⟨t2, y2, hy2, hy2ε, hopp, htr2⟩ := h2
      have hy2a : 0 < |y2| := abs_pos.mpr hy2
      refine ⟨min (|y1| / 2) (|y2| / 2), lt_min (by linarith) (by linarith),
        le_trans (min_le_left _ _) (by linarith), ?_⟩
      intro t y hy hyR htr κ' y' hy' hy'R
      rcases lt_or_gt_of_ne (mul_ne_zero hy hy1) with hneg | hpos
      · have h3 : 0 < y * y2 := by
          have h4 : 0 < (y * y1) * (y2 * y1) := mul_pos_of_neg_of_neg hneg hopp
          have hq : 0 < y1 * y1 := mul_self_pos.mpr hy1
          by_contra hh
          push_neg at hh
          have := mul_nonpos_of_nonpos_of_nonneg hh hq.le
          nlinarith
        exact trap_side htr2 hy2 κ' (same_side hy' h3) (le_trans hy'R (min_le_right _ _))
      · exact trap_side htr1 hy1 κ' (same_side hy' hpos) (le_trans hy'R (min_le_left _ _))
    · refine ⟨|y1| / 2, by linarith, by linarith, ?_⟩
      intro t y hy hyR htr κ' y' hy' hy'R
      rcases lt_or_gt_of_ne (mul_ne_zero hy hy1) with hneg | hpos
      · exact absurd ⟨t, y, hy, by linarith, hneg, htr⟩ h2
      · exact trap_side htr1 hy1 κ' (same_side hy' hpos) hy'R
  have hzR : ThreeZone A R := hz.mono hRε
  -- a trap below `R`, and the flight that starts at half its coordinate
  obtain ⟨t, y, hy, hyR, htr⟩ := htraps R hR0 hRε
  obtain ⟨-, hl1, -, r1, -⟩ := htr
  have hn1 : ncU A t (y / 2) = !t := by
    have := r1 1 one_pos le_rfl
    rw [one_mul] at this
    exact bool_eq_not_of_ne this
  have hg : y / 2 ≠ 0 := div_ne_zero hy two_ne_zero
  obtain ⟨okp, endp⟩ := runSync_ok (δ := δ) (A := A) t (!t) t t 0 (y / 2) (y / 2) 0 0 0 (y / 2)
    (y / 2) hg.symm (by rw [sub_zero]; exact hn1) (by rw [sub_zero, hl1]; ring)
    (by rw [sub_zero, hl1]; ring)
  have hw : max 0 (y / 2) - min 0 (y / 2) ≤ R := by
    have h1 : |y / 2| ≤ R := by
      rw [abs_div, abs_two]; linarith [abs_nonneg y]
    rcases le_total 0 (y / 2) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg h] at *; linarith
    · rw [max_eq_left h, min_eq_right h]; rw [abs_of_nonpos h] at h1; linarith
  refine not_mirror_of_steps (fun c => ∃ j, GoodFlight A (min 0 (y / 2)) (max 0 (y / 2)) j c)
    (startGap t (y / 2)) (initial_startGap t hg) (runSync t 0 (y / 2) (y / 2) 0) okp
    (frames_runSync t 0 (y / 2) (y / 2) 0) ?_
    (fun c hc r => flight_steps hzR hH hw c hc r) hsolve
  refine ⟨1, !t, y / 2, 0, y / 2, ?_, hg, hg, ⟨min_le_right _ _, le_max_right _ _⟩,
    ⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩, ?_⟩
  · show segEnd A (startGap t (y / 2)) (runSync t 0 (y / 2) (y / 2) 0) = _
    unfold startGap
    rw [endp]
    exact cfg2_swap 0 _ _
  · have e1 : co (other 1) (y / 2) (y / 2) = 0 := by simp
    have e2 : co (other 1) 0 (y / 2) = -(y / 2) := by simp
    rw [e1, e2]
    exact not_doomed_launch _ (neg_ne_zero.mpr hg)

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_threeMoves {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_threeMoves hε hL hs.mirror

end

end RegularLights
