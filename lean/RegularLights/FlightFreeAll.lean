import RegularLights.FlightFreeMain
import RegularLights.FlightFreeShortAF
import RegularLights.FlightFreeShortNT

/-!
# The flight game with every fraction: the last case, and the theorem

`flight_free` (`FlightFreeMain.lean`) leaves out the flights that land on an
entry that flips with a fraction strictly between `0` and `1`, on a side whose
entries all flip. `flight_free_short` is this case. Its proof trees have
450 000 nodes. They are written as bytes (`FlightFreeDecode.lean`) in
`FlightFreeShortAF.lean` and `FlightFreeShortNT.lean`, where the checker of
`FlightFreeCheck.lean` is run by `native_decide`, as compiled code, and not by
the kernel.

So the theorems of this file depend on the axioms `Lean.ofReduceBool` and
`Lean.trustCompiler` besides the three standard ones. No other file of the
development does: in particular `flight_free` and `no_mirror_free_of_no_trap`
are checked by the kernel alone.

* `flight_free_all`: from a flight that is not doomed, another one
  (Proposition 62 of the note), in every case.
* `no_mirror_free`, `no_fixedFrame_free`: no algorithm with fractions between
  `0` and `1` and countably repeated displacements solves rendezvous with
  fixed frames (Theorem 63 of the note).
-/

namespace RegularLights

open FF

variable {δ : ℝ} {A : Algorithm}

/-- The flight lands on an entry that flips with a fraction strictly between
`0` and `1`, on a side whose entries all flip: the case of
Proposition 62 that `flight_free` leaves out. -/
theorem flight_free_short {ε : ℝ} (hz : FreeZone A ε) (hC : CountDisp A ε)
    (i : Fin 2) (κ : Colour) {a ℓ x lo hi : ℝ} (hal : a ≠ ℓ) (hxl : x ≠ ℓ) (hw : hi - lo ≤ ε)
    (ha : lo ≤ a ∧ a ≤ hi) (hl : lo ≤ ℓ ∧ ℓ ≤ hi) (hx : lo ≤ x ∧ x ≤ hi)
    (hnd : ¬ Doomed A κ (co (other i) a x) (co (other i) ℓ x))
    (hp : ∀ κ' y, 0 < y * co (other i) ℓ x → |y| ≤ ε → ncU A κ' y ≠ κ')
    (hl0 : lamU A κ (co (other i) ℓ x) ≠ 0) (hl1 : lamU A κ (co (other i) ℓ x) ≠ 1)
    (hminus : (∀ κ' y, y * co (other i) ℓ x < 0 → |y| ≤ ε → ¬ Trap A κ' y) ∨
      (∀ κ' y, y * co (other i) ℓ x < 0 → |y| ≤ ε → ncU A κ' y ≠ κ')) :
    FF.GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
  obtain ⟨t, ht⟩ : ∃ t, t = co (other i) ℓ x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = co (other i) a x := ⟨_, rfl⟩
  rw [← ht, ← hs] at hnd
  rw [← ht] at hp hl0 hl1 hminus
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
  -- the fraction of the landing entry, strictly between `0` and `1`
  obtain ⟨w, hwdef⟩ : ∃ w, w = lamU A κ t := ⟨_, rfl⟩
  obtain ⟨hw0, hw1⟩ : 0 < w ∧ w < 1 := by
    obtain ⟨h0, h1⟩ := hz.range κ t ht0 htε
    rw [← hwdef] at h0 h1
    exact ⟨lt_of_le_of_ne h0 (fun h => hl0 (by rw [← hwdef, ← h])),
      lt_of_le_of_ne h1 (fun h => hl1 (by rw [← hwdef, h]))⟩
  -- the context: the variable `1` is the start of the flight, the variable `2` this fraction
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else if k = 1 then s / t else if k = 2 then w else 0
  let C : Ctx := ⟨δ, A, ε, i, κ, x, t, u, ht0, hz, rfl⟩
  have hu0 : C.u 0 = 1 := rfl
  have hu1 : C.u 1 = s / t := rfl
  have hu2 : C.u 2 = w := rfl
  have hS : Aff.ev [(1, 1)] C.u = s / t := by simp [hu1]
  have hstart : C.startCfg (s / t) = flightCfg i κ a ℓ x := by
    show flightCfg i κ (x + sg (other i) * (t * (s / t))) (x + sg (other i) * t) x = _
    rw [e1, e2]
  have hrange : C.RangeOK (s / t) := by
    refine ⟨htε, ?_, ?_⟩
    · show |t * (s / t)| ≤ ε
      rw [e0]; exact hsε
    · show |t * (s / t - 1)| ≤ ε
      have : t * (s / t - 1) = s - t := by field_simp
      rw [this]; exact hstε
  have hbox : C.BoxOK lo hi (s / t) := by
    refine ⟨hx, ?_, ?_⟩
    · show lo ≤ x + sg (other i) * (t * (s / t)) ∧ x + sg (other i) * (t * (s / t)) ≤ hi
      rw [e1]; exact ha
    · show lo ≤ x + sg (other i) * t ∧ x + sg (other i) * t ≤ hi
      rw [e2]; exact hl
  have hnd' : ¬ Doomed C.A C.κ (C.t * (s / t)) C.t := by
    show ¬ Doomed A κ (t * (s / t)) t
    rw [e0]; exact hnd
  have hs1 : s / t ≠ 1 := fun h => hst ((div_eq_one_iff_eq ht0).1 h)
  have fin : ∀ (nt : Bool × Bool) (Γ : List Aff) (Φ : List Fact) (tr : Tree),
      checkTree nt 3 [(1, 1)] Γ Φ [] tr = true → ctxBdd 3 [(1, 1)] Γ Φ [] = true →
      C.Hyp nt → Pos Γ C.u → (∀ φ ∈ Φ, C.holds φ) →
      FF.GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
    intro nt Γ Φ tr h hbdd hyp hpos hfacts
    have := tree_sound nt (lo := lo) (hi := hi) tr 3 _ Γ Φ [] h (CB.of hbdd) C
      ⟨hyp, hpos, by rw [hS]; exact hrange, by rw [hS]; exact hbox, by rw [hS]; exact hnd',
        hfacts, by simp⟩
    rw [hS, hstart] at this
    exact this
  have plt : s / t < 1 → Pos [[(0, 1), (1, -1)], [(2, 1)], [(0, 1), (2, -1)]] C.u := by
    intro h g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [ev_cons, ev_nil, hu0, hu1, hu2] <;>
      push_cast <;> linarith
  have pgt : 1 < s / t → Pos [[(0, -1), (1, 1)], [(2, 1)], [(0, 1), (2, -1)]] C.u := by
    intro h g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [ev_cons, ev_nil, hu0, hu1, hu2] <;>
      push_cast <;> linarith
  have hcd1 : C.cd [(0, 1)] = t := by
    show t * Aff.ev [(0, 1)] C.u = t
    simp [hu0]
  have hcd2 : C.cd [(2, 1)] = t * w := by
    show t * Aff.ev [(2, 1)] C.u = t * w
    simp [hu2]
  -- the entry at the landing coordinate
  have fl : C.holds (.ent false [(0, 1)] true [(2, 1)]) := by
    refine ⟨by rw [hcd1]; exact ht0, by rw [hcd1]; exact htε, ?_, ?_⟩
    · rw [hcd1, C.rc_false]
      show ncU A κ t = xor κ true
      rw [bool_eq_not_of_ne (hp κ t (mul_self_pos.2 ht0) htε)]; simp
    · rw [hcd1, hcd2, C.rc_false]
      show lamU A κ t * t = t * w
      rw [hwdef, mul_comm]
  have l3 : ∀ {f1 f2 f3 : Fact}, C.holds f1 → C.holds f2 → C.holds f3 →
      ∀ φ ∈ [f1, f2, f3], C.holds φ := by
    intro f1 f2 f3 h1 h2 h3 φ hφ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    exacts [h1, h2, h3]
  have l5 : ∀ {f1 f2 f3 f4 f5 : Fact}, C.holds f1 → C.holds f2 → C.holds f3 → C.holds f4 →
      C.holds f5 → ∀ φ ∈ [f1, f2, f3, f4, f5], C.holds φ := by
    intro f1 f2 f3 f4 f5 h1 h2 h3 h4 h5 φ hφ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4, h5]
  have noF : ∀ {P : Prop}, (false = true → P) := fun h => absurd h (by simp)
  rcases lt_or_gt_of_ne hs1 with hlt | hgt
  · rcases hminus with hm | hm
    · exact fin (false, true) _ _ _ Short.af_nt_lt_ok (by decide +kernel)
        ⟨hC, noF, fun _ => hm⟩ (plt hlt) (l3 fl (hp _) (hp _))
    · exact fin (false, false) _ _ _ Short.af_af_lt_ok (by decide +kernel)
        ⟨hC, noF, noF⟩ (plt hlt) (l5 fl (hm _) (hm _) (hp _) (hp _))
  · rcases hminus with hm | hm
    · exact fin (false, true) _ _ _ Short.af_nt_gt_ok (by decide +kernel)
        ⟨hC, noF, fun _ => hm⟩ (pgt hgt) (l3 fl (hp _) (hp _))
    · exact fin (false, false) _ _ _ Short.af_af_gt_ok (by decide +kernel)
        ⟨hC, noF, noF⟩ (pgt hgt) (l5 fl (hm _) (hm _) (hp _) (hp _))

/-- **From a flight that is not doomed, with fractions between `0` and `1`
and countably repeated displacements** (Proposition 62 of the note). On each
side of the idle robot, either both colours always flip, or there is no trap.
Then the adversary reaches another flight that is not doomed, or both robots
idle at an entry from which such a flight starts. -/
theorem flight_free_all {ε : ℝ} (hz : FreeZone A ε) (hC : CountDisp A ε)
    (i : Fin 2) (κ : Colour) {a ℓ x lo hi : ℝ} (hal : a ≠ ℓ) (hxl : x ≠ ℓ) (hw : hi - lo ≤ ε)
    (ha : lo ≤ a ∧ a ≤ hi) (hl : lo ≤ ℓ ∧ ℓ ≤ hi) (hx : lo ≤ x ∧ x ≤ hi)
    (hnd : ¬ Doomed A κ (co (other i) a x) (co (other i) ℓ x))
    (hplus : (∀ κ' y, 0 < y * co (other i) ℓ x → |y| ≤ ε → ¬ Trap A κ' y) ∨
      (∀ κ' y, 0 < y * co (other i) ℓ x → |y| ≤ ε → ncU A κ' y ≠ κ'))
    (hminus : (∀ κ' y, y * co (other i) ℓ x < 0 → |y| ≤ ε → ¬ Trap A κ' y) ∨
      (∀ κ' y, y * co (other i) ℓ x < 0 → |y| ≤ ε → ncU A κ' y ≠ κ')) :
    FF.GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
  rcases hplus with hp | hp
  · exact flight_free hz hC i κ hal hxl hw ha hl hx hnd (Or.inl hp) hminus
  by_cases h0 : lamU A κ (co (other i) ℓ x) = 0
  · exact flight_free hz hC i κ hal hxl hw ha hl hx hnd (Or.inr ⟨hp, Or.inl h0⟩) hminus
  by_cases h1 : lamU A κ (co (other i) ℓ x) = 1
  · exact flight_free hz hC i κ hal hxl hw ha hl hx hnd (Or.inr ⟨hp, Or.inr h1⟩) hminus
  exact flight_free_short hz hC i κ hal hxl hw ha hl hx hnd hp h0 h1 hminus

/-! ## Every algorithm with such fractions fails -/

lemma CountDisp.mono {ε R : ℝ} (hC : CountDisp A ε) (h : R ≤ ε) : CountDisp A R := by
  intro κ ℓ hℓ
  refine (hC κ ℓ hℓ).mono ?_
  rintro y ⟨h1, h2, h3⟩
  exact ⟨h1, le_trans h2 h, h3⟩

lemma FF.FreeZone.mono {ε R : ℝ} (hz : FreeZone A ε) (h : R ≤ ε) : FreeZone A R :=
  ⟨fun κ y hy hyR => hz.range κ y hy (le_trans hyR h),
    fun κ y hy hyR => hz.keep κ y hy (le_trans hyR h),
    fun κ y hy hyR => hz.stay κ y hy (le_trans hyR h)⟩

/-- **Fractions between `0` and `1`, countably repeated displacements, fixed
frames** (Theorem 63 of the note). Suppose that at every signed coordinate up
to `ε` a robot that reads its own colour moves a fraction of the way towards
the other robot, between `0` and `1`, and that each displacement other than
`0` is taken at countably many coordinates, as when the fractions take
countably many values. Then the algorithm does not solve rendezvous with
mirror frames. The next colour and the fraction may depend in any way on the
colour, the distance and the side.

The proof uses `flight_free_all`, and so the two files of proof trees that are
checked by `native_decide`. -/
theorem no_mirror_free {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1) (hC : CountDisp A ε) :
    ¬ SolvesRendezvousMirror δ A := by
  intro hsolve
  have hz : FreeZone A ε := by
    refine ⟨hL, fun κ y hy _ hk h0 => no_mirror_of_keep_stay hy hk h0 hsolve,
      fun κ y hy _ h0 h1 => no_mirror_of_both_stay hy (fun c => ?_) hsolve⟩
    rcases Bool.eq_or_eq_not c κ with rfl | rfl
    exacts [h0, h1]
  -- a solution has traps at every scale
  have htraps : ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∃ t y, y ≠ 0 ∧ |y| ≤ ε' ∧ Trap A t y := by
    intro ε' h0 h1
    by_contra hcon
    push_neg at hcon
    exact no_mirror_free_of_no_trap h0 (fun κ y hy hyε => hL κ y hy (le_trans hyε h1))
      (hC.mono h1) hcon hsolve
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
  have hzR : FreeZone A R := hz.mono hRε
  have hCR : CountDisp A R := hC.mono hRε
  -- on each side of a coordinate, no trap or only entries that flip
  have hside : ∀ c : ℝ, c ≠ 0 → (∀ κ' y, 0 < y * c → |y| ≤ R → ¬ Trap A κ' y) ∨
      (∀ κ' y, 0 < y * c → |y| ≤ R → ncU A κ' y ≠ κ') := by
    intro c hc
    by_cases h : ∃ κ1 y1, 0 < y1 * c ∧ |y1| ≤ R ∧ Trap A κ1 y1
    · obtain ⟨κ1, z, hz1, hzR1, htr⟩ := h
      have hz0 : z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz1; exact lt_irrefl _ hz1
      exact Or.inr fun κ' y hy hyR =>
        hH κ1 z hz0 hzR1 htr κ' y (same_side hy (by rw [mul_comm]; exact hz1)) hyR
    · exact Or.inl fun κ' y hy hyR htr => h ⟨κ', y, hy, hyR, htr⟩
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
  have hgame : FreeGame δ A (min 0 (y / 2)) (max 0 (y / 2)) := by
    intro j κ a ℓ x hal hxl ha hl hx hnd
    have hc : co (other j) ℓ x ≠ 0 := co_ne_zero _ hxl.symm
    refine flight_free_all hzR hCR j κ hal hxl hw ha hl hx hnd (hside _ hc) ?_
    rcases hside (-co (other j) ℓ x) (neg_ne_zero.mpr hc) with h | h
    · exact Or.inl fun κ' z hz1 hzR1 => h κ' z (by rw [mul_neg]; linarith) hzR1
    · exact Or.inr fun κ' z hz1 hzR1 => h κ' z (by rw [mul_neg]; linarith) hzR1
  refine not_mirror_of_steps (fun c => ∃ j, GoodFlight A (min 0 (y / 2)) (max 0 (y / 2)) j c)
    (startGap t (y / 2)) (initial_startGap t hg) (runSync t 0 (y / 2) (y / 2) 0) okp
    (frames_runSync t 0 (y / 2) (y / 2) 0) ?_
    (fun c hc r => free_steps hzR hgame hw c hc r) hsolve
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
theorem no_fixedFrame_free {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1) (hC : CountDisp A ε) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_free hε hL hC hs.mirror

end RegularLights
