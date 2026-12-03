import RegularLights.FlightFreeTree
import RegularLights.FlightFreeCert
import RegularLights.FlightGameMain

/-!
# The flight game with every fraction: from a flight that is not doomed

`flight_free` is the statement of `flight_game` (`FlightGameMain.lean`) for an
algorithm whose same-colour fractions lie between `0` and `1` up to `ε`
(`FF.FreeZone`), under two hypotheses.

* `CountDisp`: each displacement other than `0` is taken at countably many
  coordinates. It holds when the fractions take countably many values.
* On each side of the idle robot, either both colours always flip, or there is
  no trap. And if both colours always flip on the side of the landing
  coordinate, the landing entry flips in place or reaches.

The second restriction leaves out the flights that land on an entry that flips
with a fraction strictly between `0` and `1`, on a side whose entries all flip.
Their proof trees are too large for the kernel. `FlightFreeAll.lean` treats
this case with `native_decide`; nothing in the present file depends on it.

The proof applies `FF.tree_sound` to the twelve trees of
`FlightFreeCert.lean`, one for each case of the two sides and each part of the
starts.

When neither side has a trap the restriction is void. This gives
`no_mirror_free_of_no_trap`: with fractions between `0` and `1` and countably
repeated displacements up to `ε`, an algorithm without a trap up to `ε` does
not solve rendezvous with mirror frames, nor with fixed frames
(`no_fixedFrame_free_of_no_trap`).
-/

namespace RegularLights

open FF

/-- Up to `ε`, each displacement other than `0` is taken at countably many
coordinates. -/
def CountDisp (A : Algorithm) (ε : ℝ) : Prop :=
  ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {y : ℝ | y ≠ 0 ∧ |y| ≤ ε ∧ y * lamU A κ y = ℓ}.Countable

/-- From a flight that is not doomed, with fractions between `0` and `1` and
countably repeated displacements. -/
theorem flight_free {δ ε : ℝ} {A : Algorithm} (hz : FreeZone A ε) (hC : CountDisp A ε)
    (i : Fin 2) (κ : Colour) {a ℓ x lo hi : ℝ} (hal : a ≠ ℓ) (hxl : x ≠ ℓ) (hw : hi - lo ≤ ε)
    (ha : lo ≤ a ∧ a ≤ hi) (hl : lo ≤ ℓ ∧ ℓ ≤ hi) (hx : lo ≤ x ∧ x ≤ hi)
    (hnd : ¬ Doomed A κ (co (other i) a x) (co (other i) ℓ x))
    (hplus : (∀ κ' y, 0 < y * co (other i) ℓ x → |y| ≤ ε → ¬ Trap A κ' y) ∨
      ((∀ κ' y, 0 < y * co (other i) ℓ x → |y| ≤ ε → ncU A κ' y ≠ κ') ∧
        (lamU A κ (co (other i) ℓ x) = 0 ∨ lamU A κ (co (other i) ℓ x) = 1)))
    (hminus : (∀ κ' y, y * co (other i) ℓ x < 0 → |y| ≤ ε → ¬ Trap A κ' y) ∨
      (∀ κ' y, y * co (other i) ℓ x < 0 → |y| ≤ ε → ncU A κ' y ≠ κ')) :
    FF.GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
  obtain ⟨t, ht⟩ : ∃ t, t = co (other i) ℓ x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = co (other i) a x := ⟨_, rfl⟩
  rw [← ht, ← hs] at hnd
  rw [← ht] at hplus hminus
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
  -- the context: the variable `1` is the start of the flight
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else if k = 1 then s / t else 0
  let C : Ctx := ⟨δ, A, ε, i, κ, x, t, u, ht0, hz, rfl⟩
  have hu0 : C.u 0 = 1 := rfl
  have hu1 : C.u 1 = s / t := rfl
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
      checkTree nt 2 [(1, 1)] Γ Φ [] tr = true → ctxBdd 2 [(1, 1)] Γ Φ [] = true →
      C.Hyp nt → Pos Γ C.u → (∀ φ ∈ Φ, C.holds φ) →
      FF.GameStep δ A i lo hi (flightCfg i κ a ℓ x) := by
    intro nt Γ Φ tr h hbdd hyp hpos hfacts
    have := tree_sound nt (lo := lo) (hi := hi) tr 2 _ Γ Φ [] h (CB.of hbdd) C
      ⟨hyp, hpos, by rw [hS]; exact hrange, by rw [hS]; exact hbox, by rw [hS]; exact hnd',
        hfacts, by simp⟩
    rw [hS, hstart] at this
    exact this
  have plt : s / t < 1 → Pos [[(0, 1), (1, -1)]] C.u := by
    intro h g hg
    rw [List.mem_singleton.1 hg]
    simp only [ev_cons, ev_nil, hu0, hu1]
    push_cast
    linarith
  have pgt : 1 < s / t → Pos [[(0, -1), (1, 1)]] C.u := by
    intro h g hg
    rw [List.mem_singleton.1 hg]
    simp only [ev_cons, ev_nil, hu0, hu1]
    push_cast
    linarith
  have hcd1 : C.cd [(0, 1)] = t := by
    show t * Aff.ev [(0, 1)] C.u = t
    simp [hu0]
  -- the entry at the landing coordinate, on a side whose entries all flip
  have fs : (∀ κ' y, 0 < y * t → |y| ≤ ε → ncU A κ' y ≠ κ') → lamU A κ t = 0 →
      C.holds (.ent false [(0, 1)] true []) := by
    intro hp hl0
    refine ⟨by rw [hcd1]; exact ht0, by rw [hcd1]; exact htε, ?_, ?_⟩
    · rw [hcd1, C.rc_false]
      show ncU A κ t = xor κ true
      rw [bool_eq_not_of_ne (hp κ t (mul_self_pos.2 ht0) htε)]; simp
    · rw [hcd1, C.rc_false, Ctx.cd_nil]
      show lamU A κ t * t = 0
      rw [hl0, zero_mul]
  have fo : (∀ κ' y, 0 < y * t → |y| ≤ ε → ncU A κ' y ≠ κ') → lamU A κ t = 1 →
      C.holds (.ent false [(0, 1)] true [(0, 1)]) := by
    intro hp hl1
    refine ⟨by rw [hcd1]; exact ht0, by rw [hcd1]; exact htε, ?_, ?_⟩
    · rw [hcd1, C.rc_false]
      show ncU A κ t = xor κ true
      rw [bool_eq_not_of_ne (hp κ t (mul_self_pos.2 ht0) htε)]; simp
    · rw [hcd1, C.rc_false]
      show lamU A κ t * t = t
      rw [hl1, one_mul]
  have l2 : ∀ {f1 f2 : Fact}, C.holds f1 → C.holds f2 → ∀ φ ∈ [f1, f2], C.holds φ := by
    intro f1 f2 h1 h2 φ hφ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl
    exacts [h1, h2]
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
  · rcases hplus with hp | ⟨hp, hl0 | hl1⟩
    · rcases hminus with hm | hm
      · exact fin (true, true) _ _ _ Cert.nt_nt_lt_all_ok (by decide +kernel)
          ⟨hC, fun _ => hp, fun _ => hm⟩ (plt hlt) (by simp)
      · exact fin (true, false) _ _ _ Cert.nt_af_lt_all_ok (by decide +kernel)
          ⟨hC, fun _ => hp, noF⟩ (plt hlt) (l2 (hm _) (hm _))
    · rcases hminus with hm | hm
      · exact fin (false, true) _ _ _ Cert.af_nt_lt_fs_ok (by decide +kernel)
          ⟨hC, noF, fun _ => hm⟩ (plt hlt) (l3 (fs hp hl0) (hp _) (hp _))
      · exact fin (false, false) _ _ _ Cert.af_af_lt_fs_ok (by decide +kernel)
          ⟨hC, noF, noF⟩ (plt hlt) (l5 (fs hp hl0) (hm _) (hm _) (hp _) (hp _))
    · rcases hminus with hm | hm
      · exact fin (false, true) _ _ _ Cert.af_nt_lt_fo_ok (by decide +kernel)
          ⟨hC, noF, fun _ => hm⟩ (plt hlt) (l3 (fo hp hl1) (hp _) (hp _))
      · exact fin (false, false) _ _ _ Cert.af_af_lt_fo_ok (by decide +kernel)
          ⟨hC, noF, noF⟩ (plt hlt) (l5 (fo hp hl1) (hm _) (hm _) (hp _) (hp _))
  · rcases hplus with hp | ⟨hp, hl0 | hl1⟩
    · rcases hminus with hm | hm
      · exact fin (true, true) _ _ _ Cert.nt_nt_gt_all_ok (by decide +kernel)
          ⟨hC, fun _ => hp, fun _ => hm⟩ (pgt hgt) (by simp)
      · exact fin (true, false) _ _ _ Cert.nt_af_gt_all_ok (by decide +kernel)
          ⟨hC, fun _ => hp, noF⟩ (pgt hgt) (l2 (hm _) (hm _))
    · rcases hminus with hm | hm
      · exact fin (false, true) _ _ _ Cert.af_nt_gt_fs_ok (by decide +kernel)
          ⟨hC, noF, fun _ => hm⟩ (pgt hgt) (l3 (fs hp hl0) (hp _) (hp _))
      · exact fin (false, false) _ _ _ Cert.af_af_gt_fs_ok (by decide +kernel)
          ⟨hC, noF, noF⟩ (pgt hgt) (l5 (fs hp hl0) (hm _) (hm _) (hp _) (hp _))
    · rcases hminus with hm | hm
      · exact fin (false, true) _ _ _ Cert.af_nt_gt_fo_ok (by decide +kernel)
          ⟨hC, noF, fun _ => hm⟩ (pgt hgt) (l3 (fo hp hl1) (hp _) (hp _))
      · exact fin (false, false) _ _ _ Cert.af_af_gt_fo_ok (by decide +kernel)
          ⟨hC, noF, noF⟩ (pgt hgt) (l5 (fo hp hl1) (hm _) (hm _) (hp _) (hp _))

/-! ## Without a trap near `0`

`flight_free` has no restriction when neither side has a trap. So an algorithm
with fractions between `0` and `1` and countably repeated displacements fails
unless it has a trap at arbitrarily small distances: this is
`no_mirror_of_no_trap` for all such fractions instead of the three moves. -/

section noTrap

variable {δ : ℝ} {A : Algorithm}

/-- Both robots idle at an entry that keeps, or reaches: a flight starts, and
it is not doomed. Either the robot that is idle at the end has completed a
cycle, or the robot in flight is the prescribed one. -/
lemma free_take_off {ε : ℝ} (hz : FreeZone A ε) {κ : Colour} {a b lo hi : ℝ} (hab : a ≠ b)
    (hw : hi - lo ≤ ε) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (h : FF.Launch A κ (b - a)) (want : Fin 2) :
    ∃ (l : Seg) (j' : Fin 2), SegOK δ A (cfg2 0 (rIdle a κ) (rIdle b κ)) l ∧
      GoodFlight A lo hi j' (segEnd A (cfg2 0 (rIdle a κ) (rIdle b κ)) l) ∧
      (∀ e ∈ l, FixedFrame sg e) ∧ ((other j', Event.em) ∈ l ∨ j' = want) := by
  have hy0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hyε : |b - a| ≤ ε := box_dist hb ha hw
  obtain ⟨hl0, hl1⟩ := hz.range κ (b - a) hy0 hyε
  by_cases h1 : lamU A κ (b - a) = 1
  · -- the entry reaches: both Look, robot `0` lands on the place of robot `1`, which takes off
    obtain ⟨ok, e⟩ := runSync_ok (δ := δ) (A := A) κ (ncU A κ (b - a)) κ κ a b b a a a b b hab rfl
      (by rw [h1]; ring) (by rw [h1]; ring)
    refine ⟨_, 1, ok, ?_, frames_runSync κ a b b a, Or.inl (by simp [runSync])⟩
    rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
      cfg2 0 ⟨a, κ, .look, κ, a, a⟩ ⟨b, κ, .look, κ, b, b⟩ from rfl, e]
    refine ⟨ncU A κ (b - a), b, a, b, cfg2_swap 0 _ _, hab.symm, hab.symm, hb, ha, hb, ?_⟩
    have e1 : co (other 1) b b = 0 := by simp
    have e2 : co (other 1) a b = a - b := by simp
    rw [e1, e2]
    exact not_doomed_launch _ (sub_ne_zero.mpr hab)
  · -- the entry keeps and does not reach: the prescribed robot takes off
    have hk : ncU A κ (b - a) = κ := by
      rcases h with h | h
      · exact h
      · exact absurd h h1
    have hne0 : lamU A κ (b - a) ≠ 0 := hz.keep κ _ hy0 hyε hk
    rcases fin2_cases want with rfl | rfl
    · obtain ⟨ok, e⟩ := runSolo_ok (δ := δ) (A := A) 0 κ κ κ a b
        (a + (b - a) * lamU A κ (b - a)) a a b b hab (by rw [co_zero]; exact hk)
        (by rw [co_zero])
      refine ⟨_, 0, ok, ?_, frames_runSolo 0 κ a b _, Or.inr rfl⟩
      rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
        cfg2 0 ⟨a, κ, .look, κ, a, a⟩ ⟨b, κ, .look, κ, b, b⟩ from rfl, e]
      refine ⟨κ, a, a + (b - a) * lamU A κ (b - a), b, rfl, ?_, ?_, ha,
        box_combo ha hb hl0 hl1, hb, ?_⟩
      · intro h0
        have : (b - a) * lamU A κ (b - a) = 0 := by linarith
        rcases mul_eq_zero.1 this with q | q
        · exact hy0 q
        · exact hne0 q
      · intro h0
        have : (b - a) * (1 - lamU A κ (b - a)) = 0 := by linarith
        rcases mul_eq_zero.1 this with q | q
        · exact hy0 q
        · exact h1 (by linarith)
      · have : co (other 0) a b = b - a := by simp
        rw [this]
        exact not_doomed_keep hy0 hk
    · obtain ⟨ok, e⟩ := runSolo_ok (δ := δ) (A := A) 1 κ κ κ b a
        (b + (a - b) * lamU A κ (b - a)) b b a a hab.symm (by rw [co_one]; exact hk)
        (by rw [co_one])
      refine ⟨runSolo 1 κ b a (b + (a - b) * lamU A κ (b - a)), 1, ?_, ?_,
        frames_runSolo 1 κ b a _, Or.inr rfl⟩
      · rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
          cfg2 1 ⟨b, κ, .look, κ, b, b⟩ ⟨a, κ, .look, κ, a, a⟩ from cfg2_swap 0 _ _]
        exact ok
      · rw [show (cfg2 0 (rIdle a κ) (rIdle b κ)) =
          cfg2 1 ⟨b, κ, .look, κ, b, b⟩ ⟨a, κ, .look, κ, a, a⟩ from cfg2_swap 0 _ _, e]
        refine ⟨κ, b, b + (a - b) * lamU A κ (b - a), a, rfl, ?_, ?_, hb,
          box_combo hb ha hl0 hl1, ha, ?_⟩
        · intro h0
          have : (b - a) * lamU A κ (b - a) = 0 := by linarith
          rcases mul_eq_zero.1 this with q | q
          · exact hy0 q
          · exact hne0 q
        · intro h0
          have : (b - a) * (1 - lamU A κ (b - a)) = 0 := by linarith
          rcases mul_eq_zero.1 this with q | q
          · exact hy0 q
          · exact h1 (by linarith)
        · have : co (other 1) b a = b - a := by simp
          rw [this]
          exact not_doomed_keep hy0 hk

/-- What the flight game gives between `lo` and `hi`: from every flight that
is not doomed, the outcome `FF.GameStep`. -/
def FreeGame (δ : ℝ) (A : Algorithm) (lo hi : ℝ) : Prop :=
  ∀ (j : Fin 2) (κ : Colour) {a ℓ x : ℝ}, a ≠ ℓ → x ≠ ℓ → lo ≤ a ∧ a ≤ hi → lo ≤ ℓ ∧ ℓ ≤ hi →
    lo ≤ x ∧ x ≤ hi → ¬ Doomed A κ (co (other j) a x) (co (other j) ℓ x) →
    FF.GameStep δ A j lo hi (flightCfg j κ a ℓ x)

/-- From a flight that is not doomed to the next one. The robot that was in
flight lands, and the robot that is idle at the end has completed a cycle. -/
lemma free_next {R : ℝ} (hz : FreeZone A R) {lo hi : ℝ} (hgame : FreeGame δ A lo hi)
    (hw : hi - lo ≤ R) {j : Fin 2} {c : Config} (hc : GoodFlight A lo hi j c) :
    ∃ (l : Seg) (j' : Fin 2), SegOK δ A c l ∧ GoodFlight A lo hi j' (segEnd A c l) ∧
      (j, Event.em) ∈ l ∧ (other j', Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨κ, a, ℓ, x, rfl, hal, hxl, ha, hl, hx, hnd⟩ := hc
  obtain ⟨l1, ok1, fr1, em1, hout⟩ := hgame j κ hal hxl ha hl hx hnd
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
    rcases hgood with hL | ⟨hn, hfs, hL⟩
    · -- the entry keeps or reaches: a robot takes off
      obtain ⟨l2, j'', ok2, gf2, fr2, alt⟩ := free_take_off (δ := δ) hz hp01 hw hb0 hb1 hL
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
    · -- the entry flips in place: both robots flip, and the other colour decides
      obtain ⟨ok2, e2⟩ := syncO_ok (δ := δ) (A := A) κ' κ' κ' p0 p1 p0 p0 p1 p1 hp01
        (by rw [hfs]; norm_num)
      rw [hfs, hn] at e2
      simp only [mul_zero, add_zero] at e2
      obtain ⟨l3, j'', ok3, gf3, fr3, -⟩ := free_take_off (δ := δ) hz hp01 hw hb0 hb1 hL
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
  · exact ⟨l1, j', ok1, ⟨κ', a', ℓ', x', e1, h1, h2, b1, b2, b3, hnd'⟩, em1, em', fr1⟩

/-- From a flight that is not doomed, any prescribed robot completes a cycle
and the adversary reaches another such flight. -/
lemma free_steps {R : ℝ} (hz : FreeZone A R) {lo hi : ℝ} (hgame : FreeGame δ A lo hi)
    (hw : hi - lo ≤ R) (c : Config)
    (hc : ∃ j, GoodFlight A lo hi j c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ j, GoodFlight A lo hi j (segEnd A c l)) ∧
      (r, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨l1, j1, ok1, g1, em1, em1', fr1⟩ := free_next hz hgame hw hj
  by_cases hr : r = j
  · subst hr
    exact ⟨l1, ok1, ⟨j1, g1⟩, em1, fr1⟩
  · have hro : r = other j := eq_other_of_ne hr
    by_cases hj1 : j1 = j
    · subst hj1
      subst hro
      exact ⟨l1, ok1, ⟨_, g1⟩, em1', fr1⟩
    · have hj1' : j1 = other j := eq_other_of_ne hj1
      obtain ⟨l2, j2, ok2, g2, em2, -, fr2⟩ := free_next hz hgame hw g1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨j2, ?_⟩,
        List.mem_append_right _ ?_, frames_append fr1 fr2⟩
      · rw [segEnd_append]; exact g2
      · rw [hro, ← hj1']; exact em2

/-- **Fractions between `0` and `1`, countably repeated displacements: a
solution needs a trap.** Suppose that at every signed coordinate up to `ε` a
robot that reads its own colour moves a fraction of the way towards the other
robot, between `0` and `1`; that each displacement other than `0` is taken at
countably many coordinates, as when the fractions take countably many values;
and that there is no trap up to `ε`. Then the algorithm does not solve
rendezvous with mirror frames. The next colour and the fraction may depend in
any way on the colour, the distance and the side. -/
theorem no_mirror_free_of_no_trap {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1) (hC : CountDisp A ε)
    (hno : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) : ¬ SolvesRendezvousMirror δ A := by
  by_cases hK0 : ∃ κ y, y ≠ 0 ∧ |y| ≤ ε ∧ ncU A κ y = κ ∧ lamU A κ y = 0
  · obtain ⟨κ, y, hy, -, hk, h0⟩ := hK0
    exact no_mirror_of_keep_stay hy hk h0
  by_cases hBS : ∃ y, y ≠ 0 ∧ |y| ≤ ε ∧ ∀ κ, lamU A κ y = 0
  · obtain ⟨y, hy, -, h⟩ := hBS
    exact no_mirror_of_both_stay hy h
  push_neg at hK0 hBS
  have hz : FreeZone A ε := by
    refine ⟨hL, hK0, fun κ y hy hyε h0 h1 => ?_⟩
    obtain ⟨c, hc⟩ := hBS y hy hyε
    rcases Bool.eq_or_eq_not c κ with rfl | rfl
    · exact hc h0
    · exact hc h1
  -- with the three moves only, `no_mirror_threeMoves` applies
  by_cases h3 : ∀ κ y, y ≠ 0 → |y| ≤ ε →
      lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1
  · exact no_mirror_threeMoves hε h3
  push_neg at h3
  obtain ⟨κ, g, hg, hgε, f0, fh, f1⟩ := h3
  obtain ⟨hl0, hl1⟩ := hL κ g hg hgε
  -- both robots Look at the coordinate `g`; one completes its move, the other takes off
  obtain ⟨okp, endp⟩ := runSync_ok (δ := δ) (A := A) κ (ncU A κ g) κ κ 0 g (g * lamU A κ g)
    (g - g * lamU A κ g) 0 0 g g hg.symm (by rw [sub_zero]) (by rw [sub_zero]; ring)
    (by rw [sub_zero]; ring)
  have hw : max 0 g - min 0 g ≤ ε := by
    rcases le_total 0 g with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg h] at *; linarith
    · rw [max_eq_left h, min_eq_right h]; rw [abs_of_nonpos h] at hgε; linarith
  have hbx : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → min 0 g ≤ g * μ ∧ g * μ ≤ max 0 g := by
    intro μ m0 m1
    rcases le_total 0 g with h | h
    · rw [max_eq_right h, min_eq_left h]; constructor <;> nlinarith
    · rw [max_eq_left h, min_eq_right h]; constructor <;> nlinarith
  have hb0 : min 0 g ≤ 0 ∧ 0 ≤ max 0 g := ⟨min_le_left _ _, le_max_left _ _⟩
  have hbg : min 0 g ≤ g ∧ g ≤ max 0 g := ⟨min_le_right _ _, le_max_right _ _⟩
  have hb1 := hbx (lamU A κ g) hl0 hl1
  have hb2 : min 0 g ≤ g - g * lamU A κ g ∧ g - g * lamU A κ g ≤ max 0 g := by
    have := hbx (1 - lamU A κ g) (by linarith) (by linarith)
    rw [show g * (1 - lamU A κ g) = g - g * lamU A κ g by ring] at this
    exact this
  have nz : ∀ {y u : ℝ}, y * u ≠ 0 → y ≠ 0 := fun h h0 => h (by rw [h0, zero_mul])
  have hgame : FreeGame δ A (min 0 g) (max 0 g) := fun j κ' _ _ _ hal hxl ha hl hx hnd =>
    flight_free hz hC j κ' hal hxl hw ha hl hx hnd
      (Or.inl fun κ'' y hy hyR => hno κ'' y (nz hy.ne') hyR)
      (Or.inl fun κ'' y hy hyR => hno κ'' y (nz hy.ne) hyR)
  refine not_mirror_of_steps (fun c => ∃ j, GoodFlight A (min 0 g) (max 0 g) j c)
    (startGap κ g) (initial_startGap κ hg) (runSync κ 0 g (g * lamU A κ g) (g - g * lamU A κ g))
    okp (frames_runSync κ 0 g _ _) ?_ (fun c hc r => free_steps hz hgame hw c hc r)
  have hx1 : g * lamU A κ g ≠ g - g * lamU A κ g := by
    intro h
    have : g * (lamU A κ g - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with q | q
    · exact hg q
    · exact fh (by linarith)
  have ha1 : g ≠ g - g * lamU A κ g := by
    intro h
    have : g * lamU A κ g = 0 := by linarith
    rcases mul_eq_zero.1 this with q | q
    · exact hg q
    · exact f0 q
  refine ⟨1, ncU A κ g, g, g - g * lamU A κ g, g * lamU A κ g, ?_, ha1, hx1, hbg, hb2, hb1, ?_⟩
  · show segEnd A (startGap κ g) (runSync κ 0 g (g * lamU A κ g) (g - g * lamU A κ g)) = _
    unfold startGap
    rw [endp]
    exact cfg2_swap 0 _ _
  · intro hD
    refine hno _ _ (co_ne_zero _ hx1.symm) ?_ hD.1
    rw [abs_co]
    exact box_dist hb2 hb1 hw

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_free_of_no_trap {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1) (hC : CountDisp A ε)
    (hno : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) : ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_free_of_no_trap hε hL hC hno hs.mirror

end noTrap

end RegularLights
