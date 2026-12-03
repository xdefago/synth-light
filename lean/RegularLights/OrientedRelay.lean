import RegularLights.OrientedZones

/-!
# Fixed frames: the relay where every reading flips and moves

The relay of `Relay.lean` carried over to fixed frames (`Oriented.lean`), for
the case in which, below some distance and on both sides, a robot that reads
its own colour flips it and heads for the midpoint or for the other robot. It
never stays.

Without entries that stay, a frozen robot always owes a real move, and the
relay needs no assumption relating the two colours at one coordinate. That is
what makes this case go through with fixed frames: the constraint used in
`Relay.lean` ("at each distance some colour heads for the midpoint") came from
synchronous steps that keep the distance, and with fixed frames such steps may
change the side instead.

One step is new. When a plain handover would lead to the fatal state, the
frozen robot is flying away from the idle one, and the idle robot reads it
**in flight**, at the midpoint of its path (`flightO`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-- Below `ε`, on both sides, every same-colour reading flips the colour and
moves the robot `1/2` or `1` of the way. -/
structure FlipMove (A : Algorithm) (ε : ℝ) : Prop where
  flip : ∀ κ y, y ≠ 0 → |y| ≤ ε → ncU A κ y = !κ
  move : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 1 / 2 ∨ lamU A κ y = 1

/-- The relay invariant with fixed frames: robot `i` frozen at `u` inside a
flipping write window, owing a move to `v ≠ u`; the other robot idle at `w`,
away from `u` and from `v`; all three points within a box of width `ε`; and not
the fatal state. -/
def RelayO (A : Algorithm) (ε : ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ lo hi : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧ u ≠ w ∧ v ≠ w ∧ u ≠ v ∧
    hi - lo ≤ ε ∧ (lo ≤ u ∧ u ≤ hi) ∧ (lo ≤ v ∧ v ≤ hi) ∧ (lo ≤ w ∧ w ≤ hi) ∧
    ¬ (κ = f ∧ v = (u + w) / 2 ∧ lamU A κ (co (other i) u w) = 1 / 2 ∧
        lamU A (!κ) (co (other i) u w / 2) = 1)

/-! ## Two segments -/

/-- The crossing, as `crossSeg`. -/
def crossO (i : Fin 2) (κ : Colour) (u v p : ℝ) : Seg :=
  [(other i, oLook (other i) κ u v), (other i, .bw), (i, .ew), (i, .bm v), (i, .em),
   (other i, .ew), (other i, .bm u), (i, oLook i (!κ) p v), (i, .bw), (other i, .em)]

lemma crossO_ok (i : Fin 2) (u v p : ℝ) (κ nQ : Colour) (lP dQ lQ : ℝ) (huv : u ≠ v)
    (hn : ncU A κ (co (other i) u v) = !κ) (hl : lamU A κ (co (other i) u v) = 1)
    (hpv : p ≠ v) (hmin : min v u ≤ p) (hmax : p ≤ max v u) :
    SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossO i κ u v p) ∧
      segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossO i κ u v p) =
        cfg2 i ⟨v, !κ, .ew, ncU A (!κ) (co i p v), v + (p - v) * lamU A (!κ) (co i p v), v⟩
          ⟨u, !κ, .look, !κ, u, u⟩ := by
  have hvu : v ≠ u := huv.symm
  have hd : v + (u - v) * 1 = u := by ring
  simp only [segsimp, crossO, huv, hvu, hn, hl, hd, hpv, hmin, hmax]

lemma frames_crossO (i : Fin 2) (κ : Colour) (u v p : ℝ) :
    ∀ x ∈ crossO i κ u v p, FixedFrame sg x := by
  simp [crossO, FixedFrame, oLook]

/-- The frozen robot `i` takes off for `v`; the idle robot, which already has
the colour `γ` the frozen robot has just adopted, sees it in flight at `p`
and enters its own window; then the flying robot lands. -/
def flightO (i : Fin 2) (γ : Colour) (v p w : ℝ) : Seg :=
  [(i, .ew), (i, .bm v), (other i, oLook (other i) γ p w), (other i, .bw), (i, .em)]

lemma flightO_ok (i : Fin 2) (u v w p : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hvw : v ≠ w) (hpw : p ≠ w) (hmin : min u v ≤ p) (hmax : p ≤ max u v) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩)
        (flightO i (!f) v p w) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, !f, .look, nQ, dQ, lQ⟩)
          (flightO i (!f) v p w) =
        cfg2 i ⟨v, !f, .look, !f, v, v⟩
          ⟨w, !f, .ew, ncU A (!f) (co (other i) p w),
            w + (p - w) * lamU A (!f) (co (other i) p w), lQ⟩ := by
  simp only [segsimp, flightO, huw, hvw, hpw, hmin, hmax]

lemma frames_flightO (i : Fin 2) (γ : Colour) (v p w : ℝ) :
    ∀ x ∈ flightO i γ v p w, FixedFrame sg x := by
  simp [flightO, FixedFrame, oLook]

/-! ## The idle robot stands on the frozen robot's destination -/

lemma od_stepO {ε : ℝ} (hz : FlipMove A ε) (i : Fin 2) (u v : ℝ) (f κ nQ : Colour)
    (lP dQ lQ lo hi : ℝ) (huv : u ≠ v) (hbox : hi - lo ≤ ε) (hu : lo ≤ u ∧ u ≤ hi)
    (hv : lo ≤ v ∧ v ≤ hi) (hlive : ¬ (κ = !f ∧ lamU A κ (co (other i) u v) = 1)) :
    ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l ∧
      RelayO A ε i (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l) ∧
      ∀ e ∈ l, FixedFrame sg e := by
  have hy0 : co (other i) u v ≠ 0 := co_ne_zero _ huv
  have hyε : |co (other i) u v| ≤ ε := by rw [abs_co]; exact box_dist hu hv hbox
  rcases hz.move κ _ hy0 hyε with hh | h1
  · -- it halves
    have hmid : lo ≤ v + (u - v) * (1 / 2) ∧ v + (u - v) * (1 / 2) ≤ hi :=
      box_combo hv hu (by norm_num) (by norm_num)
    have hw1 : u ≠ v + (u - v) * (1 / 2) := fun h => huv (by linarith)
    have hw2 : v ≠ v + (u - v) * (1 / 2) := fun h => huv (by linarith)
    have hw3 : v ≠ (u + (v + (u - v) * (1 / 2))) / 2 := fun h => huv (by linarith)
    have hl1 : lamU A κ (co (other i) u v) ≠ 1 := by rw [hh]; norm_num
    obtain ⟨ok1, end1⟩ := cycleO_ok (δ := δ) (A := A) i u v v f κ nQ lP dQ lQ huv hl1
    rw [hh, hz.flip κ _ hy0 hyε] at end1
    refine ⟨cycleO A (other i) κ u v, ok1, ?_, frames_cycleO (other i) κ u v⟩
    rw [end1]
    exact ⟨u, v, _, f, _, _, lP, _, _, lo, hi, rfl, hw1, hw2, huv, hbox, hu, hv, hmid,
      fun h => hw3 h.2.1⟩
  · -- it heads for `u`: the crossing
    have hκ : κ = f := bool_eq_of_ne_not (fun h => hlive ⟨h, h1⟩)
    subst hκ
    set p := v + (u - v) * (1 / 3) with hp
    have hpbox : lo ≤ p ∧ p ≤ hi := box_combo hv hu (by norm_num) (by norm_num)
    have hpv : p ≠ v := fun h => huv (by rw [hp] at h; linarith)
    obtain ⟨hmin, hmax⟩ := between u v (1 / 3) (by norm_num) (by norm_num)
    rw [min_comm] at hmin
    rw [max_comm] at hmax
    have hq0 : co i p v ≠ 0 := co_ne_zero _ hpv
    have hqε : |co i p v| ≤ ε := by rw [abs_co]; exact box_dist hpbox hv hbox
    obtain ⟨ok, hend⟩ := crossO_ok (δ := δ) (A := A) i u v p κ nQ lP dQ lQ huv
      (hz.flip κ _ hy0 hyε) h1 hpv hmin hmax
    rw [hz.flip (!κ) _ hq0 hqε] at hend
    have hl01 : 0 ≤ lamU A (!κ) (co i p v) ∧ lamU A (!κ) (co i p v) ≤ 1 := by
      rcases hz.move (!κ) _ hq0 hqε with h | h <;> rw [h] <;> norm_num
    have hD0 : v ≠ v + (p - v) * lamU A (!κ) (co i p v) := by
      intro heq
      rcases hz.move (!κ) _ hq0 hqε with h | h <;> rw [h, hp] at heq <;>
        exact huv (by linarith)
    have hD1 : v + (p - v) * lamU A (!κ) (co i p v) ≠ u := by
      intro heq
      rcases hz.move (!κ) _ hq0 hqε with h | h <;> rw [h, hp] at heq <;>
        exact huv (by linarith)
    have hD2 : v + (p - v) * lamU A (!κ) (co i p v) ≠ (v + u) / 2 := by
      intro heq
      rcases hz.move (!κ) _ hq0 hqε with h | h <;> rw [h, hp] at heq <;>
        exact huv (by linarith)
    refine ⟨crossO i κ u v p, ok, ?_, frames_crossO i κ u v p⟩
    rw [hend]
    exact ⟨v, _, u, !κ, !κ, _, v, _, _, lo, hi, rfl, huv.symm, hD1, hD0, hbox, hv,
      box_combo hv hpbox hl01.1 hl01.2, hu, fun h => hD2 h.2.1⟩

/-! ## One step of the relay -/

lemma relay_stepO {ε : ℝ} (hz : FlipMove A ε) (i : Fin 2) (c : Config)
    (hc : RelayO A ε i c) :
    ∃ l : Seg, SegOK δ A c l ∧ RelayO A ε (other i) (segEnd A c l) ∧ (i, Event.em) ∈ l ∧
      ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, lo, hi, rfl, huw, hvw, huv, hbox, hu, hv, hw, hbad⟩ :=
    hc
  have hy0 : co (other i) u w ≠ 0 := co_ne_zero _ huw
  have hyε : |co (other i) u w| ≤ ε := by rw [abs_co]; exact box_dist hu hw hbox
  have hn : ncU A κ (co (other i) u w) = !κ := hz.flip κ _ hy0 hyε
  have hl01 : 0 ≤ lamU A κ (co (other i) u w) ∧ lamU A κ (co (other i) u w) ≤ 1 := by
    rcases hz.move κ _ hy0 hyε with h | h <;> rw [h] <;> norm_num
  have hDbox := box_combo hw hu hl01.1 hl01.2
  have hDw : w ≠ w + (u - w) * lamU A κ (co (other i) u w) := by
    intro heq
    rcases hz.move κ _ hy0 hyε with h | h <;> rw [h] at heq <;> exact huw (by linarith)
  obtain ⟨ok, hend⟩ := finalO_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hvw
  rw [hn] at hend
  replace hend := hend.trans (cfg2_swap i _ _)
  by_cases hDv : w + (u - w) * lamU A κ (co (other i) u w) = v
  · -- both head for `v`, the midpoint: after the handover the other robot stands on `v`
    rw [hDv] at hend
    have hlh : lamU A κ (co (other i) u w) = 1 / 2 := by
      rcases hz.move κ _ hy0 hyε with h | h
      · exact h
      · rw [h] at hDv
        exact absurd (by linarith : u = v) huv
    rw [hlh] at hDv
    have hco : co (other (other i)) w v = co (other i) u w / 2 := by
      have hv' : v = (u + w) / 2 := by linarith
      rw [other_other, co, co, sg_other, hv']
      ring
    have hlive : ¬ ((!f) = !κ ∧ lamU A (!f) (co (other (other i)) w v) = 1) := by
      rintro ⟨hfk, hl1⟩
      have hfk' : κ = f := by
        cases κ <;> cases f <;> simp_all
      subst hfk'
      rw [hco] at hl1
      exact hbad ⟨rfl, by linarith, hlh, hl1⟩
    obtain ⟨l2, ok2, rel2, fr2⟩ := od_stepO (δ := δ) hz (other i) w v κ (!f) (!f) lQ v v lo hi
      hvw.symm hbox hw hv hlive
    refine ⟨finalO i κ u v w ++ l2, ?_, ?_, List.mem_append_left _ (by simp [finalO]), ?_⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend]; exact rel2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_finalO i κ u v w e h
      · exact fr2 e h
  · by_cases hB : (!f) = κ ∧ w + (u - w) * lamU A κ (co (other i) u w) = (w + v) / 2 ∧
        lamU A (!f) (co (other (other i)) w v) = 1 / 2 ∧
        lamU A (!(!f)) (co (other (other i)) w v / 2) = 1
    · -- the handover would lead to the fatal state: read the frozen robot in flight instead
      obtain ⟨hfκ, hDmid, -, -⟩ := hB
      subst hfκ
      rcases hz.move (!f) _ hy0 hyε with hh | h1
      · rw [hh] at hDmid
        exact absurd (by linarith : u = v) huv
      · rw [h1] at hDmid
        have hv2 : v = 2 * u - w := by linarith
        set p := (u + v) / 2 with hp
        have hpe : p = (3 * u - w) / 2 := by rw [hp, hv2]; ring
        have hpw : p ≠ w := fun h => huw (by rw [hpe] at h; linarith)
        have hpbox : lo ≤ p ∧ p ≤ hi := by
          rw [hp]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        obtain ⟨hmin, hmax⟩ := between u v (1 / 2) (by norm_num) (by norm_num)
        have hpe' : v + (u - v) * (1 / 2) = p := by rw [hp]; ring
        rw [hpe'] at hmin hmax
        obtain ⟨okf, endf⟩ :=
          flightO_ok (δ := δ) (A := A) i u v w p f nQ lP dQ lQ huw hvw hpw hmin hmax
        have hq0 : co (other i) p w ≠ 0 := co_ne_zero _ hpw
        have hqε : |co (other i) p w| ≤ ε := by rw [abs_co]; exact box_dist hpbox hw hbox
        rw [hz.flip (!f) _ hq0 hqε] at endf
        replace endf := endf.trans (cfg2_swap i _ _)
        have hl01p : 0 ≤ lamU A (!f) (co (other i) p w) ∧ lamU A (!f) (co (other i) p w) ≤ 1 := by
          rcases hz.move (!f) _ hq0 hqε with h | h <;> rw [h] <;> norm_num
        have hE0 : w ≠ w + (p - w) * lamU A (!f) (co (other i) p w) := by
          intro heq
          rcases hz.move (!f) _ hq0 hqε with h | h <;> rw [h, hpe] at heq <;>
            exact huw (by linarith)
        have hE1 : w + (p - w) * lamU A (!f) (co (other i) p w) ≠ v := by
          intro heq
          rcases hz.move (!f) _ hq0 hqε with h | h <;> rw [h, hpe, hv2] at heq <;>
            exact huw (by linarith)
        have hE2 : w + (p - w) * lamU A (!f) (co (other i) p w) ≠ (w + v) / 2 := by
          intro heq
          rcases hz.move (!f) _ hq0 hqε with h | h <;> rw [h, hpe, hv2] at heq <;>
            exact huw (by linarith)
        refine ⟨flightO i (!f) v p w, okf, ?_, by simp [flightO], frames_flightO i (!f) v p w⟩
        rw [endf]
        exact ⟨w, _, v, !f, !f, !f, lQ, v, v, lo, hi, rfl, hvw.symm, hE1, hE0, hbox, hw,
          box_combo hw hpbox hl01p.1 hl01p.2, hv, fun h => hE2 h.2.1⟩
    · -- the plain handover
      refine ⟨finalO i κ u v w, ok, ?_, by simp [finalO], frames_finalO i κ u v w⟩
      rw [hend]
      exact ⟨w, _, v, κ, !f, !f, lQ, v, v, lo, hi, rfl, hvw.symm, hDv, hDw, hbox, hw, hDbox,
        hv, hB⟩

/-! ## Entering the relay, and the theorem -/

lemma look_bwO (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        [(0, oLook 0 κ b a), (0, .bw)] ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          [(0, oLook 0 κ b a), (0, .bw)] =
        cfg2 0 ⟨a, κ, .ew, ncU A κ (b - a), a + (b - a) * lamU A κ (b - a), l0⟩
          ⟨b, κ, .look, n1, d1, l1⟩ := by
  have hba : b ≠ a := hab.symm
  simp only [segsimp, hab, hba]

/-- From both robots idle with colour `κ`, seeing each other at the signed
coordinate `g`, unless the entry halves while the other colour reaches at
`g / 2`, robot `0` Looks and the relay invariant is reached. -/
lemma relay_entryO {ε : ℝ} (hz : FlipMove A ε) (κ : Colour) {g : ℝ} (hg0 : g ≠ 0)
    (hgε : |g| ≤ ε) (hgood : ¬ (lamU A κ g = 1 / 2 ∧ lamU A (!κ) (g / 2) = 1)) :
    ∃ pre : Seg, SegOK δ A (startGap κ g) pre ∧ (∀ e ∈ pre, FixedFrame sg e) ∧
      RelayO A ε 0 (segEnd A (startGap κ g) pre) := by
  have h0g : (0 : ℝ) ≠ g := hg0.symm
  obtain ⟨ok, hend⟩ := look_bwO (δ := δ) (A := A) κ κ κ 0 g 0 0 g g h0g
  rw [sub_zero, hz.flip κ g hg0 hgε] at hend
  have hfr : ∀ e ∈ [((0 : Fin 2), oLook 0 κ g 0), (0, Event.bw)], FixedFrame sg e := by
    simp [FixedFrame, oLook]
  -- the box [min 0 g, max 0 g]
  have hb0 : min 0 g ≤ 0 ∧ (0 : ℝ) ≤ max 0 g := ⟨min_le_left _ _, le_max_left _ _⟩
  have hbg : min 0 g ≤ g ∧ g ≤ max 0 g := ⟨min_le_right _ _, le_max_right _ _⟩
  have hbox : max 0 g - min 0 g ≤ ε := by
    rcases le_total 0 g with h | h
    · rw [max_eq_right h, min_eq_left h]
      rw [abs_of_nonneg h] at hgε; linarith
    · rw [max_eq_left h, min_eq_right h]
      rw [abs_of_nonpos h] at hgε; linarith
  have hco : co (other 0) 0 g = g := by simp
  rcases hz.move κ g hg0 hgε with hh | h1
  · refine ⟨_, ok, hfr, ?_⟩
    show RelayO A ε 0 (segEnd A (cfg2 0 _ _) _)
    rw [hend, hh]
    refine ⟨0, _, g, κ, κ, κ, 0, g, g, min 0 g, max 0 g, rfl, h0g, ?_, ?_, hbox, hb0, ?_, hbg, ?_⟩
    · intro h; exact hg0 (by linarith)
    · intro h; exact hg0 (by linarith)
    · have := box_combo (s := 1 / 2) hb0 hbg (by norm_num) (by norm_num)
      rwa [sub_zero] at this
    · rintro ⟨-, -, -, h⟩
      rw [hco] at h
      exact hgood ⟨hh, h⟩
  · rw [h1] at hend
    have hD : (0 : ℝ) + g * 1 = g := by ring
    rw [hD] at hend
    have hlive : ¬ (κ = !κ ∧ lamU A κ (co (other 0) 0 g) = 1) := by
      rintro ⟨h, -⟩
      cases κ <;> simp at h
    obtain ⟨l2, ok2, rel2, fr2⟩ := od_stepO (δ := δ) hz 0 0 g κ κ κ 0 g g (min 0 g) (max 0 g)
      h0g hbox hb0 hbg hlive
    refine ⟨[(0, oLook 0 κ g 0), (0, .bw)] ++ l2, ?_, ?_, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hfr e h
      · exact fr2 e h
    · show RelayO A ε 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend]; exact rel2

lemma relay_stepsO {ε : ℝ} (hz : FlipMove A ε) (c : Config) (hc : ∃ i, RelayO A ε i c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, RelayO A ε i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, FixedFrame sg x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, rel1, m1, fr1⟩ := relay_stepO (δ := δ) hz i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨_, rel1⟩, m1, fr1⟩
  · obtain ⟨l2, ok2, rel2, m2, fr2⟩ := relay_stepO (δ := δ) hz (other i) _ rel1
    refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨other (other i), ?_⟩,
      List.mem_append_right _ m2, ?_⟩
    · rw [segEnd_append]; exact rel2
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact fr1 x h
      · exact fr2 x h

/-- **Flip and move, fixed frames.** Suppose that, at every signed coordinate up
to `ε` on either side, a robot that reads its own colour flips it and heads for
the midpoint or for the other robot. Then the algorithm does not solve
rendezvous, even when each robot keeps its unit and its orientation. The choice
between the two moves may depend in any way on the colour, the distance and the
side. -/
theorem no_mirror_of_flip_move_zone {ε : ℝ} (hε : 0 < ε)
    (hflip : ∀ κ y, y ≠ 0 → |y| ≤ ε → ncU A κ y ≠ κ)
    (hmove : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousMirror δ A := by
  have hz : FlipMove A ε := ⟨fun κ y h0 h1 => bool_eq_not_of_ne (hflip κ y h0 h1), hmove⟩
  have hε' : |ε| ≤ ε := (abs_of_pos hε).le
  by_cases hV : lamU A false ε = 1 / 2 ∧ lamU A true (ε / 2) = 1
  · have hh0 : ε / 2 ≠ 0 := by linarith
    have hhε : |ε / 2| ≤ ε := by rw [abs_of_pos (by linarith)]; linarith
    have hgood : ¬ (lamU A true (ε / 2) = 1 / 2 ∧ lamU A (!true) (ε / 2 / 2) = 1) := by
      rintro ⟨h, -⟩
      rw [hV.2] at h
      norm_num at h
    obtain ⟨pre, okp, frp, relp⟩ := relay_entryO (δ := δ) hz true hh0 hhε hgood
    exact not_mirror_of_steps (fun c => ∃ i, RelayO A ε i c) (startGap true (ε / 2))
      (initial_startGap true hh0) pre okp frp ⟨0, relp⟩ (relay_stepsO hz)
  · have hgood : ¬ (lamU A false ε = 1 / 2 ∧ lamU A (!false) (ε / 2) = 1) := by
      simpa using hV
    obtain ⟨pre, okp, frp, relp⟩ := relay_entryO (δ := δ) hz false hε.ne' hε' hgood
    exact not_mirror_of_steps (fun c => ∃ i, RelayO A ε i c) (startGap false ε)
      (initial_startGap false hε.ne') pre okp frp ⟨0, relp⟩ (relay_stepsO hz)

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_flip_move_zone {ε : ℝ} (hε : 0 < ε)
    (hflip : ∀ κ y, y ≠ 0 → |y| ≤ ε → ncU A κ y ≠ κ)
    (hmove : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_flip_move_zone hε hflip hmove hs.mirror

/-- **Three moves with fixed frames: what a solution must look like.** Suppose
that on reading its own colour a robot always stays, heads for the midpoint or
heads for the other robot, the choice and the next colour depending in any way
on the colour and on the signed coordinate. If such an algorithm solves
rendezvous with fixed frames, then

* some entry flips and heads for the midpoint;
* some entry reaches the other robot while keeping the colour, or while the
  colour flips at every coordinate between `0` and it;
* at arbitrarily small distances some entry keeps the colour or stays put.

Whether such an algorithm exists is open. -/
theorem threeMoves_mirror_necessary
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (hsolve : SolvesRendezvousMirror δ A) :
    (∃ κ y, y ≠ 0 ∧ lamU A κ y = 1 / 2 ∧ ncU A κ y ≠ κ) ∧
    ((∃ κ y, y ≠ 0 ∧ ncU A κ y = κ ∧ lamU A κ y = 1) ∨
      (∃ κ y, y ≠ 0 ∧ FlipRay A κ y ∧ lamU A κ y = 1)) ∧
    (∀ ε, 0 < ε → ∃ κ y, y ≠ 0 ∧ |y| ≤ ε ∧ (ncU A κ y = κ ∨ lamU A κ y = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    exact no_mirror_of_no_halve_flip hcon hsolve
  · by_contra hcon
    push_neg at hcon
    refine no_mirror_of_convex (fun κ y hy => ?_) hcon.1 hcon.2 hsolve
    rcases hL κ y hy with h | h | h <;> rw [h] <;> norm_num
  · intro ε hε
    by_contra hcon
    push_neg at hcon
    refine no_mirror_of_flip_move_zone hε (fun κ y hy hyε => (hcon κ y hy hyε).1)
      (fun κ y hy hyε => ?_) hsolve
    rcases hL κ y hy with h | h | h
    · exact absurd h (hcon κ y hy hyε).2
    · exact Or.inl h
    · exact Or.inr h

end

end RegularLights
