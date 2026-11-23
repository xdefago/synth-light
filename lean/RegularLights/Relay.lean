import RegularLights.Chains

/-!
# Fixed units: the three moves, with rules that read the distance

`Chains.lean` shows that an algorithm whose same-colour moves are `Stay`,
`ToHalf` or `ToOther` can only solve rendezvous if, below some distance `ε`,
every same-colour reading flips the colour. This file refutes that last case,
and so every algorithm with these three moves, however its rule depends on the
measured distance (`no_rendezvous_threeMoves`).

These are the moves of the known algorithms of Viglietta's class `ℒ`. In class
`ℒ` itself the rule reads the lights only, and `ClassL.lean` covers it directly.

## The relay

Below `ε` every Look that reads the robot's own colour starts a write window
that flips the light. The adversary keeps one robot *frozen* inside such a
window at all times, so the other robot can always read its own colour. The
state is `Relay`: the frozen robot stands at `u` and owes a move to `v`; the
other robot is idle at `w`, with `w ≠ u` and `w ≠ v`. One step: the idle robot
Looks and enters its own window, the frozen robot lands, and the roles swap.

Two things can go wrong, and the invariant excludes both.

* The idle robot heads for `v` too. After the frozen robot has landed on `v`,
  the robot standing there must leave before the other arrives. It cannot if it
  heads for the other robot and the colours are such that both robots would end
  idle with different colours. The invariant rules out the one state from which
  this is forced (`v` is the midpoint, the idle robot halves, and the other
  colour heads for the other robot at half the distance).
* The robot standing on `v` heads for the other robot's place while the colours
  are the harmless way round. Then the two robots swap places, and the robot
  that lands first reads the other one **in flight**, at a point chosen so that
  the next state is again in the invariant. This is the only in-flight read.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Bookkeeping -/

/-- `not_unitOne_of_steps` with a prefix that leads into the invariant. -/
lemma not_unitOne_of_steps_pre (I : Config → Prop) (c₀ : Config) (h₀ : Initial c₀) (pre : Seg)
    (hpre : SegOK δ A c₀ pre) (hpreP : ∀ x ∈ pre, UnitFrame (fun _ => 1) x)
    (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∀ r : Fin 2, ∃ l : Seg, SegOK δ A c l ∧ I (segEnd A c l) ∧
      (r, Event.em) ∈ l ∧ ∀ x ∈ l, UnitFrame (fun _ => 1) x) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have hround : ∀ c, I c → ∃ l, Round δ A I c l ∧ ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
    intro c hc
    obtain ⟨l0, ok0, i0, m0, f0⟩ := hstep c hc 0
    obtain ⟨l1, ok1, i1, m1, f1⟩ := hstep _ i0 1
    refine ⟨l0 ++ l1, ⟨(SegOK_append _ _ _).2 ⟨ok0, ok1⟩, ?_, List.mem_append_left _ m0,
      List.mem_append_right _ m1⟩, ?_⟩
    · rw [segEnd_append]; exact i1
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact f0 x h
      · exact f1 x h
  obtain ⟨E, h0, hfair, hng, hP⟩ :=
    exists_execution_of_rounds I (UnitFrame (fun _ => 1)) c₀ pre (not_gathered_of_initial h₀)
      hpre hpreP hI hround
  obtain ⟨n, hn⟩ := hsolve E hP (by rw [h0]; exact h₀) hfair
  exact hng n hn

/-- If at some distance each colour either stays or heads for the other robot,
synchronous steps keep that distance for ever. -/
theorem no_rendezvous_of_stay_or_reach_at {x : ℝ} (hx : 0 < x)
    (h : ∀ κ, lamU A κ x = 0 ∨ lamU A κ x = 1) : ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (AtDistance x) (startAt false x) (initial_startAt false hx)
    ⟨0, x, false, false, false, 0, 0, x, x, hx.ne, by simp [abs_of_pos hx], rfl⟩ ?_
  rintro c ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hab, hd, rfl⟩ r
  have h01 : lamU A κ |b - a| = 0 ∨ lamU A κ |b - a| = 1 := by rw [hd]; exact h κ
  have hl : lamU A κ |b - a| ≠ 1 / 2 := by
    rcases h01 with h | h <;> rw [h] <;> norm_num
  obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
  refine ⟨syncU A κ a b, ok, ?_, by fin_cases r <;> simp [syncU], frames_syncU κ a b hab⟩
  rw [hend]
  refine ⟨_, _, _, _, _, _, _, _, _, fsync_sep hab hl, ?_, rfl⟩
  rw [abs_sync]
  rcases h01 with h | h <;> rw [h] <;> norm_num <;> exact hd

lemma box_combo {lo hi a b s : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : lo ≤ a + (b - a) * s ∧ a + (b - a) * s ≤ hi := by
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

lemma box_dist {lo hi a b ε : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hε : hi - lo ≤ ε) : |a - b| ≤ ε := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

/-! ## The flip zone -/

/-- Below `ε`, every same-colour reading flips the colour and moves the robot
`0`, `1/2` or `1` of the way, and at each distance some colour heads for the
midpoint. -/
structure FlipThreeMoves (A : Algorithm) (ε : ℝ) : Prop where
  flip : ∀ κ x, 0 < x → x ≤ ε → ncU A κ x = !κ
  move : ∀ κ x, 0 < x → x ≤ ε → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1
  half : ∀ κ x, 0 < x → x ≤ ε → lamU A κ x ≠ 1 / 2 → lamU A (!κ) x = 1 / 2

/-- The relay invariant: robot `i` frozen at `u` inside a flipping write window,
owing a move to `v`; the other robot idle at `w`, away from `u` and from `v`;
all three points within a box of width `ε`; and not the one fatal state. -/
def Relay (A : Algorithm) (ε : ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (f κ nQ : Colour) (lP dQ lQ lo hi : ℝ),
    c = cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩ ∧ u ≠ w ∧ v ≠ w ∧
    hi - lo ≤ ε ∧ (lo ≤ u ∧ u ≤ hi) ∧ (lo ≤ v ∧ v ≤ hi) ∧ (lo ≤ w ∧ w ≤ hi) ∧
    ¬ (κ = f ∧ v = (u + w) / 2 ∧ lamU A κ |u - w| = 1 / 2 ∧ lamU A (!κ) (|u - w| / 2) = 1)

/-! ## The crossing

The idle robot stands on `v`, the frozen robot's destination, and heads for
`u`, the frozen robot's place. They swap; the robot that reaches `v` first sees
the other in flight at `p`, and enters a window before the other lands. -/

/-- The crossing. -/
def crossSeg (i : Fin 2) (κ : Colour) (u v p : ℝ) : Seg :=
  [(other i, unitLook κ u v), (other i, .bw), (i, .ew), (i, .bm v), (i, .em),
   (other i, .ew), (other i, .bm u), (i, unitLook (!κ) p v), (i, .bw), (other i, .em)]

lemma cross_ok (i : Fin 2) (u v p : ℝ) (κ nQ : Colour) (lP dQ lQ : ℝ) (huv : u ≠ v)
    (hn : ncU A κ |u - v| = !κ) (hl : lamU A κ |u - v| = 1) (hpv : p ≠ v)
    (hmin : min v u ≤ p) (hmax : p ≤ max v u) :
    SegOK δ A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossSeg i κ u v p) ∧
      segEnd A (cfg2 i ⟨u, κ, .ew, !κ, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) (crossSeg i κ u v p) =
        cfg2 i ⟨v, !κ, .ew, ncU A (!κ) |p - v|, v + (p - v) * lamU A (!κ) |p - v|, v⟩
          ⟨u, !κ, .look, !κ, u, u⟩ := by
  have hvu : v ≠ u := huv.symm
  have hd : v + (u - v) * 1 = u := by ring
  simp only [segsimp, crossSeg, huv, hvu, hn, hl, hd, hpv, hmin, hmax]

lemma frames_crossSeg (i : Fin 2) (κ : Colour) (u v p : ℝ) (huv : u ≠ v) (hpv : p ≠ v) :
    ∀ x ∈ crossSeg i κ u v p, UnitFrame (fun _ => 1) x := by
  simp only [crossSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, true_and]
  exact ⟨unitFrame_unitLook _ _ _ _ huv, unitFrame_unitLook _ _ _ _ hpv⟩

/-! ## The idle robot stands on the frozen robot's destination -/

/-- The idle robot, of colour `κ`, stands on `v`, the destination of the robot
frozen at `u`. Unless it heads for `u` with the colours the fatal way round, it
can leave `v` and the relay invariant holds, with the same frozen robot index. -/
lemma od_step {ε : ℝ} (hz : FlipThreeMoves A ε) (i : Fin 2) (u v : ℝ) (f κ nQ : Colour)
    (lP dQ lQ lo hi : ℝ) (huv : u ≠ v) (hbox : hi - lo ≤ ε) (hu : lo ≤ u ∧ u ≤ hi)
    (hv : lo ≤ v ∧ v ≤ hi) (hlive : ¬ (κ = !f ∧ lamU A κ |u - v| = 1)) :
    ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l ∧
      Relay A ε i (segEnd A (cfg2 i ⟨u, f, .ew, !f, v, lP⟩ ⟨v, κ, .look, nQ, dQ, lQ⟩) l) ∧
      ∀ e ∈ l, UnitFrame (fun _ => 1) e := by
  have hd0 : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
  have hdε : |u - v| ≤ ε := box_dist hu hv hbox
  have hmid : lo ≤ v + (u - v) * (1 / 2) ∧ v + (u - v) * (1 / 2) ≤ hi :=
    box_combo hv hu (by norm_num) (by norm_num)
  have hw1 : u ≠ v + (u - v) * (1 / 2) := fun h => huv (by linarith)
  have hw2 : v ≠ v + (u - v) * (1 / 2) := fun h => huv (by linarith)
  have hw3 : v ≠ (u + (v + (u - v) * (1 / 2))) / 2 := fun h => huv (by linarith)
  rcases hz.move κ _ hd0 hdε with h0 | hh | h1
  · -- it flips in place; then, with the other colour, it halves
    have hl1 : lamU A κ |u - v| ≠ 1 := by rw [h0]; norm_num
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u v v f κ nQ lP dQ lQ huv hl1
    rw [h0, hz.flip κ _ hd0 hdε] at end1
    simp only [mul_zero, add_zero] at end1
    have hh' : lamU A (!κ) |u - v| = 1 / 2 := hz.half κ _ hd0 hdε (by rw [h0]; norm_num)
    have hl2 : lamU A (!κ) |u - v| ≠ 1 := by rw [hh']; norm_num
    obtain ⟨ok2, end2⟩ := cycleU_ok (δ := δ) (A := A) i u v v f (!κ) (!κ) lP v v huv hl2
    rw [hh', hz.flip (!κ) _ hd0 hdε] at end2
    refine ⟨cycleU A (other i) κ u v ++ cycleU A (other i) (!κ) u v, ?_, ?_, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1, end2]
      exact ⟨u, v, _, f, _, _, lP, _, _, lo, hi, rfl, hw1, hw2, hbox, hu, hv, hmid,
        fun h => hw3 h.2.1⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU (other i) κ u v huv e h
      · exact frames_cycleU (other i) (!κ) u v huv e h
  · -- it halves
    have hl1 : lamU A κ |u - v| ≠ 1 := by rw [hh]; norm_num
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u v v f κ nQ lP dQ lQ huv hl1
    rw [hh, hz.flip κ _ hd0 hdε] at end1
    refine ⟨cycleU A (other i) κ u v, ok1, ?_, frames_cycleU (other i) κ u v huv⟩
    rw [end1]
    exact ⟨u, v, _, f, _, _, lP, _, _, lo, hi, rfl, hw1, hw2, hbox, hu, hv, hmid,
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
    have hy0 : 0 < |p - v| := abs_pos.mpr (sub_ne_zero.mpr hpv)
    have hyε : |p - v| ≤ ε := box_dist hpbox hv hbox
    obtain ⟨ok, hend⟩ := cross_ok (δ := δ) (A := A) i u v p κ nQ lP dQ lQ huv
      (hz.flip κ _ hd0 hdε) h1 hpv hmin hmax
    rw [hz.flip (!κ) _ hy0 hyε] at hend
    have hl01 : 0 ≤ lamU A (!κ) |p - v| ∧ lamU A (!κ) |p - v| ≤ 1 := by
      rcases hz.move (!κ) _ hy0 hyε with h | h | h <;> rw [h] <;> norm_num
    have hD1 : v + (p - v) * lamU A (!κ) |p - v| ≠ u := by
      intro heq
      rcases hz.move (!κ) _ hy0 hyε with h | h | h <;> rw [h, hp] at heq <;>
        exact huv (by linarith)
    have hD2 : v + (p - v) * lamU A (!κ) |p - v| ≠ (v + u) / 2 := by
      intro heq
      rcases hz.move (!κ) _ hy0 hyε with h | h | h <;> rw [h, hp] at heq <;>
        exact huv (by linarith)
    refine ⟨crossSeg i κ u v p, ok, ?_, frames_crossSeg i κ u v p huv hpv⟩
    rw [hend]
    exact ⟨v, _, u, !κ, !κ, _, v, _, _, lo, hi, rfl, huv.symm, hD1, hbox, hv,
      box_combo hv hpbox hl01.1 hl01.2, hu, fun h => hD2 h.2.1⟩

/-! ## One step of the relay -/

lemma abs_half_left (u w : ℝ) : |u - (w + (u - w) * (1 / 2))| = |u - w| / 2 := by
  have : u - (w + (u - w) * (1 / 2)) = (u - w) / 2 := by ring
  rw [this, abs_div, abs_two]

/-- The frozen robot `i` lands, the other robot is frozen in its turn, and the
invariant holds again. -/
lemma relay_step {ε : ℝ} (hz : FlipThreeMoves A ε) (i : Fin 2) (c : Config) (hc : Relay A ε i c) :
    ∃ l : Seg, SegOK δ A c l ∧ Relay A ε (other i) (segEnd A c l) ∧ (i, Event.em) ∈ l ∧
      ∀ e ∈ l, UnitFrame (fun _ => 1) e := by
  obtain ⟨u, v, w, f, κ, nQ, lP, dQ, lQ, lo, hi, rfl, huw, hvw, hbox, hu, hv, hw, hbad⟩ := hc
  have hx0 : 0 < |u - w| := abs_pos.mpr (sub_ne_zero.mpr huw)
  have hxε : |u - w| ≤ ε := box_dist hu hw hbox
  have hn : ncU A κ |u - w| = !κ := hz.flip κ _ hx0 hxε
  have hl01 : 0 ≤ lamU A κ |u - w| ∧ lamU A κ |u - w| ≤ 1 := by
    rcases hz.move κ _ hx0 hxε with h | h | h <;> rw [h] <;> norm_num
  have hDbox := box_combo hw hu hl01.1 hl01.2
  obtain ⟨ok, hend⟩ := finalU_ok (δ := δ) (A := A) i u v w f κ nQ lP dQ lQ huw hvw
  rw [hn] at hend
  replace hend := hend.trans (cfg2_swap i _ _)
  by_cases hDv : w + (u - w) * lamU A κ |u - w| = v
  · -- the idle robot heads for `v` too: after the handover the other robot stands on `v`
    rw [hDv] at hend
    have hlive : ¬ ((!f) = !κ ∧ lamU A (!f) |w - v| = 1) := by
      rintro ⟨hfk, hl1⟩
      have hfk' : κ = f := by
        cases κ <;> cases f <;> simp_all
      subst hfk'
      rcases hz.move κ _ hx0 hxε with h0 | hh | h1
      · rw [h0] at hDv
        exact hvw (by linarith)
      · rw [hh] at hDv
        have habs : |w - v| = |u - w| / 2 := by
          have : w - v = -((u - w) / 2) := by linarith
          rw [this, abs_neg, abs_div, abs_two]
        rw [habs] at hl1
        exact hbad ⟨rfl, by linarith, hh, hl1⟩
      · rw [h1] at hDv
        have hvu : v = u := by linarith
        have hhalf := hz.half κ _ hx0 hxε (by rw [h1]; norm_num)
        rw [hvu, abs_sub_comm w u, hhalf] at hl1
        norm_num at hl1
    obtain ⟨l2, ok2, rel2, fr2⟩ := od_step (δ := δ) hz (other i) w v κ (!f) (!f) lQ v v lo hi
      hvw.symm hbox hw hv hlive
    refine ⟨finalU i κ u v w ++ l2, ?_, ?_, List.mem_append_left _ (by simp [finalU]), ?_⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend]; exact rel2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_finalU i κ u v w huw e h
      · exact fr2 e h
  · by_cases hB : (!f) = κ ∧ w + (u - w) * lamU A κ |u - w| = (w + v) / 2 ∧
        lamU A (!f) |w - v| = 1 / 2 ∧ lamU A (!(!f)) (|w - v| / 2) = 1
    · -- the handover would lead to the fatal state: then the frozen robot is not moving
      obtain ⟨hfκ, hDmid, -, hl1'⟩ := hB
      subst hfκ
      rw [Bool.not_not] at hl1'
      rcases hz.move (!f) _ hx0 hxε with h0 | hh | h1
      · rw [h0] at hDmid
        exact absurd (by linarith : v = w) hvw
      · -- `v = u`: the idle robot halves, hands over, and the robot on `u` leaves
        rw [hh] at hDmid
        have hvu : v = u := by linarith
        subst hvu
        rw [abs_sub_comm w v] at hl1'
        have hl1 : lamU A (!f) |v - w| ≠ 1 := by rw [hh]; norm_num
        obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i v v w f (!f) nQ lP dQ lQ huw hl1
        rw [hh, hz.flip (!f) _ hx0 hxε, Bool.not_not] at end1
        set m := w + (v - w) * (1 / 2) with hm
        have hmbox : lo ≤ m ∧ m ≤ hi := box_combo hw hu (by norm_num) (by norm_num)
        have hvm : v ≠ m := fun h => huw (by rw [hm] at h; linarith)
        have habs : |v - m| = |v - w| / 2 := abs_half_left v w
        have hy0 : 0 < |v - w| / 2 := by linarith
        have hyε : |v - w| / 2 ≤ ε := by linarith
        obtain ⟨ok2, end2⟩ := finalU_ok (δ := δ) (A := A) i v v m f f f lP m m hvm hvm
        have hmv : m + (v - m) * 1 = v := by ring
        rw [habs, hl1', hz.flip f _ hy0 hyε, hmv] at end2
        replace end2 := end2.trans (cfg2_swap i _ _)
        have hlive : ¬ ((!f) = !f ∧ lamU A (!f) |m - v| = 1) := by
          rintro ⟨-, h⟩
          rw [abs_sub_comm m v, habs, hz.half f _ hy0 hyε (by rw [hl1']; norm_num)] at h
          norm_num at h
        obtain ⟨l3, ok3, rel3, fr3⟩ := od_step (δ := δ) hz (other i) m v f (!f) (!f) m v v lo hi
          hvm.symm hbox hmbox hu hlive
        refine ⟨cycleU A (other i) (!f) v w ++ (finalU i f v v m ++ l3), ?_, ?_, ?_, ?_⟩
        · rw [SegOK_append, end1, SegOK_append, end2]; exact ⟨ok1, ok2, ok3⟩
        · rw [segEnd_append, end1, segEnd_append, end2]; exact rel3
        · exact List.mem_append_right _ (List.mem_append_left _ (by simp [finalU]))
        · intro e he
          rcases List.mem_append.1 he with h | h
          · exact frames_cycleU (other i) (!f) v w huw e h
          · rcases List.mem_append.1 h with h | h
            · exact frames_finalU i f v v m hvm e h
            · exact fr3 e h
      · -- impossible: both colours would head for the other robot at one distance
        rw [h1] at hDmid
        have habs : |w - v| / 2 = |u - w| := by
          have : w - v = -(2 * (u - w)) := by linarith
          rw [this, abs_neg, abs_mul, abs_two]; ring
        rw [habs] at hl1'
        have hhalf := hz.half (!f) _ hx0 hxε (by rw [h1]; norm_num)
        rw [Bool.not_not, hl1'] at hhalf
        norm_num at hhalf
    · -- the plain handover
      refine ⟨finalU i κ u v w, ok, ?_, by simp [finalU], frames_finalU i κ u v w huw⟩
      rw [hend]
      exact ⟨w, _, v, κ, !f, !f, lQ, v, v, lo, hi, rfl, hvw.symm, hDv, hbox, hw, hDbox, hv, hB⟩

/-! ## Entering the relay, and the theorems -/

lemma look_bw_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        [(0, unitLook κ b a), (0, .bw)] ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          [(0, unitLook κ b a), (0, .bw)] =
        cfg2 0 ⟨a, κ, .ew, ncU A κ |b - a|, a + (b - a) * lamU A κ |b - a|, l0⟩
          ⟨b, κ, .look, n1, d1, l1⟩ := by
  have hba : b ≠ a := hab.symm
  simp only [segsimp, hab, hba]

/-- From both robots idle with colour `κ` at distance `d`, unless the entry
halves while the other colour heads for the other robot at `d / 2`, robot `0`
Looks and the relay invariant is reached. -/
lemma relay_entry {ε : ℝ} (hz : FlipThreeMoves A ε) (κ : Colour) {d : ℝ} (hd0 : 0 < d)
    (hdε : d ≤ ε) (hgood : ¬ (lamU A κ d = 1 / 2 ∧ lamU A (!κ) (d / 2) = 1)) :
    ∃ pre : Seg, SegOK δ A (startAt κ d) pre ∧ (∀ e ∈ pre, UnitFrame (fun _ => 1) e) ∧
      Relay A ε 0 (segEnd A (startAt κ d) pre) := by
  have h0d : (0 : ℝ) ≠ d := hd0.ne
  have hx : |d - 0| = d := by rw [sub_zero, abs_of_pos hd0]
  have hx' : |(0 : ℝ) - d| = d := by rw [zero_sub, abs_neg, abs_of_pos hd0]
  obtain ⟨ok, hend⟩ := look_bw_ok (δ := δ) (A := A) κ κ κ 0 d 0 0 d d h0d
  rw [hx, hz.flip κ d hd0 hdε] at hend
  have hfr : ∀ e ∈ [((0 : Fin 2), unitLook κ d 0), (0, Event.bw)], UnitFrame (fun _ => 1) e := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      unitFrame_bw, and_true]
    exact unitFrame_unitLook _ _ _ _ hd0.ne'
  have hb0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ d := ⟨le_rfl, hd0.le⟩
  have hbd : (0 : ℝ) ≤ d ∧ d ≤ d := ⟨hd0.le, le_rfl⟩
  have hbox : d - 0 ≤ ε := by linarith
  rcases hz.move κ d hd0 hdε with h0 | hh | h1
  · refine ⟨_, ok, hfr, ?_⟩
    show Relay A ε 0 (segEnd A (cfg2 0 _ _) _)
    rw [hend, h0]
    refine ⟨0, _, d, κ, κ, κ, 0, d, d, 0, d, rfl, h0d, ?_, hbox, hb0, ?_, hbd, ?_⟩
    · intro h; linarith
    · constructor <;> linarith
    · rintro ⟨-, h, -⟩; linarith
  · refine ⟨_, ok, hfr, ?_⟩
    show Relay A ε 0 (segEnd A (cfg2 0 _ _) _)
    rw [hend, hh]
    refine ⟨0, _, d, κ, κ, κ, 0, d, d, 0, d, rfl, h0d, ?_, hbox, hb0, ?_, hbd, ?_⟩
    · intro h; linarith
    · constructor <;> linarith
    · rintro ⟨-, -, -, h⟩
      rw [hx'] at h
      exact hgood ⟨hh, h⟩
  · -- robot `1` stands on robot `0`'s destination: the crossing
    rw [h1] at hend
    have hD : (0 : ℝ) + (d - 0) * 1 = d := by ring
    rw [hD] at hend
    have hlive : ¬ (κ = !κ ∧ lamU A κ |0 - d| = 1) := by
      rintro ⟨h, -⟩
      cases κ <;> simp at h
    obtain ⟨l2, ok2, rel2, fr2⟩ := od_step (δ := δ) hz 0 0 d κ κ κ 0 d d 0 d h0d hbox hb0 hbd hlive
    refine ⟨[(0, unitLook κ d 0), (0, .bw)] ++ l2, ?_, ?_, ?_⟩
    · show SegOK δ A (cfg2 0 _ _) _
      rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hfr e h
      · exact fr2 e h
    · show Relay A ε 0 (segEnd A (cfg2 0 _ _) _)
      rw [segEnd_append, hend]; exact rel2

lemma relay_steps {ε : ℝ} (hz : FlipThreeMoves A ε) (c : Config) (hc : ∃ i, Relay A ε i c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ (∃ i, Relay A ε i (segEnd A c l)) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨i, hc⟩ := hc
  obtain ⟨l1, ok1, rel1, m1, fr1⟩ := relay_step (δ := δ) hz i c hc
  rcases mem_em i r with rfl | rfl
  · exact ⟨l1, ok1, ⟨_, rel1⟩, m1, fr1⟩
  · obtain ⟨l2, ok2, rel2, m2, fr2⟩ := relay_step (δ := δ) hz (other i) _ rel1
    refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨other (other i), ?_⟩,
      List.mem_append_right _ m2, ?_⟩
    · rw [segEnd_append]; exact rel2
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact fr1 x h
      · exact fr2 x h

/-- **Flip zone, three moves.** Suppose that at every distance up to `ε` a robot
that reads its own colour flips it, and stays, heads for the midpoint, or heads
for the other robot. Then the algorithm does not solve rendezvous, even with a
common known unit. Nothing is assumed beyond `ε`, nor about the mixed-colour
entries. -/
theorem no_rendezvous_of_flip_threeMoves_zone {ε : ℝ} (hε : 0 < ε)
    (hflip : ∀ κ x, 0 < x → x ≤ ε → ncU A κ x ≠ κ)
    (hL : ∀ κ x, 0 < x → x ≤ ε → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  by_cases hC : ∀ x, 0 < x → x ≤ ε → ∃ κ, lamU A κ x = 1 / 2
  · have hz : FlipThreeMoves A ε := by
      refine ⟨fun κ x h0 h1 => bool_eq_not_of_ne (hflip κ x h0 h1), hL, ?_⟩
      intro κ x h0 h1 hne
      obtain ⟨κ', hκ'⟩ := hC x h0 h1
      rcases Bool.eq_or_eq_not κ' κ with rfl | rfl
      · exact absurd hκ' hne
      · exact hκ'
    by_cases hV : lamU A false ε = 1 / 2 ∧ lamU A true (ε / 2) = 1
    · -- start with the other colour at half the distance
      have hgood : ¬ (lamU A true (ε / 2) = 1 / 2 ∧ lamU A (!true) (ε / 2 / 2) = 1) := by
        rintro ⟨h, -⟩
        rw [hV.2] at h
        norm_num at h
      obtain ⟨pre, okp, frp, relp⟩ :=
        relay_entry (δ := δ) hz true (d := ε / 2) (by linarith) (by linarith) hgood
      exact not_unitOne_of_steps_pre (fun c => ∃ i, Relay A ε i c) (startAt true (ε / 2))
        (initial_startAt true (by linarith)) pre okp frp ⟨0, relp⟩ (relay_steps hz)
    · have hgood : ¬ (lamU A false ε = 1 / 2 ∧ lamU A (!false) (ε / 2) = 1) := by
        simpa using hV
      obtain ⟨pre, okp, frp, relp⟩ := relay_entry (δ := δ) hz false (d := ε) hε le_rfl hgood
      exact not_unitOne_of_steps_pre (fun c => ∃ i, Relay A ε i c) (startAt false ε)
        (initial_startAt false hε) pre okp frp ⟨0, relp⟩ (relay_steps hz)
  · -- at some distance no colour halves: synchronous steps keep that distance
    push_neg at hC
    obtain ⟨x, hx0, hxε, hx⟩ := hC
    refine no_rendezvous_of_stay_or_reach_at hx0 (fun κ => ?_)
    rcases hL κ x hx0 hxε with h | h | h
    · exact Or.inl h
    · exact absurd h (hx κ)
    · exact Or.inr h

/-- Below `X`, a colour whose same-colour moves are `Stay`, `ToHalf` or `ToOther`
flips at every small enough distance, if the algorithm solves rendezvous. -/
lemma threeMoves_flips_near {X : ℝ} (hX : 0 < X)
    (hL : ∀ κ x, 0 < x → x ≤ X → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1)
    (hsolve : SolvesRendezvousUnitOne δ A) (κ : Colour) :
    ∃ ε, 0 < ε ∧ ε ≤ X ∧ ∀ x, 0 < x → x ≤ ε → ncU A κ x ≠ κ := by
  by_contra hcon
  push_neg at hcon
  refine no_rendezvous_of_keep_halve_nearby (κ := κ) (fun x hx => ?_) hsolve
  obtain ⟨y, hy0, hy1, hk⟩ := hcon (min x X) (lt_min hx hX) (min_le_right _ _)
  have hyX : y ≤ X := hy1.trans (min_le_right _ _)
  refine ⟨y, hy0, hy1.trans (min_le_left _ _), hk, ?_⟩
  rcases hL κ y hy0 hyX with h0 | hh | h1
  · exact absurd hsolve
      (no_rendezvous_of_endless_keep_run hy0 (fun h => h.lam_ne_zero hk h0))
  · exact hh
  · refine absurd hsolve (no_rendezvous_of_endless_keep_run (κ := κ) hy0 (fun h => ?_))
    cases h with
    | flip _ hf => exact hf hk
    | keep _ _ hl _ => exact hl h1

/-- **Three moves, rules that read the distance.** Suppose that, at every
distance up to some `X`, a robot that reads its own colour stays, heads for the
midpoint, or heads for the other robot's position; which of the three, and its
next colour, may depend in any way on its colour and on the distance it
measures. Then the algorithm does not solve rendezvous, even when both robots
measure distances in one common unit that the algorithm knows. What a robot
does at larger distances, or on reading the other colour, is unrestricted. -/
theorem no_rendezvous_threeMoves_near {X : ℝ} (hX : 0 < X)
    (hL : ∀ κ x, 0 < x → x ≤ X → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  obtain ⟨e0, he0, he0X, h0⟩ := threeMoves_flips_near hX hL hsolve false
  obtain ⟨e1, he1, -, h1⟩ := threeMoves_flips_near hX hL hsolve true
  refine no_rendezvous_of_flip_threeMoves_zone (ε := min e0 e1) (lt_min he0 he1) ?_ ?_ hsolve
  · intro κ x hx hxe
    cases κ
    · exact h0 x hx (hxe.trans (min_le_left _ _))
    · exact h1 x hx (hxe.trans (min_le_right _ _))
  · intro κ x hx hxe
    exact hL κ x hx ((hxe.trans (min_le_left _ _)).trans he0X)

/-- The three moves at every distance. -/
theorem no_rendezvous_threeMoves
    (hL : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_threeMoves_near one_pos (fun κ x hx _ => hL κ x hx)

/-- The same with fixed, possibly different, units chosen by the adversary. -/
theorem no_rendezvous_threeMoves_fixedUnit
    (hL : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_threeMoves hL h.unitOne

end

end RegularLights
