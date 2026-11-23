import RegularLights.Oriented

/-!
# Fixed frames: algorithms that do not reach

`Zones.lean` carried over to fixed frames (`Oriented.lean`): each robot keeps
its unit and its orientation, and the same-colour entries are consulted at
signed coordinates. The adversary and its invariant are those of `Zones.lean`:
both robots idle with one colour, or one robot standing on the destination of
the other, frozen one. Only the bookkeeping changes: the coordinate at which
the robot `other i`, standing at `w`, sees the point `u` is `co (other i) u w`
instead of `|u - w|`.

One thing does not carry over. With fixed units, an entry that keeps the colour
and heads for the other robot lets the two robots swap places for ever. With
fixed frames a swap changes the side on which each robot sees the other, so the
next entries may differ. The results below therefore assume that no entry keeps
and reaches.

Main results: `no_mirror_of_convex` and its special case
`no_mirror_of_no_reach`: an algorithm whose same-colour moves stay within the
segment and never reach the other robot fails, even with fixed frames.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Keep-runs -/

/-- The keep-run from the signed coordinate `y` ends at a colour-flipping entry,
never passing through an entry that reaches. A solo step multiplies the
coordinate by `1 - λ`. -/
inductive ReachO (A : Algorithm) (κ : Colour) : ℝ → Prop
  | flip (y : ℝ) : ncU A κ y ≠ κ → ReachO A κ y
  | keep (y : ℝ) : ncU A κ y = κ → lamU A κ y ≠ 1 →
      ReachO A κ ((1 - lamU A κ y) * y) → ReachO A κ y

lemma ReachO.lam_ne_zero {κ : Colour} {y : ℝ} (h : ReachO A κ y) (hk : ncU A κ y = κ) :
    lamU A κ y ≠ 0 := by
  induction h with
  | flip y hf => exact absurd hk hf
  | keep y _ _ _ ih =>
    intro h0
    have hy : (1 - lamU A κ y) * y = y := by rw [h0]; ring
    rw [hy] at ih
    exact ih hk h0

/-- Without keep-and-reach entries, a simple run that always halts contains no
endless keep-run. -/
lemma HaltsO.reachO (hK1 : ∀ κ y, y ≠ 0 → ncU A κ y = κ → lamU A κ y ≠ 1) {κ : Colour} {y : ℝ}
    (h : HaltsO A κ y) : y ≠ 0 → ReachO A κ y := by
  induction h with
  | mk κ y _ _ ih1 _ =>
    intro hy
    by_cases hk : ncU A κ y = κ
    · have h1 := hK1 κ y hy hk
      exact ReachO.keep y hk h1
        (ih1 hk h1 (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) hy))
    · exact ReachO.flip y hk

/-- **Endless keep-run, fixed frames.** -/
theorem no_mirror_of_endless_keep_run
    (hK1 : ∀ κ y, y ≠ 0 → ncU A κ y = κ → lamU A κ y ≠ 1) {κ : Colour} {y : ℝ} (hy : y ≠ 0)
    (h : ¬ ReachO A κ y) : ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_endless_simple_run hy (fun hh => h (hh.reachO hK1 hy))

/-- An entry that keeps the colour and stays put: a solo step changes nothing. -/
theorem no_mirror_of_keep_stay {κ : Colour} {y : ℝ} (hy : y ≠ 0) (hk : ncU A κ y = κ)
    (h0 : lamU A κ y = 0) : ¬ SolvesRendezvousMirror δ A := by
  have key : ∀ κ' y', HaltsO A κ' y' → κ' = κ → y' = y → False := by
    intro κ' y' hh
    induction hh with
    | mk κ' y' _ _ ih1 _ =>
      rintro rfl rfl
      exact ih1 hk (by rw [h0]; norm_num) rfl (by rw [h0]; ring)
  exact no_mirror_of_endless_simple_run hy (fun hh => key _ _ hh rfl rfl)

/-- If at some signed coordinate both colours stay put, nobody ever moves. -/
theorem no_mirror_of_both_stay {y : ℝ} (hy : y ≠ 0) (h : ∀ κ, lamU A κ y = 0) :
    ¬ SolvesRendezvousMirror δ A := by
  have key : ∀ κ y', HaltsO A κ y' → y' = y → False := by
    intro κ y' hh
    induction hh with
    | mk κ y' _ _ _ ih2 =>
      intro hyy
      subst hyy
      have hl : lamU A κ y' ≠ 1 / 2 := by rw [h κ]; norm_num
      refine ih2 hl ?_
      rw [h κ]; ring
  exact no_mirror_of_endless_simple_run (κ := false) hy (fun hh => key _ _ hh rfl)

/-! ## One robot frozen in a flipping write window -/

lemma co_cycle (j : Fin 2) (u w lam : ℝ) :
    co j u (w + (u - w) * lam) = (1 - lam) * co j u w := by
  unfold co; ring

/-- The idle robot `j`, of colour `κ`, completes a cycle towards the frozen
robot at `u`. -/
def cycleO (A : Algorithm) (j : Fin 2) (κ : Colour) (u w : ℝ) : Seg :=
  [(j, oLook j κ u w), (j, .bw), (j, .ew), (j, .bm (w + (u - w) * lamU A κ (co j u w))),
   (j, .em)]

/-- The idle robot Looks; the frozen robot `i` completes its move to `v`; then
the other robot completes its own. -/
def exitO (A : Algorithm) (i : Fin 2) (κ : Colour) (u v w : ℝ) : Seg :=
  [(other i, oLook (other i) κ u w), (i, .ew), (i, .bm v), (i, .em), (other i, .bw),
   (other i, .ew), (other i, .bm (w + (u - w) * lamU A κ (co (other i) u w))), (other i, .em)]

/-- The idle robot Looks and enters its own write window; then the frozen robot
`i` completes its move to `v`. -/
def finalO (i : Fin 2) (κ : Colour) (u v w : ℝ) : Seg :=
  [(other i, oLook (other i) κ u w), (other i, .bw), (i, .ew), (i, .bm v), (i, .em)]

/-- The frozen robot `i` takes off for `V`, where the other robot stands; that
robot sees it in flight at `p`, and both complete their moves. -/
def escapeO (A : Algorithm) (i : Fin 2) (κ : Colour) (V p : ℝ) : Seg :=
  [(i, .ew), (i, .bm V), (other i, oLook (other i) κ p V), (i, .em), (other i, .bw),
   (other i, .ew), (other i, .bm (V + (p - V) * lamU A κ (co (other i) p V))), (other i, .em)]

/-- Both robots Look at once; robot `other i` completes its move; robot `i`
enters its write window. -/
def formO (A : Algorithm) (i : Fin 2) (κ : Colour) (u w : ℝ) : Seg :=
  [(i, oLook i κ w u), (other i, oLook (other i) κ u w), (other i, .bw), (other i, .ew),
   (other i, .bm (w + (u - w) * lamU A κ (co (other i) u w))), (other i, .em), (i, .bw)]

lemma cycleO_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hl : lamU A κ (co (other i) u w) ≠ 1) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (cycleO A (other i) κ u w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (cycleO A (other i) κ u w) =
        cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩
          ⟨w + (u - w) * lamU A κ (co (other i) u w), ncU A κ (co (other i) u w), .look,
            ncU A κ (co (other i) u w), w + (u - w) * lamU A κ (co (other i) u w),
            w + (u - w) * lamU A κ (co (other i) u w)⟩ := by
  have h1 := window_sep huw hl
  have h1' := h1.symm
  simp only [segsimp, cycleO, huw, h1, h1']

lemma exitO_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hD : w + (u - w) * lamU A κ (co (other i) u w) ≠ v) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (exitO A i κ u v w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (exitO A i κ u v w) =
        cfg2 i ⟨v, !κP, .look, !κP, v, v⟩
          ⟨w + (u - w) * lamU A κ (co (other i) u w), ncU A κ (co (other i) u w), .look,
            ncU A κ (co (other i) u w), w + (u - w) * lamU A κ (co (other i) u w),
            w + (u - w) * lamU A κ (co (other i) u w)⟩ := by
  have hD' := hD.symm
  simp only [segsimp, exitO, huw, hD, hD']

lemma finalO_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hvw : v ≠ w) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalO i κ u v w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalO i κ u v w) =
        cfg2 i ⟨v, !κP, .look, !κP, v, v⟩
          ⟨w, κ, .ew, ncU A κ (co (other i) u w),
            w + (u - w) * lamU A κ (co (other i) u w), lQ⟩ := by
  simp only [segsimp, finalO, huw, hvw]

lemma escapeO_ok (i : Fin 2) (u V p : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ) (huV : u ≠ V)
    (hpV : p ≠ V) (hmin : min u V ≤ p) (hmax : p ≤ max u V)
    (hD : V + (p - V) * lamU A (!f) (co (other i) p V) ≠ V) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨V, !f, .look, nQ, dQ, lQ⟩)
        (escapeO A i (!f) V p) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨V, !f, .look, nQ, dQ, lQ⟩)
          (escapeO A i (!f) V p) =
        cfg2 i ⟨V, !f, .look, !f, V, V⟩
          ⟨V + (p - V) * lamU A (!f) (co (other i) p V), ncU A (!f) (co (other i) p V), .look,
            ncU A (!f) (co (other i) p V), V + (p - V) * lamU A (!f) (co (other i) p V),
            V + (p - V) * lamU A (!f) (co (other i) p V)⟩ := by
  have hD' := hD.symm
  simp only [segsimp, escapeO, huV, hpV, hmin, hmax, hD, hD']

lemma formO_ok (i : Fin 2) (u w : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ) (huw : u ≠ w)
    (hl : lamU A κ (co (other i) u w) = 1 / 2) :
    SegOK δ A (cfg2 i ⟨u, κ, .look, n0, d0, l0⟩ ⟨w, κ, .look, n1, d1, l1⟩)
        (formO A i κ u w) ∧
      segEnd A (cfg2 i ⟨u, κ, .look, n0, d0, l0⟩ ⟨w, κ, .look, n1, d1, l1⟩)
          (formO A i κ u w) =
        cfg2 i ⟨u, κ, .ew, ncU A κ (co (other i) u w), u + (w - u) * (1 / 2), l0⟩
          ⟨w + (u - w) * (1 / 2), ncU A κ (co (other i) u w), .look,
            ncU A κ (co (other i) u w), w + (u - w) * (1 / 2), w + (u - w) * (1 / 2)⟩ := by
  have hwu : w ≠ u := huw.symm
  have hx : co i w u = co (other i) u w := (co_other i u w).symm
  have hM : u ≠ w + (u - w) * (1 / 2) := fun h => huw (by linarith)
  have hM' := hM.symm
  simp only [segsimp, formO, huw, hwu, hx, hl, hM, hM']

lemma frames_cycleO (j : Fin 2) (κ : Colour) (u w : ℝ) :
    ∀ x ∈ cycleO A j κ u w, FixedFrame sg x := by
  simp [cycleO, FixedFrame, oLook]

lemma frames_exitO (i : Fin 2) (κ : Colour) (u v w : ℝ) :
    ∀ x ∈ exitO A i κ u v w, FixedFrame sg x := by
  simp [exitO, FixedFrame, oLook]

lemma frames_finalO (i : Fin 2) (κ : Colour) (u v w : ℝ) :
    ∀ x ∈ finalO i κ u v w, FixedFrame sg x := by
  simp [finalO, FixedFrame, oLook]

lemma frames_escapeO (i : Fin 2) (κ : Colour) (V p : ℝ) :
    ∀ x ∈ escapeO A i κ V p, FixedFrame sg x := by
  simp [escapeO, FixedFrame, oLook]

lemma frames_formO (i : Fin 2) (κ : Colour) (u w : ℝ) :
    ∀ x ∈ formO A i κ u w, FixedFrame sg x := by
  simp [formO, FixedFrame, oLook]

/-! ## The invariant

It is `Inv2` of `Zones.lean`: both robots idle with a common colour, or one
robot standing on the destination of the other, frozen one (`OnDest`). -/

/-- The run of the idle robot inside the frozen robot's write window, as in
`window_run`, with signed coordinates. -/
lemma window_runO (i : Fin 2) (f : Colour) (u V : ℝ) (G : ℝ → Prop)
    (hfin : ∀ w, G w → u ≠ w → ncU A f (co (other i) u w) ≠ f →
      w + (u - w) * lamU A f (co (other i) u w) = V → w ≠ V)
    (hstep : ∀ w, G w → u ≠ w → ncU A f (co (other i) u w) = f →
      lamU A f (co (other i) u w) ≠ 1 → G (w + (u - w) * lamU A f (co (other i) u w)))
    (y : ℝ) (hy : ReachO A f y) :
    ∀ (w lP : ℝ) (nQ : Colour) (dQ lQ : ℝ), u ≠ w → co (other i) u w = y → G w →
      ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) l ∧
        Inv2 (segEnd A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) l) ∧
        (i, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  induction hy with
  | flip y hf =>
    intro w lP nQ dQ lQ huw hyw hG
    subst hyw
    have hn : ncU A f (co (other i) u w) = !f := bool_eq_not_of_ne hf
    by_cases hD : w + (u - w) * lamU A f (co (other i) u w) = V
    · have hwV := hfin w hG huw hf hD
      obtain ⟨ok, hend⟩ := finalO_ok (δ := δ) (A := A) i u V w f f nQ lP dQ lQ huw hwV.symm
      refine ⟨finalO i f u V w, ok, ?_, by simp [finalO], frames_finalO i f u V w⟩
      rw [hend, hn, hD]
      exact Or.inr ⟨other i, w, V, f, !f, lQ, V, V, hwV, cfg2_swap i _ _⟩
    · obtain ⟨ok, hend⟩ := exitO_ok (δ := δ) (A := A) i u V w f f nQ lP dQ lQ huw hD
      refine ⟨exitO A i f u V w, ok, ?_, by simp [exitO], frames_exitO i f u V w⟩
      rw [hend, hn]
      exact Or.inl (bothIdle_cfg2 i _ _ _ _ _ _ _ _ _ trivial (Ne.symm hD))
  | keep y hk hl _ ih =>
    intro w lP nQ dQ lQ huw hyw hG
    subst hyw
    obtain ⟨ok, hend⟩ := cycleO_ok (δ := δ) (A := A) i u V w f f nQ lP dQ lQ huw hl
    have hw' : u ≠ w + (u - w) * lamU A f (co (other i) u w) := window_sep huw hl
    obtain ⟨l2, ok2, inv2, m2, fr2⟩ :=
      ih (w + (u - w) * lamU A f (co (other i) u w)) lP f
        (w + (u - w) * lamU A f (co (other i) u w))
        (w + (u - w) * lamU A f (co (other i) u w)) hw' (co_cycle _ _ _ _)
        (hstep w hG huw hk hl)
    rw [hk] at hend
    refine ⟨cycleO A (other i) f u w ++ l2, ?_, ?_, List.mem_append_right _ m2, ?_⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend]; exact inv2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleO (other i) f u w e h
      · exact fr2 e h

/-- From both robots idle with one colour, any prescribed robot `r` completes a
cycle and the invariant holds again. -/
lemma stepBO (c : Config) (hc : BothIdle (fun _ => True) c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ Inv2 (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, FixedFrame sg x := by
  obtain ⟨a, b, κ, n0, n1, d0, l0, d1, l1, -, hab, rfl⟩ := hc
  by_cases hl : lamU A κ (b - a) = 1 / 2
  · have hl1 : lamU A κ (b - a) ≠ 1 := by rw [hl]; norm_num
    by_cases hn : ncU A κ (b - a) = κ
    · fin_cases r
      · obtain ⟨ok, hend⟩ := soloO0_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl1
        refine ⟨soloO0 A κ a b, ok, ?_, by simp [soloO0], frames_soloO0 κ a b⟩
        rw [hend, hn]
        refine Or.inl ⟨_, _, κ, _, _, _, _, _, _, trivial, fun h => ?_, rfl⟩
        rw [hl] at h
        exact hab (by linarith)
      · obtain ⟨ok, hend⟩ := soloO1_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl1
        refine ⟨soloO1 A κ a b, ok, ?_, by simp [soloO1], frames_soloO1 κ a b⟩
        rw [hend, hn]
        refine Or.inl ⟨_, _, κ, _, _, _, _, _, _, trivial, fun h => ?_, rfl⟩
        rw [hl] at h
        exact hab (by linarith)
    · have hn' : ncU A κ (b - a) = !κ := bool_eq_not_of_ne hn
      fin_cases r
      · -- robot `0` moves, robot `1` stays frozen
        have hba : b ≠ a := hab.symm
        have hco : co (other 1) b a = b - a := by simp
        obtain ⟨ok, hend⟩ := formO_ok (δ := δ) (A := A) 1 b a κ n1 n0 d1 l1 d0 l0 hba
          (by rw [hco]; exact hl)
        rw [cfg2_swap 0, other_zero]
        refine ⟨formO A 1 κ b a, ok, ?_, by simp [formO], frames_formO 1 κ b a⟩
        have hV : a + (b - a) * (1 / 2) = b + (a - b) * (1 / 2) := by ring
        rw [hend, hco, hn', hV]
        exact Or.inr ⟨1, b, _, κ, !κ, l1, _, _, fun h => hab (by linarith), rfl⟩
      · -- robot `1` moves, robot `0` stays frozen
        have hco : co (other 0) a b = b - a := by simp
        obtain ⟨ok, hend⟩ := formO_ok (δ := δ) (A := A) 0 a b κ n0 n1 d0 l0 d1 l1 hab
          (by rw [hco]; exact hl)
        refine ⟨formO A 0 κ a b, ok, ?_, by simp [formO], frames_formO 0 κ a b⟩
        have hV : b + (a - b) * (1 / 2) = a + (b - a) * (1 / 2) := by ring
        rw [hend, hco, hn', hV]
        exact Or.inr ⟨0, a, _, κ, !κ, l0, _, _, fun h => hab (by linarith), rfl⟩
  · obtain ⟨ok, hend⟩ := syncO_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    refine ⟨syncO A κ a b, ok, ?_, by fin_cases r <;> simp [syncO], frames_syncO κ a b⟩
    rw [hend]
    exact Or.inl ⟨_, _, _, _, _, _, _, _, _, trivial, fsync_sep hab hl, rfl⟩

/-- Colour `κ` flips at every coordinate between `0` and `y`, on the side of
`y`. -/
def FlipRay (A : Algorithm) (κ : Colour) (y : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ncU A κ (θ * y) ≠ κ

/-- `Clear` of `Zones.lean`, with signed coordinates. -/
def ClearO (A : Algorithm) : Prop :=
  ∀ (i : Fin 2) (f : Colour) (u V : ℝ), u ≠ V → FlipRay A (!f) (co (other i) u V) →
    lamU A (!f) (co (other i) u V) ≠ 1 ∧ ∃ G : ℝ → Prop,
      G (V + (u - V) * lamU A (!f) (co (other i) u V)) ∧
      (∀ w, G w → u ≠ w → ncU A f (co (other i) u w) ≠ f →
        w + (u - w) * lamU A f (co (other i) u w) = V → w ≠ V) ∧
      (∀ w, G w → u ≠ w → ncU A f (co (other i) u w) = f →
        lamU A f (co (other i) u w) ≠ 1 → G (w + (u - w) * lamU A f (co (other i) u w)))

/-- From a robot standing on the destination of the frozen one, both robots
complete a cycle and the invariant holds again. -/
lemma stepADO (hR : ∀ κ y, y ≠ 0 → ReachO A κ y) (hc : ClearO A) (c : Config) (hO : OnDest c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ Inv2 (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, FixedFrame sg x := by
  obtain ⟨i, u, V, f, nQ, lP, dQ, lQ, huV, rfl⟩ := hO
  have hy0 : co (other i) u V ≠ 0 := co_ne_zero _ huV
  by_cases hK : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ncU A (!f) (θ * co (other i) u V) = !f
  · -- the standing robot sees the other in flight where it keeps its colour
    obtain ⟨θ, hθ0, hθ1, hky⟩ := hK
    set p := V + (u - V) * θ with hp
    obtain ⟨hmin, hmax⟩ := between u V θ hθ0.le hθ1
    have hpy : co (other i) p V = θ * co (other i) u V := by
      rw [hp]; unfold co; ring
    have hpV : p ≠ V := by
      intro h
      have h3 : (u - V) * θ = 0 := by rw [hp] at h; linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact huV (sub_eq_zero.1 h)
      · exact hθ0.ne' h
    have hlam : lamU A (!f) (θ * co (other i) u V) ≠ 0 :=
      (hR (!f) _ (mul_ne_zero hθ0.ne' hy0)).lam_ne_zero hky
    have hD : V + (p - V) * lamU A (!f) (co (other i) p V) ≠ V := by
      rw [hpy]
      intro h
      have h3 : (p - V) * lamU A (!f) (θ * co (other i) u V) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hpV (by linarith)
      · exact hlam h
    obtain ⟨ok, hend⟩ :=
      escapeO_ok (δ := δ) (A := A) i u V p f nQ lP dQ lQ huV hpV hmin hmax hD
    refine ⟨escapeO A i (!f) V p, ok, ?_, ?_, frames_escapeO i (!f) V p⟩
    · rw [hend, hpy, hky]
      rw [hpy] at hD
      exact Or.inl (bothIdle_cfg2 i _ _ _ _ _ _ _ _ _ trivial (Ne.symm hD))
    · rcases mem_em i r with rfl | rfl <;> simp [escapeO]
  · -- colour `!f` flips at every coordinate up to the frozen robot
    have hZ : FlipRay A (!f) (co (other i) u V) := by
      intro θ hθ0 hθ1 hky
      exact hK ⟨θ, hθ0, hθ1, hky⟩
    obtain ⟨hl1, G, hG0, hfin, hstep⟩ := hc i f u V huV hZ
    have hn : ncU A (!f) (co (other i) u V) = f := by
      have h1 := hZ 1 one_pos le_rfl
      rw [one_mul] at h1
      have := bool_eq_not_of_ne h1
      rwa [Bool.not_not] at this
    obtain ⟨ok1, end1⟩ := cycleO_ok (δ := δ) (A := A) i u V V f (!f) nQ lP dQ lQ huV hl1
    rw [hn] at end1
    have hw : u ≠ V + (u - V) * lamU A (!f) (co (other i) u V) := window_sep huV hl1
    obtain ⟨l2, ok2, inv2, m2, fr2⟩ :=
      window_runO (δ := δ) i f u V G hfin hstep _ (hR f _ (co_ne_zero (other i) hw))
        (V + (u - V) * lamU A (!f) (co (other i) u V)) lP f
        (V + (u - V) * lamU A (!f) (co (other i) u V))
        (V + (u - V) * lamU A (!f) (co (other i) u V)) hw rfl hG0
    refine ⟨cycleO A (other i) (!f) u V ++ l2, ?_, ?_, ?_, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact inv2
    · rcases mem_em i r with rfl | rfl
      · exact List.mem_append_right _ m2
      · exact List.mem_append_left _ (by simp [cycleO])
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleO (other i) (!f) u V e h
      · exact fr2 e h

/-- **Core, fixed frames.** An algorithm that is `ClearO` and has no
keep-and-reach entry does not solve rendezvous with fixed frames. -/
theorem no_mirror_of_clear (hK1 : ∀ κ y, y ≠ 0 → ncU A κ y = κ → lamU A κ y ≠ 1)
    (hc : ClearO A) : ¬ SolvesRendezvousMirror δ A := by
  by_cases hR : ∀ κ y, y ≠ 0 → ReachO A κ y
  · refine not_mirror_of_steps Inv2 (start false) (initial_start false) [] trivial
      (fun _ hx => absurd hx (List.not_mem_nil)) (Or.inl (bothIdle_start trivial)) ?_
    rintro c (hB | hO) r
    · exact stepBO c hB r
    · exact stepADO hR hc c hO r
  · push_neg at hR
    obtain ⟨κ, y, hy, hnr⟩ := hR
    exact no_mirror_of_endless_keep_run hK1 hy hnr

/-! ## Consequences -/

/-- **Convex moves, fixed frames.** Suppose that every same-colour move stays on
the segment between the robot and the other robot, that no entry keeps the
colour and reaches the other robot, and that no colour which flips at every
coordinate between `0` and `y` reaches at `y`. Then the algorithm does not solve
rendezvous, even when each robot keeps its unit and its orientation. -/
theorem no_mirror_of_convex
    (hconv : ∀ κ y, y ≠ 0 → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hK1 : ∀ κ y, y ≠ 0 → ncU A κ y = κ → lamU A κ y ≠ 1)
    (h1 : ∀ κ y, y ≠ 0 → FlipRay A κ y → lamU A κ y ≠ 1) :
    ¬ SolvesRendezvousMirror δ A := by
  by_cases hK0 : ∃ κ y, y ≠ 0 ∧ ncU A κ y = κ ∧ lamU A κ y = 0
  · obtain ⟨κ, y, hy, hk, h0⟩ := hK0
    exact no_mirror_of_endless_keep_run hK1 hy (fun h => h.lam_ne_zero hk h0)
  by_cases hS : ∃ y, y ≠ 0 ∧ ∀ κ, lamU A κ y = 0
  · obtain ⟨y, hy, h⟩ := hS
    exact no_mirror_of_both_stay hy h
  push_neg at hK0 hS
  refine no_mirror_of_clear hK1 ?_
  intro i f u V huV hZ
  have hy0 : co (other i) u V ≠ 0 := co_ne_zero _ huV
  refine ⟨h1 _ _ hy0 hZ,
    fun w => ∃ t, 0 ≤ t ∧ t < 1 ∧ w = V + (u - V) * t ∧
      (t = 0 → lamU A f (co (other i) u V) ≠ 0), ?_, ?_, ?_⟩
  · obtain ⟨hc0, hc1⟩ := hconv (!f) _ hy0
    refine ⟨lamU A (!f) (co (other i) u V), hc0, lt_of_le_of_ne hc1 (h1 _ _ hy0 hZ), rfl, ?_⟩
    intro ht hf0
    obtain ⟨κ, hκ⟩ := hS _ hy0
    rcases Bool.eq_or_eq_not κ f with rfl | rfl
    · exact hκ hf0
    · exact hκ ht
  · rintro w ⟨t, -, -, rfl, htz⟩ huw - hD hwV
    have ht : t = 0 := by
      have h3 : (u - V) * t = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd (sub_eq_zero.1 h) huV
      · exact h
    subst ht
    simp only [mul_zero, add_zero] at hD
    have h3 : (u - V) * lamU A f (co (other i) u V) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact huV (sub_eq_zero.1 h)
    · exact htz rfl h
  · rintro w ⟨t, ht0, ht1, rfl, -⟩ huw hk hl
    have hyw : co (other i) u (V + (u - V) * t) ≠ 0 := co_ne_zero _ huw
    obtain ⟨hc0, hc1⟩ := hconv f _ hyw
    have hl0 : 0 < lamU A f (co (other i) u (V + (u - V) * t)) :=
      lt_of_le_of_ne hc0 (Ne.symm (hK0 f _ hyw hk))
    have hl1 : lamU A f (co (other i) u (V + (u - V) * t)) < 1 := lt_of_le_of_ne hc1 hl
    have ht1' : 0 < 1 - t := sub_pos.2 ht1
    refine ⟨t + (1 - t) * lamU A f (co (other i) u (V + (u - V) * t)),
      by nlinarith [mul_pos ht1' hl0], by nlinarith [mul_pos ht1' (sub_pos.2 hl1)], by ring,
      fun h => ?_⟩
    exfalso
    nlinarith [mul_pos ht1' hl0]

/-- **No reach, fixed frames.** If on reading its own colour a robot always
moves to a point of the segment towards the other robot, and never all the way,
the algorithm does not solve rendezvous, even when each robot keeps its unit and
its orientation. The next colour and the fraction may depend in any way on the
colour, on the distance and on the side. -/
theorem no_mirror_of_no_reach
    (h : ∀ κ y, y ≠ 0 → 0 ≤ lamU A κ y ∧ lamU A κ y < 1) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_convex (fun κ y hy => ⟨(h κ y hy).1, (h κ y hy).2.le⟩)
    (fun κ y hy _ => (h κ y hy).2.ne) (fun κ y hy _ => (h κ y hy).2.ne)

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_no_reach
    (h : ∀ κ y, y ≠ 0 → 0 ≤ lamU A κ y ∧ lamU A κ y < 1) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_no_reach h hs.mirror

end

end RegularLights
