import RegularLights.FixedUnit

/-!
# Fixed units: beyond halve-and-flip

`FixedUnit.lean` refutes, with a common known unit, every algorithm without a
halve-and-flip entry. This file refutes algorithms that do have such entries,
under hypotheses on the *other* same-colour entries. Throughout, both robots
measure distances in the unit `1`, every Look is a unit Look, and every robot
reads its own colour off the other robot — truthfully, or because the other
robot is inside a colour-flipping write window. So only the same-colour entries
`ncU A κ x` and `lamU A κ x` are consulted.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Generic bookkeeping -/

/-- Both robots idle with colour `κ`, at `0` and at `x`. -/
def startAt (κ : Colour) (x : ℝ) : Config :=
  cfg2 0 ⟨0, κ, .look, κ, 0, 0⟩ ⟨x, κ, .look, κ, x, x⟩

lemma initial_startAt (κ : Colour) {x : ℝ} (hx : 0 < x) : Initial (startAt κ x) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [startAt, cfg2]
  · simp [startAt, cfg2, hx.ne]

/-- An invariant that the adversary can re-enter from each of its configurations
while letting any prescribed robot complete a cycle, by unit Looks only, refutes
the algorithm even with a common known unit. -/
lemma not_unitOne_of_steps (I : Config → Prop) (c₀ : Config) (h₀ : Initial c₀) (hI : I c₀)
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
    exists_execution_of_rounds I (UnitFrame (fun _ => 1)) c₀ [] (not_gathered_of_initial h₀)
      trivial (fun _ h => absurd h (List.not_mem_nil)) hI hround
  obtain ⟨n, hn⟩ := hsolve E hP (by rw [h0]; exact h₀) hfair
  exact hng n hn

lemma bothIdle_cfg2 {S : Colour → Prop} (i : Fin 2) (a b : ℝ) (κ n0 n1 : Colour)
    (d0 l0 d1 l1 : ℝ) (hS : S κ) (hab : a ≠ b) :
    BothIdle S (cfg2 i ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) := by
  fin_cases i
  · exact ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hS, hab, rfl⟩
  · exact ⟨b, a, κ, n1, n0, d1, l1, d0, l0, hS, hab.symm, cfg2_swap 1 _ _⟩

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-! ## Keep-runs

A robot of colour `κ` that reads `κ` at distance `x` and keeps its colour moves
the fraction `λ` of the way; alone, it brings the distance to `|1 - λ| x`.
`Reach A κ x` says that repeating this from distance `x` eventually meets an
entry that flips the colour, never passing through an entry with `λ = 1`. -/

/-- The keep-run from distance `x` ends at a colour-flipping entry. -/
inductive Reach (A : Algorithm) (κ : Colour) : ℝ → Prop
  | flip (x : ℝ) : ncU A κ x ≠ κ → Reach A κ x
  | keep (x : ℝ) : ncU A κ x = κ → lamU A κ x ≠ 1 →
      Reach A κ (|1 - lamU A κ x| * x) → Reach A κ x

/-- A keep-run that ends does not contain an entry that keeps the colour and
stays put. -/
lemma Reach.lam_ne_zero {κ : Colour} {x : ℝ} (h : Reach A κ x) (hk : ncU A κ x = κ) :
    lamU A κ x ≠ 0 := by
  induction h with
  | flip x hf => exact absurd hk hf
  | keep x _ _ _ ih =>
    intro h0
    have hx : |1 - lamU A κ x| * x = x := by rw [h0]; simp
    rw [hx] at ih
    exact ih hk h0

/-- Both robots idle with one colour, at a distance whose keep-run never ends. -/
def KeepIdle (A : Algorithm) (c : Config) : Prop :=
  ∃ (a b : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), a ≠ b ∧ ¬ Reach A κ |b - a| ∧
    c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

lemma abs_solo0 (a b lam : ℝ) : |b - (a + (b - a) * lam)| = |1 - lam| * |b - a| := by
  have : b - (a + (b - a) * lam) = (1 - lam) * (b - a) := by ring
  rw [this, abs_mul]

lemma abs_solo1 (a b lam : ℝ) : |b + (a - b) * lam - a| = |1 - lam| * |b - a| := by
  have : b + (a - b) * lam - a = (1 - lam) * (b - a) := by ring
  rw [this, abs_mul]

lemma keep_step (c : Config) (hc : KeepIdle A c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ KeepIdle A (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hab, hnr, rfl⟩ := hc
  have hk : ncU A κ |b - a| = κ := by
    by_contra h
    exact hnr (Reach.flip _ h)
  by_cases h1 : lamU A κ |b - a| = 1
  · -- both go to the other's place: the distance is unchanged
    have hl : lamU A κ |b - a| ≠ 1 / 2 := by rw [h1]; norm_num
    obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    refine ⟨syncU A κ a b, ok, ?_, by fin_cases r <;> simp [syncU], frames_syncU κ a b hab⟩
    rw [hend, hk]
    refine ⟨_, _, κ, _, _, _, _, _, _, fsync_sep hab hl, ?_, rfl⟩
    have : b + (a - b) * lamU A κ |b - a| - (a + (b - a) * lamU A κ |b - a|) = a - b := by
      rw [h1]; ring
    rw [this, abs_sub_comm]
    exact hnr
  · have hnr' : ¬ Reach A κ (abs (1 - lamU A κ |b - a|) * |b - a|) :=
      fun h => hnr (Reach.keep _ hk h1 h)
    fin_cases r
    · obtain ⟨ok, hend⟩ := soloU0_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab h1
      refine ⟨soloU0 A κ a b, ok, ?_, by simp [soloU0], frames_soloU0 κ a b hab⟩
      rw [hend, hk]
      refine ⟨_, _, κ, _, _, _, _, _, _, ?_, ?_, rfl⟩
      · intro h
        have h3 : (b - a) * (lamU A κ |b - a| - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact hab (by linarith)
        · exact h1 (by linarith)
      · rw [abs_solo0]; exact hnr'
    · obtain ⟨ok, hend⟩ := soloU1_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab h1
      refine ⟨soloU1 A κ a b, ok, ?_, by simp [soloU1], frames_soloU1 κ a b hab⟩
      rw [hend, hk]
      refine ⟨_, _, κ, _, _, _, _, _, _, ?_, ?_, rfl⟩
      · intro h
        have h3 : (a - b) * (lamU A κ |b - a| - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact hab (by linarith)
        · exact h1 (by linarith)
      · rw [abs_solo1]; exact hnr'

/-- **Endless keep-run.** If from some distance a robot that reads its own colour
keeps it forever (cycle after cycle, alone), the algorithm fails: the robots take
turns, or swap places when the entry sends them to each other. -/
theorem no_rendezvous_of_endless_keep_run {κ : Colour} {x : ℝ} (hx : 0 < x)
    (h : ¬ Reach A κ x) : ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (KeepIdle A) (startAt κ x) (initial_startAt κ hx) ?_
    (fun c hc r => keep_step c hc r)
  refine ⟨0, x, κ, κ, κ, 0, 0, x, x, hx.ne, ?_, rfl⟩
  simpa [abs_of_pos hx] using h

/-! ## One robot frozen in a flipping write window

Robot `i` has Looked, will flip its colour and move to `v`, and has begun to
write: its light reads as either colour. The other robot can therefore read its
own colour off it, whatever that colour is. -/

/-- The idle robot `j`, of colour `κ`, completes a cycle towards the frozen
robot at `u`. -/
def cycleU (A : Algorithm) (j : Fin 2) (κ : Colour) (u w : ℝ) : Seg :=
  [(j, unitLook κ u w), (j, .bw), (j, .ew), (j, .bm (w + (u - w) * lamU A κ |u - w|)), (j, .em)]

/-- The idle robot Looks; the frozen robot `i` completes its move to `v`; then
the other robot completes its own. -/
def exitSeg (A : Algorithm) (i : Fin 2) (κ : Colour) (u v w : ℝ) : Seg :=
  [(other i, unitLook κ u w), (i, .ew), (i, .bm v), (i, .em), (other i, .bw), (other i, .ew),
   (other i, .bm (w + (u - w) * lamU A κ |u - w|)), (other i, .em)]

/-- The idle robot Looks and enters its own write window; then the frozen robot
`i` completes its move to `v`. -/
def finalU (i : Fin 2) (κ : Colour) (u v w : ℝ) : Seg :=
  [(other i, unitLook κ u w), (other i, .bw), (i, .ew), (i, .bm v), (i, .em)]

/-- The frozen robot `i` takes off for `V`, where the other robot stands; that
robot sees it in flight at `p`, and both complete their moves. -/
def escapeSeg (A : Algorithm) (i : Fin 2) (κ : Colour) (V p : ℝ) : Seg :=
  [(i, .ew), (i, .bm V), (other i, unitLook κ p V), (i, .em), (other i, .bw), (other i, .ew),
   (other i, .bm (V + (p - V) * lamU A κ |p - V|)), (other i, .em)]

/-- Both robots Look at once; robot `other i` completes its move; robot `i`
enters its write window. -/
def formSeg (A : Algorithm) (i : Fin 2) (κ : Colour) (u w : ℝ) : Seg :=
  [(i, unitLook κ w u), (other i, unitLook κ u w), (other i, .bw), (other i, .ew),
   (other i, .bm (w + (u - w) * lamU A κ |u - w|)), (other i, .em), (i, .bw)]

lemma cycleU_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hl : lamU A κ |u - w| ≠ 1) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (cycleU A (other i) κ u w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (cycleU A (other i) κ u w) =
        cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩
          ⟨w + (u - w) * lamU A κ |u - w|, ncU A κ |u - w|, .look, ncU A κ |u - w|,
            w + (u - w) * lamU A κ |u - w|, w + (u - w) * lamU A κ |u - w|⟩ := by
  have h1 := window_sep huw hl
  have h1' := h1.symm
  simp only [segsimp, cycleU, huw, h1, h1']

lemma exit_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hD : w + (u - w) * lamU A κ |u - w| ≠ v) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (exitSeg A i κ u v w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (exitSeg A i κ u v w) =
        cfg2 i ⟨v, !κP, .look, !κP, v, v⟩
          ⟨w + (u - w) * lamU A κ |u - w|, ncU A κ |u - w|, .look, ncU A κ |u - w|,
            w + (u - w) * lamU A κ |u - w|, w + (u - w) * lamU A κ |u - w|⟩ := by
  have hD' := hD.symm
  simp only [segsimp, exitSeg, huw, hD, hD']

lemma finalU_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hvw : v ≠ w) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalU i κ u v w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalU i κ u v w) =
        cfg2 i ⟨v, !κP, .look, !κP, v, v⟩
          ⟨w, κ, .ew, ncU A κ |u - w|, w + (u - w) * lamU A κ |u - w|, lQ⟩ := by
  simp only [segsimp, finalU, huw, hvw]

lemma escape_ok (i : Fin 2) (u V p : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ) (huV : u ≠ V)
    (hpV : p ≠ V) (hmin : min u V ≤ p) (hmax : p ≤ max u V)
    (hD : V + (p - V) * lamU A (!f) |p - V| ≠ V) :
    SegOK δ A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨V, !f, .look, nQ, dQ, lQ⟩)
        (escapeSeg A i (!f) V p) ∧
      segEnd A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨V, !f, .look, nQ, dQ, lQ⟩)
          (escapeSeg A i (!f) V p) =
        cfg2 i ⟨V, !f, .look, !f, V, V⟩
          ⟨V + (p - V) * lamU A (!f) |p - V|, ncU A (!f) |p - V|, .look, ncU A (!f) |p - V|,
            V + (p - V) * lamU A (!f) |p - V|, V + (p - V) * lamU A (!f) |p - V|⟩ := by
  have hD' := hD.symm
  simp only [segsimp, escapeSeg, huV, hpV, hmin, hmax, hD, hD']

lemma form_ok (i : Fin 2) (u w : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ) (huw : u ≠ w)
    (hl : lamU A κ |u - w| = 1 / 2) :
    SegOK δ A (cfg2 i ⟨u, κ, .look, n0, d0, l0⟩ ⟨w, κ, .look, n1, d1, l1⟩)
        (formSeg A i κ u w) ∧
      segEnd A (cfg2 i ⟨u, κ, .look, n0, d0, l0⟩ ⟨w, κ, .look, n1, d1, l1⟩)
          (formSeg A i κ u w) =
        cfg2 i ⟨u, κ, .ew, ncU A κ |u - w|, u + (w - u) * (1 / 2), l0⟩
          ⟨w + (u - w) * (1 / 2), ncU A κ |u - w|, .look, ncU A κ |u - w|,
            w + (u - w) * (1 / 2), w + (u - w) * (1 / 2)⟩ := by
  have hwu : w ≠ u := huw.symm
  have hx : |w - u| = |u - w| := abs_sub_comm w u
  have hM : u ≠ w + (u - w) * (1 / 2) := fun h => huw (by linarith)
  have hM' := hM.symm
  simp only [segsimp, formSeg, huw, hwu, hx, hl, hM, hM']

lemma mem_em (i r : Fin 2) : r = i ∨ r = other i := by
  fin_cases i <;> fin_cases r <;> simp [other]

lemma frames_cycleU (j : Fin 2) (κ : Colour) (u w : ℝ) (huw : u ≠ w) :
    ∀ x ∈ cycleU A j κ u w, UnitFrame (fun _ => 1) x := by
  simp only [cycleU, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ huw

lemma frames_exitSeg (i : Fin 2) (κ : Colour) (u v w : ℝ) (huw : u ≠ w) :
    ∀ x ∈ exitSeg A i κ u v w, UnitFrame (fun _ => 1) x := by
  simp only [exitSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ huw

lemma frames_finalU (i : Fin 2) (κ : Colour) (u v w : ℝ) (huw : u ≠ w) :
    ∀ x ∈ finalU i κ u v w, UnitFrame (fun _ => 1) x := by
  simp only [finalU, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact unitFrame_unitLook _ _ _ _ huw

lemma frames_escapeSeg (i : Fin 2) (κ : Colour) (V p : ℝ) (hpV : p ≠ V) :
    ∀ x ∈ escapeSeg A i κ V p, UnitFrame (fun _ => 1) x := by
  simp only [escapeSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, true_and]
  exact unitFrame_unitLook _ _ _ _ hpV

lemma frames_formSeg (i : Fin 2) (κ : Colour) (u w : ℝ) (huw : u ≠ w) :
    ∀ x ∈ formSeg A i κ u w, UnitFrame (fun _ => 1) x := by
  simp only [formSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true]
  exact ⟨unitFrame_unitLook _ _ _ _ huw.symm, unitFrame_unitLook _ _ _ _ huw⟩

/-! ## The invariant -/

/-- Robot `i` is inside a write window that flips its colour `f`, owing a move
to `V`; the other robot stands idle **on `V`**, with colour `!f`. This is what
two halve-and-flip Looks taken at once lead to, after one robot has moved. -/
def OnDest (c : Config) : Prop :=
  ∃ (i : Fin 2) (u V : ℝ) (f nQ : Colour) (lP dQ lQ : ℝ), u ≠ V ∧
    c = cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨V, !f, .look, nQ, dQ, lQ⟩

/-- Both robots idle with a common colour, or one robot standing on the
destination of the other, frozen one. -/
def Inv2 (c : Config) : Prop := BothIdle (fun _ => True) c ∨ OnDest c

/-- The run of the idle robot inside the frozen robot's write window. The idle
robot `other i` has colour `f`, the colour the frozen robot `i` is leaving. It
completes cycles as long as it keeps its colour; at its first colour-flipping
entry it Looks, and the frozen robot lands. `G` is any property of the idle
robot's position that is preserved by its cycles and prevents it from standing
on `V` while heading for `V`. -/
lemma window_run (i : Fin 2) (f : Colour) (u V : ℝ) (G : ℝ → Prop)
    (hfin : ∀ w, G w → u ≠ w → ncU A f |u - w| ≠ f →
      w + (u - w) * lamU A f |u - w| = V → w ≠ V)
    (hstep : ∀ w, G w → u ≠ w → ncU A f |u - w| = f → lamU A f |u - w| ≠ 1 →
      G (w + (u - w) * lamU A f |u - w|))
    (x : ℝ) (hx : Reach A f x) :
    ∀ (w lP : ℝ) (nQ : Colour) (dQ lQ : ℝ), u ≠ w → |u - w| = x → G w →
      ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) l ∧
        Inv2 (segEnd A (cfg2 i ⟨u, f, .ew, !f, V, lP⟩ ⟨w, f, .look, nQ, dQ, lQ⟩) l) ∧
        (i, Event.em) ∈ l ∧ ∀ e ∈ l, UnitFrame (fun _ => 1) e := by
  induction hx with
  | flip x hf =>
    intro w lP nQ dQ lQ huw hxw hG
    subst hxw
    have hn : ncU A f |u - w| = !f := bool_eq_not_of_ne hf
    by_cases hD : w + (u - w) * lamU A f |u - w| = V
    · -- both head for `V`: the frozen robot lands there, the other is now frozen
      have hwV := hfin w hG huw hf hD
      obtain ⟨ok, hend⟩ := finalU_ok (δ := δ) (A := A) i u V w f f nQ lP dQ lQ huw hwV.symm
      refine ⟨finalU i f u V w, ok, ?_, by simp [finalU], frames_finalU i f u V w huw⟩
      rw [hend, hn, hD]
      exact Or.inr ⟨other i, w, V, f, !f, lQ, V, V, hwV, cfg2_swap i _ _⟩
    · -- they land apart, with the same colour
      obtain ⟨ok, hend⟩ := exit_ok (δ := δ) (A := A) i u V w f f nQ lP dQ lQ huw hD
      refine ⟨exitSeg A i f u V w, ok, ?_, by simp [exitSeg], frames_exitSeg i f u V w huw⟩
      rw [hend, hn]
      exact Or.inl (bothIdle_cfg2 i _ _ _ _ _ _ _ _ _ trivial (Ne.symm hD))
  | keep x hk hl _ ih =>
    intro w lP nQ dQ lQ huw hxw hG
    subst hxw
    obtain ⟨ok, hend⟩ := cycleU_ok (δ := δ) (A := A) i u V w f f nQ lP dQ lQ huw hl
    have hw' : u ≠ w + (u - w) * lamU A f |u - w| := window_sep huw hl
    have hx' : |u - (w + (u - w) * lamU A f |u - w|)| =
        abs (1 - lamU A f |u - w|) * |u - w| := by
      have : u - (w + (u - w) * lamU A f |u - w|) = (1 - lamU A f |u - w|) * (u - w) := by ring
      rw [this, abs_mul]
    obtain ⟨l2, ok2, inv2, m2, fr2⟩ :=
      ih (w + (u - w) * lamU A f |u - w|) lP f (w + (u - w) * lamU A f |u - w|)
        (w + (u - w) * lamU A f |u - w|) hw' hx' (hstep w hG huw hk hl)
    rw [hk] at hend
    refine ⟨cycleU A (other i) f u w ++ l2, ?_, ?_, List.mem_append_right _ m2, ?_⟩
    · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
    · rw [segEnd_append, hend]; exact inv2
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU (other i) f u w huw e h
      · exact fr2 e h

/-- From both robots idle with one colour, any prescribed robot `r` completes a
cycle and the invariant holds again. If the entry is halve-and-flip, both robots
Look, `r` moves to the midpoint and the other one stays frozen in its window. -/
lemma stepB (c : Config) (hc : BothIdle (fun _ => True) c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ Inv2 (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨a, b, κ, n0, n1, d0, l0, d1, l1, -, hab, rfl⟩ := hc
  by_cases hl : lamU A κ |b - a| = 1 / 2
  · have hl1 : lamU A κ |b - a| ≠ 1 := by rw [hl]; norm_num
    by_cases hn : ncU A κ |b - a| = κ
    · -- halve and keep: `r` moves alone
      fin_cases r
      · obtain ⟨ok, hend⟩ := soloU0_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl1
        refine ⟨soloU0 A κ a b, ok, ?_, by simp [soloU0], frames_soloU0 κ a b hab⟩
        rw [hend, hn]
        refine Or.inl ⟨_, _, κ, _, _, _, _, _, _, trivial, fun h => ?_, rfl⟩
        rw [hl] at h
        exact hab (by linarith)
      · obtain ⟨ok, hend⟩ := soloU1_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl1
        refine ⟨soloU1 A κ a b, ok, ?_, by simp [soloU1], frames_soloU1 κ a b hab⟩
        rw [hend, hn]
        refine Or.inl ⟨_, _, κ, _, _, _, _, _, _, trivial, fun h => ?_, rfl⟩
        rw [hl] at h
        exact hab (by linarith)
    · -- halve and flip
      have hn' : ncU A κ |b - a| = !κ := bool_eq_not_of_ne hn
      fin_cases r
      · -- robot `0` moves, robot `1` stays frozen
        have hba : b ≠ a := hab.symm
        obtain ⟨ok, hend⟩ := form_ok (δ := δ) (A := A) 1 b a κ n1 n0 d1 l1 d0 l0 hba hl
        rw [cfg2_swap 0, other_zero]
        refine ⟨formSeg A 1 κ b a, ok, ?_, by simp [formSeg], frames_formSeg 1 κ b a hba⟩
        have hV : a + (b - a) * (1 / 2) = b + (a - b) * (1 / 2) := by ring
        rw [hend, hn', hV]
        exact Or.inr ⟨1, b, _, κ, !κ, l1, _, _, fun h => hab (by linarith), rfl⟩
      · -- robot `1` moves, robot `0` stays frozen
        have hl' : lamU A κ |a - b| = 1 / 2 := by rw [abs_sub_comm]; exact hl
        have hn'' : ncU A κ |a - b| = !κ := by rw [abs_sub_comm]; exact hn'
        obtain ⟨ok, hend⟩ := form_ok (δ := δ) (A := A) 0 a b κ n0 n1 d0 l0 d1 l1 hab hl'
        refine ⟨formSeg A 0 κ a b, ok, ?_, by simp [formSeg], frames_formSeg 0 κ a b hab⟩
        have hV : b + (a - b) * (1 / 2) = a + (b - a) * (1 / 2) := by ring
        rw [hend, hn'', hV]
        exact Or.inr ⟨0, a, _, κ, !κ, l0, _, _, fun h => hab (by linarith), rfl⟩
  · -- not the midpoint: both move at once
    obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    refine ⟨syncU A κ a b, ok, ?_, by fin_cases r <;> simp [syncU], frames_syncU κ a b hab⟩
    rw [hend]
    exact Or.inl ⟨_, _, _, _, _, _, _, _, _, trivial, fsync_sep hab hl, rfl⟩

/-- Colour `κ` flips at every distance up to `x`: a robot of colour `κ` that
reads `κ` at a distance in `(0, x]` changes colour. -/
def FlipZone (A : Algorithm) (κ : Colour) (x : ℝ) : Prop :=
  ∀ y, 0 < y → y ≤ x → ncU A κ y ≠ κ

/-- What the adversary needs when a robot of colour `!f` stands on the
destination `V` of a robot frozen at `u` while leaving colour `f`, and colour
`!f` flips at every distance up to `|u - V|`: the standing robot must not head
for `u`, and after it has left `V` its run inside the window must not end on
`V` with a move that stays there. -/
def Clear (A : Algorithm) : Prop :=
  ∀ (f : Colour) (u V : ℝ), u ≠ V → FlipZone A (!f) |u - V| →
    lamU A (!f) |u - V| ≠ 1 ∧ ∃ G : ℝ → Prop,
      G (V + (u - V) * lamU A (!f) |u - V|) ∧
      (∀ w, G w → u ≠ w → ncU A f |u - w| ≠ f →
        w + (u - w) * lamU A f |u - w| = V → w ≠ V) ∧
      (∀ w, G w → u ≠ w → ncU A f |u - w| = f → lamU A f |u - w| ≠ 1 →
        G (w + (u - w) * lamU A f |u - w|))

lemma between (u V s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min u V ≤ V + (u - V) * s ∧ V + (u - V) * s ≤ max u V := by
  rcases le_total u V with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- From a robot standing on the destination of the frozen one, both robots
complete a cycle and the invariant holds again. -/
lemma stepAD (hR : ∀ κ x, 0 < x → Reach A κ x) (hc : Clear A) (c : Config) (hO : OnDest c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ Inv2 (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨i, u, V, f, nQ, lP, dQ, lQ, huV, rfl⟩ := hO
  have hpos : 0 < |u - V| := abs_pos.mpr (sub_ne_zero.mpr huV)
  by_cases hK : ∃ y, 0 < y ∧ y ≤ |u - V| ∧ ncU A (!f) y = !f
  · -- the standing robot sees the other in flight at a distance where it keeps its colour
    obtain ⟨y, hy0, hy1, hky⟩ := hK
    set p := V + (u - V) * (y / |u - V|) with hp
    have hs0 : 0 ≤ y / |u - V| := (div_pos hy0 hpos).le
    have hs1 : y / |u - V| ≤ 1 := (div_le_one hpos).mpr hy1
    obtain ⟨hmin, hmax⟩ := between u V _ hs0 hs1
    have hpy : |p - V| = y := by
      have : p - V = (u - V) * (y / |u - V|) := by rw [hp]; ring
      rw [this, abs_mul, abs_of_nonneg hs0, mul_div_cancel₀ _ hpos.ne']
    have hpV : p ≠ V := by
      intro h
      rw [h, sub_self, abs_zero] at hpy
      exact hy0.ne hpy
    have hlam : lamU A (!f) y ≠ 0 := (hR (!f) y hy0).lam_ne_zero hky
    have hD : V + (p - V) * lamU A (!f) |p - V| ≠ V := by
      rw [hpy]
      intro h
      have h3 : (p - V) * lamU A (!f) y = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hpV (by linarith)
      · exact hlam h
    obtain ⟨ok, hend⟩ :=
      escape_ok (δ := δ) (A := A) i u V p f nQ lP dQ lQ huV hpV hmin hmax hD
    refine ⟨escapeSeg A i (!f) V p, ok, ?_, ?_, frames_escapeSeg i (!f) V p hpV⟩
    · rw [hend, hpy, hky]
      rw [hpy] at hD
      exact Or.inl (bothIdle_cfg2 i _ _ _ _ _ _ _ _ _ trivial (Ne.symm hD))
    · rcases mem_em i r with rfl | rfl <;> simp [escapeSeg]
  · -- colour `!f` flips at every distance up to `|u - V|`
    have hZ : FlipZone A (!f) |u - V| := by
      intro y hy0 hy1 hky
      exact hK ⟨y, hy0, hy1, hky⟩
    obtain ⟨hl1, G, hG0, hfin, hstep⟩ := hc f u V huV hZ
    have hn : ncU A (!f) |u - V| = f := by
      have := bool_eq_not_of_ne (hZ _ hpos le_rfl)
      rwa [Bool.not_not] at this
    obtain ⟨ok1, end1⟩ := cycleU_ok (δ := δ) (A := A) i u V V f (!f) nQ lP dQ lQ huV hl1
    rw [hn] at end1
    have hw : u ≠ V + (u - V) * lamU A (!f) |u - V| := window_sep huV hl1
    have hposw : 0 < |u - (V + (u - V) * lamU A (!f) |u - V|)| :=
      abs_pos.mpr (sub_ne_zero.mpr hw)
    obtain ⟨l2, ok2, inv2, m2, fr2⟩ :=
      window_run (δ := δ) i f u V G hfin hstep _ (hR f _ hposw)
        (V + (u - V) * lamU A (!f) |u - V|) lP f (V + (u - V) * lamU A (!f) |u - V|)
        (V + (u - V) * lamU A (!f) |u - V|) hw rfl hG0
    refine ⟨cycleU A (other i) (!f) u V ++ l2, ?_, ?_, ?_, ?_⟩
    · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
    · rw [segEnd_append, end1]; exact inv2
    · rcases mem_em i r with rfl | rfl
      · exact List.mem_append_right _ m2
      · exact List.mem_append_left _ (by simp [cycleU])
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_cycleU (other i) (!f) u V huV e h
      · exact fr2 e h

/-- **Core.** An algorithm that is `Clear` does not solve rendezvous, even with a
common known unit. -/
theorem no_rendezvous_of_clear (hc : Clear A) : ¬ SolvesRendezvousUnitOne δ A := by
  by_cases hR : ∀ κ x, 0 < x → Reach A κ x
  · refine not_unitOne_of_steps Inv2 (start false) (initial_start false)
      (Or.inl (bothIdle_start trivial)) ?_
    rintro c (hB | hO) r
    · exact stepB c hB r
    · exact stepAD hR hc c hO r
  · push_neg at hR
    obtain ⟨κ, x, hx, hnr⟩ := hR
    exact no_rendezvous_of_endless_keep_run hx hnr

/-! ## Consequences -/

/-- **Flip zones.** Say that colour `κ` *flips up to `x`* if a robot of colour
`κ` reading `κ` changes colour at every distance in `(0, x]`. Suppose that
whenever `κ` flips up to `x`,

* a robot of colour `κ` reading `κ` at distance `x` does not head for the other
  robot's position, and
* a robot of the other colour reading its own colour at distance `x` does not
  change colour without moving.

Then the algorithm does not solve rendezvous, even with a common known unit. -/
theorem no_rendezvous_of_flip_zones
    (h1 : ∀ κ x, 0 < x → FlipZone A κ x → lamU A κ x ≠ 1)
    (h0 : ∀ κ x, 0 < x → FlipZone A κ x → ncU A (!κ) x ≠ !κ → lamU A (!κ) x ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_clear ?_
  intro f u V huV hZ
  have hpos : 0 < |u - V| := abs_pos.mpr (sub_ne_zero.mpr huV)
  refine ⟨h1 _ _ hpos hZ, fun _ => True, trivial, ?_, fun _ _ _ _ _ => trivial⟩
  rintro w - huw hf hD rfl
  have h3 : (u - w) * lamU A f |u - w| = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact huw (sub_eq_zero.1 h)
  · have := h0 (!f) _ hpos hZ
    rw [Bool.not_not] at this
    exact this hf h

/-- **Colours kept at small distances.** If a robot of either colour, reading
its own colour, keeps it at arbitrarily small distances, the algorithm fails. -/
theorem no_rendezvous_of_keeps_nearby
    (h : ∀ κ x, 0 < x → ∃ y, 0 < y ∧ y ≤ x ∧ ncU A κ y = κ) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_clear ?_
  intro f u V huV hZ
  obtain ⟨y, hy0, hy1, hk⟩ := h (!f) _ (abs_pos.mpr (sub_ne_zero.mpr huV))
  exact absurd hk (hZ y hy0 hy1)

/-- **Flips that move part of the way.** If a robot that changes colour on
reading its own colour never stays put and never goes all the way to the other
robot, the algorithm fails. -/
theorem no_rendezvous_of_flip_partway
    (h : ∀ κ x, 0 < x → ncU A κ x ≠ κ → lamU A κ x ≠ 0 ∧ lamU A κ x ≠ 1) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_flip_zones (fun κ x hx hZ => (h κ x hx (hZ x hx le_rfl)).2)
    (fun κ x hx _ hf => (h (!κ) x hx hf).1)

/-- **Always flip (the write-window adversary, distance by distance).** If
every same-colour reading flips the colour, none sends the robot to the other
robot's position, and the two colours never both stay put at one distance, the
algorithm fails. -/
theorem no_rendezvous_of_always_flip
    (hflip : ∀ κ x, 0 < x → ncU A κ x ≠ κ)
    (hl1 : ∀ κ x, 0 < x → lamU A κ x ≠ 1)
    (hl0 : ∀ κ x, 0 < x → lamU A κ x = 0 → lamU A (!κ) x ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_clear ?_
  intro f u V huV _
  have hpos : 0 < |u - V| := abs_pos.mpr (sub_ne_zero.mpr huV)
  refine ⟨hl1 _ _ hpos, fun w => w = V → lamU A f |u - V| ≠ 0, ?_, ?_, ?_⟩
  · intro hw
    have h3 : (u - V) * lamU A (!f) |u - V| = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) huV
    · have := hl0 (!f) _ hpos h
      rwa [Bool.not_not] at this
  · rintro w hG huw hf hD rfl
    have h3 : (u - w) * lamU A f |u - w| = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact huw (sub_eq_zero.1 h)
    · exact hG rfl h
  · intro w _ huw hk _
    exact absurd hk (hflip f _ (abs_pos.mpr (sub_ne_zero.mpr huw)))

/-- Both robots idle with one colour, at distance exactly `x`. -/
def AtDistance (x : ℝ) (c : Config) : Prop :=
  ∃ (a b : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), a ≠ b ∧ |b - a| = x ∧
    c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

/-- If at some distance both colours stay put on reading their own colour,
nobody ever moves. -/
theorem no_rendezvous_of_both_stay {x : ℝ} (hx : 0 < x) (h : ∀ κ, lamU A κ x = 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (AtDistance x) (startAt false x) (initial_startAt false hx)
    ⟨0, x, false, false, false, 0, 0, x, x, hx.ne, by simp [abs_of_pos hx], rfl⟩ ?_
  rintro c ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hab, hd, rfl⟩ r
  have h0 : lamU A κ |b - a| = 0 := by rw [hd]; exact h κ
  have hl : lamU A κ |b - a| ≠ 1 / 2 := by rw [h0]; norm_num
  obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
  refine ⟨syncU A κ a b, ok, ?_, by fin_cases r <;> simp [syncU], frames_syncU κ a b hab⟩
  rw [hend]
  refine ⟨_, _, _, _, _, _, _, _, _, fsync_sep hab hl, ?_, rfl⟩
  rw [h0]
  simpa using hd

/-- **Convex moves.** Suppose every same-colour move stays on the segment
between the robot and the other robot (`0 ≤ λ ≤ 1`). If no colour that flips up
to `x` heads for the other robot's position at distance `x`, the algorithm
fails. -/
theorem no_rendezvous_of_convex
    (hconv : ∀ κ x, 0 < x → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (h1 : ∀ κ x, 0 < x → FlipZone A κ x → lamU A κ x ≠ 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  by_cases hK0 : ∃ κ x, 0 < x ∧ ncU A κ x = κ ∧ lamU A κ x = 0
  · obtain ⟨κ, x, hx, hk, h0⟩ := hK0
    exact no_rendezvous_of_endless_keep_run hx (fun h => h.lam_ne_zero hk h0)
  by_cases hS : ∃ x, 0 < x ∧ ∀ κ, lamU A κ x = 0
  · obtain ⟨x, hx, h⟩ := hS
    exact no_rendezvous_of_both_stay hx h
  push_neg at hK0 hS
  refine no_rendezvous_of_clear ?_
  intro f u V huV hZ
  have hpos : 0 < |u - V| := abs_pos.mpr (sub_ne_zero.mpr huV)
  refine ⟨h1 _ _ hpos hZ,
    fun w => ∃ t, 0 ≤ t ∧ t < 1 ∧ w = V + (u - V) * t ∧ (t = 0 → lamU A f |u - V| ≠ 0),
    ?_, ?_, ?_⟩
  · obtain ⟨hc0, hc1⟩ := hconv (!f) _ hpos
    refine ⟨lamU A (!f) |u - V|, hc0, lt_of_le_of_ne hc1 (h1 _ _ hpos hZ), rfl, ?_⟩
    intro ht hf0
    obtain ⟨κ, hκ⟩ := hS _ hpos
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
    have h3 : (u - V) * lamU A f |u - V| = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact huV (sub_eq_zero.1 h)
    · exact htz rfl h
  · rintro w ⟨t, ht0, ht1, rfl, -⟩ huw hk hl
    have hposw : 0 < |u - (V + (u - V) * t)| := abs_pos.mpr (sub_ne_zero.mpr huw)
    obtain ⟨hc0, hc1⟩ := hconv f _ hposw
    have hl0 : 0 < lamU A f |u - (V + (u - V) * t)| :=
      lt_of_le_of_ne hc0 (Ne.symm (hK0 f _ hposw hk))
    have hl1 : lamU A f |u - (V + (u - V) * t)| < 1 := lt_of_le_of_ne hc1 hl
    have ht1' : 0 < 1 - t := sub_pos.2 ht1
    refine ⟨t + (1 - t) * lamU A f |u - (V + (u - V) * t)|, by nlinarith [mul_pos ht1' hl0],
      by nlinarith [mul_pos ht1' (sub_pos.2 hl1)], by ring, fun h => ?_⟩
    exfalso
    nlinarith [mul_pos ht1' hl0]

end

end RegularLights
