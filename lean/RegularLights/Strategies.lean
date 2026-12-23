import RegularLights.Basic

/-!
# Four adversaries

Every adversary here performs only standard Looks (`Basic.lean`), never lets a
robot Look while it stands where it sees the other robot, and lets every robot
read *its own colour* off the other robot — truthfully, or because the other
robot is inside a colour-flipping write window. So only the two same-colour
entries `nc A κ` and `lam A κ` of the algorithm are ever consulted.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-- The initial configuration used by every adversary: both robots idle with
colour `κ`, at `0` and `1`. -/
def start (κ : Colour) : Config := cfg2 0 ⟨0, κ, .look, κ, 0, 0⟩ ⟨1, κ, .look, κ, 1, 1⟩

lemma initial_start (κ : Colour) : Initial (start κ) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [start, cfg2]
  · simp [start, cfg2]

/-- Both robots idle at distinct points, with a common colour satisfying `S`. -/
def BothIdle (S : Colour → Prop) (c : Config) : Prop :=
  ∃ (a b : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), S κ ∧ a ≠ b ∧
    c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

lemma bothIdle_start {S : Colour → Prop} {κ : Colour} (h : S κ) : BothIdle S (start κ) :=
  ⟨0, 1, κ, κ, κ, 0, 0, 1, 1, h, zero_ne_one, rfl⟩

/-! ## Adversary 1: synchronous rounds

Both robots Look at the same instant, then both move. They head for the
points `λ` of the way towards each other, so the gap is multiplied by
`1 - 2λ`: this never gathers unless `λ = 1/2`. -/

/-- One synchronous round from `a` and `b`. -/
def fsyncSeg (A : Algorithm) (κ : Colour) (a b : ℝ) : Seg :=
  [(0, stdLook κ b a), (1, stdLook κ a b), (0, .bw), (0, .ew), (0, .bm (a + (b - a) * lam A κ)),
   (0, .em), (1, .bw), (1, .ew), (1, .bm (b + (a - b) * lam A κ)), (1, .em)]

lemma fsync_sep {a b lam : ℝ} (hab : a ≠ b) (hl : lam ≠ 1 / 2) :
    a + (b - a) * lam ≠ b + (a - b) * lam := by
  intro h
  have h3 : (b - a) * (1 - 2 * lam) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact hab (by linarith)
  · exact hl (by linarith)

lemma fsync_round (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hl : lam A κ ≠ 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (fsyncSeg A κ a b) ∧
    segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (fsyncSeg A κ a b) =
      cfg2 0 ⟨a + (b - a) * lam A κ, nc A κ, .look, nc A κ, a + (b - a) * lam A κ,
          a + (b - a) * lam A κ⟩
        ⟨b + (a - b) * lam A κ, nc A κ, .look, nc A κ, b + (a - b) * lam A κ,
          b + (a - b) * lam A κ⟩ := by
  have hba : b ≠ a := hab.symm
  have h1 : ¬(a + (b - a) * lam A κ = b ∧ b + (a - b) * lam A κ = a + (b - a) * lam A κ) := by
    rintro ⟨h1, h2⟩
    have h3 : (b - a) * (lam A κ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hab (by linarith)
    · have : lam A κ = 1 := by linarith
      rw [this] at h2
      exact hab (by linarith)
  have h2 := fsync_sep hab hl
  simp only [segsimp, fsyncSeg, hab, hba, h1, h2]

/-- If every colour in `S` has `λ ≠ 1/2` and `S` is closed under the colour
update, synchronous rounds from a common colour in `S` never gather. -/
theorem not_solves_fsync (S : Colour → Prop) (κ₀ : Colour) (h₀ : S κ₀)
    (hS : ∀ κ, S κ → lam A κ ≠ 1 / 2 ∧ S (nc A κ)) : ¬ SolvesRendezvous δ A := by
  refine not_solves_of_rounds (BothIdle S) (start κ₀) [] (initial_start κ₀) trivial
    (bothIdle_start h₀) ?_
  rintro c ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hSκ, hab, rfl⟩
  obtain ⟨hl, hSn⟩ := hS κ hSκ
  obtain ⟨hok, hend⟩ := fsync_round (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
  refine ⟨fsyncSeg A κ a b, hok, ?_, by simp [fsyncSeg], by simp [fsyncSeg]⟩
  rw [hend]
  exact ⟨_, _, nc A κ, _, _, _, _, _, _, hSn, fsync_sep hab hl, rfl⟩

/-! ## Adversary 2: sequential rounds

If a robot keeps its colour on reading its own colour, let the robots complete
their cycles one after the other. Each Look is truthful and each move covers
the fraction `λ` of the gap, which shrinks by `(1 - λ)²` per round: this never
gathers unless `λ = 1`. -/

/-- One sequential round from `a` and `b`. -/
def seqSeg (A : Algorithm) (κ : Colour) (a b : ℝ) : Seg :=
  [(0, stdLook κ b a), (0, .bw), (0, .ew), (0, .bm (a + (b - a) * lam A κ)), (0, .em),
   (1, stdLook κ (a + (b - a) * lam A κ) b), (1, .bw), (1, .ew),
   (1, .bm (b + (a + (b - a) * lam A κ - b) * lam A κ)), (1, .em)]

lemma seq_sep {a b lam : ℝ} (hab : a ≠ b) (hl : lam ≠ 1) :
    a + (b - a) * lam ≠ b ∧ a + (b - a) * lam ≠ b + (a + (b - a) * lam - b) * lam := by
  have h1 : a + (b - a) * lam ≠ b := by
    intro h
    have h3 : (b - a) * (lam - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hab (by linarith)
    · exact hl (by linarith)
  refine ⟨h1, fun h => ?_⟩
  have h3 : (a + (b - a) * lam - b) * (1 - lam) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact h1 (by linarith)
  · exact hl (by linarith)

lemma seq_round (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hn : nc A κ = κ) (hl : lam A κ ≠ 1) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (seqSeg A κ a b) ∧
    segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (seqSeg A κ a b) =
      cfg2 0 ⟨a + (b - a) * lam A κ, κ, .look, κ, a + (b - a) * lam A κ,
          a + (b - a) * lam A κ⟩
        ⟨b + (a + (b - a) * lam A κ - b) * lam A κ, κ, .look, κ,
          b + (a + (b - a) * lam A κ - b) * lam A κ,
          b + (a + (b - a) * lam A κ - b) * lam A κ⟩ := by
  have hba : b ≠ a := hab.symm
  obtain ⟨h1, h2⟩ := seq_sep hab hl
  have h2' := h2.symm
  simp only [segsimp, seqSeg, hab, hba, h1, h2, h2', hn]

theorem not_solves_seq (κ : Colour) (hn : nc A κ = κ) (hl : lam A κ ≠ 1) :
    ¬ SolvesRendezvous δ A := by
  refine not_solves_of_rounds (BothIdle (· = κ)) (start κ) [] (initial_start κ) trivial
    (bothIdle_start rfl) ?_
  rintro c ⟨a, b, κ', n0, n1, d0, l0, d1, l1, rfl, hab, rfl⟩
  obtain ⟨hok, hend⟩ := seq_round (δ := δ) (A := A) κ' n0 n1 a b d0 l0 d1 l1 hab hn hl
  refine ⟨seqSeg A κ' a b, hok, ?_, by simp [seqSeg], by simp [seqSeg]⟩
  rw [hend]
  exact ⟨_, _, κ', _, _, _, _, _, _, rfl, (seq_sep hab hl).2, rfl⟩

/-! ## Adversary 3: the in-flight livelock

For the shape `(h,h) ↦ (o, 1/2)`, `(o,o) ↦ (h, 1)`, the twenty-event period of
`proof/HAND_PROOF.md` §7: both robots of colour `o` swap; one of them, having
landed, catches the other in flight at the midpoint of its path and halves
towards it; the other then halves towards where the first now stands. The two
midpoints differ, and both robots end idle with colour `o`, the gap divided by
four. No colour is ever read inside a write window. -/

/-- One period from `a` and `b`. -/
def flightSeg (o h : Colour) (a b : ℝ) : Seg :=
  [(0, stdLook o b a), (1, stdLook o a b), (0, .bw), (0, .ew), (1, .bw), (1, .ew),
   (0, .bm b), (0, .em), (1, .bm a), (0, stdLook h ((a + b) / 2) b), (1, .em),
   (1, stdLook h b a), (0, .bw), (0, .ew), (0, .bm (b + ((a + b) / 2 - b) * (1 / 2))), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (a + (b - a) * (1 / 2))), (1, .em)]

lemma flight_round (o h n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hno : nc A o = h) (hnh : nc A h = o) (hlo : lam A o = 1) (hlh : lam A h = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, o, .look, n0, d0, l0⟩ ⟨b, o, .look, n1, d1, l1⟩) (flightSeg o h a b) ∧
    segEnd A (cfg2 0 ⟨a, o, .look, n0, d0, l0⟩ ⟨b, o, .look, n1, d1, l1⟩) (flightSeg o h a b) =
      cfg2 0 ⟨b + ((a + b) / 2 - b) * (1 / 2), o, .look, o, b + ((a + b) / 2 - b) * (1 / 2),
          b + ((a + b) / 2 - b) * (1 / 2)⟩
        ⟨a + (b - a) * (1 / 2), o, .look, o, a + (b - a) * (1 / 2), a + (b - a) * (1 / 2)⟩ := by
  have hba : b ≠ a := hab.symm
  have hmb : (a + b) / 2 ≠ b := fun h => hab (by linarith)
  have hmin : min b a ≤ (a + b) / 2 := by
    rcases le_total a b with h | h
    · exact min_le_iff.2 (Or.inr (by linarith))
    · exact min_le_iff.2 (Or.inl (by linarith))
  have hmax : (a + b) / 2 ≤ max b a := by
    rcases le_total a b with h | h
    · exact le_max_iff.2 (Or.inl (by linarith))
    · exact le_max_iff.2 (Or.inr (by linarith))
  have he0b : b + ((a + b) / 2 - b) * (1 / 2) ≠ b := fun h => hab (by linarith)
  have he0a : b + ((a + b) / 2 - b) * (1 / 2) ≠ a := fun h => hab (by linarith)
  have he01 : b + ((a + b) / 2 - b) * (1 / 2) ≠ a + (b - a) * (1 / 2) :=
    fun h => hab (by linarith)
  have hd0 : a + (b - a) * 1 = b := by ring
  have hd1 : b + (a - b) * 1 = a := by ring
  simp only [segsimp, flightSeg, hab, hba, hmb, hmin, hmax, he0b, he0a, he01, he01.symm,
    hno, hnh, hlo, hlh, hd0, hd1]

theorem not_solves_flight (o h : Colour) (hno : nc A o = h) (hnh : nc A h = o)
    (hlo : lam A o = 1) (hlh : lam A h = 1 / 2) : ¬ SolvesRendezvous δ A := by
  refine not_solves_of_rounds (BothIdle (· = o)) (start o) [] (initial_start o) trivial
    (bothIdle_start rfl) ?_
  rintro c ⟨a, b, κ', n0, n1, d0, l0, d1, l1, rfl, hab, rfl⟩
  obtain ⟨hok, hend⟩ :=
    flight_round (δ := δ) (A := A) κ' h n0 n1 a b d0 l0 d1 l1 hab hno hnh hlo hlh
  refine ⟨flightSeg κ' h a b, hok, ?_, by simp [flightSeg], by simp [flightSeg]⟩
  rw [hend]
  exact ⟨_, _, κ', _, _, _, _, _, _, rfl, fun h => hab (by linarith), rfl⟩

/-! ## Adversary 4: the write window

If every same-colour reading flips the colour, a robot that has just Looked is
inside a write window that flips its light, and while it is there its light
can be read as either colour. The adversary keeps one robot frozen in such a
window while the other Looks — always reading its own colour — and then lets
the frozen robot finish its move. Roles then exchange. The active robot may
first complete zero, one or two whole cycles towards the frozen one; it
chooses so that the frozen robot does not land on it. -/

/-- Robot `i` is frozen inside a flipping write window, owing a move to `v`;
the other robot is idle; they stand apart. -/
def Frozen (i : Fin 2) (c : Config) : Prop :=
  ∃ (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ), u ≠ w ∧
    c = cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩

/-- The active robot `j`, of colour `κ`, completes a whole cycle towards the
frozen robot at `u`. -/
def cycleSeg (A : Algorithm) (j : Fin 2) (κ : Colour) (u w : ℝ) : Seg :=
  [(j, stdLook κ u w), (j, .bw), (j, .ew), (j, .bm (w + (u - w) * lam A κ)), (j, .em)]

/-- The active robot Looks and enters its own write window; then the frozen
robot `i` completes its move to `v`. -/
def finalSeg (i : Fin 2) (κ : Colour) (u v w : ℝ) : Seg :=
  [(other i, stdLook κ u w), (other i, .bw), (i, .ew), (i, .bm v), (i, .em)]

lemma window_sep {u w lam : ℝ} (huw : u ≠ w) (hl : lam ≠ 1) : u ≠ w + (u - w) * lam := by
  intro h
  have h3 : (u - w) * (1 - lam) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact huw (by linarith)
  · exact hl (by linarith)

lemma cycle_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hl : lam A κ ≠ 1) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
        (cycleSeg A (other i) κ u w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (cycleSeg A (other i) κ u w) =
        cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩
          ⟨w + (u - w) * lam A κ, nc A κ, .look, nc A κ, w + (u - w) * lam A κ,
            w + (u - w) * lam A κ⟩ := by
  have h1 := window_sep huw hl
  have h1' := h1.symm
  simp only [segsimp, cycleSeg, huw, h1, h1']

lemma final_ok (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w)
    (hvw : v ≠ w) :
    SegOK δ A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalSeg i κ u v w) ∧
      segEnd A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
          (finalSeg i κ u v w) =
        cfg2 i ⟨v, !κP, .look, !κP, v, v⟩ ⟨w, κ, .ew, nc A κ, w + (u - w) * lam A κ, lQ⟩ := by
  simp only [segsimp, finalSeg, huw, hvw]

lemma frozen_of_final (hflip : ∀ κ, nc A κ = !κ) (i : Fin 2) (v w d lQ : ℝ) (κP κ : Colour)
    (hvw : v ≠ w) :
    Frozen (other i) (cfg2 i ⟨v, !κP, .look, !κP, v, v⟩ ⟨w, κ, .ew, nc A κ, d, lQ⟩) :=
  ⟨w, d, v, κ, !κP, !κP, lQ, v, v, hvw.symm, by rw [cfg2_swap, hflip]⟩

lemma turn (hflip : ∀ κ, nc A κ = !κ) (hl1 : ∀ κ, lam A κ ≠ 1)
    (hl0 : ∀ κ, lam A κ = 0 → lam A (!κ) ≠ 0) (i : Fin 2) (c : Config) (hc : Frozen i c) :
    ∃ l : Seg, SegOK δ A c l ∧ Frozen (other i) (segEnd A c l) ∧ (i, Event.em) ∈ l := by
  obtain ⟨u, v, w, κP, κ, nQ, lP, dQ, lQ, huw, rfl⟩ := hc
  by_cases hvw : v = w
  · subst hvw
    have hu1 := window_sep huw (hl1 κ)
    obtain ⟨ok1, end1⟩ := cycle_ok (δ := δ) (A := A) i u v v κP κ nQ lP dQ lQ huw (hl1 κ)
    by_cases hz : lam A κ = 0
    · -- two whole cycles: the first does not move, the second does
      have hz' : lam A (nc A κ) ≠ 0 := by rw [hflip]; exact hl0 κ hz
      have hu2 := window_sep hu1 (hl1 (nc A κ))
      obtain ⟨ok2, end2⟩ := cycle_ok (δ := δ) (A := A) i u v (v + (u - v) * lam A κ) κP
        (nc A κ) (nc A κ) lP (v + (u - v) * lam A κ) (v + (u - v) * lam A κ) hu1 (hl1 (nc A κ))
      have hv2 : v ≠ v + (u - v) * lam A κ + (u - (v + (u - v) * lam A κ)) * lam A (nc A κ) := by
        rw [hz]
        intro h
        have h3 : (u - v) * lam A (nc A κ) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact huw (by linarith)
        · exact hz' h
      set w2 := v + (u - v) * lam A κ + (u - (v + (u - v) * lam A κ)) * lam A (nc A κ)
      obtain ⟨ok3, end3⟩ := final_ok (δ := δ) (A := A) i u v w2 κP (nc A (nc A κ))
        (nc A (nc A κ)) lP w2 w2 hu2 hv2
      refine ⟨cycleSeg A (other i) κ u v ++ cycleSeg A (other i) (nc A κ) u
          (v + (u - v) * lam A κ) ++ finalSeg i (nc A (nc A κ)) u v w2, ?_, ?_, ?_⟩
      · rw [SegOK_append, SegOK_append, segEnd_append, end1, end2]
        exact ⟨⟨ok1, ok2⟩, ok3⟩
      · rw [segEnd_append, segEnd_append, end1, end2, end3]
        exact frozen_of_final hflip i v w2 _ _ κP _ hv2
      · simp [finalSeg]
    · -- one whole cycle
      have hv1 : v ≠ v + (u - v) * lam A κ := by
        intro h
        have h3 : (u - v) * lam A κ = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact huw (by linarith)
        · exact hz h
      obtain ⟨ok2, end2⟩ := final_ok (δ := δ) (A := A) i u v (v + (u - v) * lam A κ) κP
        (nc A κ) (nc A κ) lP (v + (u - v) * lam A κ) (v + (u - v) * lam A κ) hu1 hv1
      refine ⟨cycleSeg A (other i) κ u v ++ finalSeg i (nc A κ) u v (v + (u - v) * lam A κ),
        ?_, ?_, ?_⟩
      · rw [SegOK_append, end1]
        exact ⟨ok1, ok2⟩
      · rw [segEnd_append, end1, end2]
        exact frozen_of_final hflip i v _ _ _ κP _ hv1
      · simp [finalSeg]
  · -- no whole cycle
    obtain ⟨ok, hend⟩ := final_ok (δ := δ) (A := A) i u v w κP κ nQ lP dQ lQ huw hvw
    refine ⟨finalSeg i κ u v w, ok, ?_, by simp [finalSeg]⟩
    rw [hend]
    exact frozen_of_final hflip i v w _ _ κP κ hvw

theorem not_solves_window (hflip : ∀ κ, nc A κ = !κ) (hl1 : ∀ κ, lam A κ ≠ 1)
    (hl0 : ∀ κ, lam A κ = 0 → lam A (!κ) ≠ 0) : ¬ SolvesRendezvous δ A := by
  have hpre : SegOK δ A (start false) [(0, stdLook false 1 0), (0, .bw)] := by
    simp only [segsimp, start, zero_ne_one, one_ne_zero]
  refine not_solves_of_rounds (Frozen 0) (start false) [(0, stdLook false 1 0), (0, .bw)]
    (initial_start false) hpre ?_ ?_
  · simp only [segsimp, start, one_ne_zero]
    exact ⟨0, 0 + (1 - 0) * lam A false, 1, false, false, false, 0, 1, 1, zero_ne_one,
      by rw [hflip]⟩
  · intro c hc
    obtain ⟨l1, ok1, fz1, m1⟩ := turn (δ := δ) hflip hl1 hl0 0 c hc
    obtain ⟨l2, ok2, fz2, m2⟩ := turn (δ := δ) hflip hl1 hl0 1 _ (by simpa using fz1)
    refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ?_, List.mem_append_left _ m1,
      List.mem_append_right _ m2⟩
    rw [segEnd_append]
    simpa using fz2

end

end RegularLights
