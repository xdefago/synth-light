import RegularLights.Strategies

/-!
# Without reading a robot in flight

The main theorem with Looks that never read a moving robot: every Look sees the
other robot at its position `pos`, as if `ReadablePos` had no in-flight case.
Three of the four adversaries of `Strategies.lean` already read no robot in
flight. The fourth, the in-flight livelock, is replaced by the execution of
`proof/HAND_PROOF.md` §8 (Theorem 2 there, found for a rule table): write-window
turns in which the Looking robot always reads its own colour, so that only the
two same-colour entries of the algorithm are consulted, preceded by a single
move that stops short. Writing `w` for the idle robot, `u` for the frozen one
and `v` for its destination, a round of four turns maps `(u - w, v - w)` to
`-(1/2) (a + b, b)`: the ratio `a / b` grows by `1` per round, and the robots
never meet as long as it avoids `1, 0, -1, -2, …`.

Without a partial move the theorem fails: with rigid moves and no reading in
flight, the rule table `1112` whose co-located robots stay and keep their colours
solves rendezvous (`proof/noflight_check.py`, an exhaustive search; not in Lean).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-- Event `e` of robot `i` in configuration `c` reads no robot in flight: a Look
sees the other robot at its position. -/
def NoFlightEv (c : Config) (i : Fin 2) : Event → Prop
  | .look _ p _ _ => p = (c (other i)).pos
  | _ => True

/-- An execution none of whose Looks reads a robot in flight. -/
def Execution.NoFlight {δ : ℝ} {A : Algorithm} (E : Execution δ A) : Prop :=
  ∀ n, NoFlightEv (E.cfg n) (E.rob n) (E.ev n)

/-- `A` solves rendezvous without reading a robot in flight: every fair execution
from an initial configuration in which no Look reads a robot in flight reaches a
gathered configuration. This is weaker than `SolvesRendezvous`. -/
def SolvesRendezvousNF (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ E : Execution δ A, Initial (E.cfg 0) → E.Fair → E.NoFlight → ∃ n, Gathered (E.cfg n)

lemma SolvesRendezvous.noFlight (h : SolvesRendezvous δ A) : SolvesRendezvousNF δ A :=
  fun E h0 hf _ => h E h0 hf

/-- No Look of the segment reads a robot in flight. -/
def SegNF (A : Algorithm) : Config → Seg → Prop
  | _, [] => True
  | c, (i, e) :: l => NoFlightEv c i e ∧ SegNF A (exec A c i e) l

@[simp] lemma SegNF_nil (c : Config) : SegNF A c [] := trivial

@[simp] lemma SegNF_cons (c : Config) (i : Fin 2) (e : Event) (l : Seg) :
    SegNF A c ((i, e) :: l) ↔ NoFlightEv c i e ∧ SegNF A (exec A c i e) l := Iff.rfl

lemma SegNF_append (c : Config) (l₁ l₂ : Seg) :
    SegNF A c (l₁ ++ l₂) ↔ SegNF A c l₁ ∧ SegNF A (segEnd A c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons x l ih =>
    obtain ⟨i, e⟩ := x
    simp only [List.cons_append, SegNF_cons, segEnd_cons, ih]
    tauto

@[simp] lemma noFlightEv_stdLook (c : Config) (i : Fin 2) (γ : Colour) (p q : ℝ) :
    NoFlightEv c i (stdLook γ p q) ↔ p = (c (other i)).pos := Iff.rfl
@[simp] lemma noFlightEv_bw (c : Config) (i : Fin 2) : NoFlightEv c i .bw := trivial
@[simp] lemma noFlightEv_ew (c : Config) (i : Fin 2) : NoFlightEv c i .ew := trivial
@[simp] lemma noFlightEv_bm (c : Config) (i : Fin 2) (ℓ : ℝ) : NoFlightEv c i (.bm ℓ) :=
  trivial
@[simp] lemma noFlightEv_em (c : Config) (i : Fin 2) : NoFlightEv c i .em := trivial

attribute [segsimp] SegNF_cons SegNF_nil noFlightEv_stdLook noFlightEv_bw noFlightEv_ew
  noFlightEv_bm noFlightEv_em

/-! ## The run lemma, keeping track of the Looks -/

section constructionNF

variable (δ A)
variable (I : Config → Prop) (hstep : ∀ c, I c → ∃ l, Round δ A I c l ∧ SegNF A c l)

open Classical in
/-- The adversary's choice of the next round. -/
noncomputable def nextRoundNF (c : Config) : Seg :=
  if h : I c then Classical.choose (hstep c h) else []

lemma nextRoundNF_spec {c : Config} (h : I c) :
    Round δ A I c (nextRoundNF δ A I hstep c) ∧ SegNF A c (nextRoundNF δ A I hstep c) := by
  unfold nextRoundNF
  rw [dif_pos h]
  exact Classical.choose_spec (hstep c h)

/-- The events still to perform. -/
noncomputable def curNF (σ : Config × Seg) : Seg :=
  if σ.2 = [] then nextRoundNF δ A I hstep σ.1 else σ.2

/-- Perform the next event. -/
noncomputable def advNF (σ : Config × Seg) : Config × Seg :=
  match curNF δ A I hstep σ with
  | [] => σ
  | (i, e) :: l => (exec A σ.1 i e, l)

/-- The next event. -/
noncomputable def labNF (σ : Config × Seg) : Fin 2 × Event :=
  (curNF δ A I hstep σ).headD (0, .em)

/-- The invariant of the construction. -/
def InvNF (σ : Config × Seg) : Prop :=
  SegOK δ A σ.1 σ.2 ∧ I (segEnd A σ.1 σ.2) ∧ ¬ Gathered σ.1 ∧ SegNF A σ.1 σ.2

variable {δ A I hstep}

lemma curNF_spec {σ : Config × Seg} (h : InvNF δ A I σ) :
    curNF δ A I hstep σ ≠ [] ∧ SegOK δ A σ.1 (curNF δ A I hstep σ) ∧
      I (segEnd A σ.1 (curNF δ A I hstep σ)) ∧ SegNF A σ.1 (curNF δ A I hstep σ) := by
  unfold curNF
  split_ifs with h2
  · have hI : I σ.1 := by simpa [h2] using h.2.1
    obtain ⟨⟨hok, hend, hmem, -⟩, hP⟩ := nextRoundNF_spec δ A I hstep hI
    exact ⟨List.ne_nil_of_mem hmem, hok, hend, hP⟩
  · exact ⟨h2, h.1, h.2.1, h.2.2.2⟩

lemma curNF_of_ne_nil {σ : Config × Seg} (h : σ.2 ≠ []) : curNF δ A I hstep σ = σ.2 := by
  unfold curNF; rw [if_neg h]

lemma advNF_snd_of_ne_nil {σ : Config × Seg} (h : σ.2 ≠ []) :
    (advNF δ A I hstep σ).2 = σ.2.tail := by
  unfold advNF
  rw [curNF_of_ne_nil h]
  obtain ⟨σ1, σ2⟩ := σ
  cases σ2 with
  | nil => exact absurd rfl h
  | cons x l => obtain ⟨i, e⟩ := x; rfl

lemma advNF_step {σ : Config × Seg} (h : InvNF δ A I σ) :
    InvNF δ A I (advNF δ A I hstep σ) ∧
      Step δ A σ.1 (labNF δ A I hstep σ).1 (labNF δ A I hstep σ).2 (advNF δ A I hstep σ).1 ∧
      NoFlightEv σ.1 (labNF δ A I hstep σ).1 (labNF δ A I hstep σ).2 := by
  obtain ⟨hne, hok, hend, hP⟩ := curNF_spec (hstep := hstep) h
  unfold advNF labNF
  revert hne hok hend hP
  generalize curNF δ A I hstep σ = L
  intro hne hok hend hP
  cases L with
  | nil => exact absurd rfl hne
  | cons x l =>
    obtain ⟨i, e⟩ := x
    simp only [SegOK_cons, segEnd_cons, SegNF_cons] at hok hend hP
    exact ⟨⟨hok.2.2, hend, hok.2.1, hP.2⟩, ⟨hok.1, rfl⟩, hP.1⟩

lemma iterateNF_inv {σ : Config × Seg} (h : InvNF δ A I σ) (n : ℕ) :
    InvNF δ A I ((advNF δ A I hstep)^[n] σ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advNF_step ih).1

lemma iterateNF_drop (σ : Config × Seg) :
    ∀ k ≤ σ.2.length, ((advNF δ A I hstep)^[k] σ).2 = σ.2.drop k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', advNF_snd_of_ne_nil, ih (by omega), List.tail_drop]
    rw [ih (by omega)]
    intro hnil
    have := congrArg List.length hnil
    simp at this
    omega

lemma labNF_boundary {τ : Config × Seg} (k : ℕ)
    (hk : k < (curNF δ A I hstep τ).length) :
    labNF δ A I hstep ((advNF δ A I hstep)^[k] τ) = (curNF δ A I hstep τ)[k] := by
  cases k with
  | zero => exact headD_eq_getElem hk
  | succ k =>
    have hne : curNF δ A I hstep τ ≠ [] := by
      intro h; simp [h] at hk
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
    have h1 : (advNF δ A I hstep τ).2 = l := by
      unfold advNF
      rw [hxl]
    have hk' : k < l.length := by
      rw [hxl] at hk; simpa using hk
    have h2 := iterateNF_drop (hstep := hstep) (advNF δ A I hstep τ) k (by rw [h1]; omega)
    rw [h1] at h2
    rw [Function.iterate_succ_apply]
    have hne2 : ((advNF δ A I hstep)^[k] (advNF δ A I hstep τ)).2 ≠ [] := by
      rw [h2]; intro h; have := congrArg List.length h; simp at this; omega
    unfold labNF
    rw [curNF_of_ne_nil hne2, h2, List.headD_eq_head?, List.head?_drop]
    simp only [hxl, List.getElem_cons_succ, List.getElem?_eq_getElem hk', Option.getD_some]

end constructionNF

/-- **Run lemma without reading in flight.** As `exists_execution_of_rounds`,
with prefix and rounds that read no robot in flight. -/
theorem exists_execution_of_roundsNF (I : Config → Prop) (c₀ : Config) (pre : Seg)
    (h₀ : ¬ Gathered c₀) (hpre : SegOK δ A c₀ pre) (hpreNF : SegNF A c₀ pre)
    (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∃ l, Round δ A I c l ∧ SegNF A c l) :
    ∃ E : Execution δ A, E.cfg 0 = c₀ ∧ E.Fair ∧ (∀ n, ¬ Gathered (E.cfg n)) ∧ E.NoFlight := by
  let σ : ℕ → Config × Seg := fun n => (advNF δ A I hstep)^[n] (c₀, pre)
  have hinv0 : InvNF δ A I (c₀, pre) := ⟨hpre, hI, h₀, hpreNF⟩
  have hinv : ∀ n, InvNF δ A I (σ n) := fun n => iterateNF_inv hinv0 n
  let E : Execution δ A :=
    { cfg := fun n => (σ n).1
      rob := fun n => (labNF δ A I hstep (σ n)).1
      ev := fun n => (labNF δ A I hstep (σ n)).2
      step := fun n => by
        have := (advNF_step (hstep := hstep) (hinv n)).2.1
        simpa [σ, Function.iterate_succ_apply'] using this }
  have hfair : E.Fair := by
    intro j N
    have hb : (σ (N + (σ N).2.length)).2 = [] := by
      have := iterateNF_drop (hstep := hstep) (σ N) (σ N).2.length le_rfl
      simp only [σ] at this ⊢
      rw [Nat.add_comm, Function.iterate_add_apply, this, List.drop_length]
    have hτ := hinv (N + (σ N).2.length)
    have hI' : I (σ (N + (σ N).2.length)).1 := by
      have := hτ.2.1; rw [hb] at this; exact this
    have hround := (nextRoundNF_spec δ A I hstep hI').1
    have hcur : curNF δ A I hstep (σ (N + (σ N).2.length)) =
        nextRoundNF δ A I hstep (σ (N + (σ N).2.length)).1 := by
      unfold curNF; rw [if_pos hb]
    have hmem : (j, Event.em) ∈ curNF δ A I hstep (σ (N + (σ N).2.length)) := by
      rw [hcur]
      fin_cases j
      · exact hround.2.2.1
      · exact hround.2.2.2
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    refine ⟨N + (σ N).2.length + k, by omega, ?_⟩
    have hσ : σ (N + (σ N).2.length + k) =
        (advNF δ A I hstep)^[k] (σ (N + (σ N).2.length)) := by
      simp only [σ]
      rw [Nat.add_comm (N + _) k, Function.iterate_add_apply]
    have := labNF_boundary (hstep := hstep) k hk
    simp only [E, hσ, this, hkeq, and_self]
  exact ⟨E, rfl, hfair, fun n => (hinv n).2.2.1,
    fun n => (advNF_step (hstep := hstep) (hinv n)).2.2⟩

theorem not_solvesNF_of_rounds (I : Config → Prop) (c₀ : Config) (pre : Seg)
    (h₀ : Initial c₀) (hpre : SegOK δ A c₀ pre) (hpreNF : SegNF A c₀ pre)
    (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∃ l, Round δ A I c l ∧ SegNF A c l) :
    ¬ SolvesRendezvousNF δ A := by
  intro hsolve
  obtain ⟨E, h0, hfair, hng, hnf⟩ :=
    exists_execution_of_roundsNF I c₀ pre (not_gathered_of_initial h₀) hpre hpreNF hI hstep
  obtain ⟨n, hn⟩ := hsolve E (by rw [h0]; exact h₀) hfair hnf
  exact hng n hn

/-! ## Synchronous and sequential rounds read no robot in flight -/

lemma fsync_nf (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b) :
    SegNF A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (fsyncSeg A κ a b) := by
  have hba : b ≠ a := hab.symm
  simp only [segsimp, fsyncSeg, hab, hba]

theorem not_solvesNF_fsync (S : Colour → Prop) (κ₀ : Colour) (h₀ : S κ₀)
    (hS : ∀ κ, S κ → lam A κ ≠ 1 / 2 ∧ S (nc A κ)) : ¬ SolvesRendezvousNF δ A := by
  refine not_solvesNF_of_rounds (BothIdle S) (start κ₀) [] (initial_start κ₀) trivial trivial
    (bothIdle_start h₀) ?_
  rintro c ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hSκ, hab, rfl⟩
  obtain ⟨hl, hSn⟩ := hS κ hSκ
  obtain ⟨hok, hend⟩ := fsync_round (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
  refine ⟨fsyncSeg A κ a b, ⟨hok, ?_, by simp [fsyncSeg], by simp [fsyncSeg]⟩,
    fsync_nf κ n0 n1 a b d0 l0 d1 l1 hab⟩
  rw [hend]
  exact ⟨_, _, nc A κ, _, _, _, _, _, _, hSn, fsync_sep hab hl, rfl⟩

lemma seq_nf (κ n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b) (hl : lam A κ ≠ 1) :
    SegNF A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (seqSeg A κ a b) := by
  have hba : b ≠ a := hab.symm
  obtain ⟨h1, -⟩ := seq_sep hab hl
  simp only [segsimp, seqSeg, hba, h1]

theorem not_solvesNF_seq (κ : Colour) (hn : nc A κ = κ) (hl : lam A κ ≠ 1) :
    ¬ SolvesRendezvousNF δ A := by
  refine not_solvesNF_of_rounds (BothIdle (· = κ)) (start κ) [] (initial_start κ) trivial trivial
    (bothIdle_start rfl) ?_
  rintro c ⟨a, b, κ', n0, n1, d0, l0, d1, l1, rfl, hab, rfl⟩
  obtain ⟨hok, hend⟩ := seq_round (δ := δ) (A := A) κ' n0 n1 a b d0 l0 d1 l1 hab hn hl
  refine ⟨seqSeg A κ' a b, ⟨hok, ?_, by simp [seqSeg], by simp [seqSeg]⟩,
    seq_nf κ' n0 n1 a b d0 l0 d1 l1 hab hl⟩
  rw [hend]
  exact ⟨_, _, κ', _, _, _, _, _, _, rfl, (seq_sep hab hl).2, rfl⟩

/-! ## The write window reads no robot in flight -/

lemma cycle_nf (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w) :
    SegNF A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩)
      (cycleSeg A (other i) κ u w) := by
  simp only [segsimp, cycleSeg, huw]

lemma final_nf (i : Fin 2) (u v w : ℝ) (κP κ nQ : Colour) (lP dQ lQ : ℝ) (huw : u ≠ w) :
    SegNF A (cfg2 i ⟨u, κP, .ew, !κP, v, lP⟩ ⟨w, κ, .look, nQ, dQ, lQ⟩) (finalSeg i κ u v w) := by
  simp only [segsimp, finalSeg, huw]

lemma turnNF (hflip : ∀ κ, nc A κ = !κ) (hl1 : ∀ κ, lam A κ ≠ 1)
    (hl0 : ∀ κ, lam A κ = 0 → lam A (!κ) ≠ 0) (i : Fin 2) (c : Config) (hc : Frozen i c) :
    ∃ l : Seg, SegOK δ A c l ∧ SegNF A c l ∧ Frozen (other i) (segEnd A c l) ∧
      (i, Event.em) ∈ l := by
  obtain ⟨u, v, w, κP, κ, nQ, lP, dQ, lQ, huw, rfl⟩ := hc
  by_cases hvw : v = w
  · subst hvw
    have hu1 := window_sep huw (hl1 κ)
    obtain ⟨ok1, end1⟩ := cycle_ok (δ := δ) (A := A) i u v v κP κ nQ lP dQ lQ huw (hl1 κ)
    have nf1 := cycle_nf (A := A) i u v v κP κ nQ lP dQ lQ huw
    by_cases hz : lam A κ = 0
    · have hz' : lam A (nc A κ) ≠ 0 := by rw [hflip]; exact hl0 κ hz
      have hu2 := window_sep hu1 (hl1 (nc A κ))
      obtain ⟨ok2, end2⟩ := cycle_ok (δ := δ) (A := A) i u v (v + (u - v) * lam A κ) κP
        (nc A κ) (nc A κ) lP (v + (u - v) * lam A κ) (v + (u - v) * lam A κ) hu1 (hl1 (nc A κ))
      have nf2 := cycle_nf (A := A) i u v (v + (u - v) * lam A κ) κP
        (nc A κ) (nc A κ) lP (v + (u - v) * lam A κ) (v + (u - v) * lam A κ) hu1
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
      have nf3 := final_nf (A := A) i u v w2 κP (nc A (nc A κ)) (nc A (nc A κ)) lP w2 w2 hu2
      refine ⟨cycleSeg A (other i) κ u v ++ cycleSeg A (other i) (nc A κ) u
          (v + (u - v) * lam A κ) ++ finalSeg i (nc A (nc A κ)) u v w2, ?_, ?_, ?_, ?_⟩
      · rw [SegOK_append, SegOK_append, segEnd_append, end1, end2]
        exact ⟨⟨ok1, ok2⟩, ok3⟩
      · rw [SegNF_append, SegNF_append, segEnd_append, end1, end2]
        exact ⟨⟨nf1, nf2⟩, nf3⟩
      · rw [segEnd_append, segEnd_append, end1, end2, end3]
        exact frozen_of_final hflip i v w2 _ _ κP _ hv2
      · simp [finalSeg]
    · have hv1 : v ≠ v + (u - v) * lam A κ := by
        intro h
        have h3 : (u - v) * lam A κ = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact huw (by linarith)
        · exact hz h
      obtain ⟨ok2, end2⟩ := final_ok (δ := δ) (A := A) i u v (v + (u - v) * lam A κ) κP
        (nc A κ) (nc A κ) lP (v + (u - v) * lam A κ) (v + (u - v) * lam A κ) hu1 hv1
      have nf2 := final_nf (A := A) i u v (v + (u - v) * lam A κ) κP
        (nc A κ) (nc A κ) lP (v + (u - v) * lam A κ) (v + (u - v) * lam A κ) hu1
      refine ⟨cycleSeg A (other i) κ u v ++ finalSeg i (nc A κ) u v (v + (u - v) * lam A κ),
        ?_, ?_, ?_, ?_⟩
      · rw [SegOK_append, end1]
        exact ⟨ok1, ok2⟩
      · rw [SegNF_append, end1]
        exact ⟨nf1, nf2⟩
      · rw [segEnd_append, end1, end2]
        exact frozen_of_final hflip i v _ _ _ κP _ hv1
      · simp [finalSeg]
  · obtain ⟨ok, hend⟩ := final_ok (δ := δ) (A := A) i u v w κP κ nQ lP dQ lQ huw hvw
    refine ⟨finalSeg i κ u v w, ok, final_nf i u v w κP κ nQ lP dQ lQ huw, ?_, by simp [finalSeg]⟩
    rw [hend]
    exact frozen_of_final hflip i v w _ _ κP κ hvw

theorem not_solvesNF_window (hflip : ∀ κ, nc A κ = !κ) (hl1 : ∀ κ, lam A κ ≠ 1)
    (hl0 : ∀ κ, lam A κ = 0 → lam A (!κ) ≠ 0) : ¬ SolvesRendezvousNF δ A := by
  have hpre : SegOK δ A (start false) [(0, stdLook false 1 0), (0, .bw)] := by
    simp only [segsimp, start, zero_ne_one, one_ne_zero]
  have hpreNF : SegNF A (start false) [(0, stdLook false 1 0), (0, .bw)] := by
    simp only [segsimp, start, one_ne_zero]
  refine not_solvesNF_of_rounds (Frozen 0) (start false) [(0, stdLook false 1 0), (0, .bw)]
    (initial_start false) hpre hpreNF ?_ ?_
  · simp only [segsimp, start, one_ne_zero]
    exact ⟨0, 0 + (1 - 0) * lam A false, 1, false, false, false, 0, 1, 1, zero_ne_one,
      by rw [hflip]⟩
  · intro c hc
    obtain ⟨l1, ok1, nf1, fz1, m1⟩ := turnNF (δ := δ) hflip hl1 hl0 0 c hc
    obtain ⟨l2, ok2, nf2, fz2, m2⟩ := turnNF (δ := δ) hflip hl1 hl0 1 _ (by simpa using fz1)
    refine ⟨l1 ++ l2, ⟨(SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ?_, List.mem_append_left _ m1,
      List.mem_append_right _ m2⟩, (SegNF_append _ _ _).2 ⟨nf1, nf2⟩⟩
    rw [segEnd_append]
    simpa using fz2

/-! ## Case 4 without reading in flight: write-window turns and one partial move -/

/-- The ratio condition: `b ≠ 0` and `a / b` avoids `1, 0, -1, -2, …`. -/
def BlindCond (a b : ℝ) : Prop := b ≠ 0 ∧ ∀ k : ℕ, a + k * b ≠ b

/-- Robot `0` is idle with colour `o` at `w`; robot `1` is frozen at `u`, inside a
window that writes `o` over `h`, owing a move to `v`. -/
def Blind (o h : Colour) (c : Config) : Prop :=
  ∃ (w u v : ℝ) (n0 : Colour) (d0 l0 l1 : ℝ), BlindCond (u - w) (v - w) ∧
    c = cfg2 0 ⟨w, o, .look, n0, d0, l0⟩ ⟨u, h, .ew, o, v, l1⟩

/-- Four write-window turns. In each, the idle robot Looks at the frozen one,
reading its own colour, and freezes in turn; the frozen robot then completes
its move. -/
def blindSeg (o h : Colour) (u v w : ℝ) : Seg :=
  [(0, stdLook o u w), (0, .bw), (1, .ew), (1, .bm v), (1, .em),
   (1, stdLook o w v), (1, .bw), (0, .ew), (0, .bm u), (0, .em),
   (0, stdLook h v u), (0, .bw), (1, .ew), (1, .bm w), (1, .em),
   (1, stdLook h u w), (1, .bw), (0, .ew), (0, .bm (u + (v - u) * (1 / 2))), (0, .em)]

lemma blind_round (o h n0 : Colour) (w u v d0 l0 l1 : ℝ) (hu : u ≠ w) (hv : v ≠ w)
    (huv : u ≠ v) (hm : u + (v - u) * (1 / 2) ≠ w)
    (hno : nc A o = h) (hnh : nc A h = o) (hlo : lam A o = 1) (hlh : lam A h = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨w, o, .look, n0, d0, l0⟩ ⟨u, h, .ew, o, v, l1⟩) (blindSeg o h u v w) ∧
    SegNF A (cfg2 0 ⟨w, o, .look, n0, d0, l0⟩ ⟨u, h, .ew, o, v, l1⟩) (blindSeg o h u v w) ∧
    segEnd A (cfg2 0 ⟨w, o, .look, n0, d0, l0⟩ ⟨u, h, .ew, o, v, l1⟩) (blindSeg o h u v w) =
      cfg2 0 ⟨u + (v - u) * (1 / 2), o, .look, o, u + (v - u) * (1 / 2), u + (v - u) * (1 / 2)⟩
        ⟨w, h, .ew, o, w + (u - w) * (1 / 2), w⟩ := by
  have hu' : w ≠ u := hu.symm
  have hv' : w ≠ v := hv.symm
  have huv' : v ≠ u := huv.symm
  have hd1 : w + (u - w) * 1 = u := by ring
  have hd2 : v + (w - v) * 1 = w := by ring
  simp only [segsimp, blindSeg, hu, hv, huv, hm, hu', hv', huv', hno, hnh, hlo, hlh, hd1, hd2]

lemma blindCond_step {w u v : ℝ} (h : BlindCond (u - w) (v - w)) :
    BlindCond (w - (u + (v - u) * (1 / 2))) (w + (u - w) * (1 / 2) - (u + (v - u) * (1 / 2))) := by
  obtain ⟨hb, hk⟩ := h
  refine ⟨fun h0 => hb (by linarith), fun k hk' => hk (k + 1) ?_⟩
  push_cast
  linear_combination (-2 : ℝ) * hk'

theorem not_solvesNF_blind (o h : Colour) (hno : nc A o = h) (hnh : nc A h = o)
    (hlo : lam A o = 1) (hlh : lam A h = 1 / 2) : ¬ SolvesRendezvousNF δ A := by
  set m := max δ 1 with hmdef
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδm : δ ≤ m := le_max_left _ _
  have h40 : (0 : ℝ) ≠ 4 * m := by intro h; linarith
  have h40' : (4 : ℝ) * m ≠ 0 := fun h => h40 h.symm
  have hm4 : m ≠ 4 * m := by intro h; linarith
  have hd : 0 + (4 * m - 0) * (1 / 2) = 2 * m := by ring
  have hmin : min 0 (2 * m) ≤ m := min_le_iff.2 (Or.inl hm0.le)
  have hmax : m ≤ max 0 (2 * m) := le_max_iff.2 (Or.inr (by linarith))
  have hδ' : min δ |2 * m - 0| ≤ |m - 0| := by
    rw [sub_zero, sub_zero, abs_of_pos hm0]
    exact min_le_iff.2 (Or.inl hδm)
  let c₀ : Config := cfg2 0 ⟨0, h, .look, h, 0, 0⟩ ⟨4 * m, h, .look, h, 4 * m, 4 * m⟩
  let pre : Seg := [(0, stdLook h (4 * m) 0), (0, .bw), (1, stdLook h 0 (4 * m)), (1, .bw),
    (0, .ew), (0, .bm m), (0, .em)]
  have hinit : Initial c₀ := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [c₀]
    · simpa [c₀, cfg2] using h40
  have hpre : SegOK δ A c₀ pre ∧ SegNF A c₀ pre ∧
      segEnd A c₀ pre = cfg2 0 ⟨m, o, .look, o, 2 * m, m⟩
        ⟨4 * m, h, .ew, o, 4 * m + (0 - 4 * m) * (1 / 2), 4 * m⟩ := by
    simp only [c₀, pre, segsimp, h40, h40', hm4, hnh, hlh, hd, hmin, hmax, hδ']
  refine not_solvesNF_of_rounds (Blind o h) c₀ pre hinit hpre.1 hpre.2.1 ?_ ?_
  · rw [hpre.2.2]
    refine ⟨m, 4 * m, 4 * m + (0 - 4 * m) * (1 / 2), o, 2 * m, m, 4 * m, ⟨?_, fun k hk => ?_⟩, rfl⟩
    · intro h0; linarith
    · have : ((k : ℝ) + 2) * m = 0 := by linear_combination hk
      rcases mul_eq_zero.1 this with h1 | h1
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      · linarith
  · rintro c ⟨w, u, v, n0, d0, l0, l1, hc, rfl⟩
    obtain ⟨hb, hk⟩ := hc
    have hu : u ≠ w := fun h1 => hk 1 (by rw [h1]; push_cast; ring)
    have hv : v ≠ w := fun h1 => hb (by rw [h1]; ring)
    have huv : u ≠ v := fun h1 => hk 0 (by rw [h1]; push_cast; ring)
    have hm : u + (v - u) * (1 / 2) ≠ w := by
      intro h1
      apply hk 2
      push_cast
      linear_combination 2 * h1
    obtain ⟨ok, nf, hend⟩ := blind_round (δ := δ) (A := A) o h n0 w u v d0 l0 l1 hu hv huv hm
      hno hnh hlo hlh
    refine ⟨blindSeg o h u v w, ⟨ok, ?_, by simp [blindSeg], by simp [blindSeg]⟩, nf⟩
    rw [hend]
    exact ⟨_, _, _, o, _, _, _, blindCond_step ⟨hb, hk⟩, rfl⟩

/-! ## The main theorem without reading in flight -/

/-- **No two-colour algorithm solves rendezvous, even if no Look may read a
robot in flight.** The executions are those of `no_two_colour_algorithm`, except
in case 4, where one move stops short. -/
theorem no_two_colour_algorithm_noFlight (δ : ℝ) (A : Algorithm) :
    ¬ SolvesRendezvousNF δ A := by
  by_cases hNF : ∃ κ, nc A κ = κ
  · obtain ⟨κ, hκ⟩ := hNF
    by_cases h1 : lam A κ = 1
    · refine not_solvesNF_fsync (fun κ' => κ' = κ) κ rfl ?_
      rintro κ' rfl
      exact ⟨by rw [h1]; norm_num, hκ⟩
    · exact not_solvesNF_seq κ hκ h1
  · push_neg at hNF
    have hflip : ∀ κ, nc A κ = !κ := by
      intro κ
      have := hNF κ
      cases h : nc A κ <;> cases κ <;> simp_all
    by_cases hH : ∃ κ, lam A κ = 1 / 2
    · obtain ⟨κ, hκ⟩ := hH
      by_cases hO : lam A (!κ) = 1
      · exact not_solvesNF_blind (!κ) κ (by rw [hflip, Bool.not_not]) (hflip κ) hO hκ
      · refine not_solvesNF_window hflip ?_ ?_
        · intro κ'
          rcases Bool.eq_or_eq_not κ' κ with rfl | rfl
          · rw [hκ]; norm_num
          · exact hO
        · intro κ' h0
          rcases Bool.eq_or_eq_not κ' κ with rfl | rfl
          · rw [hκ] at h0; norm_num at h0
          · rw [Bool.not_not, hκ]; norm_num
    · push_neg at hH
      exact not_solvesNF_fsync (fun _ => True) false trivial (fun κ _ => ⟨hH κ, trivial⟩)

end

end RegularLights
