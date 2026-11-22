import RegularLights.Model
import RegularLights.SimpAttr

/-!
# From finite segments to an infinite execution

The adversaries below are given as finite *segments* of events. This file
proves the one generic fact needed to turn them into infinite executions: if a
set `I` of configurations is reachable from an initial configuration, and from
every configuration in `I` some gather-free segment in which both robots
complete a cycle leads back into `I`, then the algorithm does not solve
rendezvous.
-/

namespace RegularLights

noncomputable section

/-- A finite list of events, each tagged with the robot performing it. -/
abbrev Seg := List (Fin 2 × Event)

variable {δ : ℝ} {A : Algorithm}

/-- Every event of the segment is enabled when it occurs, and no configuration
reached along it is gathered. -/
def SegOK (δ : ℝ) (A : Algorithm) : Config → Seg → Prop
  | _, [] => True
  | c, (i, e) :: l => Enabled δ c i e ∧ ¬ Gathered (exec A c i e) ∧ SegOK δ A (exec A c i e) l

/-- The configuration at the end of a segment. -/
def segEnd (A : Algorithm) : Config → Seg → Config
  | c, [] => c
  | c, (i, e) :: l => segEnd A (exec A c i e) l

@[simp] lemma SegOK_nil (c : Config) : SegOK δ A c [] := trivial

@[simp] lemma SegOK_cons (c : Config) (i : Fin 2) (e : Event) (l : Seg) :
    SegOK δ A c ((i, e) :: l) ↔
      Enabled δ c i e ∧ ¬ Gathered (exec A c i e) ∧ SegOK δ A (exec A c i e) l := Iff.rfl

@[simp] lemma segEnd_nil (c : Config) : segEnd A c [] = c := rfl

@[simp] lemma segEnd_cons (c : Config) (i : Fin 2) (e : Event) (l : Seg) :
    segEnd A c ((i, e) :: l) = segEnd A (exec A c i e) l := rfl

lemma SegOK_append (c : Config) (l₁ l₂ : Seg) :
    SegOK δ A c (l₁ ++ l₂) ↔ SegOK δ A c l₁ ∧ SegOK δ A (segEnd A c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons x l ih =>
    obtain ⟨i, e⟩ := x
    simp only [List.cons_append, SegOK_cons, segEnd_cons, ih]
    tauto

lemma segEnd_append (c : Config) (l₁ l₂ : Seg) :
    segEnd A c (l₁ ++ l₂) = segEnd A (segEnd A c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons x l ih => obtain ⟨i, e⟩ := x; exact ih _

/-- A segment that starts in `I`, is gather-free, gives both robots a complete
cycle and ends in `I`. -/
def Round (δ : ℝ) (A : Algorithm) (I : Config → Prop) (c : Config) (l : Seg) : Prop :=
  SegOK δ A c l ∧ I (segEnd A c l) ∧ (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l

lemma not_gathered_of_initial {c : Config} (h : Initial c) : ¬ Gathered c :=
  fun hg => h.2 hg.1

section construction

variable (δ A)
variable (I : Config → Prop) {P : Fin 2 × Event → Prop}
  (hstep : ∀ c, I c → ∃ l, Round δ A I c l ∧ ∀ x ∈ l, P x)

open Classical in
/-- The adversary's choice of the next round. -/
noncomputable def nextRound (c : Config) : Seg :=
  if h : I c then Classical.choose (hstep c h) else []

lemma nextRound_spec {c : Config} (h : I c) :
    Round δ A I c (nextRound δ A I hstep c) ∧ ∀ x ∈ nextRound δ A I hstep c, P x := by
  unfold nextRound
  rw [dif_pos h]
  exact Classical.choose_spec (hstep c h)

/-- The events still to perform: the rest of the current segment, or the next
round when the current segment is used up. -/
noncomputable def cur (σ : Config × Seg) : Seg :=
  if σ.2 = [] then nextRound δ A I hstep σ.1 else σ.2

/-- Perform the next event. -/
noncomputable def adv (σ : Config × Seg) : Config × Seg :=
  match cur δ A I hstep σ with
  | [] => σ
  | (i, e) :: l => (exec A σ.1 i e, l)

/-- The next event. -/
noncomputable def lab (σ : Config × Seg) : Fin 2 × Event :=
  (cur δ A I hstep σ).headD (0, .em)

variable (P) in
/-- The invariant of the construction. -/
def Inv (σ : Config × Seg) : Prop :=
  SegOK δ A σ.1 σ.2 ∧ I (segEnd A σ.1 σ.2) ∧ ¬ Gathered σ.1 ∧ ∀ x ∈ σ.2, P x

variable {δ A I hstep}

lemma cur_spec {σ : Config × Seg} (h : Inv δ A I P σ) :
    cur δ A I hstep σ ≠ [] ∧ SegOK δ A σ.1 (cur δ A I hstep σ) ∧
      I (segEnd A σ.1 (cur δ A I hstep σ)) ∧ ∀ x ∈ cur δ A I hstep σ, P x := by
  unfold cur
  split_ifs with h2
  · have hI : I σ.1 := by simpa [h2] using h.2.1
    obtain ⟨⟨hok, hend, hmem, -⟩, hP⟩ := nextRound_spec δ A I hstep hI
    exact ⟨List.ne_nil_of_mem hmem, hok, hend, hP⟩
  · exact ⟨h2, h.1, h.2.1, h.2.2.2⟩

lemma cur_of_ne_nil {σ : Config × Seg} (h : σ.2 ≠ []) : cur δ A I hstep σ = σ.2 := by
  unfold cur; rw [if_neg h]

lemma adv_snd_of_ne_nil {σ : Config × Seg} (h : σ.2 ≠ []) :
    (adv δ A I hstep σ).2 = σ.2.tail := by
  unfold adv
  rw [cur_of_ne_nil h]
  obtain ⟨σ1, σ2⟩ := σ
  cases σ2 with
  | nil => exact absurd rfl h
  | cons x l => obtain ⟨i, e⟩ := x; rfl

lemma adv_step {σ : Config × Seg} (h : Inv δ A I P σ) :
    Inv δ A I P (adv δ A I hstep σ) ∧
      Step δ A σ.1 (lab δ A I hstep σ).1 (lab δ A I hstep σ).2 (adv δ A I hstep σ).1 ∧
      P (lab δ A I hstep σ) := by
  obtain ⟨hne, hok, hend, hP⟩ := cur_spec (hstep := hstep) h
  unfold adv lab
  revert hne hok hend hP
  generalize cur δ A I hstep σ = L
  intro hne hok hend hP
  cases L with
  | nil => exact absurd rfl hne
  | cons x l =>
    obtain ⟨i, e⟩ := x
    simp only [SegOK_cons, segEnd_cons] at hok hend
    exact ⟨⟨hok.2.2, hend, hok.2.1, fun y hy => hP y (by simp [hy])⟩, ⟨hok.1, rfl⟩, hP (i, e) (by simp)⟩

lemma iterate_inv {σ : Config × Seg} (h : Inv δ A I P σ) (n : ℕ) :
    Inv δ A I P ((adv δ A I hstep)^[n] σ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (adv_step ih).1

lemma iterate_drop (σ : Config × Seg) :
    ∀ k ≤ σ.2.length, ((adv δ A I hstep)^[k] σ).2 = σ.2.drop k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', adv_snd_of_ne_nil, ih (by omega), List.tail_drop]
    rw [ih (by omega)]
    intro hnil
    have := congrArg List.length hnil
    simp at this
    omega

lemma headD_eq_getElem {α : Type*} {L : List α} {d : α} (h : 0 < L.length) :
    L.headD d = L[0] := by
  cases L with
  | nil => simp at h
  | cons x l => rfl

/-- From a segment boundary, the labels run through the chosen round in order. -/
lemma lab_boundary {τ : Config × Seg} (k : ℕ)
    (hk : k < (cur δ A I hstep τ).length) :
    lab δ A I hstep ((adv δ A I hstep)^[k] τ) = (cur δ A I hstep τ)[k] := by
  cases k with
  | zero => exact headD_eq_getElem hk
  | succ k =>
    have hne : cur δ A I hstep τ ≠ [] := by
      intro h; simp [h] at hk
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
    have h1 : (adv δ A I hstep τ).2 = l := by
      unfold adv
      rw [hxl]
    have hk' : k < l.length := by
      rw [hxl] at hk; simpa using hk
    have h2 := iterate_drop (hstep := hstep) (adv δ A I hstep τ) k (by rw [h1]; omega)
    rw [h1] at h2
    rw [Function.iterate_succ_apply]
    have hne2 : ((adv δ A I hstep)^[k] (adv δ A I hstep τ)).2 ≠ [] := by
      rw [h2]; intro h; have := congrArg List.length h; simp at this; omega
    unfold lab
    rw [cur_of_ne_nil hne2, h2, List.headD_eq_head?, List.head?_drop]
    simp only [hxl, List.getElem_cons_succ, List.getElem?_eq_getElem hk', Option.getD_some]

end construction

/-- **Run lemma, general form.** A set `I` entered from `c₀` by a gather-free
prefix, and re-entered from each of its configurations by a gather-free round in
which both robots complete a cycle, yields a fair infinite execution from `c₀`
that never gathers. If every event of the prefix and of the rounds satisfies
`P`, so does every event of the execution. -/
theorem exists_execution_of_rounds (I : Config → Prop) (P : Fin 2 × Event → Prop)
    (c₀ : Config) (pre : Seg) (h₀ : ¬ Gathered c₀) (hpre : SegOK δ A c₀ pre)
    (hpreP : ∀ x ∈ pre, P x) (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∃ l, Round δ A I c l ∧ ∀ x ∈ l, P x) :
    ∃ E : Execution δ A, E.cfg 0 = c₀ ∧ E.Fair ∧ (∀ n, ¬ Gathered (E.cfg n)) ∧
      ∀ n, P (E.rob n, E.ev n) := by
  let σ : ℕ → Config × Seg := fun n => (adv δ A I hstep)^[n] (c₀, pre)
  have hinv0 : Inv δ A I P (c₀, pre) := ⟨hpre, hI, h₀, hpreP⟩
  have hinv : ∀ n, Inv δ A I P (σ n) := fun n => iterate_inv hinv0 n
  let E : Execution δ A :=
    { cfg := fun n => (σ n).1
      rob := fun n => (lab δ A I hstep (σ n)).1
      ev := fun n => (lab δ A I hstep (σ n)).2
      step := fun n => by
        have := (adv_step (hstep := hstep) (hinv n)).2.1
        simpa [σ, Function.iterate_succ_apply'] using this }
  have hfair : E.Fair := by
    intro j N
    -- reach the end of the current segment
    have hb : (σ (N + (σ N).2.length)).2 = [] := by
      have := iterate_drop (hstep := hstep) (σ N) (σ N).2.length le_rfl
      simp only [σ] at this ⊢
      rw [Nat.add_comm, Function.iterate_add_apply, this, List.drop_length]
    have hτ := hinv (N + (σ N).2.length)
    have hI' : I (σ (N + (σ N).2.length)).1 := by
      have := hτ.2.1; rw [hb] at this; exact this
    have hround := (nextRound_spec δ A I hstep hI').1
    have hcur : cur δ A I hstep (σ (N + (σ N).2.length)) =
        nextRound δ A I hstep (σ (N + (σ N).2.length)).1 := by
      unfold cur; rw [if_pos hb]
    have hmem : (j, Event.em) ∈ cur δ A I hstep (σ (N + (σ N).2.length)) := by
      rw [hcur]
      fin_cases j
      · exact hround.2.2.1
      · exact hround.2.2.2
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    refine ⟨N + (σ N).2.length + k, by omega, ?_⟩
    have hσ : σ (N + (σ N).2.length + k) =
        (adv δ A I hstep)^[k] (σ (N + (σ N).2.length)) := by
      simp only [σ]
      rw [Nat.add_comm (N + _) k, Function.iterate_add_apply]
    have := lab_boundary (hstep := hstep) k hk
    simp only [E, hσ, this, hkeq, and_self]
  exact ⟨E, rfl, hfair, fun n => (hinv n).2.2.1, fun n => (adv_step (hstep := hstep) (hinv n)).2.2⟩

/-- **Run lemma.** An invariant that is entered from an initial configuration by
a gather-free prefix, and that the adversary can always re-enter by a gather-free
round in which both robots complete a cycle, refutes the algorithm. -/
theorem not_solves_of_rounds (I : Config → Prop) (c₀ : Config) (pre : Seg)
    (h₀ : Initial c₀) (hpre : SegOK δ A c₀ pre) (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∃ l, Round δ A I c l) :
    ¬ SolvesRendezvous δ A := by
  intro hsolve
  obtain ⟨E, h0, hfair, hng, -⟩ := exists_execution_of_rounds I (fun _ => True) c₀ pre
    (not_gathered_of_initial h₀) hpre (fun _ _ => trivial) hI
    (fun c hc => (hstep c hc).imp fun _ hl => ⟨hl, fun _ _ => trivial⟩)
  obtain ⟨n, hn⟩ := hsolve E (by rw [h0]; exact h₀) hfair
  exact hng n hn

end

end RegularLights
