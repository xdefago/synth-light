import RegularLights.Basic

/-!
# Any number of colours: class `ℒ` with safe lights

The rest of the development has two colours. This file has a model of its own,
with an arbitrary type `C` of colours, for algorithms of Viglietta's class
`ℒ`: the next colour and the fraction of the way towards the other robot are
functions of the two colours only, also when the robots are co-located.

Events, write windows, non-rigid moves and gathering are those of `Model.lean`.
Two things are parameters.

* The **light**. During a write window that changes the colour, a Look may read
  the old or the new colour (`Light.regular`), or any colour at all
  (`Light.safe`).
* Whether a Look may see a robot **in flight** at an interior point of its path
  (`fl`). The adversary of this file never uses that, so its results hold with
  `fl = False` too.

Main results, for every `δ` and every `fl`:

* `no_classL_safe`: with safe lights, no class-`ℒ` algorithm on a finite,
  non-empty set of colours solves rendezvous;
* `no_classL_regular_of_two_cycle`: with regular lights, a class-`ℒ` algorithm
  fails as soon as the map `c ↦` (colour adopted on reading one's own colour
  `c`) has a fixed point or a cycle of length two.

The adversary only ever lets a robot read its own colour. On reading its own
colour `c` a robot adopts `diag A c` and moves the fraction `A.lam c c`. Colours
then follow a cycle of `diag A`. The difficulty is a step of that cycle that
heads for the midpoint: there one robot is frozen inside its write window, and
the other runs once around the colour cycle, reading its own colour through the
window at every Look. That is where safe lights are needed as soon as the cycle
has three colours.
-/

namespace RegularLights

namespace Safe

noncomputable section

/-! ## The model -/

/-- The consistency of a light: what a Look may read inside a write window that
changes the colour. -/
inductive Light
  | regular
  | safe

variable {C : Type*}

/-- A robot state, as in `Model.lean`, with colours in `C`. -/
structure Robot (C : Type*) where
  pos : ℝ
  col : C
  phase : Phase
  ncol : C
  dest : ℝ
  land : ℝ

/-- A configuration: the states of robots `0` and `1`. -/
abbrev Config (C : Type*) := Fin 2 → Robot C

/-- An algorithm of class `ℒ`: the next colour and the fraction of the way
towards the other robot, as functions of the robot's own colour and of the
colour it reads. -/
structure Alg (C : Type*) where
  col : C → C → C
  lam : C → C → ℝ

/-- The colours a Look may read off robot `o`: its current colour; and, inside
a write window that changes the colour, the new colour (regular lights) or any
colour (safe lights). -/
def ReadableCol (L : Light) (o : Robot C) (γ : C) : Prop :=
  γ = o.col ∨ (o.phase = .ew ∧ o.ncol ≠ o.col ∧
    match L with
    | .regular => γ = o.ncol
    | .safe => True)

/-- The positions at which a Look may see robot `o`: its position, and, if `fl`
holds and the robot is in flight, any point of its path. -/
def ReadablePos (fl : Prop) (o : Robot C) (p : ℝ) : Prop :=
  p = o.pos ∨ (fl ∧ o.phase = .em ∧ min o.pos o.land ≤ p ∧ p ≤ max o.pos o.land)

/-- Events. In `look γ p` the robot reads colour `γ` and position `p`. -/
inductive Event (C : Type*)
  | look (γ : C) (p : ℝ)
  | bw
  | ew
  | bm (ℓ : ℝ)
  | em

/-- When robot `i` may perform event `e` in configuration `c`. -/
def Enabled (L : Light) (fl : Prop) (δ : ℝ) (c : Config C) (i : Fin 2) : Event C → Prop
  | .look γ p =>
      (c i).phase = .look ∧ ReadableCol L (c (other i)) γ ∧ ReadablePos fl (c (other i)) p
  | .bw => (c i).phase = .bw
  | .ew => (c i).phase = .ew
  | .bm ℓ =>
      (c i).phase = .bm ∧ min (c i).pos (c i).dest ≤ ℓ ∧ ℓ ≤ max (c i).pos (c i).dest ∧
        min δ |(c i).dest - (c i).pos| ≤ |ℓ - (c i).pos|
  | .em => (c i).phase = .em

/-- The effect of an event on the robot performing it. A Look fixes the next
colour and the destination; the rule is the same whether or not the robots are
co-located. -/
def Robot.after (A : Alg C) (r : Robot C) : Event C → Robot C
  | .look γ p =>
      { r with
        ncol := A.col r.col γ
        dest := r.pos + A.lam r.col γ * (p - r.pos)
        phase := .bw }
  | .bw => { r with phase := .ew }
  | .ew => { r with col := r.ncol, phase := .bm }
  | .bm ℓ => { r with land := ℓ, phase := .em }
  | .em => { r with pos := r.land, phase := .look }

/-- The configuration after robot `i` performs `e`. -/
def exec (A : Alg C) (c : Config C) (i : Fin 2) (e : Event C) : Config C :=
  Function.update c i ((c i).after A e)

/-- The transition relation. -/
def Step (L : Light) (fl : Prop) (δ : ℝ) (A : Alg C) (c : Config C) (i : Fin 2) (e : Event C)
    (c' : Config C) : Prop :=
  Enabled L fl δ c i e ∧ c' = exec A c i e

/-- Robot `r` owes no move away from `p`. -/
def Settled (r : Robot C) (p : ℝ) : Prop :=
  match r.phase with
  | .look => True
  | .em => r.land = p
  | _ => r.dest = p

/-- Both robots at one point, and neither owes a move away from it. -/
def Gathered (c : Config C) : Prop :=
  (c 0).pos = (c 1).pos ∧ Settled (c 0) (c 0).pos ∧ Settled (c 1) (c 0).pos

/-- Initial configurations: both robots idle at distinct points, with no pending
write or move. The colours are arbitrary. -/
def Initial (c : Config C) : Prop :=
  (∀ i, (c i).phase = .look ∧ (c i).ncol = (c i).col ∧ (c i).dest = (c i).pos ∧
      (c i).land = (c i).pos) ∧
    (c 0).pos ≠ (c 1).pos

/-- An infinite execution. -/
structure Execution (L : Light) (fl : Prop) (δ : ℝ) (A : Alg C) where
  cfg : ℕ → Config C
  rob : ℕ → Fin 2
  ev : ℕ → Event C
  step : ∀ n, Step L fl δ A (cfg n) (rob n) (ev n) (cfg (n + 1))

/-- Fairness: each robot completes infinitely many cycles. -/
def Execution.Fair {L : Light} {fl : Prop} {δ : ℝ} {A : Alg C} (E : Execution L fl δ A) : Prop :=
  ∀ i N, ∃ n ≥ N, E.rob n = i ∧ E.ev n = .em

/-- `A` solves rendezvous: every fair execution from an initial configuration
reaches a gathered configuration. -/
def Solves (L : Light) (fl : Prop) (δ : ℝ) (A : Alg C) : Prop :=
  ∀ E : Execution L fl δ A, Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

/-- The weaker requirement of eventual permanent co-location: in every fair
execution from an initial configuration, the two robots share one position from
some time on. -/
def SolvesEventually (L : Light) (fl : Prop) (δ : ℝ) (A : Alg C) : Prop :=
  ∀ E : Execution L fl δ A, Initial (E.cfg 0) → E.Fair →
    ∃ N, ∀ n ≥ N, (E.cfg n 0).pos = (E.cfg n 1).pos

/-! ## Segments -/

/-- A finite list of events, each tagged with the robot performing it. -/
abbrev Seg (C : Type*) := List (Fin 2 × Event C)

variable {L : Light} {fl : Prop} {δ : ℝ} {A : Alg C}

/-- Every event of the segment is enabled when it occurs, and no configuration
reached along it is gathered. -/
def SegOK (L : Light) (fl : Prop) (δ : ℝ) (A : Alg C) : Config C → Seg C → Prop
  | _, [] => True
  | c, (i, e) :: l =>
      Enabled L fl δ c i e ∧ ¬ Gathered (exec A c i e) ∧ SegOK L fl δ A (exec A c i e) l

/-- The configuration at the end of a segment. -/
def segEnd (A : Alg C) : Config C → Seg C → Config C
  | c, [] => c
  | c, (i, e) :: l => segEnd A (exec A c i e) l

@[simp] lemma SegOK_nil (c : Config C) : SegOK L fl δ A c [] := trivial

@[simp] lemma SegOK_cons (c : Config C) (i : Fin 2) (e : Event C) (l : Seg C) :
    SegOK L fl δ A c ((i, e) :: l) ↔
      Enabled L fl δ c i e ∧ ¬ Gathered (exec A c i e) ∧ SegOK L fl δ A (exec A c i e) l :=
  Iff.rfl

@[simp] lemma segEnd_nil (c : Config C) : segEnd A c [] = c := rfl

@[simp] lemma segEnd_cons (c : Config C) (i : Fin 2) (e : Event C) (l : Seg C) :
    segEnd A c ((i, e) :: l) = segEnd A (exec A c i e) l := rfl

lemma SegOK_append (c : Config C) (l₁ l₂ : Seg C) :
    SegOK L fl δ A c (l₁ ++ l₂) ↔ SegOK L fl δ A c l₁ ∧ SegOK L fl δ A (segEnd A c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp [SegOK_nil, segEnd_nil]
  | cons x l ih =>
    obtain ⟨i, e⟩ := x
    simp only [List.cons_append, SegOK_cons, segEnd_cons, ih]
    tauto

lemma segEnd_append (c : Config C) (l₁ l₂ : Seg C) :
    segEnd A c (l₁ ++ l₂) = segEnd A (segEnd A c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons x l ih => obtain ⟨i, e⟩ := x; exact ih _

/-- Two segments in a row. -/
lemma seg_append {c c₁ c₂ : Config C} {l₁ l₂ : Seg C}
    (h₁ : SegOK L fl δ A c l₁ ∧ segEnd A c l₁ = c₁)
    (h₂ : SegOK L fl δ A c₁ l₂ ∧ segEnd A c₁ l₂ = c₂) :
    SegOK L fl δ A c (l₁ ++ l₂) ∧ segEnd A c (l₁ ++ l₂) = c₂ := by
  obtain ⟨o₁, e₁⟩ := h₁
  obtain ⟨o₂, e₂⟩ := h₂
  subst e₁
  exact ⟨(SegOK_append _ _ _).2 ⟨o₁, o₂⟩, by rw [segEnd_append, e₂]⟩

/-! ## Configurations of two robots -/

/-- The configuration in which robot `i` is in state `rP` and the other robot in
state `rQ`. -/
def cfg2 (i : Fin 2) (rP rQ : Robot C) : Config C := fun k => if k = i then rP else rQ

lemma cfg2_self (i : Fin 2) (rP rQ : Robot C) : cfg2 i rP rQ i = rP := by simp [cfg2]

lemma cfg2_other (i : Fin 2) (rP rQ : Robot C) : cfg2 i rP rQ (other i) = rQ := by
  simp [cfg2, other_ne]

lemma cfg2_swap (i : Fin 2) (rP rQ : Robot C) : cfg2 i rP rQ = cfg2 (other i) rQ rP := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

lemma cfg2_zero (rP rQ : Robot C) : cfg2 0 rP rQ = cfg2 1 rQ rP := cfg2_swap 0 rP rQ

lemma exec_cfg2_self (i : Fin 2) (rP rQ : Robot C) (e : Event C) :
    exec A (cfg2 i rP rQ) i e = cfg2 i (rP.after A e) rQ := by
  funext k
  simp only [exec, cfg2, Function.update_apply]
  split_ifs <;> simp_all

lemma gathered_cfg2 (i : Fin 2) (rP rQ : Robot C) :
    Gathered (cfg2 i rP rQ) ↔ rP.pos = rQ.pos ∧ Settled rP rP.pos ∧ Settled rQ rP.pos := by
  fin_cases i
  · simp [Gathered, cfg2]
  · simp only [Gathered, cfg2]
    simp only [Fin.isValue, Fin.mk_one, zero_ne_one, if_false, if_true]
    constructor
    · rintro ⟨h, h1, h2⟩
      rw [h] at h1 h2
      exact ⟨h.symm, h2, h1⟩
    · rintro ⟨h, h1, h2⟩
      rw [h] at h1 h2
      exact ⟨h.symm, h2, h1⟩

/-- No gathering can take place at `x` because of robot `R`: it stands
elsewhere, or it owes a move away from `x`. -/
def Apart (R : Robot C) (x : ℝ) : Prop := R.pos = x → ¬ Settled R x

/-- A robot frozen with a pending move away from its position is apart from
every point. -/
lemma apart_frozen (q m : ℝ) (c n : C) (l : ℝ) (h : m ≠ q) (X : ℝ) :
    Apart (⟨q, c, .ew, n, m, l⟩ : Robot C) X :=
  fun hq hs => h (hs.trans hq.symm)

/-- A robot that stands elsewhere is apart. -/
lemma apart_of_ne (R : Robot C) (x : ℝ) (h : R.pos ≠ x) : Apart R x := fun hq => absurd hq h

/-- The configuration is not gathered if the second robot is apart from the
position of the first, or if the first owes a move away from its position. -/
lemma not_gathered_cfg2 (j : Fin 2) (M R : Robot C) (h : Apart R M.pos ∨ ¬ Settled M M.pos) :
    ¬ Gathered (cfg2 j M R) := by
  intro hg
  obtain ⟨hpos, hsM, hsR⟩ := (gathered_cfg2 j M R).1 hg
  rcases h with h | h
  · exact h hpos.symm hsR
  · exact h hsM

/-! ## One event of one robot, the other robot standing still -/

lemma look_ok (j : Fin 2) (x : ℝ) (c n : C) (d l : ℝ) (R : Robot C) (γ : C) (q D : ℝ)
    (hq : R.pos = q) (hcol : ReadableCol L R γ) (hD : x + A.lam c γ * (q - x) = D)
    (hx : Apart R x ∨ D ≠ x) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .look, n, d, l⟩ R) [(j, .look γ q)] ∧
      segEnd A (cfg2 j ⟨x, c, .look, n, d, l⟩ R) [(j, .look γ q)] =
        cfg2 j ⟨x, c, .bw, A.col c γ, D, l⟩ R := by
  subst hq hD
  refine ⟨(SegOK_cons _ _ _ _).2 ⟨?_, ?_, trivial⟩, ?_⟩
  · show (cfg2 j _ R j).phase = .look ∧ ReadableCol L (cfg2 j _ R (other j)) γ ∧
      ReadablePos fl (cfg2 j _ R (other j)) R.pos
    rw [cfg2_self, cfg2_other]
    exact ⟨rfl, hcol, Or.inl rfl⟩
  · rw [exec_cfg2_self]
    exact not_gathered_cfg2 j _ R hx
  · rw [segEnd_cons, segEnd_nil, exec_cfg2_self]
    rfl

lemma bw_ok (j : Fin 2) (x : ℝ) (c n : C) (D l : ℝ) (R : Robot C) (hx : Apart R x ∨ D ≠ x) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .bw, n, D, l⟩ R) [(j, .bw)] ∧
      segEnd A (cfg2 j ⟨x, c, .bw, n, D, l⟩ R) [(j, .bw)] = cfg2 j ⟨x, c, .ew, n, D, l⟩ R := by
  refine ⟨(SegOK_cons _ _ _ _).2 ⟨?_, ?_, trivial⟩, ?_⟩
  · show (cfg2 j _ R j).phase = .bw
    rw [cfg2_self]
  · rw [exec_cfg2_self]
    exact not_gathered_cfg2 j _ R hx
  · rw [segEnd_cons, segEnd_nil, exec_cfg2_self]
    rfl

lemma ew_ok (j : Fin 2) (x : ℝ) (c n : C) (D l : ℝ) (R : Robot C) (hx : Apart R x ∨ D ≠ x) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .ew, n, D, l⟩ R) [(j, .ew)] ∧
      segEnd A (cfg2 j ⟨x, c, .ew, n, D, l⟩ R) [(j, .ew)] = cfg2 j ⟨x, n, .bm, n, D, l⟩ R := by
  refine ⟨(SegOK_cons _ _ _ _).2 ⟨?_, ?_, trivial⟩, ?_⟩
  · show (cfg2 j _ R j).phase = .ew
    rw [cfg2_self]
  · rw [exec_cfg2_self]
    exact not_gathered_cfg2 j _ R hx
  · rw [segEnd_cons, segEnd_nil, exec_cfg2_self]
    rfl

lemma bm_ok (j : Fin 2) (x : ℝ) (c n : C) (D l : ℝ) (R : Robot C) (hx : Apart R x ∨ D ≠ x) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .bm, n, D, l⟩ R) [(j, .bm D)] ∧
      segEnd A (cfg2 j ⟨x, c, .bm, n, D, l⟩ R) [(j, .bm D)] = cfg2 j ⟨x, c, .em, n, D, D⟩ R := by
  refine ⟨(SegOK_cons _ _ _ _).2 ⟨?_, ?_, trivial⟩, ?_⟩
  · show (cfg2 j _ R j).phase = .bm ∧ min (cfg2 j _ R j).pos (cfg2 j _ R j).dest ≤ D ∧
      D ≤ max (cfg2 j _ R j).pos (cfg2 j _ R j).dest ∧
      min δ |(cfg2 j _ R j).dest - (cfg2 j _ R j).pos| ≤ |D - (cfg2 j _ R j).pos|
    rw [cfg2_self]
    exact ⟨rfl, min_le_right _ _, le_max_right _ _, min_le_right _ _⟩
  · rw [exec_cfg2_self]
    exact not_gathered_cfg2 j _ R hx
  · rw [segEnd_cons, segEnd_nil, exec_cfg2_self]
    rfl

lemma em_ok (j : Fin 2) (x : ℝ) (c n : C) (d D : ℝ) (R : Robot C) (hD : Apart R D) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .em, n, d, D⟩ R) [(j, .em)] ∧
      segEnd A (cfg2 j ⟨x, c, .em, n, d, D⟩ R) [(j, .em)] = cfg2 j ⟨D, c, .look, n, d, D⟩ R := by
  refine ⟨(SegOK_cons _ _ _ _).2 ⟨?_, ?_, trivial⟩, ?_⟩
  · show (cfg2 j _ R j).phase = .em
    rw [cfg2_self]
  · rw [exec_cfg2_self]
    exact not_gathered_cfg2 j _ R (Or.inl hD)
  · rw [segEnd_cons, segEnd_nil, exec_cfg2_self]
    rfl

/-! ## A few events in a row -/

/-- A Look and the beginning of the write: the robot is now frozen inside its
write window. -/
lemma freeze_ok (j : Fin 2) (x : ℝ) (c n : C) (d l : ℝ) (R : Robot C) (γ : C) (q D : ℝ)
    (hq : R.pos = q) (hcol : ReadableCol L R γ) (hD : x + A.lam c γ * (q - x) = D)
    (hx : Apart R x ∨ D ≠ x) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .look, n, d, l⟩ R) [(j, .look γ q), (j, .bw)] ∧
      segEnd A (cfg2 j ⟨x, c, .look, n, d, l⟩ R) [(j, .look γ q), (j, .bw)] =
        cfg2 j ⟨x, c, .ew, A.col c γ, D, l⟩ R :=
  seg_append (look_ok j x c n d l R γ q D hq hcol hD hx) (bw_ok j x c _ D l R hx)

/-- A frozen robot ends its write and moves. -/
lemma release_ok (j : Fin 2) (x : ℝ) (c n : C) (D l : ℝ) (R : Robot C)
    (hx : Apart R x ∨ D ≠ x) (hD : Apart R D) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .ew, n, D, l⟩ R) [(j, .ew), (j, .bm D), (j, .em)] ∧
      segEnd A (cfg2 j ⟨x, c, .ew, n, D, l⟩ R) [(j, .ew), (j, .bm D), (j, .em)] =
        cfg2 j ⟨D, n, .look, n, D, D⟩ R :=
  seg_append (ew_ok j x c n D l R hx)
    (seg_append (bm_ok j x n n D l R hx) (em_ok j x n n D D R hD))

/-- A robot that has Looked completes its cycle. -/
lemma finish_ok (j : Fin 2) (x : ℝ) (c n : C) (D l : ℝ) (R : Robot C)
    (hx : Apart R x ∨ D ≠ x) (hD : Apart R D) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .bw, n, D, l⟩ R) [(j, .bw), (j, .ew), (j, .bm D), (j, .em)] ∧
      segEnd A (cfg2 j ⟨x, c, .bw, n, D, l⟩ R) [(j, .bw), (j, .ew), (j, .bm D), (j, .em)] =
        cfg2 j ⟨D, n, .look, n, D, D⟩ R :=
  seg_append (bw_ok j x c n D l R hx) (release_ok j x c n D l R hx hD)

/-- A whole cycle of robot `j`, which reads colour `γ` and sees the other robot
at `q`. -/
def cycleSeg (j : Fin 2) (γ : C) (q D : ℝ) : Seg C :=
  [(j, .look γ q), (j, .bw), (j, .ew), (j, .bm D), (j, .em)]

lemma cycle_ok (j : Fin 2) (x : ℝ) (c n : C) (d l : ℝ) (R : Robot C) (γ : C) (q D : ℝ)
    (hq : R.pos = q) (hcol : ReadableCol L R γ) (hD : x + A.lam c γ * (q - x) = D)
    (hx : Apart R x ∨ D ≠ x) (hDa : Apart R D) :
    SegOK L fl δ A (cfg2 j ⟨x, c, .look, n, d, l⟩ R) (cycleSeg j γ q D) ∧
      segEnd A (cfg2 j ⟨x, c, .look, n, d, l⟩ R) (cycleSeg j γ q D) =
        cfg2 j ⟨D, A.col c γ, .look, A.col c γ, D, D⟩ R :=
  seg_append (freeze_ok j x c n d l R γ q D hq hcol hD hx)
    (release_ok j x c (A.col c γ) D l R hx hDa)

/-! ## Once around the colour cycle -/

/-- The colour a robot adopts on reading its own colour. -/
def diag (A : Alg C) (c : C) : C := A.col c c

/-- The product of the factors `1 - λ` over `n` steps of `diag A` from `c`. A
robot that takes `n` cycles reading its own colour, towards a robot that stands
still, multiplies its offset from that robot by this number. -/
def prodFrom (A : Alg C) : C → ℕ → ℝ
  | _, 0 => 1
  | c, n + 1 => (1 - A.lam c c) * prodFrom A (diag A c) n

lemma prodFrom_zero (c : C) : prodFrom A c 0 = 1 := rfl

lemma prodFrom_succ (c : C) (n : ℕ) :
    prodFrom A c (n + 1) = (1 - A.lam c c) * prodFrom A (diag A c) n := rfl

lemma prodFrom_add (c : C) (t s : ℕ) :
    prodFrom A c (t + s) = prodFrom A c t * prodFrom A ((diag A)^[t] c) s := by
  induction t generalizing c with
  | zero => simp [prodFrom_zero]
  | succ t ih =>
    rw [Nat.add_right_comm, prodFrom_succ, ih, prodFrom_succ, Function.iterate_succ_apply]
    ring

/-- `n` cycles of robot `j`, each reading its own colour off a robot that stands
at `q`. -/
def runSeg (A : Alg C) (j : Fin 2) (q : ℝ) : C → ℝ → ℕ → Seg C
  | _, _, 0 => []
  | c, x, n + 1 =>
      cycleSeg j c q (x + A.lam c c * (q - x)) ++
        runSeg A j q (diag A c) (x + A.lam c c * (q - x)) n

lemma runSeg_succ (j : Fin 2) (q : ℝ) (c : C) (x : ℝ) (n : ℕ) :
    runSeg A j q c x (n + 1) = cycleSeg j c q (x + A.lam c c * (q - x)) ++
      runSeg A j q (diag A c) (x + A.lam c c * (q - x)) n := rfl

/-- Robot `j` takes `n` cycles reading its own colour, while the other robot
stands still at `q`. Its colour moves `n` steps along `diag A`, and its offset
from `q` is multiplied by `prodFrom A c n`. -/
lemma run_ok (j : Fin 2) (R : Robot C) (q : ℝ) (hq : R.pos = q) (n : ℕ) :
    ∀ (c : C) (x : ℝ) (nn : C) (d l : ℝ),
      (∀ t < n, ReadableCol L R ((diag A)^[t] c)) →
      (∀ t ≤ n, Apart R (q + prodFrom A c t * (x - q))) →
      ∃ (n' : C) (d' l' : ℝ),
        SegOK L fl δ A (cfg2 j ⟨x, c, .look, nn, d, l⟩ R) (runSeg A j q c x n) ∧
        segEnd A (cfg2 j ⟨x, c, .look, nn, d, l⟩ R) (runSeg A j q c x n) =
          cfg2 j ⟨q + prodFrom A c n * (x - q), (diag A)^[n] c, .look, n', d', l'⟩ R := by
  induction n with
  | zero =>
    intro c x nn d l _ _
    have e : q + prodFrom A c 0 * (x - q) = x := by rw [prodFrom_zero]; ring
    refine ⟨nn, d, l, SegOK_nil _, ?_⟩
    rw [e]
    rfl
  | succ n ih =>
    intro c x nn d l hread hap
    have e0 : q + prodFrom A c 0 * (x - q) = x := by rw [prodFrom_zero]; ring
    have hx0 : Apart R x := by
      have h := hap 0 (Nat.zero_le _)
      rwa [e0] at h
    have eX : ∀ t, q + prodFrom A (diag A c) t * (x + A.lam c c * (q - x) - q) =
        q + prodFrom A c (t + 1) * (x - q) := by
      intro t
      rw [prodFrom_succ]
      ring
    have hx1 : Apart R (x + A.lam c c * (q - x)) := by
      have h := hap 1 (by omega)
      rw [← eX 0, prodFrom_zero] at h
      have e1 : q + 1 * (x + A.lam c c * (q - x) - q) = x + A.lam c c * (q - x) := by ring
      rwa [e1] at h
    have h1 := cycle_ok (L := L) (fl := fl) (δ := δ) (A := A) j x c nn d l R c q
      (x + A.lam c c * (q - x)) hq (hread 0 (Nat.succ_pos n)) rfl (Or.inl hx0) hx1
    obtain ⟨n', d', l', ok2, end2⟩ := ih (diag A c) (x + A.lam c c * (q - x)) (A.col c c)
      (x + A.lam c c * (q - x)) (x + A.lam c c * (q - x))
      (fun t ht => by
        rw [← Function.iterate_succ_apply]
        exact hread (t + 1) (by omega))
      (fun t ht => by
        rw [eX t]
        exact hap (t + 1) (by omega))
    refine ⟨n', d', l', ?_⟩
    rw [eX n, ← Function.iterate_succ_apply] at end2
    rw [runSeg_succ]
    exact seg_append h1 ⟨ok2, end2⟩

/-! ## The invariant, and the hypothesis on the light -/

/-- Inside a write window that takes a colour of the orbit of `c₀` to the next
one, a Look may read any colour of that orbit. -/
def Window (L : Light) (A : Alg C) (c₀ : C) : Prop :=
  ∀ (a b : C) (q m l : ℝ), (∃ i, a = (diag A)^[i] c₀) → (∃ i, b = (diag A)^[i] c₀) →
    diag A a ≠ a → ReadableCol L ⟨q, a, .ew, diag A a, m, l⟩ b

/-- Safe lights allow any colour inside a window that changes the colour. -/
lemma window_safe (A : Alg C) (c₀ : C) : Window .safe A c₀ :=
  fun _ _ _ _ _ _ _ h => Or.inr ⟨rfl, h, trivial⟩

/-- Regular lights allow both colours of an orbit that has at most two. -/
lemma window_regular (A : Alg C) (c₀ : C) (h2 : diag A (diag A c₀) = c₀) :
    Window .regular A c₀ := by
  have orb : ∀ i, (diag A)^[i] c₀ = c₀ ∨ (diag A)^[i] c₀ = diag A c₀ := by
    intro i
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, h2])
  rintro a b q m l ⟨i, rfl⟩ ⟨i', rfl⟩ hne
  rcases orb i with ha | ha <;> rcases orb i' with hb | hb
  · exact Or.inl (by rw [ha, hb])
  · exact Or.inr ⟨rfl, hne, by show (diag A)^[i'] c₀ = diag A ((diag A)^[i] c₀); rw [ha, hb]⟩
  · exact Or.inr ⟨rfl, hne, by show (diag A)^[i'] c₀ = diag A ((diag A)^[i] c₀); rw [ha, hb, h2]⟩
  · exact Or.inl (by rw [ha, hb])

/-- Both robots idle with one colour of the orbit of `c₀`, at distinct points. -/
def Idle (A : Alg C) (c₀ : C) (cf : Config C) : Prop :=
  ∃ (p q : ℝ) (c n0 n1 : C) (d0 l0 d1 l1 : ℝ),
    cf = cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩ ∧ p ≠ q ∧
      ∃ i, c = (diag A)^[i] c₀

/-- Two segments in a row, the second one stated for the other way of writing
the configuration. -/
lemma seg_append' {c c₁ c₁' c₂ : Config C} {l₁ l₂ : Seg C}
    (h₁ : SegOK L fl δ A c l₁ ∧ segEnd A c l₁ = c₁) (e : c₁ = c₁')
    (h₂ : SegOK L fl δ A c₁' l₂ ∧ segEnd A c₁' l₂ = c₂) :
    SegOK L fl δ A c (l₁ ++ l₂) ∧ segEnd A c (l₁ ++ l₂) = c₂ := by
  subst e
  exact seg_append h₁ h₂

/-! ## The four blocks

Both robots are idle with colour `c`, robot `0` at `p` and robot `1` at `q`. -/

/-- The entry does not head for the midpoint: both robots Look, then both
complete their cycle. -/
lemma blockS (p q : ℝ) (c n0 n1 : C) (d0 l0 d1 l1 : ℝ) (hpq : p ≠ q)
    (hl : A.lam c c ≠ 1 / 2) :
    ∃ l : Seg C,
      SegOK L fl δ A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l ∧
      (∃ (p' q' : ℝ) (n0' n1' : C) (d0' l0' d1' l1' : ℝ),
        segEnd A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l =
          cfg2 0 ⟨p', diag A c, .look, n0', d0', l0'⟩ ⟨q', diag A c, .look, n1', d1', l1'⟩ ∧
        p' ≠ q') ∧
      (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l := by
  obtain ⟨D0, hD0⟩ : ∃ D0, p + A.lam c c * (q - p) = D0 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1, q + A.lam c c * (p - q) = D1 := ⟨_, rfl⟩
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hne : D1 ≠ D0 := by
    intro h
    have h3 : (1 - 2 * A.lam c c) * (p - q) = 0 := by rw [← hD0, ← hD1] at h; linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hl (by linarith)
    · exact hpq' h4
  have s1 := look_ok (L := L) (fl := fl) (δ := δ) (A := A) 0 p c n0 d0 l0
    ⟨q, c, .look, n1, d1, l1⟩ c q D0 rfl (Or.inl rfl) hD0 (Or.inl (apart_of_ne _ _ hpq.symm))
  have s2 := look_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c n1 d1 l1
    ⟨p, c, .bw, A.col c c, D0, l0⟩ c p D1 rfl (Or.inl rfl) hD1 (Or.inl (apart_of_ne _ _ hpq))
  have s3 := finish_ok (L := L) (fl := fl) (δ := δ) (A := A) 0 p c (A.col c c) D0 l0
    ⟨q, c, .bw, A.col c c, D1, l1⟩ (Or.inl (apart_of_ne _ _ hpq.symm)) (fun _ hs => hne hs)
  have hx4 : Apart (⟨D0, A.col c c, .look, A.col c c, D0, D0⟩ : Robot C) q ∨ D1 ≠ q := by
    by_cases h0 : A.lam c c = 0
    · refine Or.inl (apart_of_ne _ _ ?_)
      show D0 ≠ q
      rw [← hD0, h0]
      intro h
      exact hpq (by linarith)
    · refine Or.inr ?_
      rw [← hD1]
      intro h
      have h3 : A.lam c c * (p - q) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h0 h4
      · exact hpq' h4
  have s4 := finish_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c (A.col c c) D1 l1
    ⟨D0, A.col c c, .look, A.col c c, D0, D0⟩ hx4 (apart_of_ne _ _ hne.symm)
  have all := seg_append' s1 (cfg2_zero _ _)
    (seg_append' s2 (cfg2_zero _ _).symm (seg_append' s3 (cfg2_zero _ _) s4))
  refine ⟨_, all.1, ⟨D0, D1, A.col c c, A.col c c, D0, D0, D1, D1, ?_, hne.symm⟩, by simp, by simp⟩
  rw [all.2]
  exact (cfg2_zero _ _).symm

/-- The entry heads for the midpoint and keeps the colour: the robots take one
cycle each, one after the other. -/
lemma blockQ (p q : ℝ) (c n0 n1 : C) (d0 l0 d1 l1 : ℝ) (hpq : p ≠ q)
    (hl : A.lam c c = 1 / 2) (hfix : diag A c = c) :
    ∃ l : Seg C,
      SegOK L fl δ A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l ∧
      (∃ (p' q' : ℝ) (n0' n1' : C) (d0' l0' d1' l1' : ℝ),
        segEnd A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l =
          cfg2 0 ⟨p', c, .look, n0', d0', l0'⟩ ⟨q', c, .look, n1', d1', l1'⟩ ∧ p' ≠ q') ∧
      (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l := by
  have hcc : A.col c c = c := hfix
  obtain ⟨D0, hD0⟩ : ∃ D0, p + A.lam c c * (q - p) = D0 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1, q + A.lam c c * (D0 - q) = D1 := ⟨_, rfl⟩
  have h0q : D0 ≠ q := by
    rw [← hD0, hl]
    intro h
    exact hpq (by linarith)
  have h01 : D0 ≠ D1 := by
    rw [← hD1, hl]
    intro h
    exact h0q (by linarith)
  have s1 := cycle_ok (L := L) (fl := fl) (δ := δ) (A := A) 0 p c n0 d0 l0
    ⟨q, c, .look, n1, d1, l1⟩ c q D0 rfl (Or.inl rfl) hD0 (Or.inl (apart_of_ne _ _ hpq.symm))
    (apart_of_ne _ _ h0q.symm)
  rw [hcc] at s1
  have s2 := cycle_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c n1 d1 l1
    ⟨D0, c, .look, c, D0, D0⟩ c D0 D1 rfl (Or.inl rfl) hD1 (Or.inl (apart_of_ne _ _ h0q))
    (apart_of_ne _ _ h01)
  rw [hcc] at s2
  have all := seg_append' s1 (cfg2_zero _ _) s2
  refine ⟨_, all.1, ⟨D0, D1, c, c, D0, D0, D1, D1, ?_, h01⟩, by simp [cycleSeg], by simp [cycleSeg]⟩
  rw [all.2]
  exact (cfg2_zero _ _).symm

/-- The entry flips and heads for the midpoint, and the product of the factors
around the colour cycle is not `1`. Robot `1` Looks and stays frozen inside its
write window. Robot `0` goes once around the colour cycle and takes one more
cycle, reading its own colour through the window at every Look. Then robot `1`
ends its write and moves to the midpoint. -/
lemma blockT (c₀ : C) (hwin : Window L A c₀) (k : ℕ) (p q : ℝ) (c n0 n1 : C)
    (d0 l0 d1 l1 : ℝ) (hpq : p ≠ q) (horb : ∃ i, c = (diag A)^[i] c₀)
    (hc : (diag A)^[k] c = c) (hl : A.lam c c = 1 / 2) (hfix : diag A c ≠ c)
    (hP : prodFrom A c k ≠ 1) :
    ∃ l : Seg C,
      SegOK L fl δ A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l ∧
      (∃ (p' q' : ℝ) (n0' n1' : C) (d0' l0' d1' l1' : ℝ),
        segEnd A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l =
          cfg2 0 ⟨p', diag A c, .look, n0', d0', l0'⟩ ⟨q', diag A c, .look, n1', d1', l1'⟩ ∧
        p' ≠ q') ∧
      (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l := by
  obtain ⟨m, hm⟩ : ∃ m, q + A.lam c c * (p - q) = m := ⟨_, rfl⟩
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hmq : m ≠ q := by
    rw [← hm, hl]
    intro h
    exact hpq (by linarith)
  have horb' : ∀ t, ∃ i, (diag A)^[t] c = (diag A)^[i] c₀ := by
    intro t
    obtain ⟨i, hi⟩ := horb
    exact ⟨t + i, by rw [hi, ← Function.iterate_add_apply]⟩
  -- robot 1 Looks and begins its write
  have t1 := freeze_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c n1 d1 l1
    ⟨p, c, .look, n0, d0, l0⟩ c p m rfl (Or.inl rfl) hm (Or.inl (apart_of_ne _ _ hpq))
  -- robot 0 goes once around the colour cycle
  obtain ⟨n', d', l', ok2, end2⟩ := run_ok (L := L) (fl := fl) (δ := δ) (A := A) 0
    ⟨q, c, .ew, A.col c c, m, l1⟩ q rfl k c p n0 d0 l0
    (fun t _ => hwin c _ q m l1 horb (horb' t) hfix)
    (fun t _ => apart_frozen q m c _ l1 hmq _)
  rw [hc] at end2
  obtain ⟨X, hX⟩ : ∃ X, q + prodFrom A c k * (p - q) = X := ⟨_, rfl⟩
  rw [hX] at end2
  -- and takes one more cycle, with the entry of `c` again
  obtain ⟨D, hD⟩ : ∃ D, X + A.lam c c * (q - X) = D := ⟨_, rfl⟩
  have t3 := cycle_ok (L := L) (fl := fl) (δ := δ) (A := A) 0 X c n' d' l'
    ⟨q, c, .ew, A.col c c, m, l1⟩ c q D rfl (Or.inl rfl) hD
    (Or.inl (apart_frozen q m c _ l1 hmq _)) (apart_frozen q m c _ l1 hmq _)
  have hDm : D ≠ m := by
    rw [← hD, ← hm, ← hX, hl]
    intro h
    have h3 : (prodFrom A c k - 1) * (p - q) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hP (by linarith)
    · exact hpq' h4
  -- robot 1 ends its write and moves
  have t4 := release_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c (A.col c c) m l1
    ⟨D, A.col c c, .look, A.col c c, D, D⟩ (Or.inr hmq) (apart_of_ne _ _ hDm)
  have all := seg_append' t1 (cfg2_zero _ _).symm
    (seg_append' ⟨ok2, end2⟩ rfl (seg_append' t3 (cfg2_zero _ _) t4))
  rw [cfg2_zero (⟨p, c, .look, n0, d0, l0⟩ : Robot C) ⟨q, c, .look, n1, d1, l1⟩]
  refine ⟨_, all.1, ⟨D, m, A.col c c, A.col c c, D, D, m, m, ?_, hDm⟩, ?_, ?_⟩
  · rw [all.2]
    exact (cfg2_zero _ _).symm
  · simp [cycleSeg]
  · simp

/-- The entry flips and heads for the midpoint, and the product of the factors
around the colour cycle is `1`. Robot `1` Looks and stays frozen. Robot `0`
takes all the cycles of the colour cycle but one, Looks once more (it will come
back to its starting point) and stays frozen in its turn. Robot `1` moves to
the midpoint and completes the colour cycle, reading its own colour through the
window of robot `0`. Then robot `0` moves. -/
lemma blockU (c₀ : C) (hwin : Window L A c₀) (k' : ℕ) (p q : ℝ) (c n0 n1 : C)
    (d0 l0 d1 l1 : ℝ) (hpq : p ≠ q) (horb : ∃ i, c = (diag A)^[i] c₀)
    (hc : (diag A)^[k' + 1] c = c) (hl : A.lam c c = 1 / 2) (hfix : diag A c ≠ c)
    (hP : prodFrom A c (k' + 1) = 1) :
    ∃ l : Seg C,
      SegOK L fl δ A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l ∧
      (∃ (p' q' : ℝ) (n0' n1' : C) (d0' l0' d1' l1' : ℝ),
        segEnd A (cfg2 0 ⟨p, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩) l =
          cfg2 0 ⟨p', c, .look, n0', d0', l0'⟩ ⟨q', c, .look, n1', d1', l1'⟩ ∧ p' ≠ q') ∧
      (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l := by
  obtain ⟨m, hm⟩ : ∃ m, q + A.lam c c * (p - q) = m := ⟨_, rfl⟩
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hmq : m ≠ q := by
    rw [← hm, hl]
    intro h
    exact hpq (by linarith)
  have hpm : p ≠ m := by
    rw [← hm, hl]
    intro h
    exact hpq (by linarith)
  have horb' : ∀ t, ∃ i, (diag A)^[t] c = (diag A)^[i] c₀ := by
    intro t
    obtain ⟨i, hi⟩ := horb
    exact ⟨t + i, by rw [hi, ← Function.iterate_add_apply]⟩
  have horb'' : ∀ t, ∃ i, (diag A)^[t] (diag A c) = (diag A)^[i] c₀ := by
    intro t
    have h := horb' (t + 1)
    rwa [Function.iterate_succ_apply] at h
  obtain ⟨c', hc'⟩ : ∃ c', (diag A)^[k'] c = c' := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr, prodFrom A c k' = Rr := ⟨_, rfl⟩
  have horbc' : ∃ i, c' = (diag A)^[i] c₀ := by
    rw [← hc']
    exact horb' k'
  -- what the product being `1` says
  have hR : Rr * (1 - A.lam c' c') = 1 := by
    have h := prodFrom_add (A := A) c k' 1
    have e1 : prodFrom A c' 1 = 1 - A.lam c' c' := by
      show (1 - A.lam c' c') * 1 = 1 - A.lam c' c'
      ring
    rw [hP, hRr, hc', e1] at h
    exact h.symm
  have h2 : prodFrom A (diag A c) k' = 2 := by
    have h := prodFrom_succ (A := A) c k'
    rw [hP, hl] at h
    linarith
  have hdc' : diag A c' = c := by
    rw [← hc', ← Function.iterate_succ_apply' (diag A)]
    exact hc
  have hne' : diag A c' ≠ c' := by
    intro h
    have hcc' : c' = c := h.symm.trans hdc'
    rw [hcc'] at hdc'
    exact hfix hdc'
  have hcy : (diag A)^[k'] (diag A c) = c := by
    rw [← Function.iterate_succ_apply]
    exact hc
  have key : ∀ t ≤ k', prodFrom A (diag A c) t ≠ 0 := by
    intro t ht h0
    have h := prodFrom_add (A := A) (diag A c) t (k' - t)
    rw [Nat.add_sub_cancel' ht, h2, h0, zero_mul] at h
    norm_num at h
  -- robot 1 Looks and begins its write
  have u1 := freeze_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c n1 d1 l1
    ⟨p, c, .look, n0, d0, l0⟩ c p m rfl (Or.inl rfl) hm (Or.inl (apart_of_ne _ _ hpq))
  -- robot 0 takes all the cycles but one
  obtain ⟨n', d', l', ok2, end2⟩ := run_ok (L := L) (fl := fl) (δ := δ) (A := A) 0
    ⟨q, c, .ew, A.col c c, m, l1⟩ q rfl k' c p n0 d0 l0
    (fun t _ => hwin c _ q m l1 horb (horb' t) hfix)
    (fun t _ => apart_frozen q m c _ l1 hmq _)
  rw [hc', hRr] at end2
  obtain ⟨x, hx⟩ : ∃ x, q + Rr * (p - q) = x := ⟨_, rfl⟩
  rw [hx] at end2
  have hxR : x - q = Rr * (p - q) := by rw [← hx]; ring
  -- robot 0 Looks once more and begins its write: it will come back to `p`
  have hDx : x + A.lam c' c' * (q - x) = p := by
    rw [← hx]
    linear_combination (p - q) * hR
  have u3 := freeze_ok (L := L) (fl := fl) (δ := δ) (A := A) 0 x c' n' d' l'
    ⟨q, c, .ew, A.col c c, m, l1⟩ c' q p rfl (hwin c c' q m l1 horb horbc' hfix) hDx
    (Or.inl (apart_frozen q m c _ l1 hmq _))
  -- robot 1 ends its write and moves to the midpoint
  have u4 := release_ok (L := L) (fl := fl) (δ := δ) (A := A) 1 q c (A.col c c) m l1
    ⟨x, c', .ew, A.col c' c', p, l'⟩ (Or.inr hmq) (fun _ hs => hpm hs)
  -- robot 1 completes the colour cycle around robot 0
  obtain ⟨n'', d'', l'', ok5, end5⟩ := run_ok (L := L) (fl := fl) (δ := δ) (A := A) 1
    ⟨x, c', .ew, A.col c' c', p, l'⟩ x rfl k' (diag A c) m (A.col c c) m m
    (fun t _ => hwin c' _ x p l' horbc' (horb'' t) hne')
    (fun t ht hpos hs => by
      have hpos' : x = x + prodFrom A (diag A c) t * (m - x) := hpos
      have hs' : p = x + prodFrom A (diag A c) t * (m - x) := hs
      have h0 : prodFrom A (diag A c) t * (m - x) = 0 := by linarith
      have hmx : m = x := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h (key t ht)
        · linarith
      have hpx : p = x := by rw [hs', h0, add_zero]
      exact hpm (hpx.trans hmx.symm))
  rw [h2, hcy] at end5
  obtain ⟨y, hy⟩ : ∃ y, x + 2 * (m - x) = y := ⟨_, rfl⟩
  rw [hy] at end5
  -- robot 0 ends its write and moves back to `p`
  have hRr0 : Rr ≠ 0 := by
    intro h
    rw [h, zero_mul] at hR
    exact zero_ne_one hR
  have hyp : y ≠ p := by
    rw [← hy, ← hm, hl]
    intro h
    have h3 : Rr * (p - q) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hRr0 h4
    · exact hpq' h4
  have hx6 : Apart (⟨y, c, .look, n'', d'', l''⟩ : Robot C) x ∨ p ≠ x := by
    by_cases hyx : y = x
    · refine Or.inr ?_
      intro hpx
      have hmx : m = x := by rw [← hy] at hyx; linarith
      exact hpm (hpx.trans hmx.symm)
    · exact Or.inl (apart_of_ne _ _ hyx)
  have u6 := release_ok (L := L) (fl := fl) (δ := δ) (A := A) 0 x c' (A.col c' c') p l'
    ⟨y, c, .look, n'', d'', l''⟩ hx6 (apart_of_ne _ _ hyp)
  have all := seg_append' u1 (cfg2_zero _ _).symm
    (seg_append' ⟨ok2, end2⟩ rfl
      (seg_append' u3 (cfg2_zero _ _)
        (seg_append' u4 rfl (seg_append' ⟨ok5, end5⟩ (cfg2_zero _ _).symm u6))))
  rw [cfg2_zero (⟨p, c, .look, n0, d0, l0⟩ : Robot C) ⟨q, c, .look, n1, d1, l1⟩]
  refine ⟨_, all.1, ⟨p, y, c, n'', p, p, d'', l'', ?_, hyp.symm⟩, ?_, ?_⟩
  · rw [all.2, show A.col c' c' = c from hdc']
  · simp
  · simp

/-- From both robots idle with one colour of the orbit, a round: a gather-free
segment in which both robots complete a cycle, back to both robots idle with
one colour of the orbit. -/
lemma idle_round (c₀ : C) (k : ℕ) (hk : 0 < k) (hper : (diag A)^[k] c₀ = c₀)
    (hwin : Window L A c₀) (cf : Config C) (h : Idle A c₀ cf) :
    ∃ l : Seg C, SegOK L fl δ A cf l ∧ Idle A c₀ (segEnd A cf l) ∧
      (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l := by
  obtain ⟨p, q, c, n0, n1, d0, l0, d1, l1, rfl, hpq, horb⟩ := h
  have hc : (diag A)^[k] c = c := by
    obtain ⟨i, rfl⟩ := horb
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have horb1 : ∃ i, diag A c = (diag A)^[i] c₀ := by
    obtain ⟨i, hi⟩ := horb
    exact ⟨i + 1, by rw [Function.iterate_succ_apply', ← hi]⟩
  by_cases hl : A.lam c c = 1 / 2
  · by_cases hfix : diag A c = c
    · obtain ⟨l, ok, ⟨p', q', n0', n1', d0', l0', d1', l1', hend, hne⟩, m0, m1⟩ :=
        blockQ (L := L) (fl := fl) (δ := δ) p q c n0 n1 d0 l0 d1 l1 hpq hl hfix
      exact ⟨l, ok, ⟨p', q', c, n0', n1', d0', l0', d1', l1', hend, hne, horb⟩, m0, m1⟩
    · by_cases hP : prodFrom A c k = 1
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        obtain ⟨l, ok, ⟨p', q', n0', n1', d0', l0', d1', l1', hend, hne⟩, m0, m1⟩ :=
          blockU (L := L) (fl := fl) (δ := δ) c₀ hwin k' p q c n0 n1 d0 l0 d1 l1 hpq horb hc
            hl hfix hP
        exact ⟨l, ok, ⟨p', q', c, n0', n1', d0', l0', d1', l1', hend, hne, horb⟩, m0, m1⟩
      · obtain ⟨l, ok, ⟨p', q', n0', n1', d0', l0', d1', l1', hend, hne⟩, m0, m1⟩ :=
          blockT (L := L) (fl := fl) (δ := δ) c₀ hwin k p q c n0 n1 d0 l0 d1 l1 hpq horb hc
            hl hfix hP
        exact ⟨l, ok, ⟨p', q', diag A c, n0', n1', d0', l0', d1', l1', hend, hne, horb1⟩,
          m0, m1⟩
  · obtain ⟨l, ok, ⟨p', q', n0', n1', d0', l0', d1', l1', hend, hne⟩, m0, m1⟩ :=
      blockS (L := L) (fl := fl) (δ := δ) p q c n0 n1 d0 l0 d1 l1 hpq hl
    exact ⟨l, ok, ⟨p', q', diag A c, n0', n1', d0', l0', d1', l1', hend, hne, horb1⟩, m0, m1⟩

/-! ## From rounds to an infinite execution

The construction of `Run.lean`, for the model of this file. -/

/-- A segment that starts in `I`, is gather-free, gives both robots a complete
cycle and ends in `I`. -/
def Round (L : Light) (fl : Prop) (δ : ℝ) (A : Alg C) (I : Config C → Prop) (c : Config C)
    (l : Seg C) : Prop :=
  SegOK L fl δ A c l ∧ I (segEnd A c l) ∧ (0, Event.em) ∈ l ∧ (1, Event.em) ∈ l

lemma not_gathered_of_initial {c : Config C} (h : Initial c) : ¬ Gathered c :=
  fun hg => h.2 hg.1

section construction

variable (L fl δ A)
variable (I : Config C → Prop) {P : Fin 2 × Event C → Prop}
  (hstep : ∀ c, I c → ∃ l, Round L fl δ A I c l ∧ ∀ x ∈ l, P x)

open Classical in
/-- The adversary's choice of the next round. -/
noncomputable def nextRound (c : Config C) : Seg C :=
  if h : I c then Classical.choose (hstep c h) else []

lemma nextRound_spec {c : Config C} (h : I c) :
    Round L fl δ A I c (nextRound L fl δ A I hstep c) ∧ ∀ x ∈ nextRound L fl δ A I hstep c, P x := by
  unfold nextRound
  rw [dif_pos h]
  exact Classical.choose_spec (hstep c h)

/-- The events still to perform: the rest of the current segment, or the next
round when the current segment is used up. -/
noncomputable def cur (σ : Config C × Seg C) : Seg C :=
  if σ.2 = [] then nextRound L fl δ A I hstep σ.1 else σ.2

/-- Perform the next event. -/
noncomputable def adv (σ : Config C × Seg C) : Config C × Seg C :=
  match cur L fl δ A I hstep σ with
  | [] => σ
  | (i, e) :: l => (exec A σ.1 i e, l)

/-- The next event. -/
noncomputable def lab (σ : Config C × Seg C) : Fin 2 × Event C :=
  (cur L fl δ A I hstep σ).headD (0, .em)

variable (P) in
/-- The invariant of the construction. -/
def Inv (σ : Config C × Seg C) : Prop :=
  SegOK L fl δ A σ.1 σ.2 ∧ I (segEnd A σ.1 σ.2) ∧ ¬ Gathered σ.1 ∧ ∀ x ∈ σ.2, P x

variable {L fl δ A I hstep}

lemma cur_spec {σ : Config C × Seg C} (h : Inv L fl δ A I P σ) :
    cur L fl δ A I hstep σ ≠ [] ∧ SegOK L fl δ A σ.1 (cur L fl δ A I hstep σ) ∧
      I (segEnd A σ.1 (cur L fl δ A I hstep σ)) ∧ ∀ x ∈ cur L fl δ A I hstep σ, P x := by
  unfold cur
  split_ifs with h2
  · have hI : I σ.1 := by simpa [h2] using h.2.1
    obtain ⟨⟨hok, hend, hmem, -⟩, hP⟩ := nextRound_spec L fl δ A I hstep hI
    exact ⟨List.ne_nil_of_mem hmem, hok, hend, hP⟩
  · exact ⟨h2, h.1, h.2.1, h.2.2.2⟩

lemma cur_of_ne_nil {σ : Config C × Seg C} (h : σ.2 ≠ []) : cur L fl δ A I hstep σ = σ.2 := by
  unfold cur; rw [if_neg h]

lemma adv_snd_of_ne_nil {σ : Config C × Seg C} (h : σ.2 ≠ []) :
    (adv L fl δ A I hstep σ).2 = σ.2.tail := by
  unfold adv
  rw [cur_of_ne_nil h]
  obtain ⟨σ1, σ2⟩ := σ
  cases σ2 with
  | nil => exact absurd rfl h
  | cons x l => obtain ⟨i, e⟩ := x; rfl

lemma adv_step {σ : Config C × Seg C} (h : Inv L fl δ A I P σ) :
    Inv L fl δ A I P (adv L fl δ A I hstep σ) ∧
      Step L fl δ A σ.1 (lab L fl δ A I hstep σ).1 (lab L fl δ A I hstep σ).2 (adv L fl δ A I hstep σ).1 ∧
      P (lab L fl δ A I hstep σ) := by
  obtain ⟨hne, hok, hend, hP⟩ := cur_spec (hstep := hstep) h
  unfold adv lab
  revert hne hok hend hP
  generalize cur L fl δ A I hstep σ = L
  intro hne hok hend hP
  cases L with
  | nil => exact absurd rfl hne
  | cons x l =>
    obtain ⟨i, e⟩ := x
    simp only [SegOK_cons, segEnd_cons] at hok hend
    exact ⟨⟨hok.2.2, hend, hok.2.1, fun y hy => hP y (by simp [hy])⟩, ⟨hok.1, rfl⟩, hP (i, e) (by simp)⟩

lemma iterate_inv {σ : Config C × Seg C} (h : Inv L fl δ A I P σ) (n : ℕ) :
    Inv L fl δ A I P ((adv L fl δ A I hstep)^[n] σ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (adv_step ih).1

lemma iterate_drop (σ : Config C × Seg C) :
    ∀ k ≤ σ.2.length, ((adv L fl δ A I hstep)^[k] σ).2 = σ.2.drop k := by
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
lemma lab_boundary {τ : Config C × Seg C} (k : ℕ)
    (hk : k < (cur L fl δ A I hstep τ).length) :
    lab L fl δ A I hstep ((adv L fl δ A I hstep)^[k] τ) = (cur L fl δ A I hstep τ)[k] := by
  cases k with
  | zero => exact headD_eq_getElem hk
  | succ k =>
    have hne : cur L fl δ A I hstep τ ≠ [] := by
      intro h; simp [h] at hk
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
    have h1 : (adv L fl δ A I hstep τ).2 = l := by
      unfold adv
      rw [hxl]
    have hk' : k < l.length := by
      rw [hxl] at hk; simpa using hk
    have h2 := iterate_drop (hstep := hstep) (adv L fl δ A I hstep τ) k (by rw [h1]; omega)
    rw [h1] at h2
    rw [Function.iterate_succ_apply]
    have hne2 : ((adv L fl δ A I hstep)^[k] (adv L fl δ A I hstep τ)).2 ≠ [] := by
      rw [h2]; intro h; have := congrArg List.length h; simp at this; omega
    unfold lab
    rw [cur_of_ne_nil hne2, h2, List.headD_eq_head?, List.head?_drop]
    simp only [hxl, List.getElem_cons_succ, List.getElem?_eq_getElem hk', Option.getD_some]

end construction

/-- **Run lemma**, as in `Run.lean`. A set `I` entered from `c₀` by a gather-free
prefix, and re-entered from each of its configurations by a gather-free round in
which both robots complete a cycle, yields a fair infinite execution from `c₀`
that never gathers and is in `I` infinitely often. If every event of the prefix
and of the rounds satisfies `P`, so does every event of the execution. -/
theorem exists_execution_of_rounds (I : Config C → Prop) (P : Fin 2 × Event C → Prop)
    (c₀ : Config C) (pre : Seg C) (h₀ : ¬ Gathered c₀) (hpre : SegOK L fl δ A c₀ pre)
    (hpreP : ∀ x ∈ pre, P x) (hI : I (segEnd A c₀ pre))
    (hstep : ∀ c, I c → ∃ l, Round L fl δ A I c l ∧ ∀ x ∈ l, P x) :
    ∃ E : Execution L fl δ A, E.cfg 0 = c₀ ∧ E.Fair ∧ (∀ n, ¬ Gathered (E.cfg n)) ∧
      (∀ n, P (E.rob n, E.ev n)) ∧ ∀ N, ∃ n ≥ N, I (E.cfg n) := by
  let σ : ℕ → Config C × Seg C := fun n => (adv L fl δ A I hstep)^[n] (c₀, pre)
  have hinv0 : Inv L fl δ A I P (c₀, pre) := ⟨hpre, hI, h₀, hpreP⟩
  have hinv : ∀ n, Inv L fl δ A I P (σ n) := fun n => iterate_inv hinv0 n
  let E : Execution L fl δ A :=
    { cfg := fun n => (σ n).1
      rob := fun n => (lab L fl δ A I hstep (σ n)).1
      ev := fun n => (lab L fl δ A I hstep (σ n)).2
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
    have hround := (nextRound_spec L fl δ A I hstep hI').1
    have hcur : cur L fl δ A I hstep (σ (N + (σ N).2.length)) =
        nextRound L fl δ A I hstep (σ (N + (σ N).2.length)).1 := by
      unfold cur; rw [if_pos hb]
    have hmem : (j, Event.em) ∈ cur L fl δ A I hstep (σ (N + (σ N).2.length)) := by
      rw [hcur]
      fin_cases j
      · exact hround.2.2.1
      · exact hround.2.2.2
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    refine ⟨N + (σ N).2.length + k, by omega, ?_⟩
    have hσ : σ (N + (σ N).2.length + k) =
        (adv L fl δ A I hstep)^[k] (σ (N + (σ N).2.length)) := by
      simp only [σ]
      rw [Nat.add_comm (N + _) k, Function.iterate_add_apply]
    have := lab_boundary (hstep := hstep) k hk
    simp only [E, hσ, this, hkeq, and_self]
  have hoften : ∀ N, ∃ n ≥ N, I (E.cfg n) := by
    intro N
    have hb : (σ (N + (σ N).2.length)).2 = [] := by
      have := iterate_drop (hstep := hstep) (σ N) (σ N).2.length le_rfl
      simp only [σ] at this ⊢
      rw [Nat.add_comm, Function.iterate_add_apply, this, List.drop_length]
    have hτ := hinv (N + (σ N).2.length)
    refine ⟨N + (σ N).2.length, by omega, ?_⟩
    have := hτ.2.1
    rw [hb] at this
    exact this
  exact ⟨E, rfl, hfair, fun n => (hinv n).2.2.1,
    fun n => (adv_step (hstep := hstep) (hinv n)).2.2, hoften⟩

/-! ## The theorems -/

/-- Both robots idle with colour `c₀`, at `0` and `1`. -/
def start (c₀ : C) : Config C := cfg2 0 ⟨0, c₀, .look, c₀, 0, 0⟩ ⟨1, c₀, .look, c₀, 1, 1⟩

lemma initial_start (c₀ : C) : Initial (start c₀) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [start, cfg2]
  · simp [start, cfg2]

/-- **The adversary.** Let `c₀` be a periodic colour of `diag A`, and suppose
that the light lets the colours of its orbit be read through each other's write
windows. Then some fair execution from an initial configuration never gathers,
and has the two robots at distinct positions infinitely often. Every Look of
that execution reads the looking robot's own colour, sees the other robot where
it stands, and every move is rigid. -/
theorem exists_execution_of_periodic (c₀ : C) (k : ℕ) (hk : 0 < k)
    (hper : (diag A)^[k] c₀ = c₀) (hwin : Window L A c₀) :
    ∃ E : Execution L fl δ A, Initial (E.cfg 0) ∧ E.Fair ∧ (∀ n, ¬ Gathered (E.cfg n)) ∧
      ∀ N, ∃ n ≥ N, (E.cfg n 0).pos ≠ (E.cfg n 1).pos := by
  have h0 : Idle A c₀ (start c₀) := ⟨0, 1, c₀, c₀, c₀, 0, 0, 1, 1, rfl, zero_ne_one, 0, rfl⟩
  obtain ⟨E, hE0, hfair, hng, -, hoften⟩ := exists_execution_of_rounds (L := L) (fl := fl)
    (δ := δ) (A := A) (Idle A c₀) (fun _ => True) (start c₀) []
    (not_gathered_of_initial (initial_start c₀)) (SegOK_nil _) (fun _ _ => trivial) h0
    (fun cf hcf => by
      obtain ⟨l, ok, hI, m0, m1⟩ :=
        idle_round (L := L) (fl := fl) (δ := δ) c₀ k hk hper hwin cf hcf
      exact ⟨l, ⟨ok, hI, m0, m1⟩, fun _ _ => trivial⟩)
  refine ⟨E, by rw [hE0]; exact initial_start c₀, hfair, hng, fun N => ?_⟩
  obtain ⟨n, hn, p, q, c, n0, n1, d0, l0, d1, l1, hcf, hpq, -⟩ := hoften N
  refine ⟨n, hn, ?_⟩
  rw [hcf]
  simpa [cfg2] using hpq

theorem not_solves_of_periodic (c₀ : C) (k : ℕ) (hk : 0 < k) (hper : (diag A)^[k] c₀ = c₀)
    (hwin : Window L A c₀) : ¬ Solves L fl δ A := by
  intro hs
  obtain ⟨E, hI, hfair, hng, -⟩ :=
    exists_execution_of_periodic (L := L) (fl := fl) (δ := δ) c₀ k hk hper hwin
  obtain ⟨n, hn⟩ := hs E hI hfair
  exact hng n hn

theorem not_solvesEventually_of_periodic (c₀ : C) (k : ℕ) (hk : 0 < k)
    (hper : (diag A)^[k] c₀ = c₀) (hwin : Window L A c₀) : ¬ SolvesEventually L fl δ A := by
  intro hs
  obtain ⟨E, hI, hfair, -, hoften⟩ :=
    exists_execution_of_periodic (L := L) (fl := fl) (δ := δ) c₀ k hk hper hwin
  obtain ⟨N, hN⟩ := hs E hI hfair
  obtain ⟨n, hn, hne⟩ := hoften N
  exact hne (hN n hn)

/-- A map of a finite set to itself has a periodic point. -/
lemma exists_periodic [Finite C] (f : C → C) (c : C) :
    ∃ (c₀ : C) (k : ℕ), 0 < k ∧ f^[k] c₀ = c₀ := by
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] c)
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · refine ⟨f^[m] c, n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h.symm
  · refine ⟨f^[n] c, m - n, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h

/-- **Safe lights: no number of colours suffices in class `ℒ`.** With safe
lights, no class-`ℒ` algorithm on a finite, non-empty set of colours solves
rendezvous in ASYNC: some fair execution from an initial configuration never
gathers. The fractions are arbitrary reals, moves may be rigid or not (`δ`),
and the statement holds whether or not a Look may see a robot inside its flight
(`fl`). -/
theorem no_classL_safe [Finite C] [Nonempty C] (fl : Prop) (δ : ℝ) (A : Alg C) :
    ¬ Solves .safe fl δ A := by
  obtain ⟨c₀, k, hk, hper⟩ := exists_periodic (diag A) (Classical.arbitrary C)
  exact not_solves_of_periodic c₀ k hk hper (window_safe A c₀)

/-- The same for the weaker requirement of eventual permanent co-location: in
some fair execution the robots stand at distinct positions infinitely often. -/
theorem no_classL_safe_eventually [Finite C] [Nonempty C] (fl : Prop) (δ : ℝ) (A : Alg C) :
    ¬ SolvesEventually .safe fl δ A := by
  obtain ⟨c₀, k, hk, hper⟩ := exists_periodic (diag A) (Classical.arbitrary C)
  exact not_solvesEventually_of_periodic c₀ k hk hper (window_safe A c₀)

/-- **Regular lights: the diagonal has no fixed point and no cycle of length
two.** If on reading its own colour `c` twice in a row a robot comes back to
`c`, the class-`ℒ` algorithm does not solve rendezvous with regular lights,
whatever the number of colours and the fractions. So in a class-`ℒ` algorithm
that tolerates regular lights, every cycle of `diag A` has at least three
colours. -/
theorem no_classL_regular_of_two_cycle (fl : Prop) (δ : ℝ) (A : Alg C) (c : C)
    (h : diag A (diag A c) = c) : ¬ Solves .regular fl δ A :=
  not_solves_of_periodic c 2 (by norm_num) h (window_regular A c h)

/-- The same for eventual permanent co-location. -/
theorem no_classL_regular_of_two_cycle_eventually (fl : Prop) (δ : ℝ) (A : Alg C) (c : C)
    (h : diag A (diag A c) = c) : ¬ SolvesEventually .regular fl δ A :=
  not_solvesEventually_of_periodic c 2 (by norm_num) h (window_regular A c h)

/-- **Two colours, class `ℒ`, regular lights, without reading a robot in
flight.** With two colours the diagonal always has a fixed point or a cycle of
length two. So no two-colour class-`ℒ` algorithm solves rendezvous with regular
lights, even when no Look may see a robot inside its flight (`fl = False`). -/
theorem no_classL_regular_two_colours (fl : Prop) (δ : ℝ) (A : Alg Bool) :
    ¬ Solves .regular fl δ A := by
  have h : ∃ c : Bool, diag A (diag A c) = c := by
    rcases hf : diag A false with _ | _
    · exact ⟨false, by rw [hf, hf]⟩
    · rcases ht : diag A true with _ | _
      · exact ⟨false, by rw [hf, ht]⟩
      · exact ⟨true, by rw [ht, ht]⟩
  obtain ⟨c, hc⟩ := h
  exact no_classL_regular_of_two_cycle fl δ A c hc

/-- **Three colours, regular lights: the colours must cycle.** In a class-`ℒ`
algorithm on three colours that solves rendezvous with regular lights, a robot
that reads its own colour three times in a row goes through the three colours
and comes back: `diag A` is a cyclic permutation of the colours. -/
theorem diag_three_cycle_of_regular [Fintype C] (hcard : Fintype.card C = 3) (fl : Prop)
    (δ : ℝ) (A : Alg C) (hs : Solves .regular fl δ A) (c : C) :
    diag A c ≠ c ∧ diag A (diag A c) ≠ c ∧ diag A (diag A (diag A c)) = c := by
  have no2 : ∀ d, diag A (diag A d) ≠ d :=
    fun d hd => no_classL_regular_of_two_cycle fl δ A d hd hs
  have no1 : ∀ d, diag A d ≠ d := fun d hd => no2 d (by rw [hd, hd])
  refine ⟨no1 c, no2 c, ?_⟩
  classical
  have h3 : ({c, diag A c, diag A (diag A c)} : Finset C).card = 3 :=
    Finset.card_eq_three.2 ⟨c, diag A c, diag A (diag A c), (no1 c).symm, (no2 c).symm,
      (no1 (diag A c)).symm, rfl⟩
  have huniv := Finset.eq_univ_of_card _ (h3.trans hcard.symm)
  have hmem : diag A (diag A (diag A c)) ∈ ({c, diag A c, diag A (diag A c)} : Finset C) := by
    rw [huniv]
    exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact h
  · exact absurd h (no2 (diag A c))
  · exact absurd h (no1 (diag A (diag A c)))

end

end Safe

end RegularLights
