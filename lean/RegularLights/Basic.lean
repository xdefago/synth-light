import RegularLights.Run

/-!
# Bookkeeping

Configurations written by roles, and the *standard* Look: the adversary picks
the local frame in which the looking robot stands at `0` and sees the other at
`1`. Under a standard Look the algorithm behaves like a rule table
`(own colour, read colour) ↦ (next colour, fraction λ)`, the robot heading for
`own + λ · (seen − own)`. Only the two same-colour entries of that table, `nc`
and `lam` below, are ever consulted by the adversaries of this development.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

@[simp] lemma other_zero : other 0 = 1 := by decide
@[simp] lemma other_one : other 1 = 0 := by decide
@[simp] lemma other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> decide
lemma other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide
lemma ne_other (i : Fin 2) : i ≠ other i := (other_ne i).symm

/-- The configuration in which robot `i` is in state `rP` and the other robot in
state `rQ`. -/
def cfg2 (i : Fin 2) (rP rQ : Robot) : Config := fun k => if k = i then rP else rQ

@[simp] lemma cfg2_self (i : Fin 2) (rP rQ : Robot) : cfg2 i rP rQ i = rP := by simp [cfg2]

@[simp] lemma cfg2_other (i : Fin 2) (rP rQ : Robot) : cfg2 i rP rQ (other i) = rQ := by
  simp [cfg2, other_ne]

lemma cfg2_ne {i k : Fin 2} (rP rQ : Robot) (h : k ≠ i) : cfg2 i rP rQ k = rQ := by
  simp [cfg2, h]

@[simp] lemma cfg2_zero_one (rP rQ : Robot) : cfg2 0 rP rQ 1 = rQ := cfg2_ne _ _ (by decide)
@[simp] lemma cfg2_one_zero (rP rQ : Robot) : cfg2 1 rP rQ 0 = rQ := cfg2_ne _ _ (by decide)

lemma cfg2_swap (i : Fin 2) (rP rQ : Robot) : cfg2 i rP rQ = cfg2 (other i) rQ rP := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

@[simp] lemma exec_cfg2_self (i : Fin 2) (rP rQ : Robot) (e : Event) :
    exec A (cfg2 i rP rQ) i e = cfg2 i (rP.after A e) rQ := by
  funext k
  simp only [exec, cfg2, Function.update_apply]
  split_ifs <;> simp_all

@[simp] lemma exec_cfg2_other (i : Fin 2) (rP rQ : Robot) (e : Event) :
    exec A (cfg2 i rP rQ) (other i) e = cfg2 i rP (rQ.after A e) := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [exec, cfg2, other]

@[simp] lemma exec_cfg2_zero_one (rP rQ : Robot) (e : Event) :
    exec A (cfg2 0 rP rQ) 1 e = cfg2 0 rP (rQ.after A e) := exec_cfg2_other 0 rP rQ e

@[simp] lemma exec_cfg2_one_zero (rP rQ : Robot) (e : Event) :
    exec A (cfg2 1 rP rQ) 0 e = cfg2 1 rP (rQ.after A e) := exec_cfg2_other 1 rP rQ e

@[simp] lemma gathered_cfg2 (i : Fin 2) (rP rQ : Robot) :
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

lemma not_gathered_of_ne {i : Fin 2} {rP rQ : Robot} (h : rP.pos ≠ rQ.pos) :
    ¬ Gathered (cfg2 i rP rQ) := fun hg => h ((gathered_cfg2 i rP rQ).1 hg).1

/-- The rule-table entry the algorithm uses after a standard Look. -/
def rule (A : Algorithm) (κ γ : Colour) : Colour × ℝ := A κ γ 0 1

/-- The colour a robot of colour `κ` adopts on reading `κ` (standard frame). -/
def nc (A : Algorithm) (κ : Colour) : Colour := (rule A κ κ).1

/-- The fraction of the way towards the other robot that a robot of colour `κ`
heads for on reading `κ` (standard frame). -/
def lam (A : Algorithm) (κ : Colour) : ℝ := (rule A κ κ).2

@[simp] lemma rule_self (κ : Colour) : rule A κ κ = (nc A κ, lam A κ) := rfl

/-- The standard Look of a robot standing at `q`: it reads colour `γ` and
position `p`, in the frame `z ↦ (p - q) * z + q`, where it stands at `0` and the
other robot at `1`. -/
def stdLook (γ : Colour) (p q : ℝ) : Event := .look γ p (p - q) q

@[simp] lemma after_stdLook (q : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l : ℝ)
    (γ : Colour) (p : ℝ) (h : p ≠ q) :
    (Robot.mk q κ ph n d l).after A (stdLook γ p q) =
      ⟨q, κ, .bw, (rule A κ γ).1, q + (p - q) * (rule A κ γ).2, l⟩ := by
  have hs : p - q ≠ 0 := sub_ne_zero.mpr h
  simp only [Robot.after, stdLook, sub_self, zero_div, div_self hs, rule]
  congr 1
  ring

@[simp] lemma after_bw_mk (p : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l : ℝ) :
    (Robot.mk p κ ph n d l).after A .bw = ⟨p, κ, .ew, n, d, l⟩ := rfl
@[simp] lemma after_ew_mk (p : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l : ℝ) :
    (Robot.mk p κ ph n d l).after A .ew = ⟨p, n, .bm, n, d, l⟩ := rfl
@[simp] lemma after_bm_mk (p : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l ℓ : ℝ) :
    (Robot.mk p κ ph n d l).after A (.bm ℓ) = ⟨p, κ, .em, n, d, ℓ⟩ := rfl
@[simp] lemma after_em_mk (p : ℝ) (κ : Colour) (ph : Phase) (n : Colour) (d l : ℝ) :
    (Robot.mk p κ ph n d l).after A .em = ⟨l, κ, .look, n, d, l⟩ := rfl

lemma after_bw (r : Robot) : r.after A .bw = { r with phase := .ew } := rfl
lemma after_ew (r : Robot) : r.after A .ew = { r with col := r.ncol, phase := .bm } := rfl
lemma after_bm (r : Robot) (ℓ : ℝ) :
    r.after A (.bm ℓ) = { r with land := ℓ, phase := .em } := rfl
lemma after_em (r : Robot) : r.after A .em = { r with pos := r.land, phase := .look } := rfl

@[simp] lemma enabled_stdLook (c : Config) (i : Fin 2) (γ : Colour) (p q : ℝ) :
    Enabled δ c i (stdLook γ p q) ↔
      (c i).phase = .look ∧ ReadableCol (c (other i)) γ ∧ ReadablePos (c (other i)) p ∧
        p - q ≠ 0 := Iff.rfl

@[simp] lemma enabled_bm (c : Config) (i : Fin 2) (ℓ : ℝ) :
    Enabled δ c i (.bm ℓ) ↔ (c i).phase = .bm ∧ min (c i).pos (c i).dest ≤ ℓ ∧
      ℓ ≤ max (c i).pos (c i).dest ∧ min δ |(c i).dest - (c i).pos| ≤ |ℓ - (c i).pos| := Iff.rfl

@[simp] lemma enabled_bw (c : Config) (i : Fin 2) : Enabled δ c i .bw ↔ (c i).phase = .bw :=
  Iff.rfl
@[simp] lemma enabled_ew (c : Config) (i : Fin 2) : Enabled δ c i .ew ↔ (c i).phase = .ew :=
  Iff.rfl
@[simp] lemma enabled_em (c : Config) (i : Fin 2) : Enabled δ c i .em ↔ (c i).phase = .em :=
  Iff.rfl

/-- Rigid motion is always allowed, whatever `δ`. -/
lemma enabled_bm_rigid (c : Config) (i : Fin 2) (h : (c i).phase = .bm) :
    Enabled δ c i (.bm (c i).dest) :=
  ⟨h, min_le_right _ _, le_max_right _ _, min_le_right _ _⟩

lemma col_or (κ κP : Colour) : κ = κP ∨ κ = !κP := by cases κ <;> cases κP <;> simp

attribute [segsimp] SegOK_cons SegOK_nil segEnd_cons segEnd_nil exec_cfg2_self exec_cfg2_other
  exec_cfg2_zero_one exec_cfg2_one_zero after_stdLook rule_self after_bw_mk after_ew_mk after_bm_mk
  after_em_mk enabled_stdLook enabled_bw enabled_ew enabled_bm enabled_em cfg2_self cfg2_other
  cfg2_zero_one cfg2_one_zero other_zero other_one other_other gathered_cfg2 Settled ReadableCol
  ReadablePos col_or ne_eq not_false_eq_true true_or or_true true_and and_true sub_ne_zero
  false_and and_false min_le_right le_max_right and_self eq_self_iff_true not_true_eq_false
  false_or or_false

lemma readableCol_flip (o : Robot) (γ : Colour) (h1 : o.phase = .ew) (h2 : o.ncol = !o.col) :
    ReadableCol o γ := by
  unfold ReadableCol
  cases γ <;> cases hc : o.col <;> simp_all

end

end RegularLights
