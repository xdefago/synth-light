import RegularLights.FlightFreeCheck
import Mathlib.Analysis.Real.Cardinality

/-!
# The flight game with every fraction: the checker is sound

A proof tree that `FF.checkTree` accepts is a proof: whatever the algorithm,
if its table satisfies the facts, the adversary reaches the outcome
`FF.GameStep`.

The meaning of the checker's objects is fixed by a context `FF.Ctx`: the
algorithm, the robot in flight, the colour, the place `x` of the idle robot,
the landing coordinate `t ≠ 0`, and the values `u` of the variables, with
`u 0 = 1`. A form `f` stands for the coordinate `t * f.ev u` (`Ctx.cd`) and for
the point `x ± t * f.ev u` (`Ctx.pt`). A node that introduces a variable
changes the value of `u` at that variable, which no form of the context
contains.
-/

namespace RegularLights

namespace FF

noncomputable section

/-! ## Forms -/

/-- The value of a form. -/
def Aff.ev (f : Aff) (u : ℕ → ℝ) : ℝ := (f.map fun p => (p.2 : ℝ) * u p.1).sum

@[simp] lemma ev_nil (u : ℕ → ℝ) : Aff.ev [] u = 0 := rfl

@[simp] lemma ev_cons (i : ℕ) (a : ℚ) (f : Aff) (u : ℕ → ℝ) :
    Aff.ev ((i, a) :: f) u = (a : ℝ) * u i + Aff.ev f u := by
  simp [Aff.ev]

lemma ev_ins (i : ℕ) (a : ℚ) (l : Aff) (u : ℕ → ℝ) :
    (Aff.ins i a l).ev u = (a : ℝ) * u i + l.ev u := by
  induction l with
  | nil =>
    by_cases h : a = 0
    · simp [Aff.ins, h]
    · simp [Aff.ins, h]
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    simp only [Aff.ins]
    split_ifs with h1 h2 h3 h4
    · subst h2; simp
    · simp
    · subst h3
      have : ((a + b : ℚ) : ℝ) = 0 := by exact_mod_cast h4
      simp only [ev_cons]
      push_cast at this
      linear_combination (-(u i)) * this
    · subst h3
      simp only [ev_cons]
      push_cast
      ring
    · simp only [ev_cons, ih]
      ring

@[simp] lemma ev_add (f g : Aff) (u : ℕ → ℝ) : (Aff.add f g).ev u = f.ev u + g.ev u := by
  induction f with
  | nil => simp [Aff.add]
  | cons p f ih =>
    obtain ⟨i, a⟩ := p
    have : Aff.add ((i, a) :: f) g = Aff.ins i a (Aff.add f g) := rfl
    rw [this, ev_ins, ih, ev_cons]
    ring

@[simp] lemma ev_neg (f : Aff) (u : ℕ → ℝ) : (Aff.neg f).ev u = -f.ev u := by
  induction f with
  | nil => simp [Aff.neg]
  | cons p f ih =>
    obtain ⟨i, a⟩ := p
    have : Aff.neg ((i, a) :: f) = (i, -a) :: Aff.neg f := rfl
    rw [this, ev_cons, ih, ev_cons]
    push_cast
    ring

@[simp] lemma ev_sub (f g : Aff) (u : ℕ → ℝ) : (Aff.sub f g).ev u = f.ev u - g.ev u := by
  simp [Aff.sub, sub_eq_add_neg]

lemma ev_map_mul (c : ℚ) (f : Aff) (u : ℕ → ℝ) :
    Aff.ev (f.map (fun p => (p.1, c * p.2))) u = c * f.ev u := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨i, a⟩ := p
    simp only [List.map_cons, ev_cons, ih]
    push_cast
    ring

@[simp] lemma ev_smul (c : ℚ) (f : Aff) (u : ℕ → ℝ) : (Aff.smul c f).ev u = c * f.ev u := by
  unfold Aff.smul
  split_ifs with h
  · simp [h]
  · exact ev_map_mul c f u

lemma ev_const (c : ℚ) {u : ℕ → ℝ} (hu : u 0 = 1) : (Aff.const c).ev u = c := by
  unfold Aff.const
  split_ifs with h
  · simp [h]
  · simp [hu]

@[simp] lemma ev_var (k : ℕ) (u : ℕ → ℝ) : (Aff.var k).ev u = u k := by
  simp [Aff.var]

lemma ev_coef_erase (k : ℕ) (f : Aff) (u : ℕ → ℝ) :
    f.ev u = (Aff.coef k f : ℝ) * u k + (Aff.erase k f).ev u := by
  induction f with
  | nil => simp [Aff.coef, Aff.erase]
  | cons p f ih =>
    obtain ⟨i, a⟩ := p
    by_cases h : i = k
    · subst h
      have h1 : Aff.coef i ((i, a) :: f) = a + Aff.coef i f := by simp [Aff.coef]
      have h2 : Aff.erase i ((i, a) :: f) = Aff.erase i f := by simp [Aff.erase]
      rw [h1, h2, ev_cons, ih]
      push_cast
      ring
    · have h1 : Aff.coef k ((i, a) :: f) = Aff.coef k f := by simp [Aff.coef, h]
      have h2 : Aff.erase k ((i, a) :: f) = (i, a) :: Aff.erase k f := by simp [Aff.erase, h]
      rw [h1, h2, ev_cons, ev_cons, ih]
      ring

/-- Replacing a variable by a form that has its value does not change the
value. -/
lemma ev_subst {k : ℕ} {rep : Aff} {u : ℕ → ℝ} (h : u k = rep.ev u) (f : Aff) :
    (Aff.subst k rep f).ev u = f.ev u := by
  rw [Aff.subst, ev_add, ev_smul, ev_coef_erase k f u, h]

lemma ev_update {n : ℕ} {f : Aff} (h : f.bdd n = true) (u : ℕ → ℝ) (x : ℝ) :
    f.ev (Function.update u n x) = f.ev u := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨i, a⟩ := p
    simp only [Aff.bdd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i ≠ n := Nat.ne_of_lt h.1
    rw [ev_cons, ev_cons, ih (by simpa [Aff.bdd] using h.2), Function.update_of_ne hi]

/-! ### Variables below a bound -/

lemma bdd_mono {n m : ℕ} (h : n ≤ m) {f : Aff} (hf : f.bdd n = true) : f.bdd m = true := by
  simp only [Aff.bdd, List.all_eq_true, decide_eq_true_eq] at hf ⊢
  exact fun p hp => lt_of_lt_of_le (hf p hp) h

lemma bdd_ins {n i : ℕ} (hi : i < n) (a : ℚ) {l : Aff} (hl : l.bdd n = true) :
    (Aff.ins i a l).bdd n = true := by
  induction l with
  | nil =>
    by_cases h : a = 0
    · simp [Aff.ins, h, Aff.bdd]
    · simp [Aff.ins, h, Aff.bdd, hi]
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    simp only [Aff.bdd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hl' : Aff.bdd n l = true := by simpa [Aff.bdd] using hl.2
    simp only [Aff.ins]
    split_ifs
    · simp [Aff.bdd, hl.1]; simpa [Aff.bdd] using hl.2
    · simp [Aff.bdd, hl.1, hi]; simpa [Aff.bdd] using hl.2
    · exact hl'
    · simp [Aff.bdd, hi]; simpa [Aff.bdd] using hl.2
    · have := ih hl'
      simp [Aff.bdd, hl.1]; simpa [Aff.bdd] using this

lemma bdd_add {n : ℕ} {f g : Aff} (hf : f.bdd n = true) (hg : g.bdd n = true) :
    (Aff.add f g).bdd n = true := by
  induction f with
  | nil => simpa [Aff.add] using hg
  | cons p f ih =>
    obtain ⟨i, a⟩ := p
    simp only [Aff.bdd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hf
    have : Aff.add ((i, a) :: f) g = Aff.ins i a (Aff.add f g) := rfl
    rw [this]
    exact bdd_ins hf.1 a (ih (by simpa [Aff.bdd] using hf.2))

lemma bdd_neg {n : ℕ} {f : Aff} (hf : f.bdd n = true) : (Aff.neg f).bdd n = true := by
  simp only [Aff.bdd, Aff.neg, List.all_eq_true, decide_eq_true_eq, List.mem_map] at hf ⊢
  rintro p ⟨q, hq, rfl⟩
  exact hf q hq

lemma bdd_sub {n : ℕ} {f g : Aff} (hf : f.bdd n = true) (hg : g.bdd n = true) :
    (Aff.sub f g).bdd n = true := bdd_add hf (bdd_neg hg)

lemma bdd_smul {n : ℕ} (c : ℚ) {f : Aff} (hf : f.bdd n = true) : (Aff.smul c f).bdd n = true := by
  unfold Aff.smul
  split_ifs
  · rfl
  · simp only [Aff.bdd, List.all_eq_true, decide_eq_true_eq, List.mem_map] at hf ⊢
    rintro p ⟨q, hq, rfl⟩
    exact hf q hq

lemma bdd_const {n : ℕ} (hn : 0 < n) (c : ℚ) : (Aff.const c).bdd n = true := by
  unfold Aff.const
  split_ifs
  · rfl
  · simp [Aff.bdd, hn]

lemma bdd_var {n k : ℕ} (hk : k < n) : (Aff.var k).bdd n = true := by
  simp [Aff.var, Aff.bdd, hk]

lemma bdd_nil (n : ℕ) : Aff.bdd n [] = true := rfl

lemma bdd_erase {n : ℕ} (k : ℕ) {f : Aff} (hf : f.bdd n = true) : (Aff.erase k f).bdd n = true := by
  simp only [Aff.bdd, Aff.erase, List.all_eq_true, decide_eq_true_eq, List.mem_filter] at hf ⊢
  exact fun p hp => hf p hp.1

lemma bdd_subst {n : ℕ} (k : ℕ) {rep f : Aff} (hr : rep.bdd n = true) (hf : f.bdd n = true) :
    (Aff.subst k rep f).bdd n = true :=
  bdd_add (bdd_smul _ hr) (bdd_erase k hf)

/-! ## Certificates -/

/-- Every form of the region is positive at `u`. -/
def Pos (Γ : List Aff) (u : ℕ → ℝ) : Prop := ∀ g ∈ Γ, 0 < g.ev u

lemma combo_sound {Γ : List Aff} {u : ℕ → ℝ} (hΓ : Pos Γ u) :
    ∀ (ts : List (ℕ × ℚ)) (r : Aff), combo Γ ts = some r →
      0 ≤ r.ev u ∧ (ts ≠ [] → 0 < r.ev u) := by
  intro ts
  induction ts with
  | nil =>
    intro r h
    simp only [combo, Option.some.injEq] at h
    subst h
    simp
  | cons x ts ih =>
    obtain ⟨j, l⟩ := x
    intro r h
    simp only [combo] at h
    split at h
    · rename_i g r' hg hr'
      split_ifs at h with hl
      simp only [Option.some.injEq] at h
      subst h
      have hgpos : 0 < g.ev u := hΓ g (List.mem_of_getElem? hg)
      have hr := (ih r' hr').1
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      have : 0 < (Aff.add (Aff.smul l g) r').ev u := by
        rw [ev_add, ev_smul]
        have := mul_pos hl' hgpos
        linarith
      exact ⟨this.le, fun _ => this⟩
    · exact absurd h (by simp)

lemma PosCert.sound {Γ : List Aff} {u : ℕ → ℝ} (hu : u 0 = 1) (hΓ : Pos Γ u) {f : Aff}
    {c : PosCert} (h : c.check Γ f = true) : 0 < f.ev u := by
  unfold PosCert.check at h
  split at h
  · rename_i r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨h0, h1⟩, rfl⟩ := h
    obtain ⟨hr0, hr1⟩ := combo_sound hΓ _ _ hr
    rw [ev_add, ev_const _ hu]
    have h0' : (0 : ℝ) ≤ c.c0 := by exact_mod_cast h0
    rcases h1 with h1 | h1
    · have : (0 : ℝ) < c.c0 := by exact_mod_cast h1
      linarith
    · have := hr1 h1
      linarith
  · exact absurd h (by simp)

/-- The certificate gives the sign that it announces. -/
lemma NeCert.sign {Γ : List Aff} {u : ℕ → ℝ} (hu : u 0 = 1) (hΓ : Pos Γ u) {f : Aff}
    {c : NeCert} (h : c.check Γ f = true) :
    (c.isPos = true → 0 < f.ev u) ∧ (c.isPos = false → f.ev u < 0) := by
  cases c with
  | pos c => exact ⟨fun _ => PosCert.sound hu hΓ h, fun h' => absurd h' (by simp [NeCert.isPos])⟩
  | neg c =>
    have := PosCert.sound hu hΓ (f := Aff.neg f) h
    rw [ev_neg] at this
    exact ⟨fun h' => absurd h' (by simp [NeCert.isPos]), fun _ => by linarith⟩

lemma NeCert.sound {Γ : List Aff} {u : ℕ → ℝ} (hu : u 0 = 1) (hΓ : Pos Γ u) {f : Aff}
    {c : NeCert} (h : c.check Γ f = true) : f.ev u ≠ 0 := by
  obtain ⟨h1, h2⟩ := NeCert.sign hu hΓ h
  cases hp : c.isPos
  · exact (h2 hp).ne
  · exact (h1 hp).ne'

lemma GeCert.sound {Γ : List Aff} {u : ℕ → ℝ} (hu : u 0 = 1) (hΓ : Pos Γ u) {f : Aff}
    {c : GeCert} (h : c.check Γ f = true) : 0 ≤ f.ev u := by
  cases c with
  | zero =>
    simp only [GeCert.check, decide_eq_true_eq] at h
    rw [h, ev_nil]
  | pos c => exact (PosCert.sound hu hΓ h).le

/-- `p` between `a` and `b`. -/
def Between (a p b : ℝ) : Prop := (a ≤ p ∧ p ≤ b) ∨ (b ≤ p ∧ p ≤ a)

lemma Btw.sound {Γ : List Aff} {u : ℕ → ℝ} (hu : u 0 = 1) (hΓ : Pos Γ u) {a p b : Aff}
    {c : Btw} (h : c.check Γ a p b = true) : Between (a.ev u) (p.ev u) (b.ev u) := by
  cases c with
  | up c1 c2 =>
    simp only [Btw.check, Bool.and_eq_true] at h
    have h1 := GeCert.sound hu hΓ h.1
    have h2 := GeCert.sound hu hΓ h.2
    rw [ev_sub] at h1 h2
    exact Or.inl ⟨by linarith, by linarith⟩
  | down c1 c2 =>
    simp only [Btw.check, Bool.and_eq_true] at h
    have h1 := GeCert.sound hu hΓ h.1
    have h2 := GeCert.sound hu hΓ h.2
    rw [ev_sub] at h1 h2
    exact Or.inr ⟨by linarith, by linarith⟩

lemma Between.min_max {a p b : ℝ} (h : Between a p b) : min a b ≤ p ∧ p ≤ max a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩

/-- An affine map keeps a point between two others. -/
lemma Between.affine {a p b : ℝ} (h : Between a p b) (x m : ℝ) :
    Between (x + m * a) (x + m * p) (x + m * b) := by
  rcases le_total 0 m with hm | hm
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩

/-! ## The algorithms, and the outcome of a step of the game -/

/-- At the coordinates up to `ε`: the fractions lie between `0` and `1`, no
entry keeps and stays, and at no coordinate do both colours stay. -/
structure FreeZone (A : Algorithm) (ε : ℝ) : Prop where
  range : ∀ κ y, y ≠ 0 → |y| ≤ ε → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1
  keep : ∀ κ y, y ≠ 0 → |y| ≤ ε → ncU A κ y = κ → lamU A κ y ≠ 0
  stay : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 → lamU A (!κ) y ≠ 0

/-- The entry keeps, or reaches: when both robots are idle there, a flight
starts that is not doomed. -/
def Launch (A : Algorithm) (κ : Colour) (y : ℝ) : Prop := ncU A κ y = κ ∨ lamU A κ y = 1

/-- Both robots idle with colour `κ` at the coordinate `y`: the entry keeps,
or reaches, or it flips in place and the entry of the other colour keeps or
reaches. -/
def GoodIdle (A : Algorithm) (κ : Colour) (y : ℝ) : Prop :=
  Launch A κ y ∨ (ncU A κ y = !κ ∧ lamU A κ y = 0 ∧ Launch A (!κ) y)

/-- The outcome of one step of the game, as `RegularLights.GameStep` with the
idle outcome of this file. -/
def GameStep (δ : ℝ) (A : Algorithm) (i : Fin 2) (lo hi : ℝ) (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (∀ e ∈ l, FixedFrame sg e) ∧ (i, Event.em) ∈ l ∧
    ((∃ (κ' : Colour) (pz px : ℝ), segEnd A c l = cfg2 i (rIdle pz κ') (rIdle px κ') ∧
        pz ≠ px ∧ (lo ≤ pz ∧ pz ≤ hi) ∧ (lo ≤ px ∧ px ≤ hi) ∧
        GoodIdle A κ' (co (other i) pz px)) ∨
     (∃ (j : Fin 2) (κ' : Colour) (a ℓ x : ℝ), segEnd A c l = flightCfg j κ' a ℓ x ∧ a ≠ ℓ ∧
        x ≠ ℓ ∧ (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ ℓ ∧ ℓ ≤ hi) ∧ (lo ≤ x ∧ x ≤ hi) ∧
        ¬ Doomed A κ' (co (other j) a x) (co (other j) ℓ x) ∧ (other j, Event.em) ∈ l))

/-! ## The meaning of the checker's objects -/

/-- A context: the algorithm, the robot `i` in flight at the start, the colour
`κ` of that flight, the place `x` of the idle robot, the landing coordinate
`t`, and the values `u` of the variables. -/
structure Ctx where
  δ : ℝ
  A : Algorithm
  ε : ℝ
  i : Fin 2
  κ : Colour
  x : ℝ
  t : ℝ
  u : ℕ → ℝ
  ht : t ≠ 0
  hz : FreeZone A ε
  hu : u 0 = 1

namespace Ctx

variable (c : Ctx)

/-- The same context, with the value `v` for the variable `k`. -/
def upd (k : ℕ) (v : ℝ) (hk : k ≠ 0) : Ctx :=
  { c with u := Function.update c.u k v
           hu := by rw [Function.update_of_ne (Ne.symm hk)]; exact c.hu }

@[simp] lemma evc (q : ℚ) : (Aff.const q).ev c.u = q := ev_const q c.hu

/-- The orientation of the robot that is idle at the start. -/
def sgm : ℝ := sg (other c.i)

lemma sgm_mul_sgm : c.sgm * c.sgm = 1 := sg_mul_sg _

lemma sgm_ne : c.sgm ≠ 0 := sg_ne_zero _

/-- The point that a form stands for. -/
def pt (f : Aff) : ℝ := c.x + c.sgm * (c.t * f.ev c.u)

/-- The coordinate that a form stands for. -/
def cd (f : Aff) : ℝ := c.t * f.ev c.u

/-- The colour that a relative colour stands for. -/
def rc (b : Bool) : Colour := xor c.κ b

lemma pt_ne {f g : Aff} (h : (Aff.sub f g).ev c.u ≠ 0) : c.pt f ≠ c.pt g := by
  intro he
  apply h
  rw [ev_sub]
  have h0 : c.sgm * (c.t * (f.ev c.u - g.ev c.u)) = 0 := by
    unfold pt at he
    linarith
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 c.sgm_ne
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 c.ht
    · exact h2

lemma cd_ne {f : Aff} (h : f.ev c.u ≠ 0) : c.cd f ≠ 0 := mul_ne_zero c.ht h

lemma pt_between {a p b : Aff} (h : Between (a.ev c.u) (p.ev c.u) (b.ev c.u)) :
    Between (c.pt a) (c.pt p) (c.pt b) := by
  have := h.affine c.x (c.sgm * c.t)
  simpa only [pt, mul_assoc] using this

lemma cd_between {a p b : Aff} (h : Between (a.ev c.u) (p.ev c.u) (b.ev c.u)) :
    Between (c.cd a) (c.cd p) (c.cd b) := by
  have := h.affine 0 c.t
  simpa only [cd, zero_add] using this

/-- The robot that a robot of the checker stands for: `z` is `i`. -/
def ri (b : Bool) : Fin 2 := if b then c.i else other c.i

lemma ri_not (b : Bool) : c.ri (!b) = other (c.ri b) := by
  cases b <;> simp [ri]

/-- The coordinate at which a robot standing at `q` sees the point `p`. -/
lemma co_ri (b : Bool) (p q : Aff) :
    co (c.ri b) (c.pt p) (c.pt q) = c.cd (if b then Aff.sub q p else Aff.sub p q) := by
  cases b
  · simp only [ri, Bool.false_eq_true, if_false, co, pt, cd, ev_sub]
    rw [show sg (other c.i) = c.sgm from rfl]
    linear_combination (c.t * (p.ev c.u - q.ev c.u)) * c.sgm_mul_sgm
  · have h1 : sg c.i = -c.sgm := by
      rw [sgm, sg_other]; ring
    simp only [ri, if_true, co, pt, cd, ev_sub, h1]
    linear_combination (-(c.t * (p.ev c.u - q.ev c.u))) * c.sgm_mul_sgm

/-- The state of a robot. -/
def rob (r : SRob) : Robot :=
  match r.ph with
  | .I => rIdle (c.pt r.pos) (c.rc r.col)
  | .P => rPend (c.pt r.pos) (c.rc r.col) (c.rc r.ncol) (c.pt r.dest)
  | .M => rFly (c.pt r.pos) (c.rc r.col) (c.pt r.dest)

lemma rob_pos (r : SRob) : (c.rob r).pos = c.pt r.pos := by
  unfold rob
  split <;> rfl

lemma not_settled {r : SRob} (hph : r.ph ≠ .I) (h : c.pt r.dest ≠ c.pt r.pos) :
    ¬ Settled (c.rob r) (c.rob r).pos := by
  unfold rob
  split
  · rename_i h0
    exact absurd h0 hph
  · simpa [rPend, Settled] using h
  · simpa [rFly, Settled] using h

/-- The configuration of a state. -/
def cfg (σ : St) : Config := cfg2 c.i (c.rob σ.z) (c.rob σ.x)

lemma cfg_eq (σ : St) (b : Bool) :
    c.cfg σ = cfg2 (c.ri b) (c.rob (σ.get b)) (c.rob (σ.get (!b))) := by
  cases b
  · simp only [cfg, ri, St.get, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    exact cfg2_swap _ _ _
  · simp only [cfg, ri, St.get, if_true, Bool.not_true, Bool.false_eq_true, if_false]

end Ctx

@[simp] lemma get_set_self (σ : St) (b : Bool) (r : SRob) : (σ.set b r).get b = r := by
  cases b <;> simp [St.get, St.set]

@[simp] lemma get_set_not (σ : St) (b : Bool) (r : SRob) : (σ.set b r).get (!b) = σ.get (!b) := by
  cases b <;> simp [St.get, St.set]

@[simp] lemma get_done (σ : St) (b b' : Bool) : (σ.done b).get b' = σ.get b' := by
  cases b <;> cases b' <;> simp [St.get, St.done]

@[simp] lemma set_dx (σ : St) (b : Bool) (r : SRob) : (σ.set b r).dx = σ.dx := by
  cases b <;> simp [St.set]

@[simp] lemma set_dz (σ : St) (b : Bool) (r : SRob) : (σ.set b r).dz = σ.dz := by
  cases b <;> simp [St.set]

namespace Ctx

variable (c : Ctx)

lemma cfg_set (σ : St) (b : Bool) (r : SRob) :
    c.cfg (σ.set b r) = cfg2 (c.ri b) (c.rob r) (c.rob (σ.get (!b))) := by
  rw [c.cfg_eq _ b, get_set_self, get_set_not]

lemma cfg_done (σ : St) (b : Bool) : c.cfg (σ.done b) = c.cfg σ := by
  cases b <;> rfl

/-- The meaning of a fact. -/
def holds : Fact → Prop
  | .ent col y fl d => c.cd y ≠ 0 ∧ |c.cd y| ≤ c.ε ∧
      ncU c.A (c.rc col) (c.cd y) = xor (c.rc col) fl ∧
      lamU c.A (c.rc col) (c.cd y) * c.cd y = c.cd d
  | .ray col h => FlipRay c.A (c.rc col) (c.cd h)
  | .seg col s t => |c.cd s| ≤ c.ε ∧ |c.cd t| ≤ c.ε ∧
      ∀ z, z ≠ 0 → min (c.cd s) (c.cd t) ≤ z → z ≤ max (c.cd s) (c.cd t) →
        ncU c.A (c.rc col) z = !(c.rc col) ∧ lamU c.A (c.rc col) z = 0
  | .pos col => ∀ y, 0 < y * c.t → |y| ≤ c.ε → ncU c.A (c.rc col) y ≠ c.rc col
  | .neg col => ∀ y, y * c.t < 0 → |y| ≤ c.ε → ncU c.A (c.rc col) y ≠ c.rc col

lemma lookup_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) {col : Bool} {y : Aff} {fl : Bool}
    {d : Aff} (h : lookup Φ col y = some (fl, d)) : c.holds (.ent col y fl d) := by
  induction Φ with
  | nil => simp [lookup] at h
  | cons φ Φ ih =>
    have hΦ' : ∀ φ ∈ Φ, c.holds φ := fun φ' h' => hΦ φ' (List.mem_cons_of_mem _ h')
    cases φ with
    | ent c' y' fl' d' =>
      simp only [lookup] at h
      split_ifs at h with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hΦ _ List.mem_cons_self
      · exact ih hΦ' h
    | ray c' h' => exact ih hΦ' (by simpa [lookup] using h)
    | seg c' s' t' => exact ih hΦ' (by simpa [lookup] using h)
    | pos c' => exact ih hΦ' (by simpa [lookup] using h)
    | neg c' => exact ih hΦ' (by simpa [lookup] using h)

end Ctx

/-! ## Steps and paths -/

namespace Ctx

variable (c : Ctx)

/-- Every place lies between `lo` and `hi`, and a robot in flight has taken its
colour. -/
def Inv (lo hi : ℝ) (σ : St) : Prop :=
  ∀ b, (lo ≤ c.pt (σ.get b).pos ∧ c.pt (σ.get b).pos ≤ hi) ∧
    (lo ≤ c.pt (σ.get b).dest ∧ c.pt (σ.get b).dest ≤ hi) ∧
    ((σ.get b).ph = .M → (σ.get b).ncol = (σ.get b).col)

lemma inv_set {lo hi : ℝ} {σ : St} (h : c.Inv lo hi σ) (b : Bool) (r : SRob)
    (h1 : lo ≤ c.pt r.pos ∧ c.pt r.pos ≤ hi) (h2 : lo ≤ c.pt r.dest ∧ c.pt r.dest ≤ hi)
    (h3 : r.ph = .M → r.ncol = r.col) : c.Inv lo hi (σ.set b r) := by
  intro b'
  by_cases hb : b' = b
  · subst hb
    simp only [get_set_self]
    exact ⟨h1, h2, h3⟩
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb'
    simp only [get_set_not]
    exact h _

lemma inv_done {lo hi : ℝ} {σ : St} (h : c.Inv lo hi σ) (b : Bool) : c.Inv lo hi (σ.done b) := by
  intro b'
  simp only [get_done]
  exact h b'

/-- A segment leads from one state to another. The flags record the robots
that complete a cycle. -/
def Reach (lo hi : ℝ) (σ σ' : St) : Prop :=
  ∃ l : Seg, SegOK c.δ c.A (c.cfg σ) l ∧ segEnd c.A (c.cfg σ) l = c.cfg σ' ∧
    (∀ e ∈ l, FixedFrame sg e) ∧
    (σ'.dx = true → σ.dx = true ∨ (other c.i, Event.em) ∈ l) ∧
    (σ'.dz = true → σ.dz = true ∨ (c.i, Event.em) ∈ l) ∧ c.Inv lo hi σ'

lemma reach_refl {lo hi : ℝ} {σ : St} (h : c.Inv lo hi σ) : c.Reach lo hi σ σ :=
  ⟨[], trivial, rfl, fun _ he => absurd he (List.not_mem_nil), fun h => Or.inl h,
    fun h => Or.inl h, h⟩

lemma reach_trans {lo hi : ℝ} {σ σ' σ'' : St} (h1 : c.Reach lo hi σ σ')
    (h2 : c.Reach lo hi σ' σ'') : c.Reach lo hi σ σ'' := by
  obtain ⟨l1, ok1, e1, f1, x1, z1, -⟩ := h1
  obtain ⟨l2, ok2, e2, f2, x2, z2, inv2⟩ := h2
  refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, by rw [e1]; exact ok2⟩, ?_,
    frames_append f1 f2, ?_, ?_, inv2⟩
  · rw [segEnd_append, e1, e2]
  · intro h
    rcases x2 h with h | h
    · rcases x1 h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_right _ h)
  · intro h
    rcases z2 h with h | h
    · rcases z1 h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_right _ h)

lemma flags_done (σ : St) (i : Bool) (r : SRob) (l : Seg) (hem : (c.ri i, Event.em) ∈ l) :
    (((σ.set i r).done i).dx = true → σ.dx = true ∨ (other c.i, Event.em) ∈ l) ∧
      (((σ.set i r).done i).dz = true → σ.dz = true ∨ (c.i, Event.em) ∈ l) := by
  cases i
  · exact ⟨fun _ => Or.inr (by simpa [ri] using hem),
      fun h => Or.inl (by simpa [St.done, St.set] using h)⟩
  · exact ⟨fun h => Or.inl (by simpa [St.done, St.set] using h),
      fun _ => Or.inr (by simpa [ri] using hem)⟩

lemma frames_plain {l : Seg} (h : ∀ e ∈ l, ∀ γ p s t, e.2 ≠ Event.look γ p s t) :
    ∀ e ∈ l, FixedFrame sg e := by
  rintro ⟨i, e⟩ he
  cases e with
  | look γ p s t => exact absurd rfl (h _ he γ p s t)
  | _ => trivial

/-- The robot completes its cycle. -/
lemma comp_sound {Γ : List Aff} {Φ : List Fact} {lo hi : ℝ} (hΓ : Pos Γ c.u) {σ σ' : St}
    {i : Bool} {s : Side} (hinv : c.Inv lo hi σ) (h : step Γ Φ σ (.comp i s) = some σ') :
    c.Reach lo hi σ σ' := by
  simp only [step] at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hph, hs⟩ := hc
  have hside : c.pt (σ.get i).dest ≠ (c.rob (σ.get (!i))).pos ∨
      ¬ Settled (c.rob (σ.get (!i))) (c.rob (σ.get (!i))).pos := by
    cases s with
    | apart cc =>
      left
      rw [c.rob_pos]
      exact c.pt_ne (NeCert.sound c.hu hΓ hs)
    | owes cc =>
      right
      simp only [Side.check, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact c.not_settled hs.1 (c.pt_ne (NeCert.sound c.hu hΓ hs.2))
  obtain ⟨⟨hp1, hp2⟩, ⟨hd1, hd2⟩, hM⟩ := hinv i
  have hinv' : c.Inv lo hi ((σ.set i (σ.get i).complete).done i) :=
    c.inv_done (c.inv_set hinv i (σ.get i).complete ⟨hd1, hd2⟩ ⟨hd1, hd2⟩
      (fun h => absurd h (by simp [SRob.complete]))) i
  have hend : c.cfg ((σ.set i (σ.get i).complete).done i) =
      cfg2 (c.ri i) (rIdle (c.pt (σ.get i).dest) (c.rc (σ.get i).ncol)) (c.rob (σ.get (!i))) := by
    rw [c.cfg_done, c.cfg_set]
    rfl
  cases hP : (σ.get i).ph with
  | I => exact absurd hP hph
  | P =>
    have hrob : c.rob (σ.get i) = rPend (c.pt (σ.get i).pos) (c.rc (σ.get i).col)
        (c.rc (σ.get i).ncol) (c.pt (σ.get i).dest) := by
      unfold rob; rw [hP]
    obtain ⟨ok, e⟩ := gComp_ok (δ := c.δ) (A := c.A) (c.ri i) (c.pt (σ.get i).pos)
      (c.pt (σ.get i).dest) (c.rc (σ.get i).col) (c.rc (σ.get i).ncol) (c.rob (σ.get (!i))) hside
    have hmem : (c.ri i, Event.em) ∈ [(c.ri i, Event.ew), (c.ri i, .bm (c.pt (σ.get i).dest)),
        (c.ri i, .em)] := by simp
    obtain ⟨fx, fz⟩ := c.flags_done σ i (σ.get i).complete _ hmem
    refine ⟨[(c.ri i, Event.ew), (c.ri i, .bm (c.pt (σ.get i).dest)), (c.ri i, .em)], ?_, ?_,
      frames_plain (by simp), fx, fz, hinv'⟩
    · rw [c.cfg_eq σ i, hrob]; exact ok
    · rw [c.cfg_eq σ i, hrob, e, hend]
  | M =>
    have hrob : c.rob (σ.get i) = rFly (c.pt (σ.get i).pos) (c.rc (σ.get i).col)
        (c.pt (σ.get i).dest) := by
      unfold rob; rw [hP]
    obtain ⟨ok, e⟩ := gLand_ok (δ := c.δ) (A := c.A) (c.ri i) (c.pt (σ.get i).pos)
      (c.pt (σ.get i).dest) (c.rc (σ.get i).col) (c.rob (σ.get (!i))) hside
    have hmem : (c.ri i, Event.em) ∈ [(c.ri i, Event.em)] := by simp
    obtain ⟨fx, fz⟩ := c.flags_done σ i (σ.get i).complete _ hmem
    refine ⟨[(c.ri i, Event.em)], ?_, ?_, frames_plain (by simp), fx, fz, hinv'⟩
    · rw [c.cfg_eq σ i, hrob]; exact ok
    · rw [c.cfg_eq σ i, hrob, e, hend, hM hP]

/-- The robot takes off. -/
lemma adv_sound {Γ : List Aff} {Φ : List Fact} {lo hi : ℝ} (hΓ : Pos Γ c.u) {σ σ' : St}
    {j : Bool} {cc : NeCert} (hinv : c.Inv lo hi σ) (h : step Γ Φ σ (.adv j cc) = some σ') :
    c.Reach lo hi σ σ' := by
  simp only [step] at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hP, hs⟩ := hc
  have hne : c.pt (σ.get j).dest ≠ c.pt (σ.get j).pos := c.pt_ne (NeCert.sound c.hu hΓ hs)
  obtain ⟨hp, hd, -⟩ := hinv j
  have hrob : c.rob (σ.get j) = rPend (c.pt (σ.get j).pos) (c.rc (σ.get j).col)
      (c.rc (σ.get j).ncol) (c.pt (σ.get j).dest) := by
    unfold rob; rw [hP]
  obtain ⟨ok, e⟩ := gAdv_ok (δ := c.δ) (A := c.A) (c.ri j) (c.pt (σ.get j).pos)
    (c.pt (σ.get j).dest) (c.rc (σ.get j).col) (c.rc (σ.get j).ncol) (c.rob (σ.get (!j))) hne
  refine ⟨[(c.ri j, Event.ew), (c.ri j, .bm (c.pt (σ.get j).dest))], ?_, ?_,
    frames_plain (by simp), fun h => Or.inl (by simpa using h),
    fun h => Or.inl (by simpa using h),
    c.inv_set hinv j ⟨(σ.get j).pos, (σ.get j).ncol, (σ.get j).ncol, (σ.get j).dest, .M⟩ hp hd
      (fun _ => rfl)⟩
  · rw [c.cfg_eq σ j, hrob]; exact ok
  · rw [c.cfg_eq σ j, hrob, e, c.cfg_set]; rfl

/-- The destination of a robot that uses an entry with the displacement `d`. -/
lemma pt_dest (b : Bool) (pos p d : Aff) {lam : ℝ}
    (h : lam * c.cd (if b then Aff.sub pos p else Aff.sub p pos) = c.cd d) :
    c.pt (if b then Aff.sub pos d else Aff.add pos d) = c.pt pos + (c.pt p - c.pt pos) * lam := by
  cases b
  · simp only [Bool.false_eq_true, if_false, cd, pt, ev_sub, ev_add] at h ⊢
    linear_combination (-c.sgm) * h
  · simp only [if_true, cd, pt, ev_sub] at h ⊢
    linear_combination c.sgm * h

/-- An idle robot Looks at the place `p`. -/
lemma look_sound {Φ : List Fact} {lo hi : ℝ} (hΦ : ∀ φ ∈ Φ, c.holds φ) {σ σ' : St} {b : Bool}
    {p : Aff} (hinv : c.Inv lo hi σ) (h : look Φ σ b p = some σ') (hI : (σ.get b).ph = .I)
    (hpq : (Aff.sub p (σ.get b).pos).ev c.u ≠ 0)
    (hc : ReadableCol (c.rob (σ.get (!b))) (c.rc (σ.get b).col))
    (hp : ReadablePos (c.rob (σ.get (!b))) (c.pt p))
    (hng : c.pt (σ.get b).pos ≠ (c.rob (σ.get (!b))).pos ∨
      ¬ Settled (c.rob (σ.get (!b))) (c.rob (σ.get (!b))).pos)
    (hbox : lo ≤ c.pt p ∧ c.pt p ≤ hi) : c.Reach lo hi σ σ' := by
  have hlook : look Φ σ b p =
      match lookup Φ (σ.get b).col
        (if b then Aff.sub (σ.get b).pos p else Aff.sub p (σ.get b).pos) with
      | some (fl, d) => some (σ.set b ⟨(σ.get b).pos, (σ.get b).col, xor (σ.get b).col fl,
          if b then Aff.sub (σ.get b).pos d else Aff.add (σ.get b).pos d, .P⟩)
      | none => none := rfl
  rw [hlook] at h
  cases hk : lookup Φ (σ.get b).col
      (if b then Aff.sub (σ.get b).pos p else Aff.sub p (σ.get b).pos) with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some e0 =>
    obtain ⟨fl, d⟩ := e0
    rw [hk] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hy0, hyε, hnc, hdisp⟩ := c.lookup_sound hΦ hk
    have hco := c.co_ri b p (σ.get b).pos
    have hrob : c.rob (σ.get b) = rIdle (c.pt (σ.get b).pos) (c.rc (σ.get b).col) := by
      unfold rob; rw [hI]
    obtain ⟨ok, e⟩ := gLook_ok (δ := c.δ) (A := c.A) (c.ri b) (c.pt (σ.get b).pos)
      (c.rc (σ.get b).col) (c.rob (σ.get (!b))) (c.pt p) (c.pt_ne hpq) hc hp hng
    rw [hco, hnc] at e
    obtain ⟨hpos, -, -⟩ := hinv b
    obtain ⟨hl0, hl1⟩ := c.hz.range _ _ hy0 hyε
    have hdest := c.pt_dest b (σ.get b).pos p d hdisp
    refine ⟨[(c.ri b, oLook (c.ri b) (c.rc (σ.get b).col) (c.pt p) (c.pt (σ.get b).pos)),
        (c.ri b, .bw)], ?_, ?_, ?_, fun h => Or.inl (by simpa using h),
      fun h => Or.inl (by simpa using h),
      c.inv_set hinv b ⟨(σ.get b).pos, (σ.get b).col, xor (σ.get b).col fl,
        if b then Aff.sub (σ.get b).pos d else Aff.add (σ.get b).pos d, .P⟩ hpos ?_
        (fun h => absurd h (by simp))⟩
    · rw [c.cfg_eq σ b, hrob]; exact ok
    · rw [c.cfg_eq σ b, hrob, e, c.cfg_set]
      unfold rob
      simp only [hdest, rc, Bool.xor_assoc]
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact fixedFrame_oLook _ _ _ _
      · trivial
    · show lo ≤ c.pt (if b then Aff.sub (σ.get b).pos d else Aff.add (σ.get b).pos d) ∧ _
      rw [hdest]
      exact box_combo hpos hbox hl0 hl1

lemma readableCol_of {r : SRob} {col : Bool} (h : (r.ph ≠ .M ∧ r.col = col) ∨
    (r.ph = .P ∧ r.ncol = col) ∨ (r.ph = .M ∧ r.col = col)) :
    ReadableCol (c.rob r) (c.rc col) := by
  unfold rob
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · split
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rename_i hM; exact absurd hM h1
  · rw [h1]; exact Or.inr ⟨rfl, rfl⟩
  · rw [h1]; exact Or.inl rfl

/-- One step of a path. -/
lemma step_sound {Γ : List Aff} {Φ : List Fact} {lo hi : ℝ} (hΓ : Pos Γ c.u)
    (hΦ : ∀ φ ∈ Φ, c.holds φ) {σ σ' : St} (hinv : c.Inv lo hi σ) :
    ∀ s : Step, step Γ Φ σ s = some σ' → c.Reach lo hi σ σ' := by
  intro s h
  cases s with
  | comp i s => exact c.comp_sound hΓ hinv h
  | adv j cc => exact c.adv_sound hΓ hinv h
  | old i cc =>
    simp only [step] at h
    split_ifs at h with hc
    obtain ⟨hI, hM, hcol, hs⟩ := hc
    have hne := NeCert.sound c.hu hΓ hs
    refine c.look_sound hΦ hinv h hI hne (c.readableCol_of (Or.inl ⟨hM, hcol⟩))
      (Or.inl (c.rob_pos _).symm) (Or.inl ?_) (hinv _).1
    rw [c.rob_pos]
    exact (c.pt_ne hne).symm
  | new i cc =>
    simp only [step] at h
    split_ifs at h with hc
    obtain ⟨hI, hP, hcol, hs⟩ := hc
    have hne := NeCert.sound c.hu hΓ hs
    refine c.look_sound hΦ hinv h hI hne (c.readableCol_of (Or.inr (Or.inl ⟨hP, hcol⟩)))
      (Or.inl (c.rob_pos _).symm) (Or.inl ?_) (hinv _).1
    rw [c.rob_pos]
    exact (c.pt_ne hne).symm
  | path i y bt s cc =>
    simp only [step] at h
    generalize (if i = true then Aff.sub (σ.get i).pos y else Aff.add (σ.get i).pos y) = p at h
    split_ifs at h with hc
    obtain ⟨hI, hM, hcol, hbt, hs, hcc⟩ := hc
    have hne := NeCert.sound c.hu hΓ hcc
    have hbtw := c.pt_between (Btw.sound c.hu hΓ hbt)
    have hrob : c.rob (σ.get (!i)) = rFly (c.pt (σ.get (!i)).pos) (c.rc (σ.get (!i)).col)
        (c.pt (σ.get (!i)).dest) := by
      unfold rob; rw [hM]
    obtain ⟨hop, hod, -⟩ := hinv (!i)
    refine c.look_sound hΦ hinv h hI hne (c.readableCol_of (Or.inr (Or.inr ⟨hM, hcol⟩))) ?_ ?_ ?_
    · rw [hrob]
      exact Or.inr ⟨rfl, hbtw.min_max⟩
    · cases s with
      | apart c1 =>
        left
        rw [c.rob_pos]
        exact c.pt_ne (NeCert.sound c.hu hΓ hs)
      | owes c1 =>
        right
        simp only [Side.check, Bool.true_and] at hs
        exact c.not_settled (by rw [hM]; simp) (c.pt_ne (NeCert.sound c.hu hΓ hs))
    · rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans hop.1 h1, le_trans h2 hod.2⟩
      · exact ⟨le_trans hod.1 h1, le_trans h2 hop.2⟩

/-- A path. -/
lemma run_sound {Γ : List Aff} {Φ : List Fact} {lo hi : ℝ} (hΓ : Pos Γ c.u)
    (hΦ : ∀ φ ∈ Φ, c.holds φ) :
    ∀ (ss : List Step) (σ σ' : St), c.Inv lo hi σ → run Γ Φ σ ss = some σ' →
      c.Reach lo hi σ σ' := by
  intro ss
  induction ss with
  | nil =>
    intro σ σ' hinv h
    simp only [run, Option.some.injEq] at h
    subst h
    exact c.reach_refl hinv
  | cons s ss ih =>
    intro σ σ' hinv h
    simp only [run] at h
    split at h
    · rename_i σ1 h1
      have r1 := c.step_sound hΓ hΦ hinv s h1
      exact c.reach_trans r1 (ih σ1 σ' r1.choose_spec.2.2.2.2.2 h)
    · exact absurd h (by simp)

end Ctx

/-! ## Contradictions -/

namespace Ctx

variable (c : Ctx)

lemma rc_ne {c1 c2 : Bool} (h : c1 ≠ c2) : c.rc c2 = !(c.rc c1) := by
  cases c1 <;> cases c2 <;> simp_all [rc]

lemma rc_not (b : Bool) : c.rc (!b) = !(c.rc b) := by
  cases b <;> simp [rc]

lemma rc_false : c.rc false = c.κ := by simp [rc]

lemma rc_true : c.rc true = !c.κ := by simp [rc]

@[simp] lemma cd_nil : c.cd [] = 0 := by simp [cd]

lemma cd_inj {f g : Aff} (h : c.cd f = c.cd g) : f.ev c.u = g.ev c.u :=
  mul_left_cancel₀ c.ht h

/-- An entry whose displacement is `0` stays. -/
lemma lam_zero {κ' : Colour} {y : ℝ} (hy : y ≠ 0) (h : lamU c.A κ' y * y = 0) :
    lamU c.A κ' y = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h hy

/-- The values of the start of the flight for which the game stays in range. -/
def RangeOK (s : ℝ) : Prop := |c.t| ≤ c.ε ∧ |c.t * s| ≤ c.ε ∧ |c.t * (s - 1)| ≤ c.ε

lemma rng_sound {Γ : List Aff} (hΓ : Pos Γ c.u) {S y : Aff} {r : Rng}
    (h : r.check Γ S y = true) (hr : c.RangeOK (S.ev c.u)) : |c.cd y| ≤ c.ε := by
  simp only [Rng.check, Bool.and_eq_true] at h
  have h1 := GeCert.sound c.hu hΓ h.1
  have h2 := GeCert.sound c.hu hΓ h.2
  rw [ev_sub] at h1
  rw [ev_add] at h2
  have hy : |y.ev c.u| ≤ (rangeForm S r.sel).ev c.u := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : |c.t * (rangeForm S r.sel).ev c.u| ≤ c.ε := by
    obtain ⟨r1, r2, r3⟩ := hr
    rcases r with ⟨sel, c1, c2⟩
    match sel with
    | 0 => simpa [rangeForm] using r1
    | 1 => simpa [rangeForm] using r2
    | 2 => simpa [rangeForm] using r2
    | 3 => simpa [rangeForm] using r3
    | n + 4 =>
      have : c.t * (1 - S.ev c.u) = -(c.t * (S.ev c.u - 1)) := by ring
      simpa [rangeForm, this] using r3
  calc |c.cd y| = |c.t| * |y.ev c.u| := by rw [cd, abs_mul]
    _ ≤ |c.t| * (rangeForm S r.sel).ev c.u := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = |c.t * (rangeForm S r.sel).ev c.u| := by
        rw [abs_mul, abs_of_nonneg (le_trans (abs_nonneg _) hy)]
    _ ≤ c.ε := hm

lemma abs_le_of_between {a p b e : ℝ} (h : Between a p b) (ha : |a| ≤ e) (hb : |b| ≤ e) :
    |p| ≤ e := by
  rw [abs_le] at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- A coordinate of a ray. -/
lemma ray_at {t a b : ℝ} (h : (0 < a ∧ a ≤ b) ∨ (a < 0 ∧ b ≤ a)) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * (t * b) = t * a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : 0 < b := lt_of_lt_of_le h1 h2
    exact ⟨a / b, div_pos h1 hb, (div_le_one hb).mpr h2, by field_simp⟩
  · have hb : b < 0 := lt_of_le_of_lt h2 h1
    have hb' : b ≠ 0 := hb.ne
    exact ⟨a / b, div_pos_of_neg_of_neg h1 hb, (div_le_one_of_neg hb).mpr h2, by
      field_simp⟩

/-- Two facts that the checker finds contradictory cannot both hold. -/
lemma clash_sound {Γ : List Aff} (hΓ : Pos Γ c.u) {fa fb : Fact} {cl : Clash}
    (h : clash Γ fa fb cl = true) (ha : c.holds fa) (hb : c.holds fb) : False := by
  cases cl with
  | two cc =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y1 f1 d1 c2 y2 f2 d2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
    obtain ⟨-, -, hn1, hl1⟩ := ha
    obtain ⟨-, -, hn2, hl2⟩ := hb
    cases cc with
    | none =>
      simp only [decide_eq_true_eq] at h2
      apply h2
      have := hn1.symm.trans hn2
      revert this
      cases c.rc c1 <;> cases f1 <;> cases f2 <;> simp
    | some cert =>
      have := NeCert.sound c.hu hΓ h2
      rw [ev_sub] at this
      exact this (sub_eq_zero.2 (c.cd_inj (hl1.symm.trans hl2)))
  | both =>
    cases fa <;> cases fb <;> simp only [clash, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨hc, rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hy, hε, -, hl⟩ := ha
    have hl2 := hb.2.2.2
    rw [c.rc_ne hc] at hl2
    rw [cd_nil] at hl hl2
    exact c.hz.stay _ _ hy hε (c.lam_zero hy hl) (c.lam_zero hy hl2)
  | ray up p g =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y fl d c2 hh
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, hk⟩, hcert⟩ := h
    have hθ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * c.cd hh = c.cd y := by
      apply ray_at
      cases up
      · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true] at hcert
        have h1 := PosCert.sound c.hu hΓ hcert.1
        have h2 := GeCert.sound c.hu hΓ hcert.2
        rw [ev_neg] at h1
        rw [ev_sub] at h2
        exact Or.inr ⟨by linarith, by linarith⟩
      · simp only [if_true, Bool.and_eq_true] at hcert
        have h1 := PosCert.sound c.hu hΓ hcert.1
        have h2 := GeCert.sound c.hu hΓ hcert.2
        rw [ev_sub] at h2
        exact Or.inl ⟨h1, by linarith⟩
    obtain ⟨θ, h0, h1, he⟩ := hθ
    have := hb θ h0 h1
    rw [he] at this
    apply this
    rw [ha.2.2.1, hk]
    simp
  | pos p =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y fl d c2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, hk⟩, hcert⟩ := h
    have h1 := PosCert.sound c.hu hΓ hcert
    have hpos : 0 < c.cd y * c.t := by
      have := mul_pos (mul_self_pos.mpr c.ht) h1
      unfold cd
      nlinarith
    apply hb _ hpos ha.2.1
    rw [ha.2.2.1, hk]
    simp
  | neg p =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y fl d c2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, hk⟩, hcert⟩ := h
    have h1 := PosCert.sound c.hu hΓ hcert
    rw [ev_neg] at h1
    have hneg : c.cd y * c.t < 0 := by
      have := mul_pos (mul_self_pos.mpr c.ht) h1
      unfold cd
      nlinarith
    apply hb _ hneg ha.2.1
    rw [ha.2.2.1, hk]
    simp
  | seg cc bt =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y fl d c2 s t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hcert⟩, h3⟩ := h
    have hbt := (c.cd_between (Btw.sound c.hu hΓ hcert)).min_max
    obtain ⟨hy, -, hn, hl⟩ := ha
    obtain ⟨hn', hl'⟩ := hb.2.2 _ hy hbt.1 hbt.2
    cases cc with
    | none =>
      simp only [Bool.not_eq_true'] at h3
      rw [hn, h3] at hn'
      revert hn'
      cases c.rc c1 <;> simp
    | some cert =>
      have := NeCert.sound c.hu hΓ h3
      apply this
      rw [hl', zero_mul] at hl
      have : c.cd d = c.cd [] := by rw [cd_nil]; exact hl.symm
      simpa using c.cd_inj this
  | segboth bt =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y fl d c2 s t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, rfl, rfl⟩, hcert⟩ := h
    have hbt := (c.cd_between (Btw.sound c.hu hΓ hcert)).min_max
    obtain ⟨hy, hε, -, hl⟩ := ha
    have h2 := (hb.2.2 _ hy hbt.1 hbt.2).2
    rw [cd_nil] at hl
    have h1 := c.lam_zero hy hl
    rw [c.rc_ne hc] at h2
    exact c.hz.stay _ _ hy hε h1 h2
  | segs z cz b1 b2 =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 s1 t1 c2 s2 t2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hz⟩, h1⟩, h2⟩ := h
    have hz0 : c.cd z ≠ 0 := c.cd_ne (NeCert.sound c.hu hΓ hz)
    have hb1 := c.cd_between (Btw.sound c.hu hΓ h1)
    have hb2 := c.cd_between (Btw.sound c.hu hΓ h2)
    have hzε : |c.cd z| ≤ c.ε := abs_le_of_between hb1 ha.1 ha.2.1
    have l1 := (ha.2.2 _ hz0 hb1.min_max.1 hb1.min_max.2).2
    have l2 := (hb.2.2 _ hz0 hb2.min_max.1 hb2.min_max.2).2
    rw [c.rc_ne hc] at l2
    exact c.hz.stay _ _ hz0 hzε l1 l2

end Ctx

/-! ## Contexts: a new variable, a variable eliminated -/

lemma fact_bdd_mono {n m : ℕ} (h : n ≤ m) {φ : Fact} (hφ : φ.bdd n = true) : φ.bdd m = true := by
  cases φ <;> simp only [Fact.bdd, Bool.and_eq_true] at hφ ⊢
  · exact ⟨bdd_mono h hφ.1, bdd_mono h hφ.2⟩
  · exact bdd_mono h hφ
  · exact ⟨bdd_mono h hφ.1, bdd_mono h hφ.2⟩

lemma fact_bdd_subst {n : ℕ} (j : ℕ) {rep : Aff} (hr : rep.bdd n = true) {φ : Fact}
    (hφ : φ.bdd n = true) : (φ.subst j rep).bdd n = true := by
  cases φ <;> simp only [Fact.bdd, Fact.subst, Bool.and_eq_true] at hφ ⊢
  · exact ⟨bdd_subst j hr hφ.1, bdd_subst j hr hφ.2⟩
  · exact bdd_subst j hr hφ
  · exact ⟨bdd_subst j hr hφ.1, bdd_subst j hr hφ.2⟩

lemma avoid_bdd_mono {n m : ℕ} (h : n ≤ m) {ω : Avoid} (hω : ω.bdd n = true) : ω.bdd m = true := by
  cases ω <;> simp only [Avoid.bdd, Bool.and_eq_true, decide_eq_true_eq] at hω ⊢
  · exact ⟨lt_of_lt_of_le hω.1 h, bdd_mono h hω.2⟩
  · exact ⟨bdd_mono h hω.1, bdd_mono h hω.2⟩

lemma avoid_bdd_subst {n : ℕ} (j : ℕ) {rep : Aff} (hr : rep.bdd n = true) {ω : Avoid}
    (hω : ω.bdd n = true) : (ω.subst j rep).bdd n = true := by
  cases ω <;> simp only [Avoid.bdd, Avoid.subst, Bool.and_eq_true, decide_eq_true_eq] at hω ⊢
  · exact ⟨hω.1, bdd_subst j hr hω.2⟩
  · exact ⟨bdd_subst j hr hω.1, bdd_subst j hr hω.2⟩

/-- The variables of the context are below `n`. -/
structure CB (n : ℕ) (S : Aff) (Γ : List Aff) (Φ : List Fact) (Ψ : List Avoid) : Prop where
  s : S.bdd n = true
  g : ∀ g ∈ Γ, Aff.bdd n g = true
  f : ∀ φ ∈ Φ, φ.bdd n = true
  a : ∀ ω ∈ Ψ, ω.bdd n = true

lemma CB.of {n : ℕ} {S : Aff} {Γ : List Aff} {Φ : List Fact} {Ψ : List Avoid}
    (h : ctxBdd n S Γ Φ Ψ = true) : CB n S Γ Φ Ψ := by
  simp only [ctxBdd, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma CB.mono {n m : ℕ} {S : Aff} {Γ : List Aff} {Φ : List Fact} {Ψ : List Avoid}
    (h : CB n S Γ Φ Ψ) (hm : n ≤ m) : CB m S Γ Φ Ψ :=
  ⟨bdd_mono hm h.s, fun g hg => bdd_mono hm (h.g g hg), fun φ hφ => fact_bdd_mono hm (h.f φ hφ),
    fun ω hω => avoid_bdd_mono hm (h.a ω hω)⟩

namespace Ctx

variable (c : Ctx)

lemma ev_upd {n : ℕ} {f : Aff} (h : f.bdd n = true) (v : ℝ) (hn : n ≠ 0) :
    f.ev (c.upd n v hn).u = f.ev c.u := ev_update h c.u v

lemma upd_self (n : ℕ) (v : ℝ) (hn : n ≠ 0) : (c.upd n v hn).u n = v := by
  simp [upd]

lemma cd_upd {n : ℕ} {f : Aff} (h : f.bdd n = true) (v : ℝ) (hn : n ≠ 0) :
    (c.upd n v hn).cd f = c.cd f := by
  show c.t * f.ev (c.upd n v hn).u = c.t * f.ev c.u
  rw [c.ev_upd h]

lemma cd_var_upd (n : ℕ) (v : ℝ) (hn : n ≠ 0) : (c.upd n v hn).cd (Aff.var n) = c.t * v := by
  show c.t * (Aff.var n).ev (c.upd n v hn).u = c.t * v
  rw [ev_var, c.upd_self]

lemma holds_upd {n : ℕ} {φ : Fact} (h : φ.bdd n = true) (v : ℝ) (hn : n ≠ 0) :
    (c.upd n v hn).holds φ ↔ c.holds φ := by
  cases φ with
  | ent col y fl d =>
    simp only [Fact.bdd, Bool.and_eq_true] at h
    simp only [holds, c.cd_upd h.1, c.cd_upd h.2]
    exact Iff.rfl
  | ray col hh =>
    simp only [Fact.bdd] at h
    simp only [holds, c.cd_upd h]
    exact Iff.rfl
  | seg col s t =>
    simp only [Fact.bdd, Bool.and_eq_true] at h
    simp only [holds, c.cd_upd h.1, c.cd_upd h.2]
    exact Iff.rfl
  | pos col => exact Iff.rfl
  | neg col => exact Iff.rfl

/-- The meaning of an avoidance. -/
def avoids : Avoid → Prop
  | .pure k v => c.u k ≠ v.ev c.u
  | .disp col y v => v.ev c.u ≠ 0 → c.cd y ≠ 0 → |c.cd y| ≤ c.ε →
      lamU c.A (c.rc col) (c.cd y) * c.cd y ≠ c.cd v

lemma avoids_upd {n : ℕ} {ω : Avoid} (h : ω.bdd n = true) (v : ℝ) (hn : n ≠ 0) :
    (c.upd n v hn).avoids ω ↔ c.avoids ω := by
  cases ω with
  | pure k w =>
    simp only [Avoid.bdd, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [avoids, c.ev_upd h.2]
    have : (c.upd n v hn).u k = c.u k := by
      simp [upd, Function.update_of_ne (Nat.ne_of_lt h.1)]
    rw [this]
  | disp col y w =>
    simp only [Avoid.bdd, Bool.and_eq_true] at h
    simp only [avoids, c.cd_upd h.1, c.cd_upd h.2, c.ev_upd h.2]
    exact Iff.rfl

lemma cd_subst {j : ℕ} {rep : Aff} (h : c.u j = rep.ev c.u) (f : Aff) :
    c.cd (Aff.subst j rep f) = c.cd f := by
  unfold cd
  rw [ev_subst h]

lemma holds_subst {j : ℕ} {rep : Aff} (h : c.u j = rep.ev c.u) (φ : Fact) :
    c.holds (φ.subst j rep) ↔ c.holds φ := by
  cases φ <;> simp only [Fact.subst, holds, c.cd_subst h]

lemma avoids_subst {j : ℕ} {rep : Aff} (h : c.u j = rep.ev c.u) (ω : Avoid) :
    c.avoids (ω.subst j rep) ↔ c.avoids ω := by
  cases ω <;> simp only [Avoid.subst, avoids, c.cd_subst h, ev_subst h]

/-- The start of the game, for the value `s` of the first parameter: robot `i`
in flight from the coordinate `t * s` to the coordinate `t`. -/
def startCfg (s : ℝ) : Config :=
  flightCfg c.i c.κ (c.x + c.sgm * (c.t * s)) (c.x + c.sgm * c.t) c.x

lemma cfg_start (S : Aff) : c.cfg (start S) = c.startCfg (S.ev c.u) := by
  simp [cfg, start, rob, rc, flightCfg, startCfg, pt]

/-- The three places of the start lie between `lo` and `hi`. -/
def BoxOK (lo hi s : ℝ) : Prop :=
  (lo ≤ c.x ∧ c.x ≤ hi) ∧ (lo ≤ c.x + c.sgm * (c.t * s) ∧ c.x + c.sgm * (c.t * s) ≤ hi) ∧
    (lo ≤ c.x + c.sgm * c.t ∧ c.x + c.sgm * c.t ≤ hi)

lemma inv_start {lo hi : ℝ} {S : Aff} (h : c.BoxOK lo hi (S.ev c.u)) : c.Inv lo hi (start S) := by
  obtain ⟨h0, hS, h1⟩ := h
  intro b
  cases b
  · simp only [St.get, start, Bool.false_eq_true, if_false, pt, ev_nil]
    refine ⟨?_, ?_, fun h => absurd h (by simp)⟩ <;> simpa using h0
  · simp only [St.get, start, if_true, pt, evc]
    refine ⟨hS, ?_, fun _ => trivial⟩
    simpa using h1

/-- What the theorem assumes of the algorithm, besides `FreeZone`: each
displacement other than `0` is taken at countably many coordinates; and on the
sides that `nt` names there is no trap. -/
structure Hyp (nt : Bool × Bool) : Prop where
  cnt : ∀ κ' (ℓ : ℝ), ℓ ≠ 0 → {y : ℝ | y ≠ 0 ∧ |y| ≤ c.ε ∧ y * lamU c.A κ' y = ℓ}.Countable
  ntp : nt.1 = true → ∀ κ' y, 0 < y * c.t → |y| ≤ c.ε → ¬ Trap c.A κ' y
  ntn : nt.2 = true → ∀ κ' y, y * c.t < 0 → |y| ≤ c.ε → ¬ Trap c.A κ' y

/-- What a tree is checked against, at the values of a context. -/
structure Sat (nt : Bool × Bool) (lo hi : ℝ) (S : Aff) (Γ : List Aff) (Φ : List Fact)
    (Ψ : List Avoid) : Prop where
  hyp : c.Hyp nt
  pos : Pos Γ c.u
  rng : c.RangeOK (S.ev c.u)
  box : c.BoxOK lo hi (S.ev c.u)
  nd : ¬ Doomed c.A c.κ (c.t * S.ev c.u) c.t
  facts : ∀ φ ∈ Φ, c.holds φ
  av : ∀ ω ∈ Ψ, c.avoids ω

variable {c}

/-- A new variable does not change what holds. -/
lemma Sat.upd {nt : Bool × Bool} {lo hi : ℝ} {S : Aff} {Γ : List Aff} {Φ : List Fact}
    {Ψ : List Avoid} {n : ℕ} (hs : c.Sat nt lo hi S Γ Φ Ψ) (hb : CB n S Γ Φ Ψ) (v : ℝ)
    (hn : n ≠ 0) : (c.upd n v hn).Sat nt lo hi S Γ Φ Ψ where
  hyp := ⟨hs.hyp.cnt, hs.hyp.ntp, hs.hyp.ntn⟩
  pos := fun g hg => by rw [c.ev_upd (hb.g g hg)]; exact hs.pos g hg
  rng := by rw [c.ev_upd hb.s]; exact hs.rng
  box := by rw [c.ev_upd hb.s]; exact hs.box
  nd := by rw [c.ev_upd hb.s]; exact hs.nd
  facts := fun φ hφ => (c.holds_upd (hb.f φ hφ) v hn).2 (hs.facts φ hφ)
  av := fun ω hω => (c.avoids_upd (hb.a ω hω) v hn).2 (hs.av ω hω)

lemma goal_upd (c : Ctx) {n : ℕ} {S : Aff} (hS : S.bdd n = true) (v : ℝ) (hn : n ≠ 0)
    {lo hi : ℝ} (h : GameStep (c.upd n v hn).δ (c.upd n v hn).A (c.upd n v hn).i lo hi
      ((c.upd n v hn).startCfg (S.ev (c.upd n v hn).u))) :
    GameStep c.δ c.A c.i lo hi (c.startCfg (S.ev c.u)) := by
  rw [c.ev_upd hS] at h
  exact h

end Ctx

/-! ## Regions and contexts that grow -/

lemma pos_append {Γ Δ : List Aff} {u : ℕ → ℝ} (hΓ : Pos Γ u) (hΔ : Pos Δ u) : Pos (Γ ++ Δ) u := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hΓ g h
  · exact hΔ g h

lemma pos_single {f : Aff} {u : ℕ → ℝ} (hf : 0 < f.ev u) : Pos [f] u := by
  intro g hg
  rw [List.mem_singleton.1 hg]
  exact hf

lemma pos_nonConst_map {Γ : List Aff} {u : ℕ → ℝ} (hΓ : Pos Γ u) (φ : Aff → Aff)
    (hφ : ∀ g, (φ g).ev u = g.ev u) : Pos (nonConst (Γ.map φ)) u := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hg).1
  rw [hφ]
  exact hΓ g0 hg0

/-- The two forms of `strictly` are positive when the variable lies strictly
between the two values. -/
lemma pos_strictly {up : Bool} {k : ℕ} {a b : Aff} {u : ℕ → ℝ}
    (h : if up = true then a.ev u < u k ∧ u k < b.ev u else b.ev u < u k ∧ u k < a.ev u) :
    Pos (strictly up k a b) u := by
  intro g hg
  cases up
  · simp only [strictly, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff,
      or_false] at hg h
    rcases hg with rfl | rfl <;> simp only [ev_sub, ev_var] <;> linarith [h.1, h.2]
  · simp only [strictly, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hg h
    rcases hg with rfl | rfl <;> simp only [ev_sub, ev_var] <;> linarith [h.1, h.2]

lemma bdd_strictly {up : Bool} {k n : ℕ} {a b : Aff} (hk : k < n) (ha : a.bdd n = true)
    (hb : b.bdd n = true) : ∀ g ∈ strictly up k a b, Aff.bdd n g = true := by
  intro g hg
  cases up
  · simp only [strictly, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff,
      or_false] at hg
    rcases hg with rfl | rfl
    · exact bdd_sub ha (bdd_var hk)
    · exact bdd_sub (bdd_var hk) hb
  · simp only [strictly, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · exact bdd_sub (bdd_var hk) ha
    · exact bdd_sub hb (bdd_var hk)

section grow

variable {n : ℕ} {S : Aff} {Γ : List Aff} {Φ : List Fact} {Ψ : List Avoid}

lemma CB.consFact (h : CB n S Γ Φ Ψ) {φ : Fact} (hφ : φ.bdd n = true) : CB n S Γ (φ :: Φ) Ψ :=
  ⟨h.s, h.g, fun φ' h' => by
    rcases List.mem_cons.1 h' with rfl | h'
    · exact hφ
    · exact h.f _ h', h.a⟩

lemma CB.appFacts (h : CB n S Γ Φ Ψ) {Φ' : List Fact} (hφ : ∀ φ ∈ Φ', φ.bdd n = true) :
    CB n S Γ (Φ' ++ Φ) Ψ :=
  ⟨h.s, h.g, fun φ' h' => by
    rcases List.mem_append.1 h' with h' | h'
    · exact hφ _ h'
    · exact h.f _ h', h.a⟩

lemma CB.appΓ (h : CB n S Γ Φ Ψ) {Δ : List Aff} (hΔ : ∀ g ∈ Δ, Aff.bdd n g = true) :
    CB n S (Γ ++ Δ) Φ Ψ :=
  ⟨h.s, fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact h.g _ hg
    · exact hΔ _ hg, h.f, h.a⟩

lemma CB.appΨ (h : CB n S Γ Φ Ψ) {Ψ' : List Avoid} (hΨ : ∀ ω ∈ Ψ', ω.bdd n = true) :
    CB n S Γ Φ (Ψ ++ Ψ') :=
  ⟨h.s, h.g, h.f, fun ω hω => by
    rcases List.mem_append.1 hω with hω | hω
    · exact h.a _ hω
    · exact hΨ _ hω⟩

variable {c : Ctx} {nt : Bool × Bool} {lo hi : ℝ}

lemma Ctx.Sat.consFact (hs : c.Sat nt lo hi S Γ Φ Ψ) {φ : Fact} (hφ : c.holds φ) :
    c.Sat nt lo hi S Γ (φ :: Φ) Ψ := by
  refine ⟨hs.hyp, hs.pos, hs.rng, hs.box, hs.nd, fun φ' h' => ?_, hs.av⟩
  rcases List.mem_cons.1 h' with rfl | h'
  · exact hφ
  · exact hs.facts _ h'

lemma Ctx.Sat.appFacts (hs : c.Sat nt lo hi S Γ Φ Ψ) {Φ' : List Fact} (hφ : ∀ φ ∈ Φ', c.holds φ) :
    c.Sat nt lo hi S Γ (Φ' ++ Φ) Ψ := by
  refine ⟨hs.hyp, hs.pos, hs.rng, hs.box, hs.nd, fun φ' h' => ?_, hs.av⟩
  rcases List.mem_append.1 h' with h' | h'
  · exact hφ _ h'
  · exact hs.facts _ h'

lemma Ctx.Sat.appΓ (hs : c.Sat nt lo hi S Γ Φ Ψ) {Δ : List Aff} (hΔ : Pos Δ c.u) :
    c.Sat nt lo hi S (Γ ++ Δ) Φ Ψ :=
  ⟨hs.hyp, pos_append hs.pos hΔ, hs.rng, hs.box, hs.nd, hs.facts, hs.av⟩

lemma Ctx.Sat.appΨ (hs : c.Sat nt lo hi S Γ Φ Ψ) {Ψ' : List Avoid} (hΨ : ∀ ω ∈ Ψ', c.avoids ω) :
    c.Sat nt lo hi S Γ Φ (Ψ ++ Ψ') := by
  refine ⟨hs.hyp, hs.pos, hs.rng, hs.box, hs.nd, hs.facts, fun ω hω => ?_⟩
  rcases List.mem_append.1 hω with hω | hω
  · exact hs.av _ hω
  · exact hΨ _ hω

end grow

namespace Ctx

variable (c : Ctx)

lemma cd_half (t : Aff) : c.cd (Aff.smul (1 / 2) t) = c.cd t / 2 := by
  simp only [cd, ev_smul]; push_cast; ring

lemma cd_one : c.cd (Aff.const 1) = c.t := by simp [cd]

lemma cd_halfc : c.cd (Aff.const (1 / 2)) = c.t / 2 := by
  simp only [cd, evc]; push_cast; ring

/-- The fraction of an entry up to `ε` is `0`, or `1`, or strictly between. -/
lemma lam_cases (κ' : Colour) {y : ℝ} (hy : y ≠ 0) (hε : |y| ≤ c.ε) :
    lamU c.A κ' y = 0 ∨ lamU c.A κ' y = 1 ∨ (0 < lamU c.A κ' y ∧ lamU c.A κ' y < 1) := by
  obtain ⟨h0, h1⟩ := c.hz.range κ' y hy hε
  rcases eq_or_lt_of_le h0 with h | h
  · exact Or.inl h.symm
  · rcases eq_or_lt_of_le h1 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

variable {c}

/-- A new variable for the displacement of an entry, strictly between `0` and
the coordinate. -/
lemma sat_generic {nt : Bool × Bool} {lo hi : ℝ} {S : Aff} {Γ : List Aff} {Φ : List Fact}
    {Ψ : List Avoid} {n : ℕ} (hs : c.Sat nt lo hi S Γ Φ Ψ) (hb : CB n S Γ Φ Ψ) (hn : n ≠ 0)
    {col : Bool} {y : Aff} (hyb : y.bdd n = true) {up : Bool}
    (hup : if up = true then 0 < y.ev c.u else y.ev c.u < 0) (hyε : |c.cd y| ≤ c.ε) {fl : Bool}
    (hnc : ncU c.A (c.rc col) (c.cd y) = xor (c.rc col) fl)
    (h0 : 0 < lamU c.A (c.rc col) (c.cd y)) (h1 : lamU c.A (c.rc col) (c.cd y) < 1) :
    (c.upd n (lamU c.A (c.rc col) (c.cd y) * y.ev c.u) hn).Sat nt lo hi S
      (Γ ++ strictly up n [] y) (.ent col y fl (Aff.var n) :: Φ) Ψ := by
  have hy0 : y.ev c.u ≠ 0 := by
    cases up
    · simp only [Bool.false_eq_true, if_false] at hup; exact hup.ne
    · simp only [if_true] at hup; exact hup.ne'
  refine ((hs.upd hb _ hn).appΓ (pos_strictly ?_)).consFact ?_
  · rw [c.upd_self, ev_nil, c.ev_upd hyb]
    cases up
    · simp only [Bool.false_eq_true, if_false] at hup ⊢
      constructor <;> nlinarith
    · simp only [if_true] at hup ⊢
      constructor <;> nlinarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c.cd_upd hyb]; exact c.cd_ne hy0
    · rw [c.cd_upd hyb]; exact hyε
    · rw [c.cd_upd hyb]; exact hnc
    · rw [c.cd_upd hyb, c.cd_var_upd]
      show lamU c.A (c.rc col) (c.cd y) * c.cd y =
        c.t * (lamU c.A (c.rc col) (c.cd y) * y.ev c.u)
      unfold cd
      ring

/-- A value that lies in countably many sets cannot be every point of an
interval. -/
lemma exists_not_mem {a b : ℝ} (hab : a < b) {ι : Type} [Countable ι] (B : ι → Set ℝ)
    (hB : ∀ i, (B i).Countable) : ∃ θ, a < θ ∧ θ < b ∧ ∀ i, θ ∉ B i := by
  by_contra hcon
  push_neg at hcon
  have hsub : Set.Ioo a b ⊆ ⋃ i, B i := by
    intro θ hθ
    obtain ⟨i, hi⟩ := hcon θ hθ.1 hθ.2
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have := (Set.countable_iUnion hB).mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at this
  exact absurd hab (not_lt.2 this)

lemma bdd_erase_self {n : ℕ} {y : Aff} (h : y.bdd (n + 1) = true) :
    (Aff.erase n y).bdd n = true := by
  simp only [Aff.bdd, Aff.erase, List.all_eq_true, decide_eq_true_eq, List.mem_filter] at h ⊢
  rintro p ⟨hp, hne⟩
  have := h p hp
  have hne' : p.1 ≠ n := by simpa using hne
  omega

/-- The values that the generic point of a `gen` node must avoid are countably
many. -/
lemma bad_countable {nt : Bool × Bool} (hyp : c.Hyp nt) {n : ℕ} (hn : n ≠ 0) {sp : Spec}
    (hok : sp.ok n = true) :
    {θ : ℝ | ¬ (c.upd n θ hn).avoids (sp.avoid n)}.Countable := by
  cases sp with
  | pure v =>
    simp only [Spec.ok] at hok
    refine (Set.countable_singleton (v.ev c.u)).mono ?_
    intro θ hθ
    simp only [Set.mem_setOf_eq, Spec.avoid, avoids, c.ev_upd hok, c.upd_self, not_not] at hθ
    exact hθ
  | disp col y v =>
    simp only [Spec.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hv, hy⟩, hβ⟩ := hok
    by_cases hw : v.ev c.u = 0
    · refine Set.countable_empty.mono ?_
      intro θ hθ
      simp only [Set.mem_setOf_eq, Spec.avoid, avoids, c.ev_upd hv] at hθ
      exact absurd hw (fun h => hθ (fun h' => absurd h h'))
    · have hβ' : (Aff.coef n y : ℝ) ≠ 0 := by exact_mod_cast hβ
      have hℓ : c.t * v.ev c.u ≠ 0 := mul_ne_zero c.ht hw
      have hev : ∀ θ : ℝ, y.ev (c.upd n θ hn).u =
          (Aff.coef n y : ℝ) * θ + (Aff.erase n y).ev c.u := by
        intro θ
        rw [ev_coef_erase n y, c.upd_self, c.ev_upd (bdd_erase_self hy)]
      have hinj : Function.Injective
          (fun θ : ℝ => c.t * ((Aff.coef n y : ℝ) * θ + (Aff.erase n y).ev c.u)) := by
        intro θ1 θ2 h
        have h1 := mul_left_cancel₀ c.ht h
        have h2 : (Aff.coef n y : ℝ) * θ1 = (Aff.coef n y : ℝ) * θ2 := by linarith
        exact mul_left_cancel₀ hβ' h2
      refine ((hyp.cnt (c.rc col) _ hℓ).preimage_of_injOn hinj.injOn).mono ?_
      intro θ hθ
      simp only [Set.mem_setOf_eq, Spec.avoid, avoids, c.ev_upd hv, c.cd_upd hv] at hθ
      push_neg at hθ
      obtain ⟨-, h1, h2, h3⟩ := hθ
      have hcd : (c.upd n θ hn).cd y =
          c.t * ((Aff.coef n y : ℝ) * θ + (Aff.erase n y).ev c.u) := by
        show c.t * y.ev (c.upd n θ hn).u = _
        rw [hev]
      rw [hcd] at h1 h2 h3
      refine ⟨h1, h2, ?_⟩
      rw [mul_comm]
      exact h3

/-- A generic point strictly between `a` and `b`. -/
lemma exists_generic {nt : Bool × Bool} (hyp : c.Hyp nt) {n : ℕ} (hn : n ≠ 0) (av : List Spec)
    (hav : av.all (Spec.ok n) = true) {a b : ℝ} (hab : a < b) :
    ∃ θ, a < θ ∧ θ < b ∧ ∀ ω ∈ av.map (Spec.avoid n), (c.upd n θ hn).avoids ω := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_not_mem hab
    (fun i : Fin av.length => {θ : ℝ | ¬ (c.upd n θ hn).avoids ((av.get i).avoid n)})
    (fun i => bad_countable hyp hn (List.all_eq_true.1 hav _ (List.get_mem av i)))
  refine ⟨θ, h1, h2, ?_⟩
  intro ω hω
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hω
  obtain ⟨i, rfl⟩ := List.get_of_mem hsp
  have := h3 i
  simpa using this

end Ctx

end

end FF

end RegularLights
