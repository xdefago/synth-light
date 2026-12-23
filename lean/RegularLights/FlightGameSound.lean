import RegularLights.FlightGameCheck

/-!
# The flight game: the checker is sound

A proof tree that `FG.checkTree` accepts is a proof: whatever the algorithm,
if its table satisfies the facts, the adversary reaches the outcome
`GameStep` of `FlightGame.lean`. `FG.cover_sound` is the same for covers.

The meaning of the checker's objects is fixed by a context `FG.Ctx`: the
algorithm, the robot in flight, the colour, the place `x` of the idle robot,
the landing coordinate `t ≠ 0`, and the values `u` of the two free variables.
A form `f` stands for the coordinate `t * f.ev u` (`Ctx.cd`) and for the point
`x ± t * f.ev u` (`Ctx.pt`).
-/

namespace RegularLights

namespace FG

noncomputable section

/-! ## Forms -/

/-- The value of a form. -/
def Aff.ev (f : Aff) (u : ℝ × ℝ) : ℝ := f.k + f.a * u.1 + f.b * u.2

@[simp] lemma ev_add (f g : Aff) (u : ℝ × ℝ) : (f + g).ev u = f.ev u + g.ev u := by
  show ((f.k + g.k : ℚ) : ℝ) + ((f.a + g.a : ℚ) : ℝ) * u.1 + ((f.b + g.b : ℚ) : ℝ) * u.2 = _
  simp only [Aff.ev]; push_cast; ring

@[simp] lemma ev_sub (f g : Aff) (u : ℝ × ℝ) : (f - g).ev u = f.ev u - g.ev u := by
  show ((f.k - g.k : ℚ) : ℝ) + ((f.a - g.a : ℚ) : ℝ) * u.1 + ((f.b - g.b : ℚ) : ℝ) * u.2 = _
  simp only [Aff.ev]; push_cast; ring

@[simp] lemma ev_neg (f : Aff) (u : ℝ × ℝ) : (-f).ev u = -f.ev u := by
  show ((-f.k : ℚ) : ℝ) + ((-f.a : ℚ) : ℝ) * u.1 + ((-f.b : ℚ) : ℝ) * u.2 = _
  simp only [Aff.ev]; push_cast; ring

@[simp] lemma ev_smul (c : ℚ) (f : Aff) (u : ℝ × ℝ) : (Aff.smul c f).ev u = c * f.ev u := by
  simp only [Aff.ev, Aff.smul]; push_cast; ring

@[simp] lemma ev_const (c : ℚ) (u : ℝ × ℝ) : (Aff.const c).ev u = c := by
  simp [Aff.ev, Aff.const]

/-- Every form of the region is positive at `u`. -/
def Pos (Γ : List Aff) (u : ℝ × ℝ) : Prop := ∀ g ∈ Γ, 0 < g.ev u

lemma combo_sound {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) :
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
      have : 0 < (Aff.smul l g + r').ev u := by
        rw [ev_add, ev_smul]
        have := mul_pos hl' hgpos
        linarith
      exact ⟨this.le, fun _ => this⟩
    · exact absurd h (by simp)

lemma PosCert.sound {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) {f : Aff} {c : PosCert}
    (h : c.check Γ f = true) : 0 < f.ev u := by
  unfold PosCert.check at h
  split at h
  · rename_i r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨h0, h1⟩, rfl⟩ := h
    obtain ⟨hr0, hr1⟩ := combo_sound hΓ _ _ hr
    rw [ev_add, ev_const]
    have h0' : (0 : ℝ) ≤ c.c0 := by exact_mod_cast h0
    rcases h1 with h1 | h1
    · have : (0 : ℝ) < c.c0 := by exact_mod_cast h1
      linarith
    · have := hr1 h1
      linarith
  · exact absurd h (by simp)

lemma NeCert.sound {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) {f : Aff} {c : NeCert}
    (h : c.check Γ f = true) : f.ev u ≠ 0 := by
  cases c with
  | pos c => exact (PosCert.sound hΓ h).ne'
  | neg c =>
    have := PosCert.sound hΓ (f := -f) h
    rw [ev_neg] at this
    intro h0
    rw [h0] at this
    simp at this

lemma GeCert.sound {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) {f : Aff} {c : GeCert}
    (h : c.check Γ f = true) : 0 ≤ f.ev u := by
  cases c with
  | zero =>
    simp only [GeCert.check, decide_eq_true_eq] at h
    rw [h, ev_const]; simp
  | pos c => exact (PosCert.sound hΓ h).le

/-- `p` between `a` and `b`. -/
def Between (a p b : ℝ) : Prop := (a ≤ p ∧ p ≤ b) ∨ (b ≤ p ∧ p ≤ a)

lemma Btw.sound {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) {a p b : Aff} {c : Btw}
    (h : c.check Γ a p b = true) : Between (a.ev u) (p.ev u) (b.ev u) := by
  cases c with
  | up c1 c2 =>
    simp only [Btw.check, Bool.and_eq_true] at h
    have h1 := GeCert.sound hΓ h.1
    have h2 := GeCert.sound hΓ h.2
    rw [ev_sub] at h1 h2
    exact Or.inl ⟨by linarith, by linarith⟩
  | down c1 c2 =>
    simp only [Btw.check, Bool.and_eq_true] at h
    have h1 := GeCert.sound hΓ h.1
    have h2 := GeCert.sound hΓ h.2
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

/-! ## The meaning of the checker's objects -/

/-- An entry of kind `k`. -/
def IsKind (A : Algorithm) (κ : Colour) (y : ℝ) (k : Kind) : Prop :=
  ncU A κ y = xor κ k.flips ∧ lamU A κ y = (k.lamQ : ℝ)

/-- A context: the algorithm, the robot `i` in flight at the start, the colour
`κ` of that flight, the place `x` of the idle robot, the landing coordinate
`t`, and the values `u` of the free variables. -/
structure Ctx where
  δ : ℝ
  A : Algorithm
  ε : ℝ
  i : Fin 2
  κ : Colour
  x : ℝ
  t : ℝ
  u : ℝ × ℝ
  ht : t ≠ 0
  hz : ThreeZone A ε

namespace Ctx

variable (c : Ctx)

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

lemma pt_ne {f g : Aff} (h : (f - g).ev c.u ≠ 0) : c.pt f ≠ c.pt g := by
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
    co (c.ri b) (c.pt p) (c.pt q) = c.cd (if b then q - p else p - q) := by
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
  | .ent col y k => c.cd y ≠ 0 ∧ |c.cd y| ≤ c.ε ∧ IsKind c.A (c.rc col) (c.cd y) k
  | .nt col y k => c.cd y ≠ 0 ∧ |c.cd y| ≤ c.ε ∧ ¬ IsKind c.A (c.rc col) (c.cd y) k
  | .ray col h => FlipRay c.A (c.rc col) (c.cd h)
  | .seg col s t => |c.cd s| ≤ c.ε ∧ |c.cd t| ≤ c.ε ∧
      ∀ z, z ≠ 0 → min (c.cd s) (c.cd t) ≤ z → z ≤ max (c.cd s) (c.cd t) →
        ncU c.A (c.rc col) z = !(c.rc col) ∧ lamU c.A (c.rc col) z = 0
  | .pos col => ∀ y, 0 < y * c.t → |y| ≤ c.ε → ncU c.A (c.rc col) y ≠ c.rc col

lemma lookup_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) {col : Bool} {y : Aff} {k : Kind}
    (h : lookup Φ col y = some k) : c.holds (.ent col y k) := by
  induction Φ with
  | nil => simp [lookup] at h
  | cons φ Φ ih =>
    have hΦ' : ∀ φ ∈ Φ, c.holds φ := fun φ' h' => hΦ φ' (List.mem_cons_of_mem _ h')
    cases φ with
    | ent c' y' k' =>
      simp only [lookup] at h
      split_ifs at h with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        exact hΦ _ List.mem_cons_self
      · exact ih hΦ' h
    | nt c' y' k' => exact ih hΦ' (by simpa [lookup] using h)
    | ray c' h' => exact ih hΦ' (by simpa [lookup] using h)
    | seg c' s' t' => exact ih hΦ' (by simpa [lookup] using h)
    | pos c' => exact ih hΦ' (by simpa [lookup] using h)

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
      exact c.pt_ne (NeCert.sound hΓ hs)
    | owes cc =>
      right
      simp only [Side.check, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact c.not_settled hs.1 (c.pt_ne (NeCert.sound hΓ hs.2))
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
  have hne : c.pt (σ.get j).dest ≠ c.pt (σ.get j).pos := c.pt_ne (NeCert.sound hΓ hs)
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

lemma lamQ_range (k : Kind) : (0 : ℝ) ≤ (k.lamQ : ℝ) ∧ ((k.lamQ : ℚ) : ℝ) ≤ 1 := by
  cases k <;> simp [Kind.lamQ] <;> norm_num

/-- An idle robot Looks at the place `p`. -/
lemma look_sound {Φ : List Fact} {lo hi : ℝ} (hΦ : ∀ φ ∈ Φ, c.holds φ) {σ σ' : St} {b : Bool}
    {p : Aff} (hinv : c.Inv lo hi σ) (h : look Φ σ b p = some σ') (hI : (σ.get b).ph = .I)
    (hpq : (p - (σ.get b).pos).ev c.u ≠ 0)
    (hc : ReadableCol (c.rob (σ.get (!b))) (c.rc (σ.get b).col))
    (hp : ReadablePos (c.rob (σ.get (!b))) (c.pt p))
    (hng : c.pt (σ.get b).pos ≠ (c.rob (σ.get (!b))).pos ∨
      ¬ Settled (c.rob (σ.get (!b))) (c.rob (σ.get (!b))).pos)
    (hbox : lo ≤ c.pt p ∧ c.pt p ≤ hi) : c.Reach lo hi σ σ' := by
  have hlook : look Φ σ b p =
      match lookup Φ (σ.get b).col (if b then (σ.get b).pos - p else p - (σ.get b).pos) with
      | some k => some (σ.set b ⟨(σ.get b).pos, (σ.get b).col, xor (σ.get b).col k.flips,
          (σ.get b).pos + Aff.smul k.lamQ (p - (σ.get b).pos), .P⟩)
      | none => none := rfl
  rw [hlook] at h
  cases hk : lookup Φ (σ.get b).col (if b then (σ.get b).pos - p else p - (σ.get b).pos) with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some k =>
    rw [hk] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨-, -, hnc, hlam⟩ := c.lookup_sound hΦ hk
    have hco := c.co_ri b p (σ.get b).pos
    have hrob : c.rob (σ.get b) = rIdle (c.pt (σ.get b).pos) (c.rc (σ.get b).col) := by
      unfold rob; rw [hI]
    obtain ⟨ok, e⟩ := gLook_ok (δ := c.δ) (A := c.A) (c.ri b) (c.pt (σ.get b).pos)
      (c.rc (σ.get b).col) (c.rob (σ.get (!b))) (c.pt p) (c.pt_ne hpq) hc hp hng
    rw [hco, hnc, hlam] at e
    obtain ⟨hpos, -, -⟩ := hinv b
    obtain ⟨hl0, hl1⟩ := lamQ_range k
    have hdest : c.pt ((σ.get b).pos + Aff.smul k.lamQ (p - (σ.get b).pos)) =
        c.pt (σ.get b).pos + (c.pt p - c.pt (σ.get b).pos) * (k.lamQ : ℝ) := by
      simp only [pt, ev_add, ev_smul, ev_sub]; ring
    refine ⟨[(c.ri b, oLook (c.ri b) (c.rc (σ.get b).col) (c.pt p) (c.pt (σ.get b).pos)),
        (c.ri b, .bw)], ?_, ?_, ?_, fun h => Or.inl (by simpa using h),
      fun h => Or.inl (by simpa using h),
      c.inv_set hinv b ⟨(σ.get b).pos, (σ.get b).col, xor (σ.get b).col k.flips,
        (σ.get b).pos + Aff.smul k.lamQ (p - (σ.get b).pos), .P⟩ hpos ?_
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
    · show lo ≤ c.pt ((σ.get b).pos + Aff.smul k.lamQ (p - (σ.get b).pos)) ∧ _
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
    have hne := NeCert.sound hΓ hs
    refine c.look_sound hΦ hinv h hI hne (c.readableCol_of (Or.inl ⟨hM, hcol⟩))
      (Or.inl (c.rob_pos _).symm) (Or.inl ?_) (hinv _).1
    rw [c.rob_pos]
    exact (c.pt_ne hne).symm
  | new i cc =>
    simp only [step] at h
    split_ifs at h with hc
    obtain ⟨hI, hP, hcol, hs⟩ := hc
    have hne := NeCert.sound hΓ hs
    refine c.look_sound hΦ hinv h hI hne (c.readableCol_of (Or.inr (Or.inl ⟨hP, hcol⟩)))
      (Or.inl (c.rob_pos _).symm) (Or.inl ?_) (hinv _).1
    rw [c.rob_pos]
    exact (c.pt_ne hne).symm
  | path i y bt s cc =>
    simp only [step] at h
    generalize (if i = true then (σ.get i).pos - y else (σ.get i).pos + y) = p at h
    split_ifs at h with hc
    obtain ⟨hI, hM, hcol, hbt, hs, hcc⟩ := hc
    have hne := NeCert.sound hΓ hcc
    have hbtw := c.pt_between (Btw.sound hΓ hbt)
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
        exact c.pt_ne (NeCert.sound hΓ hs)
      | owes c1 =>
        right
        simp only [Side.check, Bool.true_and] at hs
        exact c.not_settled (by rw [hM]; simp) (c.pt_ne (NeCert.sound hΓ hs))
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

/-! ## Kinds -/

lemma IsKind.unique {A : Algorithm} {κ : Colour} {y : ℝ} {k1 k2 : Kind} (h1 : IsKind A κ y k1)
    (h2 : IsKind A κ y k2) : k1 = k2 := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  have hf : k1.flips = k2.flips := by
    have := a1.symm.trans a2
    cases κ <;> simpa using this
  have hl : k1.lamQ = k2.lamQ := by
    have := b1.symm.trans b2
    exact_mod_cast this
  revert hf hl
  cases k1 <;> cases k2 <;> decide +kernel

lemma isKind_FS {A : Algorithm} {κ : Colour} {y : ℝ} (h : ncU A κ y = !κ ∧ lamU A κ y = 0) :
    IsKind A κ y .FS := by
  refine ⟨?_, ?_⟩
  · rw [h.1]; simp [Kind.flips]
  · rw [h.2]; simp [Kind.lamQ]

namespace Ctx

variable (c : Ctx)

lemma kind_cases (κ : Colour) {y : ℝ} (hy : y ≠ 0) (hε : |y| ≤ c.ε) : ∃ k, IsKind c.A κ y k := by
  by_cases hk : ncU c.A κ y = κ
  · have h0 := c.hz.keep κ y hy hε hk
    rcases c.hz.move κ y hy hε with h | h | h
    · exact absurd h h0
    · exact ⟨.KH, by rw [hk]; simp [Kind.flips], by rw [h]; simp [Kind.lamQ]⟩
    · exact ⟨.KO, by rw [hk]; simp [Kind.flips], by rw [h]; simp [Kind.lamQ]⟩
  · have hn : ncU c.A κ y = !κ := bool_eq_not_of_ne hk
    rcases c.hz.move κ y hy hε with h | h | h
    · exact ⟨.FS, by rw [hn]; simp [Kind.flips], by rw [h]; simp [Kind.lamQ]⟩
    · exact ⟨.FH, by rw [hn]; simp [Kind.flips], by rw [h]; simp [Kind.lamQ]⟩
    · exact ⟨.FO, by rw [hn]; simp [Kind.flips], by rw [h]; simp [Kind.lamQ]⟩

lemma rc_ne {c1 c2 : Bool} (h : c1 ≠ c2) : c.rc c2 = !(c.rc c1) := by
  cases c1 <;> cases c2 <;> simp_all [rc]

lemma rc_not (b : Bool) : c.rc (!b) = !(c.rc b) := by
  cases b <;> simp [rc]

/-- The values of the start of the flight for which the game stays in range. -/
def RangeOK (s : ℝ) : Prop := |c.t| ≤ c.ε ∧ |c.t * s| ≤ c.ε ∧ |c.t * (s - 1)| ≤ c.ε

lemma rng_sound {Γ : List Aff} (hΓ : Pos Γ c.u) {S y : Aff} {r : Rng}
    (h : r.check Γ S y = true) (hr : c.RangeOK (S.ev c.u)) : |c.cd y| ≤ c.ε := by
  simp only [Rng.check, Bool.and_eq_true] at h
  have h1 := GeCert.sound hΓ h.1
  have h2 := GeCert.sound hΓ h.2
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
  | two =>
    cases fa <;> cases fb <;> simp only [clash, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl, hk⟩ := h
    exact hk (ha.2.2.unique hb.2.2)
  | both =>
    cases fa <;> cases fb <;> simp only [clash, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨hc, rfl, rfl, rfl⟩ := h
    obtain ⟨hy, hε, -, hl⟩ := ha
    have hl2 := hb.2.2.2
    rw [c.rc_ne hc] at hl2
    exact c.hz.stay _ _ hy hε (by simpa [Kind.lamQ] using hl) (by simpa [Kind.lamQ] using hl2)
  | nt =>
    cases fa <;> cases fb <;> simp only [clash, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hb.2.2 ha.2.2
  | ray up p g =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y k c2 hh
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, hk⟩, hcert⟩ := h
    have hθ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * c.cd hh = c.cd y := by
      apply ray_at
      cases up
      · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true] at hcert
        have h1 := PosCert.sound hΓ hcert.1
        have h2 := GeCert.sound hΓ hcert.2
        rw [ev_neg] at h1
        rw [ev_sub] at h2
        exact Or.inr ⟨by linarith, by linarith⟩
      · simp only [if_true, Bool.and_eq_true] at hcert
        have h1 := PosCert.sound hΓ hcert.1
        have h2 := GeCert.sound hΓ hcert.2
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
    rename_i c1 y k c2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, hk⟩, hcert⟩ := h
    have h1 := PosCert.sound hΓ hcert
    have hpos : 0 < c.cd y * c.t := by
      have := mul_pos (mul_self_pos.mpr c.ht) h1
      unfold cd
      nlinarith
    apply hb _ hpos ha.2.1
    rw [ha.2.2.1, hk]
    simp
  | seg bt =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y k c2 s t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hk⟩, hcert⟩ := h
    have hbt := (c.cd_between (Btw.sound hΓ hcert)).min_max
    exact hk (ha.2.2.unique (isKind_FS (hb.2.2 _ ha.1 hbt.1 hbt.2)))
  | segboth bt =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y k c2 s t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, rfl⟩, hcert⟩ := h
    have hbt := (c.cd_between (Btw.sound hΓ hcert)).min_max
    have h2 := (hb.2.2 _ ha.1 hbt.1 hbt.2).2
    rw [c.rc_ne hc] at h2
    exact c.hz.stay _ _ ha.1 ha.2.1 (by simpa [Kind.lamQ] using ha.2.2.2) h2
  | notseg bt =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 y k c2 s t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hcert⟩ := h
    have hbt := (c.cd_between (Btw.sound hΓ hcert)).min_max
    exact ha.2.2 (isKind_FS (hb.2.2 _ ha.1 hbt.1 hbt.2))
  | segs z cz b1 b2 =>
    cases fa <;> cases fb <;> simp only [clash, Bool.false_eq_true] at h
    rename_i c1 s1 t1 c2 s2 t2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hz⟩, h1⟩, h2⟩ := h
    have hz0 : c.cd z ≠ 0 := c.cd_ne (NeCert.sound hΓ hz)
    have hb1 := c.cd_between (Btw.sound hΓ h1)
    have hb2 := c.cd_between (Btw.sound hΓ h2)
    have hzε : |c.cd z| ≤ c.ε := abs_le_of_between hb1 ha.1 ha.2.1
    have l1 := (ha.2.2 _ hz0 hb1.min_max.1 hb1.min_max.2).2
    have l2 := (hb.2.2 _ hz0 hb2.min_max.1 hb2.min_max.2).2
    rw [c.rc_ne hc] at l2
    exact c.hz.stay _ _ hz0 hzε l1 l2

/-! ## Trees -/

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
  · simp only [St.get, start, Bool.false_eq_true, if_false, pt, ev_const]
    refine ⟨?_, ?_, fun h => absurd h (by simp)⟩ <;> simpa using h0
  · simp only [St.get, start, if_true, pt, ev_const]
    refine ⟨hS, ?_, fun _ => trivial⟩
    simpa using h1

lemma cd_half (t : Aff) : c.cd (Aff.smul (1 / 2) t) = c.cd t / 2 := by
  simp only [cd, ev_smul]; push_cast; ring

/-- The facts that a doomed flight adds. -/
lemma flyFacts_hold {col : Bool} {s t : Aff} (ht0 : c.cd t ≠ 0) (hs : |c.cd s| ≤ c.ε)
    (ht : |c.cd t| ≤ c.ε) (hD : Doomed c.A (c.rc col) (c.cd s) (c.cd t)) :
    ∀ φ ∈ flyFacts col s t, c.holds φ := by
  obtain ⟨⟨⟨hn1, hl1, hn2, hl2⟩, hr1, hr2, ray1, ray2⟩, hseg⟩ := hD
  have hh0 : c.cd (Aff.smul (1 / 2) t) ≠ 0 := by
    rw [c.cd_half]; exact div_ne_zero ht0 two_ne_zero
  have hhε : |c.cd (Aff.smul (1 / 2) t)| ≤ c.ε := by
    rw [c.cd_half, abs_div]
    have : |c.cd t| / |(2 : ℝ)| ≤ |c.cd t| := by
      rw [abs_two]; linarith [abs_nonneg (c.cd t)]
    linarith
  have f1 : ncU c.A (c.rc col) (c.cd t / 2) = !(c.rc col) := by
    have := ray1 1 one_pos le_rfl
    rw [one_mul] at this
    exact bool_eq_not_of_ne this
  have f2 : ncU c.A (!(c.rc col)) (c.cd t / 2) = !(!(c.rc col)) := by
    have := ray2 1 one_pos le_rfl
    rw [one_mul] at this
    exact bool_eq_not_of_ne this
  intro φ hφ
  simp only [flyFacts, List.mem_cons, List.mem_nil_iff, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hs, ht, hseg⟩
  · show FlipRay c.A (c.rc (!col)) (c.cd (Aff.smul (1 / 2) t))
    rw [c.rc_not, c.cd_half]; exact ray2
  · show FlipRay c.A (c.rc col) (c.cd (Aff.smul (1 / 2) t))
    rw [c.cd_half]; exact ray1
  · refine ⟨hh0, hhε, ?_, ?_⟩
    · rw [c.rc_not, c.cd_half, f2]; simp [Kind.flips]
    · rw [c.rc_not, c.cd_half, hr2]; simp [Kind.lamQ]
  · refine ⟨hh0, hhε, ?_, ?_⟩
    · rw [c.cd_half, f1]; simp [Kind.flips]
    · rw [c.cd_half, hr1]; simp [Kind.lamQ]
  · refine ⟨ht0, ht, ?_, ?_⟩
    · rw [c.rc_not, hn2]; simp [Kind.flips]
    · rw [c.rc_not, hl2]; simp [Kind.lamQ]
  · refine ⟨ht0, ht, ?_, ?_⟩
    · rw [hn1]; simp [Kind.flips]
    · rw [hl1]; simp [Kind.lamQ]

/-- Both robots idle at an entry from which a flight starts. -/
lemma idleGood_sound {Φ : List Fact} (hΦ : ∀ φ ∈ Φ, c.holds φ) {col : Bool} {y : Aff}
    (h : idleGood Φ col y = true) : GoodIdle c.A (c.rc col) (c.cd y) := by
  unfold idleGood at h
  cases hk : lookup Φ col y with
  | none => simp [hk] at h
  | some k =>
    obtain ⟨-, -, hn, hl⟩ := c.lookup_sound hΦ hk
    simp only [hk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hg | ⟨rfl, h2⟩
    · refine ⟨fun hh => ?_, fun hb => ?_⟩
      · cases k <;> simp [Kind.good] at hg
        · rw [hn] at hh; revert hh; cases c.rc col <;> simp [Kind.flips]
        · rw [hn] at hh; revert hh; cases c.rc col <;> simp [Kind.flips]
        · rw [hl] at hh; revert hh; simp [Kind.lamQ]
      · have := hb.2.1
        rw [hl] at this
        cases k <;> simp [Kind.good] at hg <;> simp [Kind.lamQ] at this
    · refine ⟨fun hh => ?_, fun hb => ?_⟩
      · rw [hl] at hh; revert hh; simp [Kind.lamQ]
      · cases hk' : lookup Φ (!col) y with
        | none => simp [hk'] at h2
        | some k' =>
          obtain ⟨-, -, hn', hl'⟩ := c.lookup_sound hΦ hk'
          simp only [hk'] at h2
          rw [c.rc_not] at hn' hl'
          obtain ⟨-, -, b3, b4⟩ := hb
          cases k' <;> simp [Kind.good] at h2
          · rw [hn'] at b3; revert b3; cases c.rc col <;> simp [Kind.flips]
          · rw [hn'] at b3; revert b3; cases c.rc col <;> simp [Kind.flips]
          · rw [hl'] at b4; revert b4; simp [Kind.lamQ]

lemma flight_co (σ : St) (b : Bool) :
    co (other (c.ri b)) (c.pt (σ.get b).pos) (c.pt (σ.get (!b)).pos) =
        c.cd (if b then (σ.get b).pos - (σ.get (!b)).pos else (σ.get (!b)).pos - (σ.get b).pos) ∧
      co (other (c.ri b)) (c.pt (σ.get b).dest) (c.pt (σ.get (!b)).pos) =
        c.cd (if b then (σ.get b).dest - (σ.get (!b)).pos
          else (σ.get (!b)).pos - (σ.get b).dest) := by
  rw [← c.ri_not, c.co_ri, c.co_ri]
  cases b <;> simp

/-- A tree that the checker accepts is a proof. -/
theorem tree_sound {Γ : List Aff} {S : Aff} {lo hi : ℝ} (hΓ : Pos Γ c.u)
    (hr : c.RangeOK (S.ev c.u)) (hbox : c.BoxOK lo hi (S.ev c.u)) :
    ∀ (tr : Tree) (Φ : List Fact), checkTree Γ S Φ tr = true → (∀ φ ∈ Φ, c.holds φ) →
      GameStep c.δ c.A c.i lo hi (c.startCfg (S.ev c.u)) := by
  have hinv := c.inv_start hbox
  intro tr
  induction tr with
  | ask col y cc r kh ko fs fh fo ih1 ih2 ih3 ih4 ih5 =>
    intro Φ h hΦ
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, hrg⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hy0 : c.cd y ≠ 0 := c.cd_ne (NeCert.sound hΓ hc)
    have hyε : |c.cd y| ≤ c.ε := c.rng_sound hΓ hrg hr
    obtain ⟨k, hk⟩ := c.kind_cases (c.rc col) hy0 hyε
    have hΦ' : ∀ φ ∈ Fact.ent col y k :: Φ, c.holds φ := by
      intro φ hφ
      rcases List.mem_cons.1 hφ with rfl | hφ
      · exact ⟨hy0, hyε, hk⟩
      · exact hΦ φ hφ
    cases k
    · exact ih1 _ h1 hΦ'
    · exact ih2 _ h2 hΦ'
    · exact ih3 _ h3 hΦ'
    · exact ih4 _ h4 hΦ'
    · exact ih5 _ h5 hΦ'
  | fly path b c1 c2 r1 r2 child ih =>
    intro Φ h hΦ
    simp only [checkTree] at h
    cases hrun : run Γ Φ (start S) path with
    | none => simp [hrun] at h
    | some σ =>
      simp only [hrun, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, hM⟩, hcol⟩, hdz⟩, hdx⟩, hc1⟩, hc2⟩, hr1⟩, hr2⟩, hchild⟩ := h
      obtain ⟨l, ok, e, fr, fx, fz, inv⟩ := c.run_sound hΓ hΦ path _ _ hinv hrun
      rw [c.cfg_start] at ok e
      obtain ⟨hco1, hco2⟩ := c.flight_co σ b
      have ht0 := c.cd_ne (NeCert.sound hΓ hc1)
      have hsε := c.rng_sound hΓ hr1 hr
      have htε := c.rng_sound hΓ hr2 hr
      have hemz : (c.i, Event.em) ∈ l := by
        rcases fz hdz with h | h
        · simp [start] at h
        · exact h
      by_cases hD : Doomed c.A (c.rc (σ.get (!b)).col)
          (c.cd (if b then (σ.get b).pos - (σ.get (!b)).pos
            else (σ.get (!b)).pos - (σ.get b).pos))
          (c.cd (if b then (σ.get b).dest - (σ.get (!b)).pos
            else (σ.get (!b)).pos - (σ.get b).dest))
      · refine ih _ hchild ?_
        intro φ hφ
        rcases List.mem_append.1 hφ with hφ | hφ
        · exact c.flyFacts_hold ht0 hsε htε hD φ hφ
        · exact hΦ φ hφ
      · refine ⟨l, ok, fr, hemz, Or.inr ⟨c.ri b, c.rc (σ.get (!b)).col, c.pt (σ.get b).pos,
          c.pt (σ.get b).dest, c.pt (σ.get (!b)).pos, ?_, ?_, ?_, (inv b).1, (inv b).2.1,
          (inv (!b)).1, ?_, ?_⟩⟩
        · rw [e, c.cfg_eq σ b]
          unfold rob flightCfg
          rw [hI, hM, hcol]
        · have := NeCert.sound hΓ hc2
          apply c.pt_ne
          intro h0
          apply this
          cases b <;> simp only [ev_sub, Bool.false_eq_true, if_false, if_true] at h0 ⊢ <;> linarith
        · have := NeCert.sound hΓ hc1
          apply c.pt_ne
          intro h0
          apply this
          cases b <;> simp only [ev_sub, Bool.false_eq_true, if_false, if_true] at h0 ⊢ <;> linarith
        · rw [hco1, hco2]; exact hD
        · rw [← c.ri_not]
          cases b
          · simpa [ri] using hemz
          · have hx : σ.dx = true := by simpa using hdx
            rcases fx hx with h | h
            · simp [start] at h
            · simpa [ri] using h
  | idle path cc =>
    intro Φ h hΦ
    simp only [checkTree] at h
    cases hrun : run Γ Φ (start S) path with
    | none => simp [hrun] at h
    | some σ =>
      simp only [hrun, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hIx, hIz⟩, hcol⟩, hdz⟩, hcc⟩, hgood⟩ := h
      obtain ⟨l, ok, e, fr, fx, fz, inv⟩ := c.run_sound hΓ hΦ path _ _ hinv hrun
      rw [c.cfg_start] at ok e
      have hemz : (c.i, Event.em) ∈ l := by
        rcases fz hdz with h | h
        · simp [start] at h
        · exact h
      have hco := c.co_ri false σ.z.pos σ.x.pos
      simp only [ri, Bool.false_eq_true, if_false] at hco
      refine ⟨l, ok, fr, hemz, Or.inl ⟨c.rc σ.x.col, c.pt σ.z.pos, c.pt σ.x.pos, ?_, ?_,
        (inv true).1, (inv false).1, ?_⟩⟩
      · rw [e]
        unfold cfg rob
        rw [hIx, hIz, hcol]
      · exact c.pt_ne (NeCert.sound hΓ hcc)
      · rw [hco]
        exact c.idleGood_sound hΦ hgood
  | contra a b cl =>
    intro Φ h hΦ
    simp only [checkTree] at h
    cases ha : Φ[a]? with
    | none => simp [ha] at h
    | some fa =>
      cases hb : Φ[b]? with
      | none => simp [ha, hb] at h
      | some fb =>
        simp only [ha, hb] at h
        exact (c.clash_sound hΓ h (hΦ _ (List.mem_of_getElem? ha))
          (hΦ _ (List.mem_of_getElem? hb))).elim

end Ctx

/-! ## Covers -/

lemma ev_substB {f g : Aff} {u : ℝ × ℝ} (hb : f.b ≠ 0) (h0 : f.ev u = 0) :
    (Aff.substB ⟨-f.k / f.b, -f.a / f.b, 0⟩ g).ev u = g.ev u := by
  have hb' : (f.b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hu : u.2 = -(f.k : ℝ) / f.b - (f.a : ℝ) / f.b * u.1 := by
    unfold Aff.ev at h0
    field_simp
    linarith
  simp only [Aff.ev, Aff.substB]
  push_cast
  rw [hu]
  ring

lemma ev_substA {f g : Aff} {u : ℝ × ℝ} (ha : f.a ≠ 0) (hb : f.b = 0) (h0 : f.ev u = 0) :
    (Aff.substA ⟨-f.k / f.a, 0, 0⟩ g).ev u = g.ev u := by
  have ha' : (f.a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hu : u.1 = -(f.k : ℝ) / f.a := by
    unfold Aff.ev at h0
    rw [hb] at h0
    field_simp
    simp at h0
    linarith
  simp only [Aff.ev, Aff.substA]
  push_cast
  rw [hu]
  ring

lemma pos_nonConst_map {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) (φ : Aff → Aff)
    (hφ : ∀ g, (φ g).ev u = g.ev u) : Pos (nonConst (Γ.map φ)) u := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hg).1
  rw [hφ]
  exact hΓ g0 hg0

lemma pos_append {Γ : List Aff} {u : ℝ × ℝ} (hΓ : Pos Γ u) {f : Aff} (hf : 0 < f.ev u) :
    Pos (Γ ++ [f]) u := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hΓ g h
  · rw [List.mem_singleton.1 h]; exact hf

/-- The hypotheses of a family hold, when the second parameter has the value
`cc`. -/
def Ctx.FamHyp (c : Ctx) (fam : ℕ) (cc : ℝ) : Prop :=
  ∀ C : Aff, C.ev c.u = cc → ∀ φ ∈ facts fam C, c.holds φ

/-- A cover that the checker accepts is a proof, at every point of its region. -/
theorem cover_sound (fam : ℕ) {lo hi : ℝ} :
    ∀ (cov : Cover) (S C : Aff) (Γ : List Aff), checkCover fam S C Γ cov = true →
      ∀ c : Ctx, Pos Γ c.u → c.RangeOK (S.ev c.u) → c.BoxOK lo hi (S.ev c.u) →
        c.FamHyp fam (C.ev c.u) → GameStep c.δ c.A c.i lo hi (c.startCfg (S.ev c.u)) := by
  intro cov
  induction cov with
  | leaf t =>
    intro S C Γ h c hΓ hr hbox hfam
    simp only [checkCover] at h
    exact c.tree_sound hΓ hr hbox t _ h (hfam C rfl)
  | cut f p z n ihp ihz ihn =>
    intro S C Γ h c hΓ hr hbox hfam
    simp only [checkCover, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hn⟩, hz⟩ := h
    rcases lt_trichotomy 0 (f.ev c.u) with h0 | h0 | h0
    · exact ihp S C _ hp c (pos_append hΓ h0) hr hbox hfam
    · split_ifs at hz with hb ha
      · have e := fun g : Aff => ev_substB (g := g) hb h0.symm
        have := ihz _ _ _ hz c (pos_nonConst_map hΓ _ e) (by rw [e]; exact hr)
          (by rw [e]; exact hbox) (by rw [e]; exact hfam)
        rwa [e] at this
      · have hb' : f.b = 0 := by simpa using hb
        have e := fun g : Aff => ev_substA (g := g) ha hb' h0.symm
        have := ihz _ _ _ hz c (pos_nonConst_map hΓ _ e) (by rw [e]; exact hr)
          (by rw [e]; exact hbox) (by rw [e]; exact hfam)
        rwa [e] at this
    · exact ihn S C _ hn c (pos_append hΓ (by rw [ev_neg]; linarith)) hr hbox hfam

end

end FG

end RegularLights
