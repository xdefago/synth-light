import RegularLights.OrientedSteps

/-!
# Fixed frames: rules that read the side but not the distance

With fixed frames (`Oriented.lean`) a robot sees on which side the other robot
stands, and at what distance. This file settles the algorithms with the three
moves that use the first and not the second: on reading its own colour a robot stays,
heads for the midpoint or heads for the other robot, and that choice and the
next colour depend on its colour and on the side only.

Such an algorithm is a table with four entries, one per colour and side, each
of one of six kinds. The proof is a finite case analysis over the `6 ^ 4`
tables. For each of them, either a set of (colour, side) pairs is closed under
the macro-steps of `OrientedSteps.lean` (`no_mirror_of_closed`), or the relay
on one side applies (`no_mirror_of_stay_halve_side`). The case analysis is
carried out by evaluation (`cover`).

Main result: `no_mirror_of_side_only_threeMoves`.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Kinds of entries, and tables -/

/-- The six kinds of entries with the three moves: keep (`K`) or flip (`F`) the colour;
stay (`0`), head for the midpoint (`H`) or reach the other robot (`1`). -/
inductive Kind
  | K0 | KH | K1 | F0 | FH | F1

/-- The entry `(κ, y)` of `A` is of kind `k`. -/
def HasKind (A : Algorithm) (κ : Colour) (y : ℝ) : Kind → Prop
  | .K0 => ncU A κ y = κ ∧ lamU A κ y = 0
  | .KH => ncU A κ y = κ ∧ lamU A κ y = 1 / 2
  | .K1 => ncU A κ y = κ ∧ lamU A κ y = 1
  | .F0 => ncU A κ y = (!κ) ∧ lamU A κ y = 0
  | .FH => ncU A κ y = (!κ) ∧ lamU A κ y = 1 / 2
  | .F1 => ncU A κ y = (!κ) ∧ lamU A κ y = 1

/-- The side of a coordinate: `true` for positive. -/
def sd (y : ℝ) : Bool := decide (0 < y)

lemma sd_pos_mul {c y : ℝ} (hc : 0 < c) : sd (c * y) = sd y := by
  unfold sd
  exact decide_eq_decide.2 (mul_pos_iff_of_pos_left hc)

lemma sd_neg_mul {c y : ℝ} (hc : c < 0) (hy : y ≠ 0) : sd (c * y) = !sd y := by
  unfold sd
  rcases lt_or_gt_of_ne hy with h | h
  · have h1 : 0 < c * y := mul_pos_of_neg_of_neg hc h
    have h2 : ¬ 0 < y := not_lt.2 h.le
    simp [h1, h2]
  · have h1 : ¬ 0 < c * y := not_lt.2 (mul_neg_of_neg_of_pos hc h).le
    simp [h1, h]

/-- `A` follows the table `T`: the entry `(κ, y)` is of kind `T κ (side of y)`. -/
def Agrees (A : Algorithm) (T : Bool → Bool → Kind) : Prop :=
  ∀ κ y, y ≠ 0 → HasKind A κ y (T κ (sd y))

lemma Agrees.at {T : Bool → Bool → Kind} (hA : Agrees A T) {κ s : Bool} {y : ℝ} {k : Kind}
    (hy : y ≠ 0) (hs : sd y = s) (hk : T κ s = k) : HasKind A κ y k := by
  have h := hA κ y hy
  rwa [hs, hk] at h

/-! ## Macro-steps with explicit fractions -/

lemma ms_K0 {κ : Colour} {y : ℝ} (h : HasKind A κ y .K0) : MStep A κ y κ y := by
  obtain ⟨hn, hl⟩ := h
  have := MStep.solo κ y hn (by rw [hl]; norm_num)
  rwa [hl, sub_zero, one_mul] at this

lemma ms_KH {κ : Colour} {y : ℝ} (h : HasKind A κ y .KH) : MStep A κ y κ (1 / 2 * y) := by
  obtain ⟨hn, hl⟩ := h
  have := MStep.solo κ y hn (by rw [hl]; norm_num)
  rw [hl] at this
  convert this using 2
  norm_num

lemma ms_K1 {κ : Colour} {y : ℝ} (h : HasKind A κ y .K1) : MStep A κ y κ (-1 * y) := by
  obtain ⟨hn, hl⟩ := h
  have := MStep.sync κ y (by rw [hl]; norm_num)
  rw [hn, hl] at this
  convert this using 2
  norm_num

lemma ms_F0 {κ : Colour} {y : ℝ} (h : HasKind A κ y .F0) : MStep A κ y (!κ) y := by
  obtain ⟨hn, hl⟩ := h
  have := MStep.sync κ y (by rw [hl]; norm_num)
  rwa [hn, hl, mul_zero, sub_zero, one_mul] at this

lemma ms_F1 {κ : Colour} {y : ℝ} (h : HasKind A κ y .F1) : MStep A κ y (!κ) (-1 * y) := by
  obtain ⟨hn, hl⟩ := h
  have := MStep.sync κ y (by rw [hl]; norm_num)
  rw [hn, hl] at this
  convert this using 2
  norm_num

/-- Both head for the midpoint; the other colour keeps and halves there. -/
lemma ms_FH_KH {κ : Colour} {y : ℝ} (h : HasKind A κ y .FH) (h' : HasKind A (!κ) (y / 2) .KH) :
    MStep A κ y (!κ) (-(1 / 4) * y) := by
  obtain ⟨hn, hl⟩ := h
  obtain ⟨hn', hl'⟩ := h'
  have e : (1 : ℝ) * (y / 2) = y / 2 := one_mul _
  have := MStep.escape κ y 1 hn hl one_pos le_rfl (by rw [e]; exact hn')
    (by rw [e, hl']; norm_num)
  rw [e, hl'] at this
  convert this using 1
  ring

/-- Both head for the midpoint; the other colour keeps and reaches there. -/
lemma ms_FH_K1 {κ : Colour} {y : ℝ} (h : HasKind A κ y .FH) (h' : HasKind A (!κ) (y / 2) .K1) :
    MStep A κ y (!κ) (-(1 / 2) * y) := by
  obtain ⟨hn, hl⟩ := h
  obtain ⟨hn', hl'⟩ := h'
  have e : (1 : ℝ) * (y / 2) = y / 2 := one_mul _
  have := MStep.escape κ y 1 hn hl one_pos le_rfl (by rw [e]; exact hn')
    (by rw [e, hl']; norm_num)
  rw [e, hl'] at this
  convert this using 1
  ring

/-- Both head for the midpoint; the first to land halves twice, flipping each
time. -/
lemma ms_FH_FH {κ : Colour} {y : ℝ} (h : HasKind A κ y .FH) (h' : HasKind A (!κ) (y / 2) .FH)
    (h'' : HasKind A κ (y / 4) .FH) : MStep A κ y (!κ) (-(3 / 8) * y) := by
  obtain ⟨hn, hl⟩ := h
  obtain ⟨hn', hl'⟩ := h'
  obtain ⟨hn'', hl''⟩ := h''
  rw [Bool.not_not] at hn'
  have e : (1 - lamU A (!κ) (y / 2)) * (y / 2) = y / 4 := by rw [hl']; ring
  have := MStep.window κ y hn hl hn' (by rw [hl']; norm_num) (by rw [e]; exact hn'')
    (by rw [e, hl', hl'']; norm_num)
  rw [e, hl', hl''] at this
  convert this using 1
  ring

/-- Both head for the midpoint; the first to land flips in place, then halves,
flipping back. -/
lemma ms_FH_F0 {κ : Colour} {y : ℝ} (h : HasKind A κ y .FH) (h' : HasKind A (!κ) (y / 2) .F0)
    (h'' : HasKind A κ (y / 2) .FH) : MStep A κ y (!κ) (-(1 / 4) * y) := by
  obtain ⟨hn, hl⟩ := h
  obtain ⟨hn', hl'⟩ := h'
  obtain ⟨hn'', hl''⟩ := h''
  rw [Bool.not_not] at hn'
  have e : (1 - lamU A (!κ) (y / 2)) * (y / 2) = y / 2 := by rw [hl']; ring
  have := MStep.window κ y hn hl hn' (by rw [hl']; norm_num) (by rw [e]; exact hn'')
    (by rw [e, hl', hl'']; norm_num)
  rw [e, hl', hl''] at this
  convert this using 1
  ring

/-- A staggered swap, the two second Looks heading for two different midpoints. -/
lemma ms_F1_FH {κ : Colour} {y : ℝ} (h : HasKind A κ y .F1)
    (h' : HasKind A (!κ) (-(1 / 2 * y)) .FH) (h'' : HasKind A (!κ) (-y) .FH) :
    MStep A κ y κ (-(1 / 4) * y) := by
  obtain ⟨hn, hl⟩ := h
  obtain ⟨hn', hl'⟩ := h'
  obtain ⟨hn'', hl''⟩ := h''
  rw [Bool.not_not] at hn' hn''
  have := MStep.stagger κ y (1 / 2) hn hl (by norm_num) (by norm_num) hn' hn''
    (by rw [hl', hl'']; norm_num)
  rw [hl', hl''] at this
  convert this using 2
  norm_num

/-- Two hops that keep the colour, then two Looks heading for two different
midpoints. -/
lemma ms_K1_FH {κ : Colour} {y : ℝ} (h : HasKind A κ y .K1)
    (h' : HasKind A κ (-(1 / 2 * y)) .FH) (h'' : HasKind A κ (-y) .FH) :
    MStep A κ y (!κ) (-(1 / 4) * y) := by
  obtain ⟨hn, hl⟩ := h
  obtain ⟨hn', hl'⟩ := h'
  obtain ⟨hn'', hl''⟩ := h''
  have := MStep.hop κ y (1 / 2) hn hl (by norm_num) (by norm_num) hn' hn''
    (by rw [hl', hl'']; norm_num)
  rw [hl', hl''] at this
  convert this using 2
  norm_num

/-! ## The abstract graph

Its nodes are the pairs (colour, side). `aedge T κ s κ' s'` says that, for an
algorithm that follows the table `T`, a macro-step leads from both robots idle
with colour `κ` on side `s` to both robots idle with colour `κ'` on side `s'`. -/

namespace Kind

def isFH : Kind → Bool
  | FH => true
  | _ => false

def isF0 : Kind → Bool
  | F0 => true
  | _ => false

/-- An entry of the other colour that lets the first robot to land on the
midpoint leave it again. -/
def lets : Kind → Bool
  | KH => true
  | K1 => true
  | FH => true
  | F0 => true
  | _ => false

lemma isFH_iff {k : Kind} : k.isFH = true ↔ k = FH := by cases k <;> simp [isFH]

lemma isF0_iff {k : Kind} : k.isF0 = true ↔ k = F0 := by cases k <;> simp [isF0]

end Kind

def aedge (T : Bool → Bool → Kind) (κ s κ' s' : Bool) : Bool :=
  match T κ s with
  | .K0 => (κ' == κ) && (s' == s)
  | .KH => (κ' == κ) && (s' == s)
  | .K1 => (s' == !s) && ((κ' == κ) || ((T κ (!s)).isFH && (κ' == !κ)))
  | .F0 => (κ' == !κ) && (s' == s)
  | .F1 => (s' == !s) && ((κ' == !κ) || ((T (!κ) (!s)).isFH && (κ' == κ)))
  | .FH => (κ' == !κ) && (s' == !s) && (T (!κ) s).lets

lemma aedge_sound {T : Bool → Bool → Kind} (hA : Agrees A T) {κ s κ' s' : Bool}
    (h : aedge T κ s κ' s' = true) {y : ℝ} (hy : y ≠ 0) (hs : sd y = s) :
    ∃ y', y' ≠ 0 ∧ sd y' = s' ∧ MStep A κ y κ' y' := by
  have n2 : y / 2 ≠ 0 := div_ne_zero hy (by norm_num)
  have n4 : y / 4 ≠ 0 := div_ne_zero hy (by norm_num)
  have nn : -y ≠ 0 := neg_ne_zero.mpr hy
  have nh : -(1 / 2 * y) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)
  have s2 : sd (y / 2) = s := by
    rw [← hs, show y / 2 = 1 / 2 * y by ring]; exact sd_pos_mul (by norm_num)
  have s4 : sd (y / 4) = s := by
    rw [← hs, show y / 4 = 1 / 4 * y by ring]; exact sd_pos_mul (by norm_num)
  have sn : sd (-y) = !s := by
    rw [← hs, show -y = -1 * y by ring]; exact sd_neg_mul (by norm_num) hy
  have sh : sd (-(1 / 2 * y)) = !s := by
    rw [← hs, show -(1 / 2 * y) = -(1 / 2) * y by ring]; exact sd_neg_mul (by norm_num) hy
  have pos : ∀ c : ℝ, 0 < c → c * y ≠ 0 ∧ sd (c * y) = s := fun c hc =>
    ⟨mul_ne_zero hc.ne' hy, by rw [← hs]; exact sd_pos_mul hc⟩
  have neg : ∀ c : ℝ, c < 0 → c * y ≠ 0 ∧ sd (c * y) = !s := fun c hc =>
    ⟨mul_ne_zero hc.ne hy, by rw [← hs]; exact sd_neg_mul hc hy⟩
  unfold aedge at h
  cases hT : T κ s with
  | K0 =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨y, hy, hs, ms_K0 (hA.at hy hs hT)⟩
  | KH =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1 / 2 * y, (pos _ (by norm_num)).1, (pos _ (by norm_num)).2, ms_KH (hA.at hy hs hT)⟩
  | K1 =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Kind.isFH_iff] at h
    obtain ⟨rfl, rfl | ⟨hF, rfl⟩⟩ := h
    · exact ⟨-1 * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2, ms_K1 (hA.at hy hs hT)⟩
    · exact ⟨-(1 / 4) * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2,
        ms_K1_FH (hA.at hy hs hT) (hA.at nh sh hF) (hA.at nn sn hF)⟩
  | F0 =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨y, hy, hs, ms_F0 (hA.at hy hs hT)⟩
  | F1 =>
    simp only [hT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Kind.isFH_iff] at h
    obtain ⟨rfl, rfl | ⟨hF, rfl⟩⟩ := h
    · exact ⟨-1 * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2, ms_F1 (hA.at hy hs hT)⟩
    · exact ⟨-(1 / 4) * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2,
        ms_F1_FH (hA.at hy hs hT) (hA.at nh sh hF) (hA.at nn sn hF)⟩
  | FH =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hlets⟩ := h
    cases hT' : T (!κ) s with
    | KH =>
      exact ⟨-(1 / 4) * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2,
        ms_FH_KH (hA.at hy hs hT) (hA.at n2 s2 hT')⟩
    | K1 =>
      exact ⟨-(1 / 2) * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2,
        ms_FH_K1 (hA.at hy hs hT) (hA.at n2 s2 hT')⟩
    | FH =>
      exact ⟨-(3 / 8) * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2,
        ms_FH_FH (hA.at hy hs hT) (hA.at n2 s2 hT') (hA.at n4 s4 hT)⟩
    | F0 =>
      exact ⟨-(1 / 4) * y, (neg _ (by norm_num)).1, (neg _ (by norm_num)).2,
        ms_FH_F0 (hA.at hy hs hT) (hA.at n2 s2 hT') (hA.at n2 s2 hT)⟩
    | K0 => rw [hT'] at hlets; exact absurd hlets (by simp [Kind.lets])
    | F1 => rw [hT'] at hlets; exact absurd hlets (by simp [Kind.lets])

/-! ## Every table is covered -/

def nodes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

lemma mem_nodes (n : Bool × Bool) : n ∈ nodes := by
  obtain ⟨κ, s⟩ := n
  cases κ <;> cases s <;> simp [nodes]

/-- The set `g` of nodes is closed: every node of `g` has an edge into `g`. -/
def closedB (T : Bool → Bool → Kind) (g : Bool → Bool → Bool) : Bool :=
  nodes.all fun n => !g n.1 n.2 || nodes.any fun n' => g n'.1 n'.2 && aedge T n.1 n.2 n'.1 n'.2

lemma closedB_sound {T : Bool → Bool → Kind} {g : Bool → Bool → Bool}
    (h : closedB T g = true) (κ s : Bool) (hg : g κ s = true) :
    ∃ κ' s', g κ' s' = true ∧ aedge T κ s κ' s' = true := by
  have h1 := List.all_eq_true.1 h (κ, s) (mem_nodes _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | ⟨n', -, h2, h3⟩
  · rw [hg] at h1; exact absurd h1 (by simp)
  · exact ⟨n'.1, n'.2, h2, h3⟩

/-- A set of nodes, given by its four truth values. -/
def mk4 (a b c d : Bool) : Bool → Bool → Bool := fun κ s =>
  match κ, s with
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d

/-- The fifteen non-empty sets of nodes. -/
def masks : List (Bool × Bool × Bool × Bool) :=
  [(false, false, false, true), (false, false, true, false), (false, false, true, true), (false, true, false, false), (false, true, false, true), (false, true, true, false), (false, true, true, true), (true, false, false, false), (true, false, false, true), (true, false, true, false), (true, false, true, true), (true, true, false, false), (true, true, false, true), (true, true, true, false), (true, true, true, true)]

/-- On one side, one colour flips and stays and the other flips and halves. -/
def oneSidedB (T : Bool → Bool → Kind) : Bool :=
  nodes.any fun n => (T n.1 n.2).isF0 && (T (!n.1) n.2).isFH

/-- Some non-empty set of nodes is closed, or the relay on one side applies. -/
def coveredB (T : Bool → Bool → Kind) : Bool :=
  (masks.any fun m => (m.1 || m.2.1 || m.2.2.1 || m.2.2.2) &&
    closedB T (mk4 m.1 m.2.1 m.2.2.1 m.2.2.2)) || oneSidedB T

/-- The table with the given entries for white and black, on the positive and
negative sides. -/
def tb4 (wp wm bp bm : Kind) : Bool → Bool → Kind := fun κ s =>
  match κ, s with
  | false, true => wp
  | false, false => wm
  | true, true => bp
  | true, false => bm

/-- **The case analysis.** All `6 ^ 4` tables are covered. -/
theorem cover (wp wm bp bm : Kind) : coveredB (tb4 wp wm bp bm) = true := by
  cases wp <;> cases wm <;> cases bp <;> cases bm <;> rfl

/-! ## The theorems -/

/-- An algorithm that follows a table of such entries indexed by colour and side
does not solve rendezvous with fixed frames. -/
theorem no_mirror_of_table (T : Bool → Bool → Kind) (hA : Agrees A T) :
    ¬ SolvesRendezvousMirror δ A := by
  have hT : T = tb4 (T false true) (T false false) (T true true) (T true false) := by
    funext κ s
    cases κ <;> cases s <;> rfl
  have hc := cover (T false true) (T false false) (T true true) (T true false)
  rw [← hT, coveredB, Bool.or_eq_true] at hc
  rcases hc with h | h
  · -- a closed set of nodes
    obtain ⟨m, -, hm⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at hm
    obtain ⟨hne, hcl⟩ := hm
    obtain ⟨a, b, c, d⟩ := m
    have hex : ∃ κ s, mk4 a b c d κ s = true := by
      cases a
      · cases b
        · cases c
          · cases d
            · simp at hne
            · exact ⟨true, true, rfl⟩
          · exact ⟨true, false, rfl⟩
        · exact ⟨false, true, rfl⟩
      · exact ⟨false, false, rfl⟩
    refine no_mirror_of_closed (fun κ y => y ≠ 0 ∧ mk4 a b c d κ (sd y) = true) ?_ ?_
    · obtain ⟨κ, s, hg⟩ := hex
      have e1 : sd (1 : ℝ) = true := by norm_num [sd]
      have e2 : sd (-1 : ℝ) = false := by norm_num [sd]
      cases s
      · exact ⟨κ, -1, by norm_num, by norm_num, by rw [e2]; exact hg⟩
      · exact ⟨κ, 1, by norm_num, by norm_num, by rw [e1]; exact hg⟩
    · rintro κ y hy ⟨-, hg⟩
      obtain ⟨κ', s', hg', he⟩ := closedB_sound hcl κ (sd y) hg
      obtain ⟨y', hy', hs', hstep⟩ := aedge_sound hA he hy rfl
      exact ⟨κ', y', ⟨hy', by rw [hs']; exact hg'⟩, hstep⟩
  · -- the relay on one side
    obtain ⟨⟨o, s⟩, -, hn⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Kind.isF0_iff, Kind.isFH_iff] at hn
    obtain ⟨h0, hH⟩ := hn
    have hside : ∀ y : ℝ, 0 < (if s then (1 : ℝ) else -1) * y → y ≠ 0 ∧ sd y = s := by
      intro y hpos
      cases s
      · have hy : y < 0 := by simpa using hpos
        exact ⟨hy.ne, by simp [sd, not_lt.2 hy.le]⟩
      · have hy : 0 < y := by simpa using hpos
        exact ⟨hy.ne', by simp [sd, hy]⟩
    refine no_mirror_of_stay_halve_side (σ := if s then 1 else -1) (ε := 1)
      (by cases s <;> simp) one_pos o ?_ ?_
    · intro y hpos _
      obtain ⟨hy, hs⟩ := hside y hpos
      exact hA.at hy hs h0
    · intro y hpos _
      obtain ⟨hy, hs⟩ := hside y hpos
      obtain ⟨hn, hl⟩ := hA.at hy hs hH
      exact ⟨by simpa using hn, by rw [hl]; norm_num, by rw [hl]; norm_num⟩

/-- The same-colour entries of `A` depend on the colour and on the side only,
not on the distance. -/
def SideOnly (A : Algorithm) : Prop :=
  ∀ κ y y', 0 < y * y' → ncU A κ y = ncU A κ y' ∧ lamU A κ y = lamU A κ y'

/-- The kind of an entry with one of the three moves. -/
def kindOf (keep : Prop) [Decidable keep] (l : ℝ) : Kind :=
  if keep then (if l = 0 then .K0 else if l = 1 / 2 then .KH else .K1)
  else (if l = 0 then .F0 else if l = 1 / 2 then .FH else .F1)

lemma hasKind_kindOf (κ : Colour) (y : ℝ)
    (hl : lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    HasKind A κ y (kindOf (ncU A κ y = κ) (lamU A κ y)) := by
  by_cases hk : ncU A κ y = κ
  · rcases hl with h | h | h
    · simp [kindOf, hk, h, HasKind]
    · simp [kindOf, hk, h, HasKind]
    · simp [kindOf, hk, h, HasKind]
  · have hk' : ncU A κ y = !κ := bool_eq_not_of_ne hk
    rcases hl with h | h | h
    · simp [kindOf, hk', h, HasKind]
    · simp [kindOf, hk', h, HasKind]
    · simp [kindOf, hk', h, HasKind]

lemma hasKind_congr {κ : Colour} {y y' : ℝ} {k : Kind} (hn : ncU A κ y = ncU A κ y')
    (hl : lamU A κ y = lamU A κ y') (h : HasKind A κ y' k) : HasKind A κ y k := by
  cases k <;> simpa [HasKind, hn, hl] using h

/-- **Three moves with fixed frames, rules that read the side only.** Suppose
that on reading its own colour a robot stays, heads for the midpoint or heads
for the other robot, and that this choice and the next colour depend on its
colour and on the side on which it sees the other robot, not on the distance.
Then the algorithm does not solve rendezvous, even when each robot keeps its
unit and its orientation. -/
theorem no_mirror_of_side_only_threeMoves (hside : SideOnly A)
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousMirror δ A := by
  refine no_mirror_of_table
    (fun κ s => kindOf (ncU A κ (if s then 1 else -1) = κ) (lamU A κ (if s then 1 else -1))) ?_
  intro κ y hy
  have hpos : 0 < y * (if sd y then (1 : ℝ) else -1) := by
    by_cases h : 0 < y
    · simp [sd, h]
    · have h' : y < 0 := lt_of_le_of_ne (not_lt.1 h) hy
      simp [sd, h, h']
  have h0 : (if sd y then (1 : ℝ) else -1) ≠ 0 := by
    cases sd y <;> simp
  obtain ⟨hn, hl⟩ := hside κ y _ hpos
  exact hasKind_congr hn hl (hasKind_kindOf κ _ (hL κ _ h0))

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_side_only_threeMoves (hside : SideOnly A)
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_side_only_threeMoves hside hL hs.mirror

end

end RegularLights
