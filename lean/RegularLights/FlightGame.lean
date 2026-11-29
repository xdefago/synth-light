import RegularLights.OrientedFlight

/-!
# Fixed frames, three moves: the flight game

`OrientedFlight.lean` proves that a three-move algorithm fails with fixed
frames unless it has traps. This file and the next ones deal with the traps.

A flight is *doomed* if it lands on a trap whose toggling colour is its own
while its colour flips in place at every coordinate of its path. The statement
proved in `FlightGameMain.lean` is that from a flight that is not doomed the
adversary reaches another one, or both robots idle at an entry from which a
flight starts.

This file contains what does not depend on the proof of that statement:

* three canonical states of a robot (`rIdle`, `rPend`, `rFly`) and the four
  segments between them (`gAdv_ok`, `gComp_ok`, `gLand_ok`, `gLook_ok`). They
  are the steps of a model in which only Looks are scheduled: a robot that has
  Looked and not yet left can be read at its place with its old or its new
  colour, a robot in flight at any point of its path, and a robot completes its
  cycle when it Looks again;
* the five kinds of entries of a three-move algorithm (`Kind`, `IsKind`);
* doomed flights (`Doomed`) and the outcome of one step of the game
  (`GameStep`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Three states of a robot -/

/-- An idle robot at `p`, with colour `c`. -/
def rIdle (p : ℝ) (c : Colour) : Robot := ⟨p, c, .look, c, p, p⟩

/-- A robot at `p` that has Looked and is in its write window: it leaves the
colour `c` for `n`, and will move to `d`. -/
def rPend (p : ℝ) (c n : Colour) (d : ℝ) : Robot := ⟨p, c, .ew, n, d, p⟩

/-- A robot in flight from `p` to `d`, with colour `c`. -/
def rFly (p : ℝ) (c : Colour) (d : ℝ) : Robot := ⟨p, c, .em, c, d, d⟩

/-- A robot that has Looked takes off. -/
lemma gAdv_ok (r : Fin 2) (p d : ℝ) (c n : Colour) (ot : Robot) (hd : d ≠ p) :
    SegOK δ A (cfg2 r (rPend p c n d) ot) [(r, .ew), (r, .bm d)] ∧
      segEnd A (cfg2 r (rPend p c n d) ot) [(r, .ew), (r, .bm d)] =
        cfg2 r (rFly p n d) ot := by
  simp only [segsimp, rPend, rFly, hd]

/-- A robot in flight lands. The other robot is not at the landing point, or it
owes a move. -/
lemma gLand_ok (r : Fin 2) (p d : ℝ) (c : Colour) (ot : Robot)
    (h : d ≠ ot.pos ∨ ¬ Settled ot ot.pos) :
    SegOK δ A (cfg2 r (rFly p c d) ot) [(r, .em)] ∧
      segEnd A (cfg2 r (rFly p c d) ot) [(r, .em)] = cfg2 r (rIdle d c) ot := by
  have hng : ¬ (d = ot.pos ∧ Settled ot d) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h h1
    · exact h (h1 ▸ h2)
  simp only [segsimp, rFly, rIdle]
  exact hng

/-- A robot that has Looked completes its cycle. -/
lemma gComp_ok (r : Fin 2) (p d : ℝ) (c n : Colour) (ot : Robot)
    (h : d ≠ ot.pos ∨ ¬ Settled ot ot.pos) :
    SegOK δ A (cfg2 r (rPend p c n d) ot) [(r, .ew), (r, .bm d), (r, .em)] ∧
      segEnd A (cfg2 r (rPend p c n d) ot) [(r, .ew), (r, .bm d), (r, .em)] =
        cfg2 r (rIdle d n) ot := by
  have hng : ¬ (d = ot.pos ∧ Settled ot d) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h h1
    · exact h (h1 ▸ h2)
  have hng' : ¬ (p = ot.pos ∧ d = p ∧ Settled ot p) := by
    rintro ⟨h1, h2, h3⟩
    exact hng ⟨h2.trans h1, h2 ▸ h3⟩
  simp only [segsimp, rPend, rIdle]
  exact ⟨hng', hng', hng⟩

/-- An idle robot Looks, reads its own colour, and begins its write. -/
lemma gLook_ok (r : Fin 2) (q : ℝ) (c : Colour) (ot : Robot) (p : ℝ) (hpq : p ≠ q)
    (hc : ReadableCol ot c) (hp : ReadablePos ot p)
    (h : q ≠ ot.pos ∨ ¬ Settled ot ot.pos) :
    SegOK δ A (cfg2 r (rIdle q c) ot) [(r, oLook r c p q), (r, .bw)] ∧
      segEnd A (cfg2 r (rIdle q c) ot) [(r, oLook r c p q), (r, .bw)] =
        cfg2 r (rPend q c (ncU A c (co r p q)) (q + (p - q) * lamU A c (co r p q))) ot := by
  have hng : ∀ d : ℝ, ¬ (q = ot.pos ∧ d = q ∧ Settled ot q) := by
    rintro d ⟨h1, -, h3⟩
    rcases h with h | h
    · exact h h1
    · exact h (h1 ▸ h3)
  simp only [SegOK_cons, SegOK_nil, segEnd_cons, segEnd_nil, exec_cfg2_self, rIdle, rPend,
    after_oLook _ _ _ _ _ _ _ _ _ hpq, ruleU_self, after_bw_mk, enabled_oLook, enabled_bw,
    cfg2_self, cfg2_other, gathered_cfg2, Settled, and_true, true_and]
  exact ⟨⟨hc, hp⟩, hng _, hng _⟩

/-! ## Doomed flights, and the outcome of a step of the game -/

/-- The flight `⟨κ; s → t⟩` is doomed: there is a trap at `t` with toggling
colour `κ`, and `κ` flips in place at every nonzero coordinate between `s` and
`t`. -/
def Doomed (A : Algorithm) (κ : Colour) (s t : ℝ) : Prop :=
  Trap A κ t ∧ ∀ c, c ≠ 0 → min s t ≤ c → c ≤ max s t → ncU A κ c = !κ ∧ lamU A κ c = 0

/-- Both robots idle with colour `κ` at the coordinate `y`: the entry does not
flip and halve, and there is no bad pair. A flight then starts. -/
def GoodIdle (A : Algorithm) (κ : Colour) (y : ℝ) : Prop :=
  ¬ (ncU A κ y = !κ ∧ lamU A κ y = 1 / 2) ∧ ¬ BadPair A κ y

/-- Robot `j` in flight from `a` to `ℓ`, the other robot idle at `x`, both
with colour `κ`. -/
def flightCfg (j : Fin 2) (κ : Colour) (a ℓ x : ℝ) : Config := cfg2 j (rFly a κ ℓ) (rIdle x κ)

/-- The outcome of one step of the game from a flight of robot `i`, all places
lying between `lo` and `hi`. The adversary reaches both robots idle at a
coordinate from which a flight starts, or a flight that is not doomed. Robot
`i` lands on the way. In the second case the robot that is idle at the end has
completed a cycle. -/
def GameStep (δ : ℝ) (A : Algorithm) (i : Fin 2) (lo hi : ℝ) (c : Config) : Prop :=
  ∃ l : Seg, SegOK δ A c l ∧ (∀ e ∈ l, FixedFrame sg e) ∧ (i, Event.em) ∈ l ∧
    ((∃ (κ' : Colour) (pz px : ℝ), segEnd A c l = cfg2 i (rIdle pz κ') (rIdle px κ') ∧
        pz ≠ px ∧ (lo ≤ pz ∧ pz ≤ hi) ∧ (lo ≤ px ∧ px ≤ hi) ∧
        GoodIdle A κ' (co (other i) pz px)) ∨
     (∃ (j : Fin 2) (κ' : Colour) (a ℓ x : ℝ), segEnd A c l = flightCfg j κ' a ℓ x ∧ a ≠ ℓ ∧
        x ≠ ℓ ∧ (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ ℓ ∧ ℓ ≤ hi) ∧ (lo ≤ x ∧ x ≤ hi) ∧
        ¬ Doomed A κ' (co (other j) a x) (co (other j) ℓ x) ∧ (other j, Event.em) ∈ l))

end

end RegularLights
