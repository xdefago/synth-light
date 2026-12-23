import RegularLights.OrientedRelay

/-!
# Fixed frames: flight runs

The macro-steps of `OrientedSteps.lean` that read a robot in flight all have
one shape: a robot takes off, the other reads it in flight, and both end idle.
This file states that shape once, with any number of reads.

A *flight* is a configuration in which one robot is in flight and the other is
idle, with one colour `κ`. The idle robot sees the flight go from the
coordinate `s` (where the flying robot left) to the coordinate `t` (where it
will land). `FRun A κ s t κ' y'` says that from such a flight the adversary can
reach both robots idle with colour `κ'` at the coordinate `y'`. Its steps:

* `land`: the flying robot lands, at the coordinate `t ≠ 0`.
* `keep`: the idle robot sees the other in flight at a coordinate `c` between
  `s` and `t`, at an entry that keeps the colour, and completes a cycle while
  the other is still in flight.
* `flipA`, `flipB`: the idle robot sees the other in flight at `c`, at an entry
  that flips. The flying robot lands, and Looks at the first before it begins
  its write: it sees it at the coordinate `t`, at an entry that must flip too.
  Then one of the two completes its move and the other takes off: a flight of
  the other colour. In `flipA` the robot that was flying flies again; in
  `flipB` the roles are exchanged.

No step reads a light during a write: the adversary of this file needs
regular lights for nothing, only Looks at a robot in flight.

`frun_seg` realises a run by a segment. `OrientedSteps.lean` adds two ways to
start a flight from both robots idle, which turns runs into macro-steps.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Segments from a flight

Robot `i` is in flight from `a` to `ℓ`; the other robot is idle at `x`. Both
have colour `κ`. -/

/-- The flying robot lands. -/
lemma runLand_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x dZ dX lX : ℝ) (hxl : x ≠ ℓ) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) [(i, .em)] ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) [(i, .em)] =
        cfg2 i ⟨ℓ, κ, .look, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  simp only [segsimp, hlx]

/-- The idle robot sees the flying one at `p`, keeps its colour and completes a
cycle, to `D`, while the other is still in flight. -/
def runKeep (i : Fin 2) (κ : Colour) (x p D : ℝ) : Seg :=
  [(other i, oLook (other i) κ p x), (other i, .bw), (other i, .ew), (other i, .bm D),
   (other i, .em)]

lemma runKeep_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x p D dZ dX lX : ℝ) (hal : a ≠ ℓ)
    (hpx : p ≠ x) (hmin : min a ℓ ≤ p) (hmax : p ≤ max a ℓ)
    (hk : ncU A κ (co (other i) p x) = κ)
    (hD : x + (p - x) * lamU A κ (co (other i) p x) = D) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) (runKeep i κ x p D) ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) (runKeep i κ x p D) =
        cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨D, κ, .look, κ, D, D⟩ := by
  have hla : ℓ ≠ a := hal.symm
  simp only [segsimp, runKeep, hla, hpx, hmin, hmax, hk, hD]

lemma frames_runKeep (i : Fin 2) (κ : Colour) (x p D : ℝ) :
    ∀ e ∈ runKeep i κ x p D, FixedFrame sg e := by
  simp [runKeep, FixedFrame, oLook]

/-- The idle robot sees the flying one at `p`, at an entry that flips. The
flying robot lands and Looks at the first, which has not begun its write: its
entry flips too. The first robot completes its move, to `D`, and the second
takes off for `m`. -/
def runFlipA (i : Fin 2) (κ : Colour) (x ℓ p D m : ℝ) : Seg :=
  [(other i, oLook (other i) κ p x), (i, .em), (i, oLook i κ x ℓ),
   (other i, .bw), (other i, .ew), (other i, .bm D), (other i, .em),
   (i, .bw), (i, .ew), (i, .bm m)]

lemma runFlipA_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x p D m dZ dX lX : ℝ) (hal : a ≠ ℓ)
    (hxl : x ≠ ℓ) (hpx : p ≠ x) (hmin : min a ℓ ≤ p) (hmax : p ≤ max a ℓ)
    (hn : ncU A κ (co (other i) p x) = !κ)
    (hD : x + (p - x) * lamU A κ (co (other i) p x) = D)
    (hn' : ncU A κ (co i x ℓ) = !κ) (hm : ℓ + (x - ℓ) * lamU A κ (co i x ℓ) = m)
    (hml : m ≠ ℓ) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
        (runFlipA i κ x ℓ p D m) ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
          (runFlipA i κ x ℓ p D m) =
        cfg2 i ⟨ℓ, !κ, .em, !κ, m, m⟩ ⟨D, !κ, .look, !κ, D, D⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have hla : ℓ ≠ a := hal.symm
  simp only [segsimp, runFlipA, hxl, hlx, hla, hpx, hmin, hmax, hn, hD, hn', hm, hml]

lemma frames_runFlipA (i : Fin 2) (κ : Colour) (x ℓ p D m : ℝ) :
    ∀ e ∈ runFlipA i κ x ℓ p D m, FixedFrame sg e := by
  simp [runFlipA, FixedFrame, oLook]

/-- The same two Looks. Then the robot that has just landed completes its move,
to `m`, and the other takes off for `D`: the roles are exchanged. -/
def runFlipB (i : Fin 2) (κ : Colour) (x ℓ p D m : ℝ) : Seg :=
  [(other i, oLook (other i) κ p x), (i, .em), (i, oLook i κ x ℓ),
   (i, .bw), (i, .ew), (i, .bm m), (i, .em),
   (other i, .bw), (other i, .ew), (other i, .bm D)]

lemma runFlipB_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x p D m dZ dX lX : ℝ) (hal : a ≠ ℓ)
    (hxl : x ≠ ℓ) (hpx : p ≠ x) (hmin : min a ℓ ≤ p) (hmax : p ≤ max a ℓ)
    (hn : ncU A κ (co (other i) p x) = !κ)
    (hD : x + (p - x) * lamU A κ (co (other i) p x) = D)
    (hn' : ncU A κ (co i x ℓ) = !κ) (hm : ℓ + (x - ℓ) * lamU A κ (co i x ℓ) = m)
    (hDx : D ≠ x) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
        (runFlipB i κ x ℓ p D m) ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
          (runFlipB i κ x ℓ p D m) =
        cfg2 i ⟨m, !κ, .look, !κ, m, m⟩ ⟨x, !κ, .em, !κ, D, D⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have hla : ℓ ≠ a := hal.symm
  -- the robot that lands may complete its move onto the other, which still owes its own
  rcases eq_or_ne m x with rfl | hmx
  · simp only [segsimp, runFlipB, hxl, hlx, hla, hpx, hmin, hmax, hn, hD, hn', hm, hDx]
  · simp only [segsimp, runFlipB, hxl, hlx, hla, hpx, hmin, hmax, hn, hD, hn', hm, hmx]

lemma frames_runFlipB (i : Fin 2) (κ : Colour) (x ℓ p D m : ℝ) :
    ∀ e ∈ runFlipB i κ x ℓ p D m, FixedFrame sg e := by
  simp [runFlipB, FixedFrame, oLook]

/-! ## Starting a flight from both robots idle -/

/-- Robot `i`, at `z`, keeps its colour and takes off for `D`. The other robot,
at `x`, does nothing. -/
def runSolo (i : Fin 2) (κ : Colour) (z x D : ℝ) : Seg :=
  [(i, oLook i κ x z), (i, .bw), (i, .ew), (i, .bm D)]

lemma runSolo_ok (i : Fin 2) (κ nZ nX : Colour) (z x D dZ lZ dX lX : ℝ) (hzx : z ≠ x)
    (hk : ncU A κ (co i x z) = κ) (hD : z + (x - z) * lamU A κ (co i x z) = D) :
    SegOK δ A (cfg2 i ⟨z, κ, .look, nZ, dZ, lZ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
        (runSolo i κ z x D) ∧
      segEnd A (cfg2 i ⟨z, κ, .look, nZ, dZ, lZ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
          (runSolo i κ z x D) =
        cfg2 i ⟨z, κ, .em, κ, D, D⟩ ⟨x, κ, .look, nX, dX, lX⟩ := by
  have hxz : x ≠ z := hzx.symm
  simp only [segsimp, runSolo, hzx, hxz, hk, hD]

lemma frames_runSolo (i : Fin 2) (κ : Colour) (z x D : ℝ) :
    ∀ e ∈ runSolo i κ z x D, FixedFrame sg e := by
  simp [runSolo, FixedFrame, oLook]

/-- Both robots Look. Robot `0` completes its move, to `a'`, and robot `1` takes
off for `b'`. -/
def runSync (κ : Colour) (a b a' b' : ℝ) : Seg :=
  [(0, oLook 0 κ b a), (1, oLook 1 κ a b), (0, .bw), (0, .ew), (0, .bm a'), (0, .em),
   (1, .bw), (1, .ew), (1, .bm b')]

lemma runSync_ok (κ ν n0 n1 : Colour) (a b a' b' d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hν : ncU A κ (b - a) = ν)
    (ha' : a + (b - a) * lamU A κ (b - a) = a') (hb' : b + (a - b) * lamU A κ (b - a) = b') :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        (runSync κ a b a' b') ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          (runSync κ a b a' b') =
        cfg2 0 ⟨a', ν, .look, ν, a', a'⟩ ⟨b, ν, .em, ν, b', b'⟩ := by
  have hba : b ≠ a := hab.symm
  -- robot `0` may land on the place of robot `1`, which then still owes its move
  have h1 : a' = b → b' ≠ a' := by
    intro hc h
    have e1 : (b - a) * (lamU A κ (b - a) - 1) = 0 := by rw [← ha'] at hc; linarith
    rcases mul_eq_zero.1 e1 with h3 | h3
    · exact hab (by linarith)
    · have e2 : lamU A κ (b - a) = 1 := by linarith
      rw [e2] at hb'
      exact hab (by linarith)
  rcases eq_or_ne a' b with rfl | hc
  · have h2 := h1 rfl
    simp only [segsimp, runSync, hab, hba, hν, ha', hb', h2]
  · simp only [segsimp, runSync, hab, hba, hν, ha', hb', hc]

lemma frames_runSync (κ : Colour) (a b a' b' : ℝ) :
    ∀ e ∈ runSync κ a b a' b', FixedFrame sg e := by
  simp [runSync, FixedFrame, oLook]

/-! ## Flight runs -/

/-- `FRun A κ s t κ' y'`: from a flight of colour `κ` that the idle robot sees
go from the coordinate `s` to the coordinate `t`, the adversary can reach both
robots idle with colour `κ'`, seeing each other at the coordinate `y'`. -/
inductive FRun (A : Algorithm) : Colour → ℝ → ℝ → Colour → ℝ → Prop
  /-- The flying robot lands. -/
  | land (κ : Colour) (s t : ℝ) : t ≠ 0 → FRun A κ s t κ t
  /-- The idle robot sees the other at the coordinate `c`, keeps its colour and
  completes a cycle. -/
  | keep (κ : Colour) (s t c : ℝ) {κ' : Colour} {y' : ℝ} : c ≠ 0 → min s t ≤ c → c ≤ max s t →
      ncU A κ c = κ →
      FRun A κ (s - lamU A κ c * c) (t - lamU A κ c * c) κ' y' → FRun A κ s t κ' y'
  /-- The idle robot sees the other at `c` and will flip. The other lands, sees
  the first at `t` before it begins its write, and will flip too. The first
  completes its move and the second takes off again. -/
  | flipA (κ : Colour) (s t c : ℝ) {κ' : Colour} {y' : ℝ} : c ≠ 0 → min s t ≤ c →
      c ≤ max s t → ncU A κ c = !κ → t ≠ 0 → ncU A κ t = !κ → lamU A κ t ≠ 0 →
      FRun A (!κ) (t - lamU A κ c * c) ((1 - lamU A κ t) * t - lamU A κ c * c) κ' y' →
      FRun A κ s t κ' y'
  /-- The same two Looks. The robot that has landed completes its move and the
  other takes off. -/
  | flipB (κ : Colour) (s t c : ℝ) {κ' : Colour} {y' : ℝ} : c ≠ 0 → min s t ≤ c →
      c ≤ max s t → ncU A κ c = !κ → t ≠ 0 → ncU A κ t = !κ → lamU A κ c ≠ 0 →
      FRun A (!κ) ((1 - lamU A κ t) * t) ((1 - lamU A κ t) * t - lamU A κ c * c) κ' y' →
      FRun A κ s t κ' y'

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- The point that robot `j`, standing at `x`, sees at the coordinate `c`. -/
lemma co_point (j : Fin 2) (x c : ℝ) : co j (x + sg j * c) x = c := by
  rw [co, add_sub_cancel_left, ← mul_assoc, sg_mul_sg, one_mul]

/-- A coordinate between those of the two ends of a path is seen on the path. -/
lemma point_between (j : Fin 2) {x a ℓ c : ℝ} (h1 : min (co j a x) (co j ℓ x) ≤ c)
    (h2 : c ≤ max (co j a x) (co j ℓ x)) :
    min a ℓ ≤ x + sg j * c ∧ x + sg j * c ≤ max a ℓ := by
  rcases fin2_cases j with rfl | rfl <;>
    simp only [co_zero, co_one, sg_zero, sg_one, one_mul, neg_one_mul, min_def, max_def]
      at h1 h2 ⊢ <;>
    split_ifs at h1 h2 ⊢ <;> constructor <;> linarith

/-- The coordinate of a point `q` after the robot has moved the fraction `μ` of
the way to the point it saw at the coordinate `c`. -/
lemma co_step (j : Fin 2) (q x c μ : ℝ) :
    co j q (x + (x + sg j * c - x) * μ) = co j q x - μ * c := by
  simp only [co]
  linear_combination (-(c * μ)) * sg_mul_sg j

lemma point_ne (j : Fin 2) (x : ℝ) {c : ℝ} (hc : c ≠ 0) : x + sg j * c ≠ x := by
  intro h
  exact hc (by rw [← co_point j x c, h, co, sub_self, mul_zero])

/-- A flight run is realised by a segment, in which the flying robot lands.
Robot `i` is in flight from `a` to `ℓ` and the other robot is idle at `x`. -/
lemma frun_seg {κ κ' : Colour} {s t y' : ℝ} (h : FRun A κ s t κ' y') :
    ∀ (i : Fin 2) (a ℓ x : ℝ) (nZ nX : Colour) (dZ dX lX : ℝ),
      co (other i) a x = s → co (other i) ℓ x = t → a ≠ ℓ →
      ∃ (l : Seg) (a' b' : ℝ) (n0' n1' : Colour) (d0' l0' d1' l1' : ℝ),
        SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) l ∧
        segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) l =
          cfg2 0 ⟨a', κ', .look, n0', d0', l0'⟩ ⟨b', κ', .look, n1', d1', l1'⟩ ∧
        b' - a' = y' ∧ a' ≠ b' ∧ (i, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  induction h with
  | land κ s t ht =>
    intro i a ℓ x nZ nX dZ dX lX hs ht' hal
    have hxl : x ≠ ℓ := by
      rintro rfl
      exact ht (by rw [← ht', co, sub_self, mul_zero])
    obtain ⟨ok, hend⟩ := runLand_ok (δ := δ) (A := A) i κ nZ nX a ℓ x dZ dX lX hxl
    rcases fin2_cases i with rfl | rfl
    · refine ⟨[(0, .em)], ℓ, x, nZ, nX, dZ, ℓ, dX, lX, ok, hend, ?_, hxl.symm, by simp,
        by simp [FixedFrame]⟩
      rw [← ht']; simp
    · have e : cfg2 1 ⟨ℓ, κ, .look, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩ =
          cfg2 0 ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, ℓ⟩ := by
        rw [cfg2_swap 1, other_one]
      refine ⟨[(1, .em)], x, ℓ, nX, nZ, dX, lX, dZ, ℓ, ok, hend.trans e, ?_, hxl, by simp,
        by simp [FixedFrame]⟩
      rw [← ht']; simp
  | keep κ s t c hc hmin hmax hk _ ih =>
    intro i a ℓ x nZ nX dZ dX lX hs ht' hal
    subst hs ht'
    obtain ⟨hb1, hb2⟩ := point_between (other i) hmin hmax
    have hcp := co_point (other i) x c
    obtain ⟨ok1, end1⟩ := runKeep_ok (δ := δ) (A := A) i κ nZ nX a ℓ x (x + sg (other i) * c)
      _ dZ dX lX hal (point_ne (other i) x hc) hb1 hb2 (by rw [hcp]; exact hk) rfl
    rw [hcp] at ok1 end1
    obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok2, end2, hy, hab', hem, hfr⟩ :=
      ih i a ℓ (x + (x + sg (other i) * c - x) * lamU A κ c) nZ κ dZ _ _
        (co_step (other i) a x c _) (co_step (other i) ℓ x c _) hal
    rw [← end1] at ok2 end2
    refine ⟨runKeep i κ x (x + sg (other i) * c) _ ++ l, a', b', n0', n1', d0', l0', d1', l1',
      (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact end2, hy, hab',
      List.mem_append_right _ hem, ?_⟩
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact frames_runKeep i κ x _ _ e h
    · exact hfr e h
  | flipA κ s t c hc hmin hmax hn ht hn' hl _ ih =>
    intro i a ℓ x nZ nX dZ dX lX hs ht' hal
    subst hs ht'
    have hxl : x ≠ ℓ := by
      rintro rfl
      exact ht (by rw [co, sub_self, mul_zero])
    obtain ⟨hb1, hb2⟩ := point_between (other i) hmin hmax
    have hcp := co_point (other i) x c
    have hct : co i x ℓ = co (other i) ℓ x := (co_other i ℓ x).symm
    have hml : ℓ + (x - ℓ) * lamU A κ (co (other i) ℓ x) ≠ ℓ := by
      intro h
      rcases mul_eq_zero.1 (show (x - ℓ) * lamU A κ (co (other i) ℓ x) = 0 by linarith) with h | h
      · exact hxl (by linarith)
      · exact hl h
    obtain ⟨ok1, end1⟩ := runFlipA_ok (δ := δ) (A := A) i κ nZ nX a ℓ x (x + sg (other i) * c)
      _ _ dZ dX lX hal hxl (point_ne (other i) x hc) hb1 hb2 (by rw [hcp]; exact hn) rfl
      (by rw [hct]; exact hn') rfl (by rw [hct]; exact hml)
    rw [hcp, hct] at ok1 end1
    obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok2, end2, hy, hab', -, hfr⟩ :=
      ih i ℓ (ℓ + (x - ℓ) * lamU A κ (co (other i) ℓ x))
        (x + (x + sg (other i) * c - x) * lamU A κ c) (!κ) (!κ) _ _ _
        (co_step (other i) ℓ x c _)
        (by rw [co_step]; simp only [co]; ring) hml.symm
    rw [← end1] at ok2 end2
    refine ⟨runFlipA i κ x ℓ (x + sg (other i) * c) _ _ ++ l, a', b', n0', n1', d0', l0', d1',
      l1', (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact end2, hy, hab',
      List.mem_append_left _ (by simp [runFlipA]), ?_⟩
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact frames_runFlipA i κ x ℓ _ _ _ e h
    · exact hfr e h
  | flipB κ s t c hc hmin hmax hn ht hn' hl _ ih =>
    intro i a ℓ x nZ nX dZ dX lX hs ht' hal
    subst hs ht'
    have hxl : x ≠ ℓ := by
      rintro rfl
      exact ht (by rw [co, sub_self, mul_zero])
    obtain ⟨hb1, hb2⟩ := point_between (other i) hmin hmax
    have hcp := co_point (other i) x c
    have hct : co i x ℓ = co (other i) ℓ x := (co_other i ℓ x).symm
    have hDx : x + (x + sg (other i) * c - x) * lamU A κ c ≠ x := by
      intro h
      rcases mul_eq_zero.1
        (show (x + sg (other i) * c - x) * lamU A κ c = 0 by linarith) with h | h
      · exact point_ne (other i) x hc (by linarith)
      · exact hl h
    obtain ⟨ok1, end1⟩ := runFlipB_ok (δ := δ) (A := A) i κ nZ nX a ℓ x (x + sg (other i) * c)
      _ _ dZ dX lX hal hxl (point_ne (other i) x hc) hb1 hb2 (by rw [hcp]; exact hn) rfl
      (by rw [hct]; exact hn') rfl (by rw [hcp]; exact hDx)
    rw [hcp, hct] at ok1 end1
    -- the roles are exchanged: robot `other i` is now in flight
    have end1' := end1.trans (cfg2_swap i _ _)
    obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok2, end2, hy, hab', -, hfr⟩ :=
      ih (other i) x (x + (x + sg (other i) * c - x) * lamU A κ c)
        (ℓ + (x - ℓ) * lamU A κ (co (other i) ℓ x)) (!κ) (!κ) _ _ _
        (by rw [other_other]; simp only [co, sg_other]; ring)
        (by rw [other_other]; simp only [co, sg_other]
            linear_combination (-(c * lamU A κ c)) * sg_mul_sg i) hDx.symm
    rw [← end1'] at ok2 end2
    refine ⟨runFlipB i κ x ℓ (x + sg (other i) * c) _ _ ++ l, a', b', n0', n1', d0', l0', d1',
      l1', (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact end2, hy, hab',
      List.mem_append_left _ (by simp [runFlipB]), ?_⟩
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact frames_runFlipB i κ x ℓ _ _ _ e h
    · exact hfr e h

end

end RegularLights
