import RegularLights.OrientedRelay

/-!
# Fixed frames: macro-steps between idle configurations

With fixed frames (`Oriented.lean`) the adversaries of the previous files each
need a hypothesis on a whole range of coordinates. This file gives a tool that
needs none: a list of *macro-steps*. Each one leads from both robots idle with
a common colour `κ`, seeing each other at the signed coordinate `y`, to both
robots idle with a common colour `κ'` at a coordinate `y'`, without gathering.
It consults only finitely many entries of the algorithm, and those are its
hypotheses.

* `sync`, `solo`: the simple steps of `Oriented.lean`.
* `escape`, `window`: both robots head for the midpoint. The first to land
  leaves it again, by reading the other **in flight** at an entry that keeps
  the colour, or by a cycle and a further Look inside the other's flipping
  write window.
* `stagger`: both robots flip and head for each other's place. The first to
  land reads the other in flight on its way out; the other, once landed, reads
  the first inside its write window. The two Looks see different coordinates,
  so two entries that head for the midpoint no longer collide.
* `hop`: the same after two moves that keep the colour and reach.

`no_mirror_of_closed`: if some set of pairs `(κ, y)` is closed under
macro-steps, the algorithm does not solve rendezvous with fixed frames.

The file ends with a relay of another kind, `no_mirror_of_stay_halve_side`,
which never passes through a configuration with both robots idle: on one side,
one colour flips in place and the other flips and moves part of the way.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Two new segments -/

/-- The staggered swap. Both robots, of colour `κ`, flip and head for each
other's place. Robot `0` lands first and reads robot `1` in flight at `p`;
robot `1` lands and reads robot `0` inside its write window. -/
def staggerO (A : Algorithm) (κ : Colour) (a b p : ℝ) : Seg :=
  [(0, oLook 0 κ b a), (0, .bw), (1, oLook 1 κ a b), (0, .ew), (0, .bm b), (0, .em),
   (1, .bw), (1, .ew), (1, .bm a),
   (0, oLook 0 (!κ) p b), (0, .bw), (1, .em), (1, oLook 1 (!κ) b a),
   (0, .ew), (0, .bm (b + (p - b) * lamU A (!κ) (p - b))), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (a + (b - a) * lamU A (!κ) (a - b))), (1, .em)]

lemma staggerO_ok (κ n0 n1 : Colour) (a b p d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hn : ncU A κ (b - a) = !κ) (hl : lamU A κ (b - a) = 1)
    (hpb : p ≠ b) (hmin : min b a ≤ p) (hmax : p ≤ max b a)
    (hn2 : ncU A (!κ) (p - b) = κ) (hn3 : ncU A (!κ) (a - b) = κ)
    (hsep : b + (p - b) * lamU A (!κ) (p - b) ≠ a + (b - a) * lamU A (!κ) (a - b)) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        (staggerO A κ a b p) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          (staggerO A κ a b p) =
        cfg2 0 ⟨b + (p - b) * lamU A (!κ) (p - b), κ, .look, κ,
            b + (p - b) * lamU A (!κ) (p - b), b + (p - b) * lamU A (!κ) (p - b)⟩
          ⟨a + (b - a) * lamU A (!κ) (a - b), κ, .look, κ,
            a + (b - a) * lamU A (!κ) (a - b), a + (b - a) * lamU A (!κ) (a - b)⟩ := by
  have hba : b ≠ a := hab.symm
  have hd0 : a + (b - a) * 1 = b := by ring
  have hd1 : b + (a - b) * 1 = a := by ring
  have hsep' := hsep.symm
  simp only [segsimp, staggerO, hab, hba, hn, hl, hd0, hd1, hpb, hmin, hmax, hn2, hn3, hsep,
    hsep']

lemma frames_staggerO (κ : Colour) (a b p : ℝ) :
    ∀ x ∈ staggerO A κ a b p, FixedFrame sg x := by
  simp [staggerO, FixedFrame, oLook]

/-- The hop. Robot `0`, of colour `κ`, keeps its colour and flies to robot `1`;
robot `1` sees it at its starting point, keeps its colour too and flies there.
Then, as in `staggerO`, robot `0` reads robot `1` in flight at `p`, and robot
`1`, once landed, reads robot `0` inside its write window. -/
def hopO (A : Algorithm) (κ : Colour) (a b p : ℝ) : Seg :=
  [(0, oLook 0 κ b a), (0, .bw), (0, .ew), (0, .bm b), (1, oLook 1 κ a b), (0, .em),
   (1, .bw), (1, .ew), (1, .bm a),
   (0, oLook 0 κ p b), (0, .bw), (1, .em), (1, oLook 1 κ b a),
   (0, .ew), (0, .bm (b + (p - b) * lamU A κ (p - b))), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (a + (b - a) * lamU A κ (a - b))), (1, .em)]

lemma hopO_ok (κ n0 n1 : Colour) (a b p d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hn : ncU A κ (b - a) = κ) (hl : lamU A κ (b - a) = 1)
    (hpb : p ≠ b) (hmin : min b a ≤ p) (hmax : p ≤ max b a)
    (hn2 : ncU A κ (p - b) = !κ) (hn3 : ncU A κ (a - b) = !κ)
    (hsep : b + (p - b) * lamU A κ (p - b) ≠ a + (b - a) * lamU A κ (a - b)) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        (hopO A κ a b p) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          (hopO A κ a b p) =
        cfg2 0 ⟨b + (p - b) * lamU A κ (p - b), !κ, .look, !κ,
            b + (p - b) * lamU A κ (p - b), b + (p - b) * lamU A κ (p - b)⟩
          ⟨a + (b - a) * lamU A κ (a - b), !κ, .look, !κ,
            a + (b - a) * lamU A κ (a - b), a + (b - a) * lamU A κ (a - b)⟩ := by
  have hba : b ≠ a := hab.symm
  have hd0 : a + (b - a) * 1 = b := by ring
  have hd1 : b + (a - b) * 1 = a := by ring
  have hsep' := hsep.symm
  simp only [segsimp, hopO, hab, hba, hn, hl, hd0, hd1, hpb, hmin, hmax, hn2, hn3, hsep,
    hsep']

lemma frames_hopO (κ : Colour) (a b p : ℝ) :
    ∀ x ∈ hopO A κ a b p, FixedFrame sg x := by
  simp [hopO, FixedFrame, oLook]

/-! ## Macro-steps -/

/-- `MStep A κ y κ' y'`: from both robots idle with colour `κ`, seeing each
other at the signed coordinate `y`, the adversary can reach both robots idle
with colour `κ'` at the coordinate `y'`. The hypotheses of each step are the
entries of `A` that it consults. In `escape`, `stagger` and `hop` the adversary
chooses where a robot is seen in flight, through `θ`. -/
inductive MStep (A : Algorithm) : Colour → ℝ → Colour → ℝ → Prop
  /-- Both robots Look at once; the entry does not head for the midpoint. -/
  | sync (κ : Colour) (y : ℝ) : lamU A κ y ≠ 1 / 2 →
      MStep A κ y (ncU A κ y) ((1 - 2 * lamU A κ y) * y)
  /-- One robot completes a cycle; the entry keeps the colour. -/
  | solo (κ : Colour) (y : ℝ) : ncU A κ y = κ → lamU A κ y ≠ 1 →
      MStep A κ y κ ((1 - lamU A κ y) * y)
  /-- Both head for the midpoint. The first to land sees the other in flight
  at an entry that keeps the colour, and steps off the midpoint. -/
  | escape (κ : Colour) (y θ : ℝ) : ncU A κ y = !κ → lamU A κ y = 1 / 2 → 0 < θ → θ ≤ 1 →
      ncU A (!κ) (θ * (y / 2)) = !κ → lamU A (!κ) (θ * (y / 2)) ≠ 0 →
      MStep A κ y (!κ) (-(lamU A (!κ) (θ * (y / 2)) * (θ * (y / 2))))
  /-- Both head for the midpoint. The first to land completes one cycle inside
  the other's write window, flipping; it Looks again, flipping back; then both
  complete their moves. -/
  | window (κ : Colour) (y : ℝ) : ncU A κ y = !κ → lamU A κ y = 1 / 2 →
      ncU A (!κ) (y / 2) = κ → lamU A (!κ) (y / 2) ≠ 1 →
      ncU A κ ((1 - lamU A (!κ) (y / 2)) * (y / 2)) = !κ →
      lamU A (!κ) (y / 2) + (1 - lamU A (!κ) (y / 2)) *
        lamU A κ ((1 - lamU A (!κ) (y / 2)) * (y / 2)) ≠ 0 →
      MStep A κ y (!κ) (-((lamU A (!κ) (y / 2) + (1 - lamU A (!κ) (y / 2)) *
        lamU A κ ((1 - lamU A (!κ) (y / 2)) * (y / 2))) * (y / 2)))
  /-- Both flip and head for each other's place; the second Looks of the two
  robots see the coordinates `-(θ * y)` and `-y`. -/
  | stagger (κ : Colour) (y θ : ℝ) : ncU A κ y = !κ → lamU A κ y = 1 → 0 < θ → θ ≤ 1 →
      ncU A (!κ) (-(θ * y)) = κ → ncU A (!κ) (-y) = κ →
      lamU A (!κ) (-(θ * y)) * θ + lamU A (!κ) (-y) ≠ 1 →
      MStep A κ y κ ((lamU A (!κ) (-(θ * y)) * θ + lamU A (!κ) (-y) - 1) * y)
  /-- Both keep their colour and head for each other's place, one after the
  other; then as in `stagger`. -/
  | hop (κ : Colour) (y θ : ℝ) : ncU A κ y = κ → lamU A κ y = 1 → 0 < θ → θ ≤ 1 →
      ncU A κ (-(θ * y)) = !κ → ncU A κ (-y) = !κ →
      lamU A κ (-(θ * y)) * θ + lamU A κ (-y) ≠ 1 →
      MStep A κ y (!κ) ((lamU A κ (-(θ * y)) * θ + lamU A κ (-y) - 1) * y)

/-- A macro-step is realised by a segment, in which the prescribed robot `r`
completes a cycle. Robot `0` stands at `a` and robot `1` at `b`. -/
lemma mstep_seg {κ κ' : Colour} {y y' : ℝ} (h : MStep A κ y κ' y') (a b : ℝ) (hy : b - a = y)
    (hab : a ≠ b) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ) (r : Fin 2) :
    ∃ (l : Seg) (a' b' : ℝ) (n0' n1' : Colour) (d0' l0' d1' l1' : ℝ),
      SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) l =
        cfg2 0 ⟨a', κ', .look, n0', d0', l0'⟩ ⟨b', κ', .look, n1', d1', l1'⟩ ∧
      b' - a' = y' ∧ a' ≠ b' ∧ (r, Event.em) ∈ l ∧ ∀ x ∈ l, FixedFrame sg x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  subst hy
  cases h with
  | sync hl =>
    obtain ⟨ok, hend⟩ := syncO_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    exact ⟨syncO A κ a b, _, _, _, _, _, _, _, _, ok, hend, by ring, fsync_sep hab hl,
      by fin_cases r <;> simp [syncO], frames_syncO κ a b⟩
  | solo hk hl =>
    have h1 : (1 - lamU A κ (b - a)) * (b - a) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hl)) hba
    fin_cases r
    · obtain ⟨ok, hend⟩ := soloO0_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
      rw [hk] at hend
      exact ⟨soloO0 A κ a b, _, _, _, _, _, _, _, _, ok, hend, by ring,
        fun h => h1 (by linarith), by simp [soloO0], frames_soloO0 κ a b⟩
    · obtain ⟨ok, hend⟩ := soloO1_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
      rw [hk] at hend
      exact ⟨soloO1 A κ a b, _, _, _, _, _, _, _, _, ok, hend, by ring,
        fun h => h1 (by linarith), by simp [soloO1], frames_soloO1 κ a b⟩
  | escape θ hn hl hθ0 hθ1 hk hm =>
    -- robot `0` stays frozen at `a`; robot `1` moves to the midpoint `V`
    obtain ⟨V, hV⟩ : ∃ V, V = b + (a - b) * (1 / 2) := ⟨_, rfl⟩
    have haV : a ≠ V := fun h => hab (by rw [hV] at h; linarith)
    have hco : co (other 0) a b = b - a := by simp
    obtain ⟨ok1, end1⟩ := formO_ok (δ := δ) (A := A) 0 a b κ n0 n1 d0 l0 d1 l1 hab
      (by rw [hco]; exact hl)
    have hV' : a + (b - a) * (1 / 2) = V := by rw [hV]; ring
    rw [hco, hn, hV', ← hV] at end1
    obtain ⟨p, hp⟩ : ∃ p, p = V + (a - V) * θ := ⟨_, rfl⟩
    have hpV : p ≠ V := by
      rw [hp]; intro h
      have h3 : (a - V) * θ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact haV (by linarith)
      · exact hθ0.ne' h
    obtain ⟨hmin, hmax⟩ := between a V θ hθ0.le hθ1
    rw [← hp] at hmin hmax
    have hcp : co (other 0) p V = θ * ((b - a) / 2) := by
      simp only [other_zero, co_one, hp, hV]; ring
    have hD : V + (p - V) * lamU A (!κ) (co (other 0) p V) ≠ V := by
      rw [hcp]; intro h
      have h3 : (p - V) * lamU A (!κ) (θ * ((b - a) / 2)) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hpV (by linarith)
      · exact hm h
    obtain ⟨ok2, end2⟩ :=
      escapeO_ok (δ := δ) (A := A) 0 a V p κ (!κ) l0 V V haV hpV hmin hmax hD
    rw [hcp] at hD
    rw [hcp, hk, ← end1, ← segEnd_append] at end2
    rw [← end1] at ok2
    refine ⟨formO A 0 κ a b ++ escapeO A 0 (!κ) V p, _, _, _, _, _, _, _, _,
      (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, end2, ?_, hD.symm, ?_, ?_⟩
    · rw [hp, hV]; ring
    · fin_cases r <;> simp [formO, escapeO]
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact frames_formO 0 κ a b x h
      · exact frames_escapeO 0 (!κ) V p x h
  | window hn hl hn1 hl1 hn2 hsep =>
    obtain ⟨V, hV⟩ : ∃ V, V = b + (a - b) * (1 / 2) := ⟨_, rfl⟩
    have haV : a ≠ V := fun h => hab (by rw [hV] at h; linarith)
    have hco : co (other 0) a b = b - a := by simp
    obtain ⟨ok1, end1⟩ := formO_ok (δ := δ) (A := A) 0 a b κ n0 n1 d0 l0 d1 l1 hab
      (by rw [hco]; exact hl)
    have hV' : a + (b - a) * (1 / 2) = V := by rw [hV]; ring
    rw [hco, hn, hV', ← hV] at end1
    -- robot `1` completes a cycle inside the window of robot `0`
    have hc1 : co (other 0) a V = (b - a) / 2 := by
      simp only [other_zero, co_one, hV]; ring
    obtain ⟨ok2, end2⟩ := cycleO_ok (δ := δ) (A := A) 0 a V V κ (!κ) (!κ) l0 V V haV
      (by rw [hc1]; exact hl1)
    obtain ⟨w, hw⟩ : ∃ w, w = V + (a - V) * lamU A (!κ) ((b - a) / 2) := ⟨_, rfl⟩
    rw [hc1, hn1, ← hw] at end2
    have haw : a ≠ w := by rw [hw]; exact window_sep haV hl1
    have hc2 : co (other 0) a w =
        (1 - lamU A (!κ) ((b - a) / 2)) * ((b - a) / 2) := by
      simp only [other_zero, co_one, hw, hV]; ring
    have hD : w + (a - w) * lamU A κ (co (other 0) a w) ≠ V := by
      rw [hc2]; intro h
      apply hsep
      have h3 : (a - V) * (lamU A (!κ) ((b - a) / 2) + (1 - lamU A (!κ) ((b - a) / 2)) *
          lamU A κ ((1 - lamU A (!κ) ((b - a) / 2)) * ((b - a) / 2))) = 0 := by
        rw [hw] at h; linear_combination h
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd (by linarith) haV
      · exact h
    obtain ⟨ok3, end3⟩ := exitO_ok (δ := δ) (A := A) 0 a V w κ κ κ l0 w w haw hD
    rw [hc2] at hD
    rw [hc2, hn2, ← end2, ← segEnd_append, ← end1, ← segEnd_append] at end3
    rw [← end2, ← end1] at ok3
    rw [← end1] at ok2
    refine ⟨formO A 0 κ a b ++ (cycleO A (other 0) (!κ) a V ++ exitO A 0 κ a V w),
      _, _, _, _, _, _, _, _,
      (SegOK_append _ _ _).2 ⟨ok1, (SegOK_append _ _ _).2 ⟨ok2, ?_⟩⟩, end3, ?_, hD.symm, ?_, ?_⟩
    · rw [← segEnd_append] at ok3; exact ok3
    · rw [hw, hV]; ring
    · fin_cases r <;> simp [formO, exitO]
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact frames_formO 0 κ a b x h
      · rcases List.mem_append.1 h with h | h
        · exact frames_cycleO (other 0) (!κ) a V x h
        · exact frames_exitO 0 κ a V w x h
  | stagger θ hn hl hθ0 hθ1 hn2 hn3 hsep =>
    obtain ⟨p, hp⟩ : ∃ p, p = b + (a - b) * θ := ⟨_, rfl⟩
    have hpb : p ≠ b := by
      rw [hp]; intro h
      have h3 : (a - b) * θ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hab (by linarith)
      · exact hθ0.ne' h
    obtain ⟨hmin, hmax⟩ := between a b θ hθ0.le hθ1
    rw [← hp, min_comm] at hmin
    rw [← hp, max_comm] at hmax
    have e1 : p - b = -(θ * (b - a)) := by rw [hp]; ring
    have e2 : a - b = -(b - a) := by ring
    have hs : b + (p - b) * lamU A (!κ) (p - b) ≠ a + (b - a) * lamU A (!κ) (a - b) := by
      rw [e1, e2]; intro h
      have h3 : (b - a) * (lamU A (!κ) (-(θ * (b - a))) * θ + lamU A (!κ) (-(b - a)) - 1) = 0 := by
        linear_combination -h
      rcases mul_eq_zero.1 h3 with h | h
      · exact hba h
      · exact hsep (by linarith)
    obtain ⟨ok, hend⟩ := staggerO_ok (δ := δ) (A := A) κ n0 n1 a b p d0 l0 d1 l1 hab hn hl hpb
      hmin hmax (by rw [e1]; exact hn2) (by rw [e2]; exact hn3) hs
    refine ⟨staggerO A κ a b p, _, _, _, _, _, _, _, _, ok, hend, ?_, hs,
      by fin_cases r <;> simp [staggerO], frames_staggerO κ a b p⟩
    rw [e1, e2]; ring
  | hop θ hn hl hθ0 hθ1 hn2 hn3 hsep =>
    obtain ⟨p, hp⟩ : ∃ p, p = b + (a - b) * θ := ⟨_, rfl⟩
    have hpb : p ≠ b := by
      rw [hp]; intro h
      have h3 : (a - b) * θ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hab (by linarith)
      · exact hθ0.ne' h
    obtain ⟨hmin, hmax⟩ := between a b θ hθ0.le hθ1
    rw [← hp, min_comm] at hmin
    rw [← hp, max_comm] at hmax
    have e1 : p - b = -(θ * (b - a)) := by rw [hp]; ring
    have e2 : a - b = -(b - a) := by ring
    have hs : b + (p - b) * lamU A κ (p - b) ≠ a + (b - a) * lamU A κ (a - b) := by
      rw [e1, e2]; intro h
      have h3 : (b - a) * (lamU A κ (-(θ * (b - a))) * θ + lamU A κ (-(b - a)) - 1) = 0 := by
        linear_combination -h
      rcases mul_eq_zero.1 h3 with h | h
      · exact hba h
      · exact hsep (by linarith)
    obtain ⟨ok, hend⟩ := hopO_ok (δ := δ) (A := A) κ n0 n1 a b p d0 l0 d1 l1 hab hn hl hpb
      hmin hmax (by rw [e1]; exact hn2) (by rw [e2]; exact hn3) hs
    refine ⟨hopO A κ a b p, _, _, _, _, _, _, _, _, ok, hend, ?_, hs,
      by fin_cases r <;> simp [hopO], frames_hopO κ a b p⟩
    rw [e1, e2]; ring

/-- **Closed sets of macro-steps.** Let `G` be a set of pairs (colour, signed
coordinate), not empty, such that from every pair of `G` some macro-step leads
to a pair of `G`. Then the algorithm does not solve rendezvous, even when each
robot keeps its unit and its orientation. -/
theorem no_mirror_of_closed (G : Colour → ℝ → Prop) (h0 : ∃ κ y, y ≠ 0 ∧ G κ y)
    (hstep : ∀ κ y, y ≠ 0 → G κ y → ∃ κ' y', G κ' y' ∧ MStep A κ y κ' y') :
    ¬ SolvesRendezvousMirror δ A := by
  obtain ⟨κ, y, hy, hG⟩ := h0
  refine not_mirror_of_steps
    (fun c => ∃ (a b : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), a ≠ b ∧ G κ (b - a) ∧
      c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
    (startGap κ y) (initial_startGap κ hy) [] trivial
    (fun _ hx => absurd hx (List.not_mem_nil)) ?_ ?_
  · exact ⟨0, y, κ, κ, κ, 0, 0, y, y, hy.symm, by simpa using hG, rfl⟩
  · rintro c ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hab, hG, rfl⟩ r
    obtain ⟨κ', y', hG', hm⟩ := hstep κ (b - a) (sub_ne_zero.mpr hab.symm) hG
    obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok, hend, hy', hab', hr, hf⟩ :=
      mstep_seg (δ := δ) hm a b rfl hab n0 n1 d0 l0 d1 l1 r
    refine ⟨l, ok, ?_, hr, hf⟩
    rw [hend]
    exact ⟨a', b', κ', n0', n1', d0', l0', d1', l1', hab', by rw [hy']; exact hG', rfl⟩

/-! ## A relay on one side

On one side, one colour `o` flips in place and the other colour flips and moves
part of the way. Then a relay with a frozen robot that owes no move never
changes side: nothing is assumed about the entries of the other side. -/

/-- Robot `i` is frozen at `u`, flipping from `o`, and owes no move; the other
robot, of colour `o`, Looks and flips in place; robot `i` ends its write, Looks
at the other robot inside its window, and completes a cycle towards it. -/
def stayHalveO (A : Algorithm) (i : Fin 2) (o : Colour) (u w : ℝ) : Seg :=
  [(other i, oLook (other i) o u w), (i, .ew), (i, .bm u), (i, .em), (other i, .bw),
   (i, oLook i (!o) w u), (i, .bw), (i, .ew),
   (i, .bm (u + (w - u) * lamU A (!o) (co i w u))), (i, .em)]

lemma stayHalveO_ok (i : Fin 2) (o nQ : Colour) (u w lP dQ lQ : ℝ) (huw : u ≠ w)
    (hn : ncU A o (co (other i) u w) = !o) (hl : lamU A o (co (other i) u w) = 0)
    (hn' : ncU A (!o) (co i w u) = o) (hl' : lamU A (!o) (co i w u) ≠ 1) :
    SegOK δ A (cfg2 i ⟨u, o, .ew, !o, u, lP⟩ ⟨w, o, .look, nQ, dQ, lQ⟩)
        (stayHalveO A i o u w) ∧
      segEnd A (cfg2 i ⟨u, o, .ew, !o, u, lP⟩ ⟨w, o, .look, nQ, dQ, lQ⟩)
          (stayHalveO A i o u w) =
        cfg2 i ⟨u + (w - u) * lamU A (!o) (co i w u), o, .look, o,
            u + (w - u) * lamU A (!o) (co i w u), u + (w - u) * lamU A (!o) (co i w u)⟩
          ⟨w, o, .ew, !o, w, lQ⟩ := by
  have hwu : w ≠ u := huw.symm
  have h1 : w ≠ u + (w - u) * lamU A (!o) (co i w u) := window_sep hwu hl'
  have h1' := h1.symm
  simp only [segsimp, stayHalveO, huw, hwu, hn, hl, hn', h1, h1', mul_zero, add_zero]

lemma frames_stayHalveO (i : Fin 2) (o : Colour) (u w : ℝ) :
    ∀ x ∈ stayHalveO A i o u w, FixedFrame sg x := by
  simp [stayHalveO, FixedFrame, oLook]

/-- The invariant of the one-sided relay: robot `i` frozen at `u`, flipping from
`o` and owing no move; the other robot idle with colour `o`, seeing it on the
side `σ`, at distance at most `ε`. -/
def StayRelay (σ ε : ℝ) (o : Colour) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u w : ℝ) (nQ : Colour) (lP dQ lQ : ℝ),
    c = cfg2 i ⟨u, o, .ew, !o, u, lP⟩ ⟨w, o, .look, nQ, dQ, lQ⟩ ∧
    0 < σ * co (other i) u w ∧ |co (other i) u w| ≤ ε

lemma stayRelay_step {σ ε : ℝ} {o : Colour}
    (hS : ∀ y, 0 < σ * y → |y| ≤ ε → ncU A o y = !o ∧ lamU A o y = 0)
    (hH : ∀ y, 0 < σ * y → |y| ≤ ε →
      ncU A (!o) y = o ∧ 0 < lamU A (!o) y ∧ lamU A (!o) y < 1)
    (i : Fin 2) (c : Config) (hc : StayRelay σ ε o i c) :
    ∃ l : Seg, SegOK δ A c l ∧ StayRelay σ ε o (other i) (segEnd A c l) ∧
      (i, Event.em) ∈ l ∧ ∀ x ∈ l, FixedFrame sg x := by
  obtain ⟨u, w, nQ, lP, dQ, lQ, rfl, hpos, hle⟩ := hc
  have hx : co i w u = co (other i) u w := (co_other i u w).symm
  have huw : u ≠ w := by
    rintro rfl
    simp [co] at hpos
  obtain ⟨hn, hl⟩ := hS _ hpos hle
  obtain ⟨hn', hl0, hl1⟩ := hH _ hpos hle
  obtain ⟨ok, hend⟩ := stayHalveO_ok (δ := δ) (A := A) i o nQ u w lP dQ lQ huw hn hl
    (by rw [hx]; exact hn') (by rw [hx]; exact hl1.ne)
  refine ⟨stayHalveO A i o u w, ok, ?_, by simp [stayHalveO], frames_stayHalveO i o u w⟩
  rw [hend, cfg2_swap i]
  have hy : co (other (other i)) w (u + (w - u) * lamU A (!o) (co i w u)) =
      (1 - lamU A (!o) (co (other i) u w)) * co (other i) u w := by
    rw [other_other, co_cycle, hx]
  refine ⟨w, _, o, lQ, _, _, rfl, ?_, ?_⟩
  · rw [hy]
    have h := mul_pos (sub_pos.2 hl1) hpos
    have e : σ * ((1 - lamU A (!o) (co (other i) u w)) * co (other i) u w) =
        (1 - lamU A (!o) (co (other i) u w)) * (σ * co (other i) u w) := by ring
    rw [e]; exact h
  · rw [hy, abs_mul, abs_of_pos (sub_pos.2 hl1)]
    nlinarith [abs_nonneg (co (other i) u w)]

/-- **A relay on one side.** Suppose that on one side (`σ = 1`: positive
coordinates, `σ = -1`: negative ones), up to the distance `ε`, a robot of colour
`o` that reads `o` flips and stays, and a robot of the other colour that reads
its own colour flips and moves part of the way. Then the algorithm does not
solve rendezvous with fixed frames, whatever its entries on the other side. -/
theorem no_mirror_of_stay_halve_side {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (o : Colour)
    (hS : ∀ y, 0 < σ * y → |y| ≤ ε → ncU A o y = !o ∧ lamU A o y = 0)
    (hH : ∀ y, 0 < σ * y → |y| ≤ ε →
      ncU A (!o) y = o ∧ 0 < lamU A (!o) y ∧ lamU A (!o) y < 1) :
    ¬ SolvesRendezvousMirror δ A := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hg0 : σ * ε ≠ 0 := mul_ne_zero hσ0 hε.ne'
  have hpos : 0 < σ * (σ * ε) := by rw [← mul_assoc, hσ2, one_mul]; exact hε
  have habs : |σ * ε| ≤ ε := by
    rw [abs_mul, abs_of_pos hε]
    rcases hσ with h | h <;> rw [h] <;> norm_num
  obtain ⟨hn, hl⟩ := hS _ hpos habs
  obtain ⟨ok, hend⟩ :=
    look_bwO (δ := δ) (A := A) o o o 0 (σ * ε) 0 0 (σ * ε) (σ * ε) hg0.symm
  rw [sub_zero, hn, hl, mul_zero, add_zero] at hend
  refine not_mirror_of_steps (fun c => ∃ i, StayRelay σ ε o i c) (startGap o (σ * ε))
    (initial_startGap o hg0) [(0, oLook 0 o (σ * ε) 0), (0, .bw)] ok ?_ ?_ ?_
  · simp [FixedFrame, oLook]
  · refine ⟨0, ?_⟩
    show StayRelay σ ε o 0 (segEnd A (cfg2 0 _ _) _)
    rw [hend]
    exact ⟨0, σ * ε, o, 0, σ * ε, σ * ε, rfl, by simpa using hpos, by simpa using habs⟩
  · rintro c ⟨i, hc⟩ r
    obtain ⟨l1, ok1, rel1, m1, fr1⟩ := stayRelay_step (δ := δ) hS hH i c hc
    rcases mem_em i r with rfl | rfl
    · exact ⟨l1, ok1, ⟨_, rel1⟩, m1, fr1⟩
    · obtain ⟨l2, ok2, rel2, m2, fr2⟩ := stayRelay_step (δ := δ) hS hH (other i) _ rel1
      refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ⟨other (other i), ?_⟩,
        List.mem_append_right _ m2, ?_⟩
      · rw [segEnd_append]; exact rel2
      · intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact fr1 x h
        · exact fr2 x h

end

end RegularLights
