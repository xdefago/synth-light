import RegularLights.OrientedRuns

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
* `chase`: one robot keeps its colour and takes off; the other reads it in
  flight and keeps its colour too. It reads the flight from its own place, so
  two moves to the midpoint leave the robots on their sides.
* `follow`: both robots Look and head for the same fraction of the way; one
  completes its move, the other takes off, and the first reads it in flight at
  an entry that keeps the colour. With a move to the midpoint this is `escape`.
  With a move to the other robot's place, the first to land follows the other.
* `flySolo`, `flySync`: a robot takes off, alone or after both have Looked,
  and a flight run (`FRun`, in `OrientedRuns.lean`) ends the flight, with any
  number of Looks at it. Most of the steps above are the runs with at most one
  such Look.

`no_mirror_of_closed`: if some set of pairs `(κ, y)` is closed under
macro-steps, the algorithm does not solve rendezvous with fixed frames.

`no_mirror_of_keep_halve_intervals` is the keep-and-halve chain for fixed
frames, a closed set of `chase` steps: an algorithm fails if, on one side, some
colour keeps and heads for the midpoint on intervals arbitrarily close to `0`.
`no_mirror_of_keep_halve_scaling` needs one interval when the entries repeat
under a scaling, as in a table indexed by the octave of the distance.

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

/-- The chase. Robot `0`, of colour `κ`, keeps its colour and takes off. Robot
`1` sees it **in flight** at `p` and keeps its colour too. Then both land.
Robot `1` has not Looked before, so it reads the flight from its own place and
the robots do not swap sides. -/
def chaseO (A : Algorithm) (κ : Colour) (a b p : ℝ) : Seg :=
  [(0, oLook 0 κ b a), (0, .bw), (0, .ew), (0, .bm (a + (b - a) * lamU A κ (b - a))),
   (1, oLook 1 κ p b), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (b + (p - b) * lamU A κ (b - p))), (1, .em)]

lemma chaseO_ok (κ n0 n1 : Colour) (a b p d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hn : ncU A κ (b - a) = κ) (hpb : p ≠ b)
    (hmin : min a (a + (b - a) * lamU A κ (b - a)) ≤ p)
    (hmax : p ≤ max a (a + (b - a) * lamU A κ (b - a)))
    (hn2 : ncU A κ (b - p) = κ)
    (hsep : a + (b - a) * lamU A κ (b - a) ≠ b + (p - b) * lamU A κ (b - p)) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        (chaseO A κ a b p) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          (chaseO A κ a b p) =
        cfg2 0 ⟨a + (b - a) * lamU A κ (b - a), κ, .look, κ,
            a + (b - a) * lamU A κ (b - a), a + (b - a) * lamU A κ (b - a)⟩
          ⟨b + (p - b) * lamU A κ (b - p), κ, .look, κ,
            b + (p - b) * lamU A κ (b - p), b + (p - b) * lamU A κ (b - p)⟩ := by
  have hba : b ≠ a := hab.symm
  have hsep' := hsep.symm
  simp only [segsimp, chaseO, hab, hba, hn, hpb, hmin, hmax, hn2, hsep, hsep']

lemma frames_chaseO (κ : Colour) (a b p : ℝ) :
    ∀ x ∈ chaseO A κ a b p, FixedFrame sg x := by
  simp [chaseO, FixedFrame, oLook]

/-- The follow. Both robots, of colour `κ`, Look, and head for `a'` and `b'`.
Robot `0` completes its move and robot `1` takes off. Robot `0`, now of colour
`ν`, sees it **in flight** at `p`, keeps its colour and moves to `D`. Then
robot `1` lands. -/
def followO (κ ν : Colour) (a b a' b' p D : ℝ) : Seg :=
  [(0, oLook 0 κ b a), (1, oLook 1 κ a b), (0, .bw), (0, .ew), (0, .bm a'), (0, .em),
   (1, .bw), (1, .ew), (1, .bm b'),
   (0, oLook 0 ν p a'), (0, .bw), (0, .ew), (0, .bm D), (0, .em),
   (1, .em)]

lemma followO_ok (κ ν n0 n1 : Colour) (a b a' b' p D d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hν : ncU A κ (b - a) = ν)
    (ha' : a + (b - a) * lamU A κ (b - a) = a') (hb' : b + (a - b) * lamU A κ (b - a) = b')
    (hpa : p ≠ a') (hmin : min b b' ≤ p) (hmax : p ≤ max b b')
    (hk : ncU A ν (p - a') = ν) (hD : a' + (p - a') * lamU A ν (p - a') = D)
    (hsep : D ≠ b') :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        (followO κ ν a b a' b' p D) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          (followO κ ν a b a' b' p D) =
        cfg2 0 ⟨D, ν, .look, ν, D, D⟩ ⟨b', ν, .look, ν, b', b'⟩ := by
  have hba : b ≠ a := hab.symm
  have hsep' := hsep.symm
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
    simp only [segsimp, followO, hab, hba, hν, ha', hb', hpa, hmin, hmax, hk, hD, hsep, hsep', h2]
  · simp only [segsimp, followO, hab, hba, hν, ha', hb', hpa, hmin, hmax, hk, hD, hsep, hsep', hc]

lemma frames_followO (κ ν : Colour) (a b a' b' p D : ℝ) :
    ∀ x ∈ followO κ ν a b a' b' p D, FixedFrame sg x := by
  simp [followO, FixedFrame, oLook]

/-! ## Macro-steps -/

/-- `MStep A κ y κ' y'`: from both robots idle with colour `κ`, seeing each
other at the signed coordinate `y`, the adversary can reach both robots idle
with colour `κ'` at the coordinate `y'`. The hypotheses of each step are the
entries of `A` that it consults. In `escape`, `stagger`, `hop`, `chase` and
`follow` the adversary chooses where a robot is seen in flight, through `θ`;
in `flySolo` and `flySync`, through the coordinates of the flight run. -/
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
  /-- One robot keeps its colour and takes off, for the fraction `λ` of the way;
  the other sees it in flight at the coordinate `θ * y`, anywhere between `y`
  (the flight begins) and `(1 - λ) * y` (it ends), and keeps its colour too.
  When both fractions are `1 / 2` the robots do not swap sides. -/
  | chase (κ : Colour) (y θ : ℝ) : ncU A κ y = κ → 1 - lamU A κ y ≤ θ → θ ≤ 1 → θ ≠ 0 →
      ncU A κ (θ * y) = κ → 1 - lamU A κ y - lamU A κ (θ * y) * θ ≠ 0 →
      MStep A κ y κ ((1 - lamU A κ y - lamU A κ (θ * y) * θ) * y)
  /-- Both robots Look, and head for the point a fraction `λ` of the way to
  each other. One completes its move and the other takes off. The first sees it
  in flight at the coordinate `θ * y`, anywhere between `(1 - λ) * y` (the
  flight begins) and `(1 - 2 * λ) * y` (it ends), keeps the colour it now has,
  and moves; then the other lands. With `λ = 1 / 2` this is `escape`, without
  its hypothesis that the first entry flips. With `λ = 1` the robots swap
  places first, and the first to land follows the other. -/
  | follow (κ : Colour) (y θ : ℝ) : 1 - 2 * lamU A κ y ≤ θ → θ ≤ 1 - lamU A κ y → θ ≠ 0 →
      ncU A (ncU A κ y) (θ * y) = ncU A κ y →
      1 - 2 * lamU A κ y - lamU A (ncU A κ y) (θ * y) * θ ≠ 0 →
      MStep A κ y (ncU A κ y) ((1 - 2 * lamU A κ y - lamU A (ncU A κ y) (θ * y) * θ) * y)
  /-- One robot keeps its colour and takes off, the other does nothing: a
  flight from the coordinate `y` to `(1 - λ) * y`. A flight run ends it. -/
  | flySolo (κ : Colour) (y : ℝ) {κ' : Colour} {y' : ℝ} : ncU A κ y = κ → lamU A κ y ≠ 0 →
      FRun A κ y ((1 - lamU A κ y) * y) κ' y' → MStep A κ y κ' y'
  /-- Both robots Look; one completes its move and the other takes off: a
  flight from the coordinate `(1 - λ) * y` to `(1 - 2 * λ) * y`. A flight run
  ends it. -/
  | flySync (κ : Colour) (y : ℝ) {κ' : Colour} {y' : ℝ} : lamU A κ y ≠ 0 →
      FRun A (ncU A κ y) ((1 - lamU A κ y) * y) ((1 - 2 * lamU A κ y) * y) κ' y' →
      MStep A κ y κ' y'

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
  | chase θ hn hθ0 hθ1 hθ hn2 hsep =>
    -- robot `0` flies from `a`; robot `1` sees it at `p`, at the coordinate `θ * (b - a)`
    obtain ⟨p, hp⟩ : ∃ p, p = b + (a - b) * θ := ⟨_, rfl⟩
    have hpb : p ≠ b := by
      rw [hp]; intro h
      have h3 : (a - b) * θ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hab (by linarith)
      · exact hθ h
    have e1 : b - p = θ * (b - a) := by rw [hp]; ring
    have hmin : min a (a + (b - a) * lamU A κ (b - a)) ≤ p := by
      rw [hp]
      rcases le_total a b with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    have hmax : p ≤ max a (a + (b - a) * lamU A κ (b - a)) := by
      rw [hp]
      rcases le_total a b with h | h
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    have hs : a + (b - a) * lamU A κ (b - a) ≠ b + (p - b) * lamU A κ (b - p) := by
      rw [e1]; intro h
      have h3 : (b - a) * (1 - lamU A κ (b - a) - lamU A κ (θ * (b - a)) * θ) = 0 := by
        rw [hp] at h; linear_combination -h
      rcases mul_eq_zero.1 h3 with h | h
      · exact hba h
      · exact hsep h
    obtain ⟨ok, hend⟩ := chaseO_ok (δ := δ) (A := A) κ n0 n1 a b p d0 l0 d1 l1 hab hn hpb
      hmin hmax (by rw [e1]; exact hn2) hs
    refine ⟨chaseO A κ a b p, _, _, _, _, _, _, _, _, ok, hend, ?_, hs,
      by fin_cases r <;> simp [chaseO], frames_chaseO κ a b p⟩
    rw [e1, hp]; ring
  | follow θ hθ0 hθ1 hθ hk hsep =>
    -- robot `0` moves to `a'`; from there it sees the flight of robot `1` from `b` to `b'`
    obtain ⟨a', ha'⟩ : ∃ a', a + (b - a) * lamU A κ (b - a) = a' := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b + (a - b) * lamU A κ (b - a) = b' := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a' + θ * (b - a) := ⟨_, rfl⟩
    have e1 : p - a' = θ * (b - a) := by rw [hp]; ring
    have hpa : p ≠ a' := fun h => mul_ne_zero hθ hba (by rw [← e1, h, sub_self])
    have hmin : min b b' ≤ p := by
      rw [hp, ← ha', ← hb']
      rcases le_total a b with h | h
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact (min_le_left _ _).trans (by nlinarith)
    have hmax : p ≤ max b b' := by
      rw [hp, ← ha', ← hb']
      rcases le_total a b with h | h
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    obtain ⟨D, hD⟩ : ∃ D, a' + (p - a') * lamU A (ncU A κ (b - a)) (p - a') = D := ⟨_, rfl⟩
    have hs : D ≠ b' := by
      rw [← hD, e1, ← ha', ← hb']; intro h
      have h3 : (b - a) * (1 - 2 * lamU A κ (b - a) -
          lamU A (ncU A κ (b - a)) (θ * (b - a)) * θ) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 h3 with h | h
      · exact hba h
      · exact hsep h
    obtain ⟨ok, hend⟩ := followO_ok (δ := δ) (A := A) κ _ n0 n1 a b a' b' p D d0 l0 d1 l1 hab rfl
      ha' hb' hpa hmin hmax (by rw [e1]; exact hk) hD hs
    refine ⟨followO κ _ a b a' b' p D, _, _, _, _, _, _, _, _, ok, hend, ?_, hs,
      by fin_cases r <;> simp [followO], frames_followO κ _ a b a' b' p D⟩
    rw [← hD, e1, ← ha', ← hb']; ring
  | flySolo hk hl hrun =>
    -- robot `r` takes off; the other is the idle robot of the flight
    have hne : (b - a) * lamU A κ (b - a) ≠ 0 := mul_ne_zero hba hl
    rcases fin2_cases r with rfl | rfl
    · obtain ⟨ok1, end1⟩ := runSolo_ok (δ := δ) (A := A) 0 κ n0 n1 a b
        (a + (b - a) * lamU A κ (b - a)) d0 l0 d1 l1 hab (by rw [co_zero]; exact hk)
        (by rw [co_zero])
      obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok2, end2, hy', hab', hem, hfr⟩ :=
        frun_seg (δ := δ) hrun 0 a (a + (b - a) * lamU A κ (b - a)) b κ n1 _ d1 l1
          (by simp) (by simp; ring) (fun h => hne (by linarith))
      rw [← end1] at ok2 end2
      refine ⟨runSolo 0 κ a b _ ++ l, a', b', n0', n1', d0', l0', d1', l1',
        (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact end2, hy', hab',
        List.mem_append_right _ hem, ?_⟩
      intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_runSolo 0 κ a b _ e h
      · exact hfr e h
    · have e0 : cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩ =
          cfg2 1 ⟨b, κ, .look, n1, d1, l1⟩ ⟨a, κ, .look, n0, d0, l0⟩ := by
        rw [cfg2_swap 0, other_zero]
      rw [e0]
      obtain ⟨ok1, end1⟩ := runSolo_ok (δ := δ) (A := A) 1 κ n1 n0 b a
        (b + (a - b) * lamU A κ (b - a)) d1 l1 d0 l0 hab.symm (by rw [co_one]; exact hk)
        (by rw [co_one])
      obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok2, end2, hy', hab', hem, hfr⟩ :=
        frun_seg (δ := δ) hrun 1 b (b + (a - b) * lamU A κ (b - a)) a κ n0 _ d0 l0
          (by simp) (by simp; ring) (fun h => hne (by linarith))
      rw [← end1] at ok2 end2
      refine ⟨runSolo 1 κ b a _ ++ l, a', b', n0', n1', d0', l0', d1', l1',
        (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact end2, hy', hab',
        List.mem_append_right _ hem, ?_⟩
      intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_runSolo 1 κ b a _ e h
      · exact hfr e h
  | flySync hl hrun =>
    -- robot `0` completes its move, to `a'`; robot `1` flies from `b` to `b'`
    have hne : (b - a) * lamU A κ (b - a) ≠ 0 := mul_ne_zero hba hl
    obtain ⟨ok1, end1⟩ := runSync_ok (δ := δ) (A := A) κ _ n0 n1 a b _ _ d0 l0 d1 l1 hab rfl
      rfl rfl
    have end1' := end1.trans (cfg2_swap 0 _ _)
    rw [other_zero] at end1'
    obtain ⟨l, a', b', n0', n1', d0', l0', d1', l1', ok2, end2, hy', hab', hem, hfr⟩ :=
      frun_seg (δ := δ) hrun 1 b (b + (a - b) * lamU A κ (b - a))
        (a + (b - a) * lamU A κ (b - a)) (ncU A κ (b - a)) (ncU A κ (b - a)) _ _ _
        (by simp; ring) (by simp; ring) (fun h => hne (by linarith))
    rw [← end1'] at ok2 end2
    refine ⟨runSync κ a b _ _ ++ l, a', b', n0', n1', d0', l0', d1', l1',
      (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, by rw [segEnd_append]; exact end2, hy', hab', ?_, ?_⟩
    · rcases fin2_cases r with rfl | rfl
      · exact List.mem_append_left _ (by simp [runSync])
      · exact List.mem_append_right _ hem
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact frames_runSync κ a b _ _ e h
      · exact hfr e h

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

/-! ## The keep-and-halve chain

With fixed units, an algorithm that keeps and halves at arbitrarily small
distances fails (`no_rendezvous_of_keep_halve_nearby`), but a round of that
adversary ends with the robots on swapped sides. A round of `chase` steps does
not swap them. From `[κ, y]` it leads to `[κ, (1 - θ) * y / 2]`, where the
adversary chooses `θ` in `[1 / 2, 1)` among the coordinates `θ * y` at which
`κ` keeps and halves. To make the new coordinate as small as it likes, it needs
such coordinates just below `y`: an interval, not a single point. -/

/-- **Keep-and-halve chain, fixed frames.** Suppose that on one side (`σ = 1`:
positive coordinates, `σ = -1`: negative ones) a robot of colour `κ` that reads
`κ` keeps its colour and heads for the midpoint on intervals arbitrarily close
to `0`. Then the algorithm does not solve rendezvous, even when each robot
keeps its unit and its orientation. Nothing is assumed about the other
entries. -/
theorem no_mirror_of_keep_halve_intervals {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Colour}
    (h : ∀ ε, 0 < ε → ∃ u v, 0 < u ∧ u < v ∧ v ≤ ε ∧
      ∀ x, u ≤ x → x ≤ v → ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2) :
    ¬ SolvesRendezvousMirror δ A := by
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  -- `[κ, σ * v]`, where `v` is the upper end of an interval of such entries
  refine no_mirror_of_closed
    (fun c y => c = κ ∧ ∃ u v, 0 < u ∧ u < v ∧ y = σ * v ∧
      ∀ x, u ≤ x → x ≤ v → ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2) ?_ ?_
  · obtain ⟨u, v, hu, huv, -, hK⟩ := h 1 one_pos
    exact ⟨κ, σ * v, mul_ne_zero hσ0 (hu.trans huv).ne', rfl, u, v, hu, huv, rfl, hK⟩
  · rintro c y - ⟨rfl, u, v, hu, huv, rfl, hK⟩
    have hv : 0 < v := hu.trans huv
    obtain ⟨u', v', hu', huv', hv', hK'⟩ := h ((v - max u (v / 2)) / 2)
      (by linarith [max_lt huv (show v / 2 < v by linarith)])
    have hv'0 : 0 < v' := hu'.trans huv'
    -- the robot in flight is seen at `σ * (v - 2 * v')`, between `σ * v / 2` and `σ * v`
    have hz1 : u ≤ v - 2 * v' := by linarith [le_max_left u (v / 2)]
    have hz2 : v / 2 ≤ v - 2 * v' := by linarith [le_max_right u (v / 2)]
    obtain ⟨hn, hl⟩ := hK v huv.le le_rfl
    obtain ⟨hn2, hl2⟩ := hK (v - 2 * v') hz1 (by linarith)
    have e : (v - 2 * v') / v * (σ * v) = σ * (v - 2 * v') := by field_simp
    have e3 : 1 - 1 / 2 - 1 / 2 * ((v - 2 * v') / v) = v' / v := by field_simp; ring
    have hm := MStep.chase (A := A) c (σ * v) ((v - 2 * v') / v) hn
      (by rw [hl, le_div_iff₀ hv]; linarith) (by rw [div_le_one hv]; linarith)
      (div_ne_zero (by linarith) hv.ne') (by rw [e]; exact hn2)
      (by rw [e, hl, hl2, e3]; exact div_ne_zero hv'0.ne' hv.ne')
    rw [e, hl, hl2, e3] at hm
    have e2 : v' / v * (σ * v) = σ * v' := by field_simp
    rw [e2] at hm
    exact ⟨c, σ * v', ⟨rfl, u', v', hu', huv', rfl, hK'⟩, hm⟩

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_keep_halve_intervals {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Colour}
    (h : ∀ ε, 0 < ε → ∃ u v, 0 < u ∧ u < v ∧ v ≤ ε ∧
      ∀ x, u ≤ x → x ≤ v → ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_keep_halve_intervals hσ h hs.mirror

/-- **Keep-and-halve chain, entries that repeat under a scaling.** Suppose that
on one side the entries of colour `κ` are the same at `x` and at `q * x`, for
some `0 < q < 1`: this is the case of a table indexed by the octave of the
distance modulo `m`, with `q = 1 / 2 ^ m`. Then one interval on which `κ` keeps
and heads for the midpoint is enough. -/
theorem no_mirror_of_keep_halve_scaling {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Colour}
    {q u v : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 < u) (huv : u < v)
    (hper : ∀ x, 0 < x → ncU A κ (σ * (q * x)) = ncU A κ (σ * x) ∧
      lamU A κ (σ * (q * x)) = lamU A κ (σ * x))
    (hK : ∀ x, u ≤ x → x ≤ v → ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2) :
    ¬ SolvesRendezvousMirror δ A := by
  have hv : 0 < v := hu.trans huv
  -- the interval `[q ^ n * u, q ^ n * v]` has the same entries
  have key : ∀ n : ℕ, ∀ x, q ^ n * u ≤ x → x ≤ q ^ n * v →
      ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2 := by
    intro n
    induction n with
    | zero => intro x h1 h2; exact hK x (by simpa using h1) (by simpa using h2)
    | succ n ih =>
      intro x h1 h2
      have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
      have e : q * (x / q) = x := by field_simp
      obtain ⟨hp1, hp2⟩ := hper (x / q) (div_pos hx hq0)
      rw [e] at hp1 hp2
      obtain ⟨hn, hl⟩ := ih (x / q)
        (by rw [le_div_iff₀ hq0]; calc q ^ n * u * q = q ^ (n + 1) * u := by ring
              _ ≤ x := h1)
        (by rw [div_le_iff₀ hq0]; calc x ≤ q ^ (n + 1) * v := h2
              _ = q ^ n * v * q := by ring)
      exact ⟨hp1.trans hn, hp2.trans hl⟩
  refine no_mirror_of_keep_halve_intervals hσ (κ := κ) (fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hv) hq1
  have hqn : 0 < q ^ n := pow_pos hq0 n
  refine ⟨q ^ n * u, q ^ n * v, mul_pos hqn hu, mul_lt_mul_of_pos_left huv hqn, ?_, key n⟩
  rw [lt_div_iff₀ hv] at hn
  exact hn.le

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
