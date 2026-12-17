import RegularLights.Chains

/-!
# Fixed units: an adversary on the dyadic lattice

The adversaries of `Fractions.lean`, `Lengths.lean` and `LengthsReach.lean`
choose distances outside a countable set. This one does the opposite: every
distance it ever measures is `d / 2 ^ n` for a fixed `d`. On those distances
only, it assumes:

* colour `!κ`, on reading its own colour, flips and heads for the midpoint;
* colour `κ`, on reading its own colour, flips and stays or heads for the other
  robot.

Nothing is assumed anywhere else. For quantized moves (`2 ^ ⌊log₂ x⌋` and half
of it), the distances `2 ^ k` are exactly where those steps act as `ToOther` and
`ToHalf`; this covers algorithms that a step of fixed length puts beyond the
adversaries that choose distances outside a field.

## The adversary

Both robots are idle with colour `κ` at distance `x = d / 2 ^ n`. One of four
rounds, chosen by the entries of `κ` at `x`, `x / 2` and `x / 4`, brings them
back to that form at distance `x / 4`, `x / 8` or `x / 16`, each robot having
completed at least one cycle:

* `roundA`, if `κ` reaches at `x`: the robots cross, the first to land sees the
  other in flight at the midpoint, and both halve;
* `roundB`, if `κ` stays at `x` and at `x / 2`;
* `roundC`, if `κ` stays at `x`, reaches at `x / 2` and stays at `x / 4`;
* `roundD`, if `κ` stays at `x` and reaches at `x / 2` and at `x / 4`.

Every Look reads the looking robot's own colour, the robots move rigidly, and
all positions are points `a + (b - a) * t` with dyadic `t`.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Points of the segment -/

/-- The point a fraction `t` of the way from `a` to `b`. -/
def pt (a b t : ℝ) : ℝ := a + (b - a) * t

lemma pt_sub (a b s t : ℝ) : pt a b s - pt a b t = (b - a) * (s - t) := by
  unfold pt; ring

lemma abs_pt (a b s t : ℝ) : |pt a b s - pt a b t| = |b - a| * |s - t| := by
  rw [pt_sub, abs_mul]

lemma pt_ne {a b s t : ℝ} (hab : a ≠ b) (hst : s ≠ t) : pt a b s ≠ pt a b t := by
  intro h
  have h1 := pt_sub a b s t
  rw [h, sub_self] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact hab (by linarith)
  · exact hst (by linarith)

lemma pt_zero (a b : ℝ) : pt a b 0 = a := by unfold pt; ring
lemma pt_one (a b : ℝ) : pt a b 1 = b := by unfold pt; ring

/-- `pt a b t` lies between `pt a b r` and `pt a b s` when `t` lies between `r`
and `s`. -/
lemma pt_between (a b : ℝ) {r s t : ℝ} (h1 : min r s ≤ t) (h2 : t ≤ max r s) :
    min (pt a b r) (pt a b s) ≤ pt a b t ∧ pt a b t ≤ max (pt a b r) (pt a b s) := by
  unfold pt
  rcases le_total a b with hab | hab
  · have hm : 0 ≤ b - a := by linarith
    constructor
    · rcases min_choice r s with h | h <;> rw [h] at h1
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    · rcases max_choice r s with h | h <;> rw [h] at h2
      · exact (by nlinarith : a + (b - a) * t ≤ a + (b - a) * r).trans (le_max_left _ _)
      · exact (by nlinarith : a + (b - a) * t ≤ a + (b - a) * s).trans (le_max_right _ _)
  · have hm : b - a ≤ 0 := by linarith
    constructor
    · rcases max_choice r s with h | h <;> rw [h] at h2
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    · rcases min_choice r s with h | h <;> rw [h] at h1
      · exact (by nlinarith : a + (b - a) * t ≤ a + (b - a) * r).trans (le_max_left _ _)
      · exact (by nlinarith : a + (b - a) * t ≤ a + (b - a) * s).trans (le_max_right _ _)

/-- Distances between points of the segment, from the distance `x` of its ends. -/
lemma dist_pt {a b x : ℝ} (hx : |b - a| = x) (s t c : ℝ) (h : |s - t| = c) :
    |pt a b s - pt a b t| = x * c := by
  rw [abs_pt, hx, h]

/-! ## Round A: `κ` reaches at `x` -/

/-- Both Look and head for each other; robot `0` lands on `b`, sees robot `1` in
flight at the midpoint and halves; robot `1` lands on `a`, sees robot `0` in its
window and halves. -/
def roundA (κ : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook κ b a), (0, .bw), (1, unitLook κ a b), (0, .ew), (0, .bm b), (0, .em),
   (1, .bw), (1, .ew), (1, .bm a),
   (0, unitLook (!κ) (pt a b (1 / 2)) b), (0, .bw), (1, .em),
   (1, unitLook (!κ) b a), (0, .ew), (0, .bm (pt a b (3 / 4))), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (pt a b (1 / 2))), (1, .em)]

lemma roundA_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 x : ℝ) (hab : a ≠ b) (hx : |b - a| = x)
    (h1n : ncU A κ x = !κ) (h1l : lamU A κ x = 1)
    (h2n : ncU A (!κ) (x / 2) = κ) (h2l : lamU A (!κ) (x / 2) = 1 / 2)
    (h3n : ncU A (!κ) x = κ) (h3l : lamU A (!κ) x = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundA κ a b) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundA κ a b) =
        cfg2 0 ⟨pt a b (3 / 4), κ, .look, κ, pt a b (3 / 4), pt a b (3 / 4)⟩
          ⟨pt a b (1 / 2), κ, .look, κ, pt a b (1 / 2), pt a b (1 / 2)⟩ := by
  have hba : b ≠ a := hab.symm
  have xba : |b - a| = x := hx
  have xab : |a - b| = x := by rw [abs_sub_comm]; exact hx
  have xm : |pt a b (1 / 2) - b| = x / 2 := by
    have := dist_pt hx (1 / 2) 1 (1 / 2) (by norm_num)
    rw [pt_one] at this; rw [this]; ring
  have Ha : a + (b - a) * 1 = b := by ring
  have Hb : b + (a - b) * 1 = a := by ring
  have Hm : b + (pt a b (1 / 2) - b) * (1 / 2) = pt a b (3 / 4) := by unfold pt; ring
  have Hm' : a + (b - a) * (1 / 2) = pt a b (1 / 2) := by unfold pt; ring
  have nm_b : pt a b (1 / 2) ≠ b := by
    have := pt_ne (s := 1 / 2) (t := 1) hab (by norm_num); rwa [pt_one] at this
  have n34_m : pt a b (3 / 4) ≠ pt a b (1 / 2) := pt_ne hab (by norm_num)
  have n34_a : pt a b (3 / 4) ≠ a := by
    have := pt_ne (s := 3 / 4) (t := 0) hab (by norm_num); rwa [pt_zero] at this
  have nm_a : pt a b (1 / 2) ≠ a := by
    have := pt_ne (s := 1 / 2) (t := 0) hab (by norm_num); rwa [pt_zero] at this
  have bet : min b a ≤ pt a b (1 / 2) ∧ pt a b (1 / 2) ≤ max b a := by
    have := pt_between a b (r := 1) (s := 0) (t := 1 / 2) (by norm_num) (by norm_num)
    rwa [pt_one, pt_zero] at this
  simp only [segsimp, roundA, hab, hba, xba, xab, xm, h1n, h1l, h2n, h2l, h3n, h3l, Ha, Hb, Hm,
    Hm', nm_b, n34_m, n34_m.symm, n34_a, bet.1, bet.2]

lemma pt_ne_left {a b s : ℝ} (hab : a ≠ b) (hs : s ≠ 0) : pt a b s ≠ a := by
  have := pt_ne (s := s) (t := 0) hab hs; rwa [pt_zero] at this

lemma pt_ne_right {a b s : ℝ} (hab : a ≠ b) (hs : s ≠ 1) : pt a b s ≠ b := by
  have := pt_ne (s := s) (t := 1) hab hs; rwa [pt_one] at this

/-! ## Round B: `κ` stays at `x` and at `x / 2` -/

/-- Both robots flip in place; both then head for the midpoint `m`. Robot `0`
lands there first, flips in place again, and halves towards robot `1`, which
then lands on `m`. -/
def roundB (κ : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook κ b a), (0, .bw), (1, unitLook κ a b), (0, .ew), (0, .bm a), (0, .em),
   (1, .bw),
   (0, unitLook (!κ) b a), (0, .bw), (1, .ew), (1, .bm b), (1, .em),
   (1, unitLook (!κ) a b), (0, .ew), (0, .bm (pt a b (1 / 2))), (0, .em), (1, .bw),
   (0, unitLook κ b (pt a b (1 / 2))), (0, .bw), (0, .ew), (0, .bm (pt a b (1 / 2))), (0, .em),
   (0, unitLook (!κ) b (pt a b (1 / 2))), (0, .bw), (0, .ew), (0, .bm (pt a b (3 / 4))),
   (0, .em), (1, .ew), (1, .bm (pt a b (1 / 2))), (1, .em)]

lemma roundB_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 x : ℝ) (hab : a ≠ b) (hx : |b - a| = x)
    (h1n : ncU A κ x = !κ) (h1l : lamU A κ x = 0)
    (h2n : ncU A (!κ) x = κ) (h2l : lamU A (!κ) x = 1 / 2)
    (h3n : ncU A κ (x / 2) = !κ) (h3l : lamU A κ (x / 2) = 0)
    (h4n : ncU A (!κ) (x / 2) = κ) (h4l : lamU A (!κ) (x / 2) = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundB κ a b) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundB κ a b) =
        cfg2 0 ⟨pt a b (3 / 4), κ, .look, κ, pt a b (3 / 4), pt a b (3 / 4)⟩
          ⟨pt a b (1 / 2), κ, .look, κ, pt a b (1 / 2), pt a b (1 / 2)⟩ := by
  have hba : b ≠ a := hab.symm
  have xab : |a - b| = x := by rw [abs_sub_comm]; exact hx
  have xbm : |b - pt a b (1 / 2)| = x / 2 := by
    have := dist_pt hx 1 (1 / 2) (1 / 2) (by norm_num)
    rw [pt_one] at this; rw [this]; ring
  have F1 : a + (b - a) * 0 = a := by ring
  have F2 : b + (a - b) * 0 = b := by ring
  have F3 : a + (b - a) * (1 / 2) = pt a b (1 / 2) := by unfold pt; ring
  have F4 : b + (a - b) * (1 / 2) = pt a b (1 / 2) := by unfold pt; ring
  have F5 : pt a b (1 / 2) + (b - pt a b (1 / 2)) * 0 = pt a b (1 / 2) := by ring
  have F6 : pt a b (1 / 2) + (b - pt a b (1 / 2)) * (1 / 2) = pt a b (3 / 4) := by unfold pt; ring
  have N1 := pt_ne_left (s := 1 / 2) hab (by norm_num)
  have N2 := pt_ne_right (s := 1 / 2) hab (by norm_num)
  have N3 := pt_ne_right (s := 3 / 4) hab (by norm_num)
  have N4 : pt a b (3 / 4) ≠ pt a b (1 / 2) := pt_ne hab (by norm_num)
  simp only [segsimp, roundB, hab, hba, hx, xab, xbm, h1n, h1l, h2n, h2l, h3n, h3l, h4n, h4l,
    F1, F2, F3, F4, F5, F6, N1, N2, N2.symm, N3, N4, N4.symm]

/-! ## Rounds C and D: `κ` stays at `x` and reaches at `x / 2` -/

/-- As round B up to robot `0` landing on the midpoint `m`; there it heads for
robot `1`, which lands on `b` and halves to `q = 3/4`, then flips in place while
robot `0` takes off for `b`; robot `1` sees it in flight at `e = 7/8` and halves
to `13/16`, robot `0` lands on `b` and halves to `e`. -/
def roundC (κ : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook κ b a), (0, .bw), (1, unitLook κ a b), (0, .ew), (0, .bm a), (0, .em),
   (1, .bw),
   (0, unitLook (!κ) b a), (0, .bw), (0, .ew), (0, .bm (pt a b (1 / 2))), (0, .em),
   (0, unitLook κ b (pt a b (1 / 2))), (0, .bw), (1, .ew), (1, .bm b), (1, .em),
   (1, unitLook (!κ) (pt a b (1 / 2)) b), (1, .bw), (1, .ew), (1, .bm (pt a b (3 / 4))), (1, .em),
   (1, unitLook κ (pt a b (1 / 2)) (pt a b (3 / 4))), (0, .ew), (0, .bm b),
   (1, .bw), (1, .ew), (1, .bm (pt a b (3 / 4))), (1, .em),
   (1, unitLook (!κ) (pt a b (7 / 8)) (pt a b (3 / 4))), (0, .em),
   (0, unitLook (!κ) (pt a b (3 / 4)) b), (0, .bw), (0, .ew), (0, .bm (pt a b (7 / 8))), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (pt a b (13 / 16))), (1, .em)]

lemma roundC_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 x : ℝ) (hab : a ≠ b) (hx : |b - a| = x)
    (h1n : ncU A κ x = !κ) (h1l : lamU A κ x = 0)
    (h2n : ncU A (!κ) x = κ) (h2l : lamU A (!κ) x = 1 / 2)
    (h3n : ncU A κ (x / 2) = !κ) (h3l : lamU A κ (x / 2) = 1)
    (h4n : ncU A (!κ) (x / 2) = κ) (h4l : lamU A (!κ) (x / 2) = 1 / 2)
    (h5n : ncU A κ (x / 4) = !κ) (h5l : lamU A κ (x / 4) = 0)
    (h6n : ncU A (!κ) (x / 4) = κ) (h6l : lamU A (!κ) (x / 4) = 1 / 2)
    (h7n : ncU A (!κ) (x / 8) = κ) (h7l : lamU A (!κ) (x / 8) = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundC κ a b) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundC κ a b) =
        cfg2 0 ⟨pt a b (7 / 8), κ, .look, κ, pt a b (7 / 8), pt a b (7 / 8)⟩
          ⟨pt a b (13 / 16), κ, .look, κ, pt a b (13 / 16), pt a b (13 / 16)⟩ := by
  have hba : b ≠ a := hab.symm
  have xab : |a - b| = x := by rw [abs_sub_comm]; exact hx
  have xbm : |b - pt a b (1 / 2)| = x / 2 := by
    have := dist_pt hx 1 (1 / 2) (1 / 2) (by norm_num)
    rw [pt_one] at this; rw [this]; ring
  have xmb : |pt a b (1 / 2) - b| = x / 2 := by rw [abs_sub_comm]; exact xbm
  have xmq : |pt a b (1 / 2) - pt a b (3 / 4)| = x / 4 := by
    rw [dist_pt hx (1 / 2) (3 / 4) (1 / 4) (by norm_num)]; ring
  have xeq : |pt a b (7 / 8) - pt a b (3 / 4)| = x / 8 := by
    rw [dist_pt hx (7 / 8) (3 / 4) (1 / 8) (by norm_num)]; ring
  have xqb : |pt a b (3 / 4) - b| = x / 4 := by
    have := dist_pt hx (3 / 4) 1 (1 / 4) (by norm_num)
    rw [pt_one] at this; rw [this]; ring
  have F1 : a + (b - a) * 0 = a := by ring
  have F2 : b + (a - b) * 0 = b := by ring
  have F3 : a + (b - a) * (1 / 2) = pt a b (1 / 2) := by unfold pt; ring
  have F4 : pt a b (1 / 2) + (b - pt a b (1 / 2)) * 1 = b := by ring
  have F5 : b + (pt a b (1 / 2) - b) * (1 / 2) = pt a b (3 / 4) := by unfold pt; ring
  have F6 : pt a b (3 / 4) + (pt a b (1 / 2) - pt a b (3 / 4)) * 0 = pt a b (3 / 4) := by ring
  have F7 : pt a b (3 / 4) + (pt a b (7 / 8) - pt a b (3 / 4)) * (1 / 2) = pt a b (13 / 16) := by
    unfold pt; ring
  have F8 : b + (pt a b (3 / 4) - b) * (1 / 2) = pt a b (7 / 8) := by unfold pt; ring
  have N1 := pt_ne_left (s := 1 / 2) hab (by norm_num)
  have N2 := pt_ne_right (s := 1 / 2) hab (by norm_num)
  have N3 := pt_ne_right (s := 3 / 4) hab (by norm_num)
  have N4 : pt a b (3 / 4) ≠ pt a b (1 / 2) := pt_ne hab (by norm_num)
  have N5 := pt_ne_right (s := 7 / 8) hab (by norm_num)
  have N6 : pt a b (7 / 8) ≠ pt a b (3 / 4) := pt_ne hab (by norm_num)
  have N7 : pt a b (7 / 8) ≠ pt a b (13 / 16) := pt_ne hab (by norm_num)
  have N8 := pt_ne_right (s := 13 / 16) hab (by norm_num)
  have N9 : pt a b (13 / 16) ≠ pt a b (3 / 4) := pt_ne hab (by norm_num)
  have bet : min (pt a b (1 / 2)) b ≤ pt a b (7 / 8) ∧ pt a b (7 / 8) ≤ max (pt a b (1 / 2)) b := by
    have := pt_between a b (r := 1 / 2) (s := 1) (t := 7 / 8) (by norm_num) (by norm_num)
    rwa [pt_one] at this
  simp only [segsimp, roundC, hab, hba, hx, xab, xbm, xmb, xmq, xeq, xqb, h1n, h1l, h2n, h2l,
    h3n, h3l, h4n, h4l, h5n, h5l, h6n, h6l, h7n, h7l, F1, F2, F3, F4, F5, F6, F7, F8,
    N1, N2, N2.symm, N3, N3.symm, N4, N4.symm, N5, N6, N7, N7.symm,
    N8, bet.1, bet.2]

/-- As round C up to robot `1` standing at `q = 3/4`, where it now heads for
robot `0`, still at `m`. Robot `0` lands on `b` and halves to `e = 7/8`; robot `1`
lands on `m` and halves back to `q`. -/
def roundD (κ : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook κ b a), (0, .bw), (1, unitLook κ a b), (0, .ew), (0, .bm a), (0, .em),
   (1, .bw),
   (0, unitLook (!κ) b a), (0, .bw), (0, .ew), (0, .bm (pt a b (1 / 2))), (0, .em),
   (0, unitLook κ b (pt a b (1 / 2))), (0, .bw), (1, .ew), (1, .bm b), (1, .em),
   (1, unitLook (!κ) (pt a b (1 / 2)) b), (1, .bw), (1, .ew), (1, .bm (pt a b (3 / 4))), (1, .em),
   (1, unitLook κ (pt a b (1 / 2)) (pt a b (3 / 4))), (0, .ew), (0, .bm b), (0, .em), (1, .bw),
   (0, unitLook (!κ) (pt a b (3 / 4)) b), (0, .bw), (1, .ew), (1, .bm (pt a b (1 / 2))), (1, .em),
   (1, unitLook (!κ) b (pt a b (1 / 2))), (0, .ew), (0, .bm (pt a b (7 / 8))), (0, .em),
   (1, .bw), (1, .ew), (1, .bm (pt a b (3 / 4))), (1, .em)]

lemma roundD_ok (κ n0 n1 : Colour) (a b d0 l0 d1 l1 x : ℝ) (hab : a ≠ b) (hx : |b - a| = x)
    (h1n : ncU A κ x = !κ) (h1l : lamU A κ x = 0)
    (h2n : ncU A (!κ) x = κ) (h2l : lamU A (!κ) x = 1 / 2)
    (h3n : ncU A κ (x / 2) = !κ) (h3l : lamU A κ (x / 2) = 1)
    (h4n : ncU A (!κ) (x / 2) = κ) (h4l : lamU A (!κ) (x / 2) = 1 / 2)
    (h5n : ncU A κ (x / 4) = !κ) (h5l : lamU A κ (x / 4) = 1)
    (h6n : ncU A (!κ) (x / 4) = κ) (h6l : lamU A (!κ) (x / 4) = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundD κ a b) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩) (roundD κ a b) =
        cfg2 0 ⟨pt a b (7 / 8), κ, .look, κ, pt a b (7 / 8), pt a b (7 / 8)⟩
          ⟨pt a b (3 / 4), κ, .look, κ, pt a b (3 / 4), pt a b (3 / 4)⟩ := by
  have hba : b ≠ a := hab.symm
  have xab : |a - b| = x := by rw [abs_sub_comm]; exact hx
  have xbm : |b - pt a b (1 / 2)| = x / 2 := by
    have := dist_pt hx 1 (1 / 2) (1 / 2) (by norm_num)
    rw [pt_one] at this; rw [this]; ring
  have xmb : |pt a b (1 / 2) - b| = x / 2 := by rw [abs_sub_comm]; exact xbm
  have xmq : |pt a b (1 / 2) - pt a b (3 / 4)| = x / 4 := by
    rw [dist_pt hx (1 / 2) (3 / 4) (1 / 4) (by norm_num)]; ring
  have xqb : |pt a b (3 / 4) - b| = x / 4 := by
    have := dist_pt hx (3 / 4) 1 (1 / 4) (by norm_num)
    rw [pt_one] at this; rw [this]; ring
  have F1 : a + (b - a) * 0 = a := by ring
  have F2 : b + (a - b) * 0 = b := by ring
  have F3 : a + (b - a) * (1 / 2) = pt a b (1 / 2) := by unfold pt; ring
  have F4 : pt a b (1 / 2) + (b - pt a b (1 / 2)) * 1 = b := by ring
  have F5 : b + (pt a b (1 / 2) - b) * (1 / 2) = pt a b (3 / 4) := by unfold pt; ring
  have F6 : pt a b (3 / 4) + (pt a b (1 / 2) - pt a b (3 / 4)) * 1 = pt a b (1 / 2) := by ring
  have F7 : b + (pt a b (3 / 4) - b) * (1 / 2) = pt a b (7 / 8) := by unfold pt; ring
  have F8 : pt a b (1 / 2) + (b - pt a b (1 / 2)) * (1 / 2) = pt a b (3 / 4) := by unfold pt; ring
  have N1 := pt_ne_left (s := 1 / 2) hab (by norm_num)
  have N2 := pt_ne_right (s := 1 / 2) hab (by norm_num)
  have N3 := pt_ne_right (s := 3 / 4) hab (by norm_num)
  have N4 : pt a b (3 / 4) ≠ pt a b (1 / 2) := pt_ne hab (by norm_num)
  have N5 := pt_ne_right (s := 7 / 8) hab (by norm_num)
  have N6 : pt a b (7 / 8) ≠ pt a b (3 / 4) := pt_ne hab (by norm_num)
  have N7 : pt a b (7 / 8) ≠ pt a b (1 / 2) := pt_ne hab (by norm_num)
  simp only [segsimp, roundD, hab, hba, hx, xab, xbm, xmb, xmq, xqb, h1n, h1l, h2n, h2l,
    h3n, h3l, h4n, h4l, h5n, h5l, h6n, h6l, F1, F2, F3, F4, F5, F6, F7, F8,
    N1, N2, N2.symm, N3, N3.symm, N4, N4.symm, N5, N6, N6.symm, N7]

/-! ## The adversary -/

lemma unitFrame_unitLook_iff (i : Fin 2) (γ : Colour) (p q : ℝ) :
    UnitFrame (fun _ => 1) (i, unitLook γ p q) ↔ p ≠ q := by
  refine ⟨fun h hpq => ?_, unitFrame_unitLook i γ p q⟩
  have h' : abs ((p - q) / |p - q|) = 1 := h
  rw [hpq, sub_self, zero_div, abs_zero] at h'
  exact zero_ne_one h'

/-- Both robots idle with colour `κ`, at a distance `d / 2 ^ n`. -/
def LatIdle (κ : Colour) (d : ℝ) (c : Config) : Prop :=
  ∃ (a b : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ) (n : ℕ), |b - a| = d / 2 ^ n ∧
    c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

/-- **The dyadic lattice.** Suppose that, at every distance `d / 2 ^ n`, a robot
of colour `!κ` that reads its own colour flips and heads for the midpoint, and a
robot of colour `κ` that reads its own colour flips and either stays or heads for
the other robot. Then the algorithm does not solve rendezvous with a common known
unit. Nothing is assumed at other distances. -/
theorem no_rendezvous_of_lattice {κ : Colour} {d : ℝ} (hd : 0 < d)
    (hH : ∀ n : ℕ, ncU A (!κ) (d / 2 ^ n) = κ ∧ lamU A (!κ) (d / 2 ^ n) = 1 / 2)
    (hK : ∀ n : ℕ, ncU A κ (d / 2 ^ n) = !κ ∧
      (lamU A κ (d / 2 ^ n) = 0 ∨ lamU A κ (d / 2 ^ n) = 1)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (LatIdle κ d) (startAt κ d) (initial_startAt κ hd)
    ⟨0, d, κ, κ, 0, 0, d, d, 0, by simp [abs_of_pos hd], rfl⟩ ?_
  rintro c ⟨a, b, n0, n1, d0, l0, d1, l1, n, hx, rfl⟩ r
  have hx0 : 0 < d / 2 ^ n := by positivity
  have hab : a ≠ b := by
    intro h; rw [h, sub_self, abs_zero] at hx; linarith
  have x2 : d / 2 ^ n / 2 = d / 2 ^ (n + 1) := by rw [pow_succ]; ring
  have x4 : d / 2 ^ n / 4 = d / 2 ^ (n + 2) := by rw [pow_add]; ring
  have x8 : d / 2 ^ n / 8 = d / 2 ^ (n + 3) := by rw [pow_add]; ring
  have x16 : d / 2 ^ n / 16 = d / 2 ^ (n + 4) := by rw [pow_add]; ring
  have K0 := hK n
  have K1 := hK (n + 1)
  have K2 := hK (n + 2)
  have H0 := hH n
  have H1 := hH (n + 1)
  have H2 := hH (n + 2)
  have H3 := hH (n + 3)
  rw [← x2] at K1 H1
  rw [← x4] at K2 H2
  rw [← x8] at H3
  -- the end of a round, at a quarter, an eighth or a sixteenth of the distance
  have endI : ∀ (s t c : ℝ) (j : ℕ), |s - t| = c → d / 2 ^ n * c = d / 2 ^ (n + j) →
      LatIdle κ d (cfg2 0 ⟨pt a b t, κ, .look, κ, pt a b t, pt a b t⟩
        ⟨pt a b s, κ, .look, κ, pt a b s, pt a b s⟩) := by
    intro s t c j hst hc
    exact ⟨pt a b t, pt a b s, κ, κ, pt a b t, pt a b t, pt a b s, pt a b s, n + j,
      by rw [dist_pt hx s t c hst, hc], rfl⟩
  have N1 := pt_ne_left (s := 1 / 2) hab (by norm_num)
  have N2 := pt_ne_right (s := 1 / 2) hab (by norm_num)
  have N3 := pt_ne_right (s := 3 / 4) hab (by norm_num)
  have N4 : pt a b (3 / 4) ≠ pt a b (1 / 2) := pt_ne hab (by norm_num)
  have N6 : pt a b (7 / 8) ≠ pt a b (3 / 4) := pt_ne hab (by norm_num)
  rcases K0.2 with s0 | o0
  · rcases K1.2 with s1 | o1
    · -- round B
      obtain ⟨ok, hend⟩ := roundB_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 _ hab hx K0.1 s0
        H0.1 H0.2 K1.1 s1 H1.1 H1.2
      refine ⟨roundB κ a b, ok, ?_, by fin_cases r <;> simp [roundB], ?_⟩
      · rw [hend]; exact endI _ _ (1 / 4) 2 (by norm_num) (by rw [← x4]; ring)
      · simp only [roundB, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, unitFrame_unitLook_iff, ne_eq, not_false_eq_true, hab, hab.symm, N2.symm]
    · rcases K2.2 with s2 | o2
      · -- round C
        obtain ⟨ok, hend⟩ := roundC_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 _ hab hx K0.1
          s0 H0.1 H0.2 K1.1 o1 H1.1 H1.2 K2.1 s2 H2.1 H2.2 H3.1 H3.2
        refine ⟨roundC κ a b, ok, ?_, by fin_cases r <;> simp [roundC], ?_⟩
        · rw [hend]; exact endI _ _ (1 / 16) 4 (by norm_num) (by rw [← x16]; ring)
        · simp only [roundC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, unitFrame_unitLook_iff, ne_eq, not_false_eq_true, hab, hab.symm, N2, N2.symm, N3, N4.symm, N6]
      · -- round D
        obtain ⟨ok, hend⟩ := roundD_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 _ hab hx K0.1
          s0 H0.1 H0.2 K1.1 o1 H1.1 H1.2 K2.1 o2 H2.1 H2.2
        refine ⟨roundD κ a b, ok, ?_, by fin_cases r <;> simp [roundD], ?_⟩
        · rw [hend]; exact endI _ _ (1 / 8) 3 (by norm_num) (by rw [← x8]; ring)
        · simp only [roundD, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, unitFrame_unitLook_iff, ne_eq, not_false_eq_true, hab, hab.symm, N2, N2.symm, N3, N4.symm]
  · -- round A
    obtain ⟨ok, hend⟩ := roundA_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 _ hab hx K0.1 o0
      H1.1 H1.2 H0.1 H0.2
    refine ⟨roundA κ a b, ok, ?_, by fin_cases r <;> simp [roundA], ?_⟩
    · rw [hend]; exact endI _ _ (1 / 4) 2 (by norm_num) (by rw [← x4]; ring)
    · simp only [roundA, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, unitFrame_unitLook_iff, ne_eq, not_false_eq_true, hab, hab.symm, N2]

/-- **Quantized steps on the lattice.** At the distance `x = 1 / 2 ^ n`, the
step `2 ^ ⌊log₂ x⌋` has length `x` and its half has length `x / 2`. Suppose that
at every such distance a robot of colour `!κ` that reads its own colour flips and
heads for the midpoint or moves by `x / 2`, and a robot of colour `κ` flips and
stays, heads for the other robot, or moves by `x`. Then the algorithm fails.
Nothing is assumed at other distances. -/
theorem no_rendezvous_of_lattice_quantized {κ : Colour}
    (hH : ∀ n : ℕ, ncU A (!κ) (1 / 2 ^ n) = κ ∧ (lamU A (!κ) (1 / 2 ^ n) = 1 / 2 ∨
      1 / 2 ^ n * lamU A (!κ) (1 / 2 ^ n) = 1 / 2 ^ n / 2))
    (hK : ∀ n : ℕ, ncU A κ (1 / 2 ^ n) = !κ ∧ (lamU A κ (1 / 2 ^ n) = 0 ∨
      lamU A κ (1 / 2 ^ n) = 1 ∨ 1 / 2 ^ n * lamU A κ (1 / 2 ^ n) = 1 / 2 ^ n)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have hx : ∀ n : ℕ, (1 / 2 ^ n : ℝ) ≠ 0 := fun n => by positivity
  refine no_rendezvous_of_lattice (κ := κ) (d := 1) one_pos (fun n => ⟨(hH n).1, ?_⟩)
    (fun n => ⟨(hK n).1, ?_⟩)
  · rcases (hH n).2 with h | h
    · exact h
    · have := mul_left_cancel₀ (hx n) (h.trans (by ring : (1 / 2 ^ n : ℝ) / 2 = 1 / 2 ^ n * (1 / 2)))
      exact this
  · rcases (hK n).2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (mul_left_cancel₀ (hx n) (h.trans (mul_one _).symm))

theorem no_rendezvous_fixedUnit_of_lattice {κ : Colour} {d : ℝ} (hd : 0 < d)
    (hH : ∀ n : ℕ, ncU A (!κ) (d / 2 ^ n) = κ ∧ lamU A (!κ) (d / 2 ^ n) = 1 / 2)
    (hK : ∀ n : ℕ, ncU A κ (d / 2 ^ n) = !κ ∧
      (lamU A κ (d / 2 ^ n) = 0 ∨ lamU A κ (d / 2 ^ n) = 1)) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_lattice hd hH hK h.unitOne

end

end RegularLights
