import RegularLights.OrientedSteps

/-!
# Fixed frames: one robot always in flight

The adversaries of the previous files return, sooner or later, to a
configuration with both robots idle, or keep one robot frozen inside a write
window in which it owes a move. The adversary of this file keeps one robot **in
flight** instead. Its main invariant is `Flight`: one robot in flight, the
other idle and away from the landing point, both with one colour. Nothing is
assumed about the entries in it.

## From a flight

The idle robot `X` reads the flying robot `Z`, and what the adversary does
depends on the entry `X` would use if it saw `Z` on its landing point.

* The entry keeps the colour, or it flips it and reaches the other robot: `Z`
  lands, and the next flight starts from both robots idle (`idleKeep`,
  `idleHop`, `idleSwap`).
* The entry flips and heads for the midpoint. From both robots idle this entry
  is the dangerous one. Here `X` reads `Z` **elsewhere on its path**, at a
  point chosen so that the two destinations differ (`elseKeep`, `elseFlip`).
* The entry flips in place. Then `Z` lands, both robots flip in place
  (`idleToggle`), and the entry of the other colour at the same coordinate
  decides. It works as above unless that entry flips and heads for the
  midpoint.

So a flight can always be followed by another one, except at a **bad pair**: a
coordinate at which one colour, `t`, flips in place and the other flips and
heads for the midpoint.

## At a bad pair

The adversary freezes one robot inside a flipping write window in which it owes
no move, and lets the other complete its flip (`idleFreeze`). This is the
second invariant, `Stay`. The idle robot then heads for the midpoint, flipping
back to `t`, and reads the frozen robot again from there, at half the
distance. What it finds there decides (`stay_step`):

* colour `t` keeps somewhere between `0` and half the distance: both robots
  are released, head for the midpoint, and the first to land escapes
  (`stayEscape`);
* `t` flips and halves there: a flight starts (`stayHalf`);
* `t` flips in place there: the two robots exchange their roles
  (`stayNext`), at another bad pair or, after a release, from both robots
  idle;
* `t` flips and reaches there: a flight starts unless the other colour flips
  and reaches there too and flips everywhere below (`reachEscape`,
  `reachToggle`, `reachHalfToggle`, `reachHalfMove`).

What is left is a **trap** (`Trap`): a bad pair at `y`; at `y / 2` both colours
flip and reach the other robot; and both colours flip at every coordinate
between `0` and `y / 2`.

## Results

`no_mirror_of_no_trap`: with the three moves `Stay`, `ToHalf` and `ToOther`,
chosen by a rule that may read the colour, the distance and the side, an
algorithm without trap at small coordinates fails with fixed frames. Hence a
solution has traps at arbitrarily small distances (`threeMoves_mirror_trap`),
and so a whole side on which both colours flip near zero. Special cases: an
algorithm without bad pair fails (`no_mirror_of_no_bad_pair`), and so does an
algorithm that never stays (`no_mirror_of_never_stay`), whatever it does with
the colours.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Segments from both robots idle

Robot `j` stands at `x` and the other robot at `ℓ`, both idle with colour `κ`.
They see each other at the coordinate `co j ℓ x`. -/

/-- Robot `j` keeps its colour and takes off for `D`. -/
def idleKeep (j : Fin 2) (κ : Colour) (x ℓ D : ℝ) : Seg :=
  [(j, oLook j κ ℓ x), (j, .bw), (j, .ew), (j, .bm D)]

lemma idleKeep_ok (j : Fin 2) (κ nX nZ : Colour) (x ℓ D dX lX dZ lZ : ℝ) (hxl : x ≠ ℓ)
    (hk : ncU A κ (co j ℓ x) = κ) (hD : x + (ℓ - x) * lamU A κ (co j ℓ x) = D) :
    SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
        (idleKeep j κ x ℓ D) ∧
      segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
          (idleKeep j κ x ℓ D) =
        cfg2 j ⟨x, κ, .em, κ, D, D⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  simp only [segsimp, idleKeep, hxl, hlx, hk, hD]

lemma frames_idleKeep (j : Fin 2) (κ : Colour) (x ℓ D : ℝ) :
    ∀ e ∈ idleKeep j κ x ℓ D, FixedFrame sg e := by
  simp [idleKeep, FixedFrame, oLook]

/-- The hop: both robots keep their colour and head for each other's place.
Robot `j` takes off first; the other robot sees it on its starting point, and
takes off once `j` has landed. -/
def idleHop (j : Fin 2) (κ : Colour) (x ℓ : ℝ) : Seg :=
  [(j, oLook j κ ℓ x), (j, .bw), (j, .ew), (j, .bm ℓ), (other j, oLook (other j) κ x ℓ),
   (j, .em), (other j, .bw), (other j, .ew), (other j, .bm x)]

lemma idleHop_ok (j : Fin 2) (κ nX nZ : Colour) (x ℓ dX lX dZ lZ : ℝ) (hxl : x ≠ ℓ)
    (hk : ncU A κ (co j ℓ x) = κ) (hl : lamU A κ (co j ℓ x) = 1)
    (hk' : ncU A κ (co (other j) x ℓ) = κ) (hl' : lamU A κ (co (other j) x ℓ) = 1) :
    SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) (idleHop j κ x ℓ) ∧
      segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) (idleHop j κ x ℓ) =
        cfg2 j ⟨ℓ, κ, .look, κ, ℓ, ℓ⟩ ⟨ℓ, κ, .em, κ, x, x⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have h1 : x + (ℓ - x) * 1 = ℓ := by ring
  have h2 : ℓ + (x - ℓ) * 1 = x := by ring
  simp only [segsimp, idleHop, hxl, hlx, hk, hl, hk', hl', h1, h2]

lemma frames_idleHop (j : Fin 2) (κ : Colour) (x ℓ : ℝ) :
    ∀ e ∈ idleHop j κ x ℓ, FixedFrame sg e := by
  simp [idleHop, FixedFrame, oLook]

/-- The swap: both robots flip and head for each other's place. The second Look
is taken inside the write window of the first robot. -/
def idleSwap (j : Fin 2) (κ : Colour) (x ℓ : ℝ) : Seg :=
  [(j, oLook j κ ℓ x), (j, .bw), (other j, oLook (other j) κ x ℓ), (j, .ew), (j, .bm ℓ),
   (j, .em), (other j, .bw), (other j, .ew), (other j, .bm x)]

lemma idleSwap_ok (j : Fin 2) (κ nX nZ : Colour) (x ℓ dX lX dZ lZ : ℝ) (hxl : x ≠ ℓ)
    (hn : ncU A κ (co j ℓ x) = !κ) (hl : lamU A κ (co j ℓ x) = 1)
    (hn' : ncU A κ (co (other j) x ℓ) = !κ) (hl' : lamU A κ (co (other j) x ℓ) = 1) :
    SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
        (idleSwap j κ x ℓ) ∧
      segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
          (idleSwap j κ x ℓ) =
        cfg2 j ⟨ℓ, !κ, .look, !κ, ℓ, ℓ⟩ ⟨ℓ, !κ, .em, !κ, x, x⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have h1 : x + (ℓ - x) * 1 = ℓ := by ring
  have h2 : ℓ + (x - ℓ) * 1 = x := by ring
  simp only [segsimp, idleSwap, hxl, hlx, hn, hl, hn', hl', h1, h2]

lemma frames_idleSwap (j : Fin 2) (κ : Colour) (x ℓ : ℝ) :
    ∀ e ∈ idleSwap j κ x ℓ, FixedFrame sg e := by
  simp [idleSwap, FixedFrame, oLook]

/-- The toggle: both robots flip in place. -/
def idleToggle (j : Fin 2) (κ : Colour) (x ℓ : ℝ) : Seg :=
  [(j, oLook j κ ℓ x), (j, .bw), (other j, oLook (other j) κ x ℓ), (j, .ew), (j, .bm x),
   (j, .em), (other j, .bw), (other j, .ew), (other j, .bm ℓ), (other j, .em)]

lemma idleToggle_ok (j : Fin 2) (κ nX nZ : Colour) (x ℓ dX lX dZ lZ : ℝ) (hxl : x ≠ ℓ)
    (hn : ncU A κ (co j ℓ x) = !κ) (hl : lamU A κ (co j ℓ x) = 0)
    (hn' : ncU A κ (co (other j) x ℓ) = !κ) (hl' : lamU A κ (co (other j) x ℓ) = 0) :
    SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
        (idleToggle j κ x ℓ) ∧
      segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
          (idleToggle j κ x ℓ) =
        cfg2 j ⟨x, !κ, .look, !κ, x, x⟩ ⟨ℓ, !κ, .look, !κ, ℓ, ℓ⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have h1 : x + (ℓ - x) * 0 = x := by ring
  have h2 : ℓ + (x - ℓ) * 0 = ℓ := by ring
  simp only [segsimp, idleToggle, hxl, hlx, hn, hl, hn', hl', h1, h2]

lemma frames_idleToggle (j : Fin 2) (κ : Colour) (x ℓ : ℝ) :
    ∀ e ∈ idleToggle j κ x ℓ, FixedFrame sg e := by
  simp [idleToggle, FixedFrame, oLook]

/-! ## Segments from a flight

Robot `i` is in flight from `a` to `ℓ`; the other robot is idle at `x`. -/

/-- The flying robot lands. -/
lemma land_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x dZ dX lX : ℝ) (hxl : x ≠ ℓ) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) [(i, .em)] ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) [(i, .em)] =
        cfg2 i ⟨ℓ, κ, .look, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  simp only [segsimp, hlx]

/-- The idle robot sees the flying one at `p`, keeps its colour, and takes off
for `D` once the flying robot has landed. -/
def elseKeep (i : Fin 2) (κ : Colour) (x p D : ℝ) : Seg :=
  [(other i, oLook (other i) κ p x), (i, .em), (other i, .bw), (other i, .ew), (other i, .bm D)]

lemma elseKeep_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x p D dZ dX lX : ℝ) (hal : a ≠ ℓ)
    (hxl : x ≠ ℓ) (hpx : p ≠ x) (hmin : min a ℓ ≤ p) (hmax : p ≤ max a ℓ)
    (hk : ncU A κ (co (other i) p x) = κ)
    (hD : x + (p - x) * lamU A κ (co (other i) p x) = D) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) (elseKeep i κ x p D) ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩) (elseKeep i κ x p D) =
        cfg2 i ⟨ℓ, κ, .look, nZ, dZ, ℓ⟩ ⟨x, κ, .em, κ, D, D⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have hla : ℓ ≠ a := hal.symm
  simp only [segsimp, elseKeep, hlx, hla, hpx, hmin, hmax, hk, hD]

lemma frames_elseKeep (i : Fin 2) (κ : Colour) (x p D : ℝ) :
    ∀ e ∈ elseKeep i κ x p D, FixedFrame sg e := by
  simp [elseKeep, FixedFrame, oLook]

/-- The idle robot sees the flying one at `p` and enters a flipping write
window. The flying robot lands, reads the old colour, and enters its own
window, heading for `m`. The first robot completes its move to `D`, and the
second takes off. -/
def elseFlip (i : Fin 2) (κ : Colour) (x ℓ p D m : ℝ) : Seg :=
  [(other i, oLook (other i) κ p x), (other i, .bw), (i, .em), (i, oLook i κ x ℓ),
   (other i, .ew), (other i, .bm D), (other i, .em), (i, .bw), (i, .ew), (i, .bm m)]

lemma elseFlip_ok (i : Fin 2) (κ nZ nX : Colour) (a ℓ x p D m dZ dX lX : ℝ) (hal : a ≠ ℓ)
    (hxl : x ≠ ℓ) (hpx : p ≠ x) (hmin : min a ℓ ≤ p) (hmax : p ≤ max a ℓ)
    (hn : ncU A κ (co (other i) p x) = !κ)
    (hD : x + (p - x) * lamU A κ (co (other i) p x) = D)
    (hn' : ncU A κ (co i x ℓ) = !κ) (hm : ℓ + (x - ℓ) * lamU A κ (co i x ℓ) = m)
    (hml : m ≠ ℓ) :
    SegOK δ A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
        (elseFlip i κ x ℓ p D m) ∧
      segEnd A (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
          (elseFlip i κ x ℓ p D m) =
        cfg2 i ⟨ℓ, !κ, .em, !κ, m, m⟩ ⟨D, !κ, .look, !κ, D, D⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have hla : ℓ ≠ a := hal.symm
  simp only [segsimp, elseFlip, hxl, hlx, hla, hpx, hmin, hmax, hn, hD, hn', hm, hml]

lemma frames_elseFlip (i : Fin 2) (κ : Colour) (x ℓ p D m : ℝ) :
    ∀ e ∈ elseFlip i κ x ℓ p D m, FixedFrame sg e := by
  simp [elseFlip, FixedFrame, oLook]

/-! ## Segments around a robot frozen with a pending stay

At a bad pair the adversary freezes one robot inside a flipping write window in
which it owes no move. Below, robot `i` is frozen at `u`, leaving colour `t`;
the other robot is idle at `w` and already has the colour `!t`. -/

/-- From both robots idle with colour `κ` at an entry that flips in place: both
Look, robot `j` completes its cycle, and the other robot stays frozen. -/
def idleFreeze (j : Fin 2) (κ : Colour) (x ℓ : ℝ) : Seg :=
  [(j, oLook j κ ℓ x), (j, .bw), (other j, oLook (other j) κ x ℓ), (other j, .bw), (j, .ew),
   (j, .bm x), (j, .em)]

lemma idleFreeze_ok (j : Fin 2) (κ nX nZ : Colour) (x ℓ dX lX dZ lZ : ℝ) (hxl : x ≠ ℓ)
    (hn : ncU A κ (co j ℓ x) = !κ) (hl : lamU A κ (co j ℓ x) = 0)
    (hn' : ncU A κ (co (other j) x ℓ) = !κ) (hl' : lamU A κ (co (other j) x ℓ) = 0) :
    SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
        (idleFreeze j κ x ℓ) ∧
      segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩)
          (idleFreeze j κ x ℓ) =
        cfg2 j ⟨x, !κ, .look, !κ, x, x⟩ ⟨ℓ, κ, .ew, !κ, ℓ, lZ⟩ := by
  have hlx : ℓ ≠ x := hxl.symm
  have h1 : x + (ℓ - x) * 0 = x := by ring
  have h2 : ℓ + (x - ℓ) * 0 = ℓ := by ring
  simp only [segsimp, idleFreeze, hxl, hlx, hn, hl, hn', hl', h1, h2]

lemma frames_idleFreeze (j : Fin 2) (κ : Colour) (x ℓ : ℝ) :
    ∀ e ∈ idleFreeze j κ x ℓ, FixedFrame sg e := by
  simp [idleFreeze, FixedFrame, oLook]

/-- The idle robot heads for the midpoint `m`, flipping to `t`; it lands, reads
the old colour of the frozen robot, flips again and takes off for `m₂`; the
frozen robot completes its stay. -/
def stayHalf (i : Fin 2) (t : Colour) (u w m m₂ : ℝ) : Seg :=
  [(other i, oLook (other i) (!t) u w), (other i, .bw), (other i, .ew), (other i, .bm m),
   (other i, .em), (other i, oLook (other i) t u m), (other i, .bw), (other i, .ew),
   (other i, .bm m₂), (i, .ew), (i, .bm u), (i, .em)]

lemma stayHalf_ok (i : Fin 2) (t nA : Colour) (u w m m₂ lF dA lA : ℝ) (huw : u ≠ w)
    (hum : u ≠ m) (hn : ncU A (!t) (co (other i) u w) = t)
    (hm : w + (u - w) * lamU A (!t) (co (other i) u w) = m)
    (hn2 : ncU A t (co (other i) u m) = !t)
    (hm2 : m + (u - m) * lamU A t (co (other i) u m) = m₂) :
    SegOK δ A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩)
        (stayHalf i t u w m m₂) ∧
      segEnd A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩)
          (stayHalf i t u w m m₂) =
        cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, !t, .em, !t, m₂, m₂⟩ := by
  simp only [segsimp, stayHalf, huw, hum, hn, hm, hn2, hm2]

lemma frames_stayHalf (i : Fin 2) (t : Colour) (u w m m₂ : ℝ) :
    ∀ e ∈ stayHalf i t u w m m₂, FixedFrame sg e := by
  simp [stayHalf, FixedFrame, oLook]

/-- The idle robot heads for the midpoint `m`, lands, reads the old colour of
the frozen robot and enters a write window with destination `D`; the frozen
robot completes its stay. -/
def stayNext (i : Fin 2) (t : Colour) (u w m : ℝ) : Seg :=
  [(other i, oLook (other i) (!t) u w), (other i, .bw), (other i, .ew), (other i, .bm m),
   (other i, .em), (other i, oLook (other i) t u m), (other i, .bw), (i, .ew), (i, .bm u),
   (i, .em)]

lemma stayNext_ok (i : Fin 2) (t nA : Colour) (u w m D lF dA lA : ℝ) (huw : u ≠ w)
    (hum : u ≠ m) (hn : ncU A (!t) (co (other i) u w) = t)
    (hm : w + (u - w) * lamU A (!t) (co (other i) u w) = m)
    (hn2 : ncU A t (co (other i) u m) = !t)
    (hD : m + (u - m) * lamU A t (co (other i) u m) = D) :
    SegOK δ A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩) (stayNext i t u w m) ∧
      segEnd A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩) (stayNext i t u w m) =
        cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, D, m⟩ := by
  simp only [segsimp, stayNext, huw, hum, hn, hm, hn2, hD]

lemma frames_stayNext (i : Fin 2) (t : Colour) (u w m : ℝ) :
    ∀ e ∈ stayNext i t u w m, FixedFrame sg e := by
  simp [stayNext, FixedFrame, oLook]

/-- A robot frozen with a pending stay completes it. -/
def release (j : Fin 2) (m : ℝ) : Seg := [(j, .ew), (j, .bm m), (j, .em)]

lemma release_ok (j : Fin 2) (c nZ : Colour) (m u lA dZ lZ : ℝ) (hmu : m ≠ u) :
    SegOK δ A (cfg2 j ⟨m, c, .ew, !c, m, lA⟩ ⟨u, !c, .look, nZ, dZ, lZ⟩) (release j m) ∧
      segEnd A (cfg2 j ⟨m, c, .ew, !c, m, lA⟩ ⟨u, !c, .look, nZ, dZ, lZ⟩) (release j m) =
        cfg2 j ⟨m, !c, .look, !c, m, m⟩ ⟨u, !c, .look, nZ, dZ, lZ⟩ := by
  simp only [segsimp, release, hmu]

/-- After `stayNext` with a reach: the other robot takes off for `u`; robot `i`,
idle at `u`, sees it in flight at `q`, at an entry that keeps the colour, and
takes off for `D` once the other robot has landed. -/
def reachEscape (i : Fin 2) (t : Colour) (u q D : ℝ) : Seg :=
  [(other i, .ew), (other i, .bm u), (i, oLook i (!t) q u), (other i, .em), (i, .bw), (i, .ew),
   (i, .bm D)]

lemma reachEscape_ok (i : Fin 2) (t : Colour) (u m q D : ℝ) (hum : u ≠ m) (hqu : q ≠ u)
    (hmin : min m u ≤ q) (hmax : q ≤ max m u) (hk : ncU A (!t) (co i q u) = !t)
    (hD : u + (q - u) * lamU A (!t) (co i q u) = D) (hDu : D ≠ u) :
    SegOK δ A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩) (reachEscape i t u q D) ∧
      segEnd A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩) (reachEscape i t u q D) =
        cfg2 i ⟨u, !t, .em, !t, D, D⟩ ⟨u, !t, .look, !t, u, u⟩ := by
  simp only [segsimp, reachEscape, hum, hqu, hmin, hmax, hk, hD, hDu]

lemma frames_reachEscape (i : Fin 2) (t : Colour) (u q D : ℝ) :
    ∀ e ∈ reachEscape i t u q D, FixedFrame sg e := by
  simp [reachEscape, FixedFrame, oLook]

/-- After `stayNext` with a reach: robot `i` flips and moves to `q`, reads the
old colour of the other robot and flips back in place; then the other robot
takes off for `u`, over `q`. -/
def reachHalfToggle (i : Fin 2) (t : Colour) (u m q : ℝ) : Seg :=
  [(i, oLook i (!t) m u), (i, .bw), (i, .ew), (i, .bm q), (i, .em), (i, oLook i t m q),
   (i, .bw), (i, .ew), (i, .bm q), (i, .em), (other i, .ew), (other i, .bm u)]

lemma reachHalfToggle_ok (i : Fin 2) (t : Colour) (u m q : ℝ) (hum : u ≠ m) (hqm : q ≠ m)
    (hn : ncU A (!t) (co i m u) = t) (hq : u + (m - u) * lamU A (!t) (co i m u) = q)
    (hn2 : ncU A t (co i m q) = !t) (hl2 : lamU A t (co i m q) = 0) :
    SegOK δ A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩)
        (reachHalfToggle i t u m q) ∧
      segEnd A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩)
          (reachHalfToggle i t u m q) =
        cfg2 i ⟨q, !t, .look, !t, q, q⟩ ⟨m, !t, .em, !t, u, u⟩ := by
  have hmu : m ≠ u := hum.symm
  have hmq : m ≠ q := hqm.symm
  have h0 : q + (m - q) * 0 = q := by ring
  simp only [segsimp, reachHalfToggle, hum, hmu, hqm, hmq, hn, hq, hn2, hl2, h0]

lemma frames_reachHalfToggle (i : Fin 2) (t : Colour) (u m q : ℝ) :
    ∀ e ∈ reachHalfToggle i t u m q, FixedFrame sg e := by
  simp [reachHalfToggle, FixedFrame, oLook]

/-- After `stayNext` with a reach: robot `i` flips and moves to `q`, reads the
old colour of the other robot and enters a flipping window with destination
`D`; both robots take off, and the other one lands on `u`. -/
def reachHalfMove (i : Fin 2) (t : Colour) (u m q D : ℝ) : Seg :=
  [(i, oLook i (!t) m u), (i, .bw), (i, .ew), (i, .bm q), (i, .em), (i, oLook i t m q),
   (i, .bw), (other i, .ew), (other i, .bm u), (i, .ew), (i, .bm D), (other i, .em)]

lemma reachHalfMove_ok (i : Fin 2) (t : Colour) (u m q D : ℝ) (hum : u ≠ m) (hqm : q ≠ m)
    (hqu : q ≠ u) (hn : ncU A (!t) (co i m u) = t)
    (hq : u + (m - u) * lamU A (!t) (co i m u) = q)
    (hn2 : ncU A t (co i m q) = !t) (hD : q + (m - q) * lamU A t (co i m q) = D) :
    SegOK δ A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩)
        (reachHalfMove i t u m q D) ∧
      segEnd A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩)
          (reachHalfMove i t u m q D) =
        cfg2 i ⟨q, !t, .em, !t, D, D⟩ ⟨u, !t, .look, !t, u, u⟩ := by
  have hmu : m ≠ u := hum.symm
  have hmq : m ≠ q := hqm.symm
  simp only [segsimp, reachHalfMove, hum, hmu, hqm, hmq, hqu, hn, hq, hn2, hD]

lemma frames_reachHalfMove (i : Fin 2) (t : Colour) (u m q D : ℝ) :
    ∀ e ∈ reachHalfMove i t u m q D, FixedFrame sg e := by
  simp [reachHalfMove, FixedFrame, oLook]

/-- After `stayNext` with a reach: robot `i` flips in place, reads the old
colour of the other robot, and the two robots swap places with one colour. -/
def reachToggle (i : Fin 2) (t : Colour) (u m : ℝ) : Seg :=
  [(i, oLook i (!t) m u), (i, .bw), (i, .ew), (i, .bm u), (i, .em), (i, oLook i t m u),
   (i, .bw), (other i, .ew), (other i, .bm u), (other i, .em), (i, .ew), (i, .bm m)]

lemma reachToggle_ok (i : Fin 2) (t : Colour) (u m : ℝ) (hum : u ≠ m)
    (hn : ncU A (!t) (co i m u) = t) (hl : lamU A (!t) (co i m u) = 0)
    (hn2 : ncU A t (co i m u) = !t) (hl2 : lamU A t (co i m u) = 1) :
    SegOK δ A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩) (reachToggle i t u m) ∧
      segEnd A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩) (reachToggle i t u m) =
        cfg2 i ⟨u, !t, .em, !t, m, m⟩ ⟨u, !t, .look, !t, u, u⟩ := by
  have hmu : m ≠ u := hum.symm
  have h0 : u + (m - u) * 0 = u := by ring
  have h1 : u + (m - u) * 1 = m := by ring
  simp only [segsimp, reachToggle, hum, hmu, hn, hl, hn2, hl2, h0, h1]

lemma frames_reachToggle (i : Fin 2) (t : Colour) (u m : ℝ) :
    ∀ e ∈ reachToggle i t u m, FixedFrame sg e := by
  simp [reachToggle, FixedFrame, oLook]

/-- The escape. The frozen robot completes its stay; both robots flip and head
for the midpoint `m`. The first to land sees the other in flight at `q`, at an
entry that keeps the colour, and takes off for `D` once the other has landed. -/
def stayEscape (i : Fin 2) (t : Colour) (u w m q D : ℝ) : Seg :=
  [(i, .ew), (i, .bm u), (i, .em), (other i, oLook (other i) (!t) u w), (other i, .bw),
   (i, oLook i (!t) w u), (i, .bw), (other i, .ew), (other i, .bm m), (other i, .em), (i, .ew),
   (i, .bm m), (other i, oLook (other i) t q m), (i, .em), (other i, .bw), (other i, .ew),
   (other i, .bm D)]

lemma stayEscape_ok (i : Fin 2) (t nA : Colour) (u w m q D lF dA lA : ℝ) (huw : u ≠ w)
    (hum : u ≠ m) (hn : ncU A (!t) (co (other i) u w) = t)
    (hm : w + (u - w) * lamU A (!t) (co (other i) u w) = m)
    (hn' : ncU A (!t) (co i w u) = t) (hm' : u + (w - u) * lamU A (!t) (co i w u) = m)
    (hqm : q ≠ m) (hmin : min u m ≤ q) (hmax : q ≤ max u m)
    (hk : ncU A t (co (other i) q m) = t)
    (hD : m + (q - m) * lamU A t (co (other i) q m) = D) (hDm : D ≠ m) :
    SegOK δ A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩)
        (stayEscape i t u w m q D) ∧
      segEnd A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩)
          (stayEscape i t u w m q D) =
        cfg2 i ⟨m, t, .look, t, m, m⟩ ⟨m, t, .em, t, D, D⟩ := by
  have hwu : w ≠ u := huw.symm
  have hmu : m ≠ u := hum.symm
  simp only [segsimp, stayEscape, huw, hwu, hum, hmu, hn, hm, hn', hm', hqm, hmin, hmax, hk, hD,
    hDm]

lemma frames_stayEscape (i : Fin 2) (t : Colour) (u w m q D : ℝ) :
    ∀ e ∈ stayEscape i t u w m q D, FixedFrame sg e := by
  simp [stayEscape, FixedFrame, oLook]

/-! ## The invariant -/

/-- Below `ε`, on both sides: the three moves; no entry keeps the colour and
stays; at no coordinate do both colours stay. -/
structure ThreeZone (A : Algorithm) (ε : ℝ) : Prop where
  move : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1
  keep : ∀ κ y, y ≠ 0 → |y| ≤ ε → ncU A κ y = κ → lamU A κ y ≠ 0
  stay : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 → lamU A (!κ) y ≠ 0

/-- A bad pair at `y`: colour `t` flips in place, and the other colour flips and
heads for the midpoint. -/
def BadPair (A : Algorithm) (t : Colour) (y : ℝ) : Prop :=
  ncU A t y = !t ∧ lamU A t y = 0 ∧ ncU A (!t) y = t ∧ lamU A (!t) y = 1 / 2

/-- A trap at `y`: a bad pair at `y`; at `y / 2` both colours reach the other
robot; and both colours flip at every coordinate between `0` and `y / 2`
(included). -/
def Trap (A : Algorithm) (t : Colour) (y : ℝ) : Prop :=
  BadPair A t y ∧ lamU A t (y / 2) = 1 ∧ lamU A (!t) (y / 2) = 1 ∧
    FlipRay A t (y / 2) ∧ FlipRay A (!t) (y / 2)

/-- The flight invariant: robot `i` in flight from `a` to `ℓ ≠ a`, the other
robot idle at `x ≠ ℓ`, both with one colour; all three points within a box of
width `ε`. -/
def Flight (ε : ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (a ℓ x : ℝ) (κ nZ nX : Colour) (dZ dX lX lo hi : ℝ),
    c = cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩ ∧ a ≠ ℓ ∧ x ≠ ℓ ∧
    hi - lo ≤ ε ∧ (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ ℓ ∧ ℓ ≤ hi) ∧ (lo ≤ x ∧ x ≤ hi)

/-- The stay invariant: robot `i` frozen at `u` inside a flipping write window,
leaving colour `t` and owing no move; the other robot idle at `w` with the
colour `!t`; and they see each other at a bad pair. -/
def Stay (A : Algorithm) (ε : ℝ) (i : Fin 2) (c : Config) : Prop :=
  ∃ (u w : ℝ) (t nA : Colour) (lF dA lA lo hi : ℝ),
    c = cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩ ∧ u ≠ w ∧
    hi - lo ≤ ε ∧ (lo ≤ u ∧ u ≤ hi) ∧ (lo ≤ w ∧ w ≤ hi) ∧ BadPair A t (co (other i) u w)

/-- The invariant of the adversary. -/
def FlightOrStay (A : Algorithm) (ε : ℝ) (c : Config) : Prop :=
  ∃ i, Flight ε i c ∨ Stay A ε i c

/-- A segment has infinitely many points: one of them avoids four given values. -/
lemma exists_point {a ℓ : ℝ} (h : a ≠ ℓ) (u v w : ℝ) :
    ∃ p, min a ℓ ≤ p ∧ p ≤ max a ℓ ∧ p ≠ ℓ ∧ p ≠ u ∧ p ≠ v ∧ p ≠ w := by
  have hinf : (Set.Icc (min a ℓ) (max a ℓ)).Infinite := Set.Icc_infinite (min_lt_max.mpr h)
  obtain ⟨p, hp, hnp⟩ := hinf.exists_notMem_finset {ℓ, u, v, w}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
  exact ⟨p, hp.1, hp.2, hnp.1, hnp.2.1, hnp.2.2.1, hnp.2.2.2⟩

lemma eq_other_of_ne {r i : Fin 2} (h : r ≠ i) : r = other i := by
  fin_cases r <;> fin_cases i <;> simp_all [other]

lemma frames_append {l₁ l₂ : Seg} (h₁ : ∀ e ∈ l₁, FixedFrame sg e)
    (h₂ : ∀ e ∈ l₂, FixedFrame sg e) : ∀ e ∈ l₁ ++ l₂, FixedFrame sg e := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h₁ e h
  · exact h₂ e h

/-- From both robots idle with colour `κ`, robot `j` at `x` and the other at
`ℓ`: unless the entry flips and heads for the midpoint, the adversary reaches
its invariant. Either `j` completes a cycle on the way, or `j` is the robot in
flight at the end. -/
lemma idle_step {ε : ℝ} (hz : ThreeZone A ε) (j : Fin 2) (κ nX nZ : Colour)
    (x ℓ dX lX dZ lZ lo hi : ℝ) (hxl : x ≠ ℓ) (hbox : hi - lo ≤ ε) (hx : lo ≤ x ∧ x ≤ hi)
    (hl : lo ≤ ℓ ∧ ℓ ≤ hi)
    (hFH : ¬ (ncU A κ (co j ℓ x) = !κ ∧ lamU A κ (co j ℓ x) = 1 / 2)) :
    ∃ l : Seg, SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) l ∧
      FlightOrStay A ε
        (segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) l) ∧
      ((j, Event.em) ∈ l ∨ Flight ε j
        (segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) l)) ∧
      ∀ e ∈ l, FixedFrame sg e := by
  have hlx : ℓ ≠ x := hxl.symm
  have hco : co (other j) x ℓ = co j ℓ x := co_other j x ℓ
  obtain ⟨y, hy⟩ : ∃ y, y = co j ℓ x := ⟨_, rfl⟩
  rw [← hy] at hFH
  rw [← hy] at hco
  have hy0 : y ≠ 0 := by rw [hy]; exact co_ne_zero j hlx
  have hyε : |y| ≤ ε := by rw [hy, abs_co]; exact box_dist hl hx hbox
  have hmid : lo ≤ x + (ℓ - x) * (1 / 2) ∧ x + (ℓ - x) * (1 / 2) ≤ hi :=
    box_combo hx hl (by norm_num) (by norm_num)
  have hxm : x ≠ x + (ℓ - x) * (1 / 2) := fun h => hxl (by linarith)
  have hlm : ℓ ≠ x + (ℓ - x) * (1 / 2) := fun h => hxl (by linarith)
  -- the three ways of starting a flight, for any colour
  have keepF : ∀ (c n1 n2 : Colour) (d1 l1 d2 l2 : ℝ), ncU A c y = c → lamU A c y = 1 / 2 →
      ∃ l : Seg, SegOK δ A (cfg2 j ⟨x, c, .look, n1, d1, l1⟩ ⟨ℓ, c, .look, n2, d2, l2⟩) l ∧
        Flight ε j (segEnd A (cfg2 j ⟨x, c, .look, n1, d1, l1⟩ ⟨ℓ, c, .look, n2, d2, l2⟩) l) ∧
        ∀ e ∈ l, FixedFrame sg e := by
    intro c n1 n2 d1 l1 d2 l2 hk hh
    obtain ⟨ok, hend⟩ := idleKeep_ok (δ := δ) (A := A) j c n1 n2 x ℓ (x + (ℓ - x) * (1 / 2))
      d1 l1 d2 l2 hxl (by rw [← hy]; exact hk) (by rw [← hy, hh])
    refine ⟨_, ok, ?_, frames_idleKeep j c x ℓ _⟩
    rw [hend]
    exact ⟨x, _, ℓ, c, c, n2, _, d2, l2, lo, hi, rfl, hxm, hlm, hbox, hx, hmid, hl⟩
  have hopF : ∀ (c n1 n2 : Colour) (d1 l1 d2 l2 : ℝ), ncU A c y = c → lamU A c y = 1 →
      ∃ l : Seg, SegOK δ A (cfg2 j ⟨x, c, .look, n1, d1, l1⟩ ⟨ℓ, c, .look, n2, d2, l2⟩) l ∧
        Flight ε (other j)
          (segEnd A (cfg2 j ⟨x, c, .look, n1, d1, l1⟩ ⟨ℓ, c, .look, n2, d2, l2⟩) l) ∧
        (j, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
    intro c n1 n2 d1 l1 d2 l2 hk h1
    obtain ⟨ok, hend⟩ := idleHop_ok (δ := δ) (A := A) j c n1 n2 x ℓ d1 l1 d2 l2 hxl
      (by rw [← hy]; exact hk) (by rw [← hy]; exact h1) (by rw [hco]; exact hk)
      (by rw [hco]; exact h1)
    refine ⟨_, ok, ?_, by simp [idleHop], frames_idleHop j c x ℓ⟩
    rw [hend, cfg2_swap]
    exact ⟨ℓ, x, ℓ, c, c, c, x, ℓ, ℓ, lo, hi, rfl, hlx, hlx, hbox, hl, hx, hl⟩
  have swapF : ∀ (c n1 n2 : Colour) (d1 l1 d2 l2 : ℝ), ncU A c y = !c → lamU A c y = 1 →
      ∃ l : Seg, SegOK δ A (cfg2 j ⟨x, c, .look, n1, d1, l1⟩ ⟨ℓ, c, .look, n2, d2, l2⟩) l ∧
        Flight ε (other j)
          (segEnd A (cfg2 j ⟨x, c, .look, n1, d1, l1⟩ ⟨ℓ, c, .look, n2, d2, l2⟩) l) ∧
        (j, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
    intro c n1 n2 d1 l1 d2 l2 hn h1
    obtain ⟨ok, hend⟩ := idleSwap_ok (δ := δ) (A := A) j c n1 n2 x ℓ d1 l1 d2 l2 hxl
      (by rw [← hy]; exact hn) (by rw [← hy]; exact h1) (by rw [hco]; exact hn)
      (by rw [hco]; exact h1)
    refine ⟨_, ok, ?_, by simp [idleSwap], frames_idleSwap j c x ℓ⟩
    rw [hend, cfg2_swap]
    exact ⟨ℓ, x, ℓ, !c, !c, !c, x, ℓ, ℓ, lo, hi, rfl, hlx, hlx, hbox, hl, hx, hl⟩
  by_cases hk : ncU A κ y = κ
  · rcases hz.move κ y hy0 hyε with h0 | hh | h1
    · exact absurd h0 (hz.keep κ y hy0 hyε hk)
    · obtain ⟨l, ok, hF, fr⟩ := keepF κ nX nZ dX lX dZ lZ hk hh
      exact ⟨l, ok, ⟨j, Or.inl hF⟩, Or.inr hF, fr⟩
    · obtain ⟨l, ok, hF, hem, fr⟩ := hopF κ nX nZ dX lX dZ lZ hk h1
      exact ⟨l, ok, ⟨_, Or.inl hF⟩, Or.inl hem, fr⟩
  · have hn : ncU A κ y = !κ := bool_eq_not_of_ne hk
    rcases hz.move κ y hy0 hyε with h0 | hh | h1
    · by_cases hbp : ncU A (!κ) y = κ ∧ lamU A (!κ) y = 1 / 2
      · -- a bad pair: the other robot stays frozen
        obtain ⟨ok, hend⟩ := idleFreeze_ok (δ := δ) (A := A) j κ nX nZ x ℓ dX lX dZ lZ hxl
          (by rw [← hy]; exact hn) (by rw [← hy]; exact h0) (by rw [hco]; exact hn)
          (by rw [hco]; exact h0)
        refine ⟨_, ok, ⟨other j, Or.inr ?_⟩, Or.inl (by simp [idleFreeze]),
          frames_idleFreeze j κ x ℓ⟩
        rw [hend, cfg2_swap]
        refine ⟨ℓ, x, κ, !κ, lZ, x, x, lo, hi, rfl, hlx, hbox, hl, hx, ?_⟩
        rw [other_other, ← hy]
        exact ⟨hn, h0, hbp.1, hbp.2⟩
      · -- both robots flip in place, and the other colour decides
        obtain ⟨ok1, end1⟩ := idleToggle_ok (δ := δ) (A := A) j κ nX nZ x ℓ dX lX dZ lZ hxl
          (by rw [← hy]; exact hn) (by rw [← hy]; exact h0) (by rw [hco]; exact hn)
          (by rw [hco]; exact h0)
        have hem : (j, Event.em) ∈ idleToggle j κ x ℓ := by simp [idleToggle]
        have hs := hz.stay κ y hy0 hyε h0
        have glue : ∀ (l2 : Seg) (i' : Fin 2),
            SegOK δ A (cfg2 j ⟨x, !κ, .look, !κ, x, x⟩ ⟨ℓ, !κ, .look, !κ, ℓ, ℓ⟩) l2 →
            Flight ε i'
              (segEnd A (cfg2 j ⟨x, !κ, .look, !κ, x, x⟩ ⟨ℓ, !κ, .look, !κ, ℓ, ℓ⟩) l2) →
            (∀ e ∈ l2, FixedFrame sg e) →
            ∃ l : Seg, SegOK δ A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) l ∧
              FlightOrStay A ε
                (segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) l) ∧
              ((j, Event.em) ∈ l ∨ Flight ε j
                (segEnd A (cfg2 j ⟨x, κ, .look, nX, dX, lX⟩ ⟨ℓ, κ, .look, nZ, dZ, lZ⟩) l)) ∧
              ∀ e ∈ l, FixedFrame sg e := by
          intro l2 i' ok2 hF fr2
          refine ⟨idleToggle j κ x ℓ ++ l2, ?_, ⟨i', Or.inl ?_⟩,
            Or.inl (List.mem_append_left _ hem), frames_append (frames_idleToggle j κ x ℓ) fr2⟩
          · rw [SegOK_append, end1]; exact ⟨ok1, ok2⟩
          · rw [segEnd_append, end1]; exact hF
        by_cases hk2 : ncU A (!κ) y = !κ
        · rcases hz.move (!κ) y hy0 hyε with g0 | gh | g1
          · exact absurd g0 hs
          · obtain ⟨l2, ok2, hF, fr2⟩ := keepF (!κ) (!κ) (!κ) x x ℓ ℓ hk2 gh
            exact glue l2 j ok2 hF fr2
          · obtain ⟨l2, ok2, hF, -, fr2⟩ := hopF (!κ) (!κ) (!κ) x x ℓ ℓ hk2 g1
            exact glue l2 _ ok2 hF fr2
        · have hn2 : ncU A (!κ) y = !(!κ) := bool_eq_not_of_ne hk2
          rcases hz.move (!κ) y hy0 hyε with g0 | gh | g1
          · exact absurd g0 hs
          · exact absurd ⟨by rw [hn2, Bool.not_not], gh⟩ hbp
          · obtain ⟨l2, ok2, hF, -, fr2⟩ := swapF (!κ) (!κ) (!κ) x x ℓ ℓ hn2 g1
            exact glue l2 _ ok2 hF fr2
    · exact absurd ⟨hn, hh⟩ hFH
    · obtain ⟨l, ok, hF, hem, fr⟩ := swapF κ nX nZ dX lX dZ lZ hn h1
      exact ⟨l, ok, ⟨_, Or.inl hF⟩, Or.inl hem, fr⟩

/-- One step from a flight. The robot in flight lands; either the other robot
completes a cycle too, or it is the robot in flight at the end. -/
lemma flight_step {ε : ℝ} (hz : ThreeZone A ε) (i : Fin 2) (c : Config) (hc : Flight ε i c) :
    ∃ l : Seg, SegOK δ A c l ∧ FlightOrStay A ε (segEnd A c l) ∧ (i, Event.em) ∈ l ∧
      ((other i, Event.em) ∈ l ∨ Flight ε (other i) (segEnd A c l)) ∧
      ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨a, ℓ, x, κ, nZ, nX, dZ, dX, lX, lo, hi, rfl, hal, hxl, hbox, ha, hl, hx⟩ := hc
  by_cases hFH : ncU A κ (co (other i) ℓ x) = !κ ∧ lamU A κ (co (other i) ℓ x) = 1 / 2
  · -- the idle robot reads the flying one elsewhere on its path
    obtain ⟨hn, hh⟩ := hFH
    obtain ⟨p, hpmin, hpmax, hpl, hpx, hp2, hpm⟩ := exists_point hal x (2 * ℓ - x) ((x + ℓ) / 2)
    have hp : lo ≤ p ∧ p ≤ hi :=
      ⟨le_trans (le_min ha.1 hl.1) hpmin, le_trans hpmax (max_le ha.2 hl.2)⟩
    have hy0 : co (other i) p x ≠ 0 := co_ne_zero _ hpx
    have hyε : |co (other i) p x| ≤ ε := by rw [abs_co]; exact box_dist hp hx hbox
    have hl01 : 0 ≤ lamU A κ (co (other i) p x) ∧ lamU A κ (co (other i) p x) ≤ 1 := by
      rcases hz.move κ _ hy0 hyε with h | h | h <;> rw [h] <;> norm_num
    have hD := box_combo hx hp hl01.1 hl01.2
    have hpx' : p - x ≠ 0 := sub_ne_zero.mpr hpx
    by_cases hkp : ncU A κ (co (other i) p x) = κ
    · have hne0 := hz.keep κ _ hy0 hyε hkp
      obtain ⟨ok, hend⟩ := elseKeep_ok (δ := δ) (A := A) i κ nZ nX a ℓ x p
        (x + (p - x) * lamU A κ (co (other i) p x)) dZ dX lX hal hxl hpx hpmin hpmax hkp rfl
      have hF : Flight ε (other i) (segEnd A
          (cfg2 i ⟨a, κ, .em, nZ, dZ, ℓ⟩ ⟨x, κ, .look, nX, dX, lX⟩)
          (elseKeep i κ x p (x + (p - x) * lamU A κ (co (other i) p x)))) := by
        rw [hend, cfg2_swap]
        refine ⟨x, _, ℓ, κ, κ, nZ, _, dZ, ℓ, lo, hi, rfl, ?_, ?_, hbox, hx, hD, hl⟩
        · intro h
          have h3 : (p - x) * lamU A κ (co (other i) p x) = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h | h
          · exact hpx' h
          · exact hne0 h
        · intro h
          rcases hz.move κ _ hy0 hyε with g | g | g
          · exact hne0 g
          · rw [g] at h
            exact hp2 (by linarith)
          · rw [g] at h
            exact hpl (by linarith)
      exact ⟨_, ok, ⟨_, Or.inl hF⟩, by simp [elseKeep], Or.inr hF, frames_elseKeep i κ x p _⟩
    · have hnp : ncU A κ (co (other i) p x) = !κ := bool_eq_not_of_ne hkp
      have hco : co i x ℓ = co (other i) ℓ x := (co_other i ℓ x).symm
      have hml : ℓ + (x - ℓ) * (1 / 2) ≠ ℓ := fun h => hxl (by linarith)
      obtain ⟨ok, hend⟩ := elseFlip_ok (δ := δ) (A := A) i κ nZ nX a ℓ x p
        (x + (p - x) * lamU A κ (co (other i) p x)) (ℓ + (x - ℓ) * (1 / 2)) dZ dX lX hal hxl hpx
        hpmin hpmax hnp rfl (by rw [hco]; exact hn) (by rw [hco, hh]) hml
      refine ⟨_, ok, ⟨i, Or.inl ?_⟩, by simp [elseFlip], Or.inl (by simp [elseFlip]),
        frames_elseFlip i κ x ℓ p _ _⟩
      rw [hend]
      refine ⟨ℓ, _, _, !κ, !κ, !κ, _, _, _, lo, hi, rfl, hml.symm, ?_, hbox, hl,
        box_combo hl hx (by norm_num) (by norm_num), hD⟩
      intro h
      rcases hz.move κ _ hy0 hyε with g | g | g
      · rw [g] at h
        exact hxl (by linarith)
      · rw [g] at h
        exact hpl (by linarith)
      · rw [g] at h
        exact hpm (by linarith)
  · -- the flying robot lands, and the adversary goes on from both robots idle
    obtain ⟨ok0, end0⟩ := land_ok (δ := δ) (A := A) i κ nZ nX a ℓ x dZ dX lX hxl
    replace end0 := end0.trans (cfg2_swap i _ _)
    obtain ⟨l, ok, hF, halt, fr⟩ := idle_step (δ := δ) hz (other i) κ nX nZ x ℓ dX lX dZ ℓ
      lo hi hxl hbox hx hl hFH
    refine ⟨[(i, .em)] ++ l, ?_, ?_, List.mem_append_left _ (by simp), ?_, ?_⟩
    · rw [SegOK_append, end0]; exact ⟨ok0, ok⟩
    · rw [segEnd_append, end0]; exact hF
    · rw [segEnd_append, end0]
      rcases halt with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h
    · refine frames_append (fun e he => ?_) fr
      simp only [List.mem_singleton] at he
      subst he
      trivial

/-- One step from a robot frozen with a pending stay, at a bad pair that is not
a trap: both robots complete a cycle, and the invariant holds again. The idle
robot heads for the midpoint and reads the frozen robot again from there. What
it does next depends on the entries of the two colours at half the distance. -/
lemma stay_step {ε : ℝ} (hz : ThreeZone A ε)
    (htrap : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) (i : Fin 2) (c : Config)
    (hc : Stay A ε i c) :
    ∃ l : Seg, SegOK δ A c l ∧ FlightOrStay A ε (segEnd A c l) ∧ (i, Event.em) ∈ l ∧
      (other i, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨u, w, t, nA, lF, dA, lA, lo, hi, rfl, huw, hbox, hu, hw, hnt, hlt, hnh, hlh⟩ := hc
  obtain ⟨m, hm⟩ : ∃ m, m = w + (u - w) * (1 / 2) := ⟨_, rfl⟩
  have hmbox : lo ≤ m ∧ m ≤ hi := by
    rw [hm]; exact box_combo hw hu (by norm_num) (by norm_num)
  have hum : u ≠ m := by
    rw [hm]; intro h; exact huw (by linarith)
  have hy0 : co (other i) u w ≠ 0 := co_ne_zero _ huw
  have hyε : |co (other i) u w| ≤ ε := by rw [abs_co]; exact box_dist hu hw hbox
  have hy2 : co (other i) u m = co (other i) u w / 2 := by
    rw [hm]; simp only [co]; ring
  have hy20 : co (other i) u m ≠ 0 := co_ne_zero _ hum
  have hy2ε : |co (other i) u m| ≤ ε := by rw [abs_co]; exact box_dist hu hmbox hbox
  have hmA : w + (u - w) * lamU A (!t) (co (other i) u w) = m := by rw [hlh, hm]
  have hcoF2 : co i m u = co (other i) u m := (co_other i u m).symm
  by_cases hesc : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ncU A t (θ * co (other i) u m) = t
  · -- the escape
    obtain ⟨θ, hθ0, hθ1, hk⟩ := hesc
    obtain ⟨q, hq⟩ : ∃ q, q = m + (u - m) * θ := ⟨_, rfl⟩
    have hqco : co (other i) q m = θ * co (other i) u m := by
      rw [hq]; simp only [co]; ring
    have hqm : q ≠ m := by
      rw [hq]; intro h
      have h3 : (u - m) * θ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hum (sub_eq_zero.1 h)
      · exact hθ0.ne' h
    have hqbox : lo ≤ q ∧ q ≤ hi := by rw [hq]; exact box_combo hmbox hu hθ0.le hθ1
    have hbetw := between u m θ hθ0.le hθ1
    have hyq0 : co (other i) q m ≠ 0 := co_ne_zero _ hqm
    have hyqε : |co (other i) q m| ≤ ε := by rw [abs_co]; exact box_dist hqbox hmbox hbox
    rw [← hqco] at hk
    have hne0 := hz.keep t _ hyq0 hyqε hk
    have hl01 : 0 ≤ lamU A t (co (other i) q m) ∧ lamU A t (co (other i) q m) ≤ 1 := by
      rcases hz.move t _ hyq0 hyqε with h | h | h <;> rw [h] <;> norm_num
    have hDm : m + (q - m) * lamU A t (co (other i) q m) ≠ m := by
      intro h
      have h3 : (q - m) * lamU A t (co (other i) q m) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact hqm (sub_eq_zero.1 h)
      · exact hne0 h
    have hcoF : co i w u = co (other i) u w := (co_other i u w).symm
    obtain ⟨ok, hend⟩ := stayEscape_ok (δ := δ) (A := A) i t nA u w m q
      (m + (q - m) * lamU A t (co (other i) q m)) lF dA lA huw hum hnh hmA
      (by rw [hcoF]; exact hnh) (by rw [hcoF, hlh, hm]; ring) hqm (by rw [hq]; exact hbetw.1)
      (by rw [hq]; exact hbetw.2) hk rfl hDm
    refine ⟨_, ok, ⟨other i, Or.inl ?_⟩, by simp [stayEscape], by simp [stayEscape],
      frames_stayEscape i t u w m q _⟩
    rw [hend, cfg2_swap]
    exact ⟨m, _, m, t, t, t, _, m, m, lo, hi, rfl, hDm.symm, hDm.symm, hbox, hmbox,
      box_combo hmbox hqbox hl01.1 hl01.2, hmbox⟩
  · -- colour `t` flips all the way down
    push_neg at hesc
    have hray : FlipRay A t (co (other i) u w / 2) := by
      intro θ hθ0 hθ1
      rw [← hy2]
      exact hesc θ hθ0 hθ1
    have hn2 : ncU A t (co (other i) u m) = !t := by
      have h := hesc 1 one_pos le_rfl
      rw [one_mul] at h
      exact bool_eq_not_of_ne h
    rcases hz.move t _ hy20 hy2ε with h0 | hh | h1
    · -- it flips in place at half the distance: the relay goes on, or both are released
      obtain ⟨ok, hend⟩ := stayNext_ok (δ := δ) (A := A) i t nA u w m m lF dA lA huw hum hnh hmA
        hn2 (by rw [h0]; ring)
      have em1 : (i, Event.em) ∈ stayNext i t u w m := by simp [stayNext]
      have em2 : (other i, Event.em) ∈ stayNext i t u w m := by simp [stayNext]
      by_cases hbp : ncU A (!t) (co (other i) u m) = t ∧ lamU A (!t) (co (other i) u m) = 1 / 2
      · refine ⟨_, ok, ⟨other i, Or.inr ?_⟩, em1, em2, frames_stayNext i t u w m⟩
        rw [hend, cfg2_swap]
        refine ⟨m, u, t, !t, m, u, u, lo, hi, rfl, hum.symm, hbox, hmbox, hu, ?_⟩
        rw [other_other, hcoF2]
        exact ⟨hn2, h0, hbp.1, hbp.2⟩
      · have hend' := hend.trans (cfg2_swap i _ _)
        obtain ⟨ok2, end2⟩ := release_ok (δ := δ) (A := A) (other i) t (!t) m u m u u hum.symm
        obtain ⟨l3, ok3, inv3, -, fr3⟩ := idle_step (δ := δ) hz (other i) (!t) (!t) (!t) m u m m
          u u lo hi hum.symm hbox hmbox hu (by rw [Bool.not_not]; exact hbp)
        refine ⟨stayNext i t u w m ++ (release (other i) m ++ l3), ?_, ?_,
          List.mem_append_left _ em1, List.mem_append_left _ em2,
          frames_append (frames_stayNext i t u w m)
            (frames_append (by simp [release, FixedFrame]) fr3)⟩
        · rw [SegOK_append, hend', SegOK_append, end2]; exact ⟨ok, ok2, ok3⟩
        · rw [segEnd_append, hend', segEnd_append, end2]; exact inv3
    · -- it flips and halves at half the distance
      have hm2 : u ≠ m + (u - m) * (1 / 2) := fun h => hum (by linarith)
      have hm3 : m ≠ m + (u - m) * (1 / 2) := fun h => hum (by linarith)
      obtain ⟨ok, hend⟩ := stayHalf_ok (δ := δ) (A := A) i t nA u w m (m + (u - m) * (1 / 2)) lF
        dA lA huw hum hnh hmA hn2 (by rw [hh])
      refine ⟨_, ok, ⟨other i, Or.inl ?_⟩, by simp [stayHalf], by simp [stayHalf],
        frames_stayHalf i t u w m _⟩
      rw [hend, cfg2_swap]
      exact ⟨m, _, u, !t, !t, !t, _, u, u, lo, hi, rfl, hm3, hm2, hbox, hmbox,
        box_combo hmbox hu (by norm_num) (by norm_num), hu⟩
    · -- it flips and reaches at half the distance: the other colour decides
      obtain ⟨ok, hend⟩ := stayNext_ok (δ := δ) (A := A) i t nA u w m u lF dA lA huw hum hnh hmA
        hn2 (by rw [h1]; ring)
      have em1 : (i, Event.em) ∈ stayNext i t u w m := by simp [stayNext]
      have em2 : (other i, Event.em) ∈ stayNext i t u w m := by simp [stayNext]
      have glue : ∀ (l2 : Seg) (i' : Fin 2),
          SegOK δ A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩) l2 →
          Flight ε i' (segEnd A (cfg2 i ⟨u, !t, .look, !t, u, u⟩ ⟨m, t, .ew, !t, u, m⟩) l2) →
          (∀ e ∈ l2, FixedFrame sg e) →
          ∃ l : Seg, SegOK δ A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩) l ∧
            FlightOrStay A ε
              (segEnd A (cfg2 i ⟨u, t, .ew, !t, u, lF⟩ ⟨w, !t, .look, nA, dA, lA⟩) l) ∧
            (i, Event.em) ∈ l ∧ (other i, Event.em) ∈ l ∧ ∀ e ∈ l, FixedFrame sg e := by
        intro l2 i' ok2 hF fr2
        refine ⟨stayNext i t u w m ++ l2, ?_, ⟨i', Or.inl ?_⟩, List.mem_append_left _ em1,
          List.mem_append_left _ em2, frames_append (frames_stayNext i t u w m) fr2⟩
        · rw [SegOK_append, hend]; exact ⟨ok, ok2⟩
        · rw [segEnd_append, hend]; exact hF
      have hflight : Flight ε i (cfg2 i ⟨u, !t, .em, !t, m, m⟩ ⟨u, !t, .look, !t, u, u⟩) :=
        ⟨u, m, u, !t, !t, !t, m, u, u, lo, hi, rfl, hum, hum, hbox, hu, hmbox, hu⟩
      have hsg : co (other i) u m = sg i * (m - u) := by
        simp only [co, sg_other]; ring
      by_cases hesc2 : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ncU A (!t) (θ * co (other i) u m) = !t
      · -- the other colour keeps somewhere below: the robot on `u` escapes
        obtain ⟨θ, hθ0, hθ1, hk⟩ := hesc2
        obtain ⟨q, hq⟩ : ∃ q, q = u + (m - u) * θ := ⟨_, rfl⟩
        have hqco : co i q u = θ * co (other i) u m := by
          rw [hq, hsg]; simp only [co]; ring
        have hqu : q ≠ u := by
          rw [hq]; intro h
          have h3 : (m - u) * θ = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h | h
          · exact hum (sub_eq_zero.1 h).symm
          · exact hθ0.ne' h
        have hqbox : lo ≤ q ∧ q ≤ hi := by rw [hq]; exact box_combo hu hmbox hθ0.le hθ1
        have hbetw := between m u θ hθ0.le hθ1
        have hyq0 : co i q u ≠ 0 := co_ne_zero _ hqu
        have hyqε : |co i q u| ≤ ε := by rw [abs_co]; exact box_dist hqbox hu hbox
        rw [← hqco] at hk
        have hne0 := hz.keep (!t) _ hyq0 hyqε hk
        have hl01 : 0 ≤ lamU A (!t) (co i q u) ∧ lamU A (!t) (co i q u) ≤ 1 := by
          rcases hz.move (!t) _ hyq0 hyqε with h | h | h <;> rw [h] <;> norm_num
        have hDu : u + (q - u) * lamU A (!t) (co i q u) ≠ u := by
          intro h
          have h3 : (q - u) * lamU A (!t) (co i q u) = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h | h
          · exact hqu (sub_eq_zero.1 h)
          · exact hne0 h
        obtain ⟨ok2, end2⟩ := reachEscape_ok (δ := δ) (A := A) i t u m q
          (u + (q - u) * lamU A (!t) (co i q u)) hum hqu (by rw [hq]; exact hbetw.1)
          (by rw [hq]; exact hbetw.2) hk rfl hDu
        refine glue _ i ok2 ?_ (frames_reachEscape i t u q _)
        rw [end2]
        exact ⟨u, _, u, !t, !t, !t, _, u, u, lo, hi, rfl, hDu.symm, hDu.symm, hbox, hu,
          box_combo hu hqbox hl01.1 hl01.2, hu⟩
      · -- both colours flip all the way down
        push_neg at hesc2
        have hray2 : FlipRay A (!t) (co (other i) u w / 2) := by
          intro θ hθ0 hθ1
          rw [← hy2]
          exact hesc2 θ hθ0 hθ1
        have hnh2 : ncU A (!t) (co (other i) u m) = t := by
          have h := hesc2 1 one_pos le_rfl
          rw [one_mul] at h
          have h' := bool_eq_not_of_ne h
          rwa [Bool.not_not] at h'
        rcases hz.move (!t) _ hy20 hy2ε with g0 | gh | g1
        · obtain ⟨ok2, end2⟩ := reachToggle_ok (δ := δ) (A := A) i t u m hum
            (by rw [hcoF2]; exact hnh2) (by rw [hcoF2]; exact g0) (by rw [hcoF2]; exact hn2)
            (by rw [hcoF2]; exact h1)
          refine glue _ i ok2 ?_ (frames_reachToggle i t u m)
          rw [end2]
          exact hflight
        · -- the other colour flips and halves: one more cycle, at a quarter of the distance
          obtain ⟨q, hq⟩ : ∃ q, q = u + (m - u) * (1 / 2) := ⟨_, rfl⟩
          have hqm : q ≠ m := by
            rw [hq]; intro h; exact hum (by linarith)
          have hqu : q ≠ u := by
            rw [hq]; intro h; exact hum (by linarith)
          have hqbox : lo ≤ q ∧ q ≤ hi := by
            rw [hq]; exact box_combo hu hmbox (by norm_num) (by norm_num)
          have hqco : co i m q = 1 / 2 * co (other i) u m := by
            rw [hq, hsg]; simp only [co]; ring
          have hy30 : co i m q ≠ 0 := co_ne_zero _ hqm.symm
          have hy3ε : |co i m q| ≤ ε := by rw [abs_co]; exact box_dist hmbox hqbox hbox
          have hn3 : ncU A t (co i m q) = !t := by
            have h := hesc (1 / 2) (by norm_num) (by norm_num)
            rw [← hqco] at h
            exact bool_eq_not_of_ne h
          have hqA : u + (m - u) * lamU A (!t) (co i m u) = q := by rw [hcoF2, gh, hq]
          rcases hz.move t _ hy30 hy3ε with k0 | kh | k1
          · obtain ⟨ok2, end2⟩ := reachHalfToggle_ok (δ := δ) (A := A) i t u m q hum hqm
              (by rw [hcoF2]; exact hnh2) hqA hn3 k0
            refine glue _ (other i) ok2 ?_ (frames_reachHalfToggle i t u m q)
            rw [end2, cfg2_swap]
            exact ⟨m, u, q, !t, !t, !t, u, q, q, lo, hi, rfl, hum.symm, hqu, hbox, hmbox, hu,
              hqbox⟩
          · obtain ⟨ok2, end2⟩ := reachHalfMove_ok (δ := δ) (A := A) i t u m q
              (q + (m - q) * (1 / 2)) hum hqm hqu (by rw [hcoF2]; exact hnh2) hqA hn3
              (by rw [kh])
            refine glue _ i ok2 ?_ (frames_reachHalfMove i t u m q _)
            rw [end2]
            refine ⟨q, _, u, !t, !t, !t, _, u, u, lo, hi, rfl, ?_, ?_, hbox, hqbox,
              box_combo hqbox hmbox (by norm_num) (by norm_num), hu⟩
            · intro h; exact hqm (by linarith)
            · rw [hq]; intro h; exact hum (by linarith)
          · obtain ⟨ok2, end2⟩ := reachHalfMove_ok (δ := δ) (A := A) i t u m q
              (q + (m - q) * 1) hum hqm hqu (by rw [hcoF2]; exact hnh2) hqA hn3 (by rw [k1])
            refine glue _ i ok2 ?_ (frames_reachHalfMove i t u m q _)
            rw [end2]
            refine ⟨q, _, u, !t, !t, !t, _, u, u, lo, hi, rfl, ?_, ?_, hbox, hqbox,
              box_combo hqbox hmbox (by norm_num) (by norm_num), hu⟩
            · intro h; exact hqm (by linarith)
            · intro h; exact hum (by linarith)
        · -- both colours reach at half the distance: the trap
          refine absurd ⟨⟨hnt, hlt, hnh, hlh⟩, ?_, ?_, hray, hray2⟩ (htrap t _ hy0 hyε)
          · rw [← hy2]; exact h1
          · rw [← hy2]; exact g1

/-- From the invariant, any prescribed robot completes a cycle and the invariant
holds again. -/
lemma flightOrStay_steps {ε : ℝ} (hz : ThreeZone A ε)
    (htrap : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) (c : Config) (hc : FlightOrStay A ε c)
    (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ FlightOrStay A ε (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ e ∈ l, FixedFrame sg e := by
  obtain ⟨i, hF | hS⟩ := hc
  · obtain ⟨l1, ok1, inv1, em1, alt, fr1⟩ := flight_step (δ := δ) hz i c hF
    by_cases hr : r = i
    · subst hr
      exact ⟨l1, ok1, inv1, em1, fr1⟩
    · have hro : r = other i := eq_other_of_ne hr
      subst hro
      rcases alt with hmem | hF2
      · exact ⟨l1, ok1, inv1, hmem, fr1⟩
      · obtain ⟨l2, ok2, inv2, em2, -, fr2⟩ := flight_step (δ := δ) hz (other i) _ hF2
        refine ⟨l1 ++ l2, (SegOK_append _ _ _).2 ⟨ok1, ok2⟩, ?_, List.mem_append_right _ em2,
          frames_append fr1 fr2⟩
        rw [segEnd_append]; exact inv2
  · obtain ⟨l, ok, inv, em1, em2, fr⟩ := stay_step (δ := δ) hz htrap i c hS
    by_cases hr : r = i
    · subst hr
      exact ⟨l, ok, inv, em1, fr⟩
    · have hro : r = other i := eq_other_of_ne hr
      subst hro
      exact ⟨l, ok, inv, em2, fr⟩

/-! ## The theorems -/

/-- **A solution needs a trap.** Suppose that, at every signed coordinate up to
`ε` on either side, a robot that reads its own colour stays, heads for the
midpoint or heads for the other robot, the choice and the next colour depending
in any way on the colour, the distance and the side. Suppose also that no such
coordinate carries a trap: a bad pair at `y`, with both colours reaching the
other robot at `y / 2` and flipping at every coordinate between `0` and
`y / 2`. Then the algorithm does not solve rendezvous, even when each robot
keeps its unit and its orientation. -/
theorem no_mirror_of_no_trap {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (htrap : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) :
    ¬ SolvesRendezvousMirror δ A := by
  by_cases hK0 : ∃ κ y, y ≠ 0 ∧ |y| ≤ ε ∧ ncU A κ y = κ ∧ lamU A κ y = 0
  · obtain ⟨κ, y, hy, -, hk, h0⟩ := hK0
    exact no_mirror_of_keep_stay hy hk h0
  by_cases hBS : ∃ y, y ≠ 0 ∧ |y| ≤ ε ∧ ∀ κ, lamU A κ y = 0
  · obtain ⟨y, hy, -, h⟩ := hBS
    exact no_mirror_of_both_stay hy h
  push_neg at hK0 hBS
  have hz : ThreeZone A ε := by
    refine ⟨hL, hK0, fun κ y hy hyε h0 h1 => ?_⟩
    obtain ⟨c, hc⟩ := hBS y hy hyε
    rcases Bool.eq_or_eq_not c κ with rfl | rfl
    · exact hc h0
    · exact hc h1
  by_cases hall : ∀ κ y, y ≠ 0 → |y| ≤ ε → ncU A κ y = !κ ∧ lamU A κ y = 1 / 2
  · -- every entry flips and heads for the midpoint: the relay of `OrientedRelay.lean`
    refine no_mirror_of_flip_move_zone hε (fun κ y hy hyε => ?_)
      (fun κ y hy hyε => Or.inl (hall κ y hy hyε).2)
    rw [(hall κ y hy hyε).1]
    cases κ <;> simp
  · push_neg at hall
    obtain ⟨κ, g, hg0, hgε, hne⟩ := hall
    have hbox : max 0 g - min 0 g ≤ ε := by
      rcases le_total 0 g with h | h
      · rw [max_eq_right h, min_eq_left h]
        rw [abs_of_nonneg h] at hgε
        linarith
      · rw [max_eq_left h, min_eq_right h]
        rw [abs_of_nonpos h] at hgε
        linarith
    have hFH : ¬ (ncU A κ (co 0 g 0) = !κ ∧ lamU A κ (co 0 g 0) = 1 / 2) := by
      rw [co_zero, sub_zero]
      exact fun h => hne h.1 h.2
    obtain ⟨pre, okp, inv, -, frp⟩ := idle_step (δ := δ) hz 0 κ κ κ 0 g 0 0 g g
      (min 0 g) (max 0 g) (Ne.symm hg0) hbox ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hFH
    exact not_mirror_of_steps (FlightOrStay A ε) (startGap κ g)
      (initial_startGap κ hg0) pre okp frp inv
      (fun c hc r => flightOrStay_steps hz htrap c hc r)

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_no_trap {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (htrap : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_no_trap hε hL htrap hs.mirror

/-- **A solution needs a bad pair.** With the three moves, an algorithm in which
no coordinate up to `ε` carries a bad pair (one colour flips in place while the
other flips and heads for the midpoint) does not solve rendezvous with fixed
frames. -/
theorem no_mirror_of_no_bad_pair {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (hpair : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ BadPair A t y) :
    ¬ SolvesRendezvousMirror δ A :=
  no_mirror_of_no_trap hε hL (fun t y hy hyε h => hpair t y hy hyε h.1)

/-- **Never stay.** If at every signed coordinate up to `ε` a robot that reads
its own colour heads for the midpoint or for the other robot, the algorithm
does not solve rendezvous with fixed frames, whatever it does with the colours:
the next colour and the choice between the two moves may depend in any way on
the colour, the distance and the side. -/
theorem no_mirror_of_never_stay {ε : ℝ} (hε : 0 < ε)
    (h : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousMirror δ A := by
  refine no_mirror_of_no_bad_pair hε (fun κ y hy hyε => Or.inr (h κ y hy hyε))
    (fun t y hy hyε hb => ?_)
  have h0 := hb.2.1
  rcases h t y hy hyε with g | g <;> rw [g] at h0 <;> norm_num at h0

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_never_stay {ε : ℝ} (hε : 0 < ε)
    (h : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_never_stay hε h hs.mirror

/-- **Three moves with fixed frames: a solution has traps near zero.** If the
same-colour moves are `Stay`, `ToHalf` and `ToOther` and the algorithm solves
rendezvous with fixed frames, then at arbitrarily small distances there is a
trap: a coordinate `y` at which one colour flips in place and the other flips
and heads for the midpoint, such that at `y / 2` both colours flip and reach
the other robot, and both colours flip at every coordinate between `0` and
`y / 2`. -/
theorem threeMoves_mirror_trap
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (hsolve : SolvesRendezvousMirror δ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ t y, y ≠ 0 ∧ |y| ≤ ε ∧ Trap A t y := by
  by_contra hcon
  push_neg at hcon
  exact no_mirror_of_no_trap hε (fun κ y hy _ => hL κ y hy) hcon hsolve

/-- **Three moves with fixed frames: a solution has a flip side.** If the
same-colour moves are `Stay`, `ToHalf` and `ToOther` and the algorithm solves
rendezvous with fixed frames, then on one side both colours flip at every small
enough coordinate. -/
theorem threeMoves_mirror_flip_side
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (hsolve : SolvesRendezvousMirror δ A) :
    ∃ σ η : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < η ∧ ∀ κ y, 0 < σ * y → |y| ≤ η → ncU A κ y ≠ κ := by
  obtain ⟨t, y, hy, -, -, -, -, hr1, hr2⟩ := threeMoves_mirror_trap hL hsolve 1 one_pos
  have hray : ∀ κ, FlipRay A κ (y / 2) := by
    intro κ
    rcases Bool.eq_or_eq_not κ t with rfl | rfl
    · exact hr1
    · exact hr2
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · refine ⟨-1, -y / 2, Or.inr rfl, by linarith, fun κ z hz hzη => ?_⟩
    have hz0 : z < 0 := by linarith
    have hy2 : y / 2 < 0 := by linarith
    have hmul : z / (y / 2) * (y / 2) = z := by field_simp
    have h := hray κ (z / (y / 2)) (div_pos_of_neg_of_neg hz0 hy2)
      (by rw [div_le_one_of_neg hy2]; rw [abs_of_neg hz0] at hzη; linarith)
    rwa [hmul] at h
  · refine ⟨1, y / 2, Or.inl rfl, by linarith, fun κ z hz hzη => ?_⟩
    have hz0 : 0 < z := by linarith
    have hy2 : 0 < y / 2 := by linarith
    have hmul : z / (y / 2) * (y / 2) = z := by field_simp
    have h := hray κ (z / (y / 2)) (div_pos hz0 hy2)
      (by rw [div_le_one hy2]; rw [abs_of_pos hz0] at hzη; exact hzη)
    rwa [hmul] at h

/-- **Moves that read the side only.** Suppose that the move of a robot that
reads its own colour (`Stay`, `ToHalf` or `ToOther`) depends on its colour and
on the side on which it sees the other robot, not on the distance. The next
colour may depend on the distance as well. Then the algorithm does not solve
rendezvous with fixed frames: a trap needs a colour that stays at `y` and
reaches at `y / 2`.

In particular this proves `no_mirror_of_side_only_threeMoves` again, without
the case analysis of `OrientedSide.lean`. -/
theorem no_mirror_of_side_only_moves
    (hside : ∀ κ y y', 0 < y * y' → lamU A κ y = lamU A κ y')
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousMirror δ A := by
  refine no_mirror_of_no_trap one_pos (fun κ y hy _ => hL κ y hy) (fun t y hy _ htr => ?_)
  obtain ⟨⟨-, h0, -, -⟩, h1, -⟩ := htr
  have hpos : 0 < y * (y / 2) := by
    have h2 := mul_self_pos.mpr hy
    nlinarith
  rw [hside t y (y / 2) hpos, h1] at h0
  norm_num at h0

/-- The same for every choice of fixed frames. -/
theorem no_fixedFrame_of_side_only_moves
    (hside : ∀ κ y y', 0 < y * y' → lamU A κ y = lamU A κ y')
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousFixedFrame δ A :=
  fun hs => no_mirror_of_side_only_moves hside hL hs.mirror

end

end RegularLights
