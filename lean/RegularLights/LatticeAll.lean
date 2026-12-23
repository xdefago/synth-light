import RegularLights.LatticeRelay
import RegularLights.Relay
import RegularLights.LengthsReach

/-!
# Fixed units: the dyadic lattice, every sequence of moves but one

`Lattice.lean`, `LatticeHalve.lean`, `LatticeCycles.lean`, `LatticeCycles4.lean`
and `LatticeRelay.lean` refute families of patterns of moves at the distances
`d / 2 ^ n`. This file refutes every sequence of the moves stay, midpoint and
other robot, with any next colours and whether or not it is periodic, except
those in which, from some scale on, both colours flip, one halves and the other
reaches, in turn (`no_rendezvous_of_lattice_three`). It follows that quantized
moves fail for every table by octaves (`no_rendezvous_of_quantized_octaves`):
in the excepted sequences no colour stays, and `LengthsReach.lean` applies.

## Passages

The adversary goes through two forms: both robots idle with one colour at
distance `d / 2 ^ t` (`Nd`), and one robot idle at distance `d / 2 ^ t` from the
other, which is frozen in its write window and owes a move of a given length
(`Fz`). `Go E I J` says that it leads from every configuration of `I` to `J`,
each robot of `E` completing a move. Seven passages do everything:

* `go_freeze`: one of two idle robots Looks and freezes;
* `go_half`, `go_stay`: one step of the idle robot next to the frozen one;
* `go_release`: the frozen robot completes its move;
* `go_swap`: the idle robot Looks and freezes, and the frozen one completes its
  move;
* `go_land`: the idle robot lands on the frozen one, reads it in flight at a
  distance that the adversary chooses, and freezes;
* `go_cross`: the idle robot stands where the frozen one is heading; it Looks,
  halves and freezes, the other lands on it and reads it in flight, at a distance
  that the adversary chooses, and freezes.

A walk next to a frozen robot never completes the frozen robot's move, so an
endless walk is not a fair execution: each loop below contains, for each robot, a
passage in which that robot completes a move (`no_of_loop`).

## The cases, when every entry flips and a colour halves at each scale

* Every walk ends. If from some scale on the walk of `!γ` from each scale where
  `γ` reaches ends with `γ`, and there are infinitely many such scales:
  `loop_one`. Otherwise each colour `γ` reaches at infinitely many scales from
  which the walk of `!γ` ends with `!γ`: `loop_two`.
* Some walk is endless (`Trk`). It stays at infinitely many scales: `loop_hit`.
  Otherwise it ends up halving at every scale, with alternating colours, and the
  other colour stays at infinitely many scales (`loop_offstay`), or halves and
  reaches at infinitely many scales each (`loop_both`), or always halves
  (`loop_halve`), or always reaches: the exception.

A scale where no colour halves loses on its own
(`no_rendezvous_of_stay_or_reach_at`), and so does an entry that keeps its colour
and stays or reaches (`no_rendezvous_of_keep_at`); entries that keep and halve at
infinitely many scales lose too (`no_rendezvous_of_keep_halve_nearby`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Moving between sets of configurations -/

/-- From every configuration of `I` the adversary reaches `J`, by unit Looks,
never gathered, and every robot of `E` completes a move on the way. -/
def Go (δ : ℝ) (A : Algorithm) (E : Fin 2 → Prop) (I J : Config → Prop) : Prop :=
  ∀ cf, I cf → ∃ l : Seg, SegOK δ A cf l ∧ J (segEnd A cf l) ∧ (∀ r, E r → (r, Event.em) ∈ l) ∧
    ∀ x ∈ l, UnitFrame (fun _ => 1) x

lemma Go.trans {E E' : Fin 2 → Prop} {I J K : Config → Prop} (h : Go δ A E I J)
    (h' : Go δ A E' J K) : Go δ A (fun r => E r ∨ E' r) I K := by
  intro cf hI
  obtain ⟨l, ok, hJ, em, fr⟩ := h cf hI
  obtain ⟨l', ok', hK, em', fr'⟩ := h' _ hJ
  refine ⟨l ++ l', (SegOK_append _ _ _).2 ⟨ok, ok'⟩, by rw [segEnd_append]; exact hK, ?_, ?_⟩
  · rintro r (hr | hr)
    · exact List.mem_append_left _ (em r hr)
    · exact List.mem_append_right _ (em' r hr)
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    exacts [fr x h, fr' x h]

lemma Go.mono {E E' : Fin 2 → Prop} {I J : Config → Prop} (h : Go δ A E I J)
    (hE : ∀ r, E' r → E r) : Go δ A E' I J := by
  intro cf hI
  obtain ⟨l, ok, hJ, em, fr⟩ := h cf hI
  exact ⟨l, ok, hJ, fun r hr => em r (hE r hr), fr⟩

lemma Go.refl (I : Config → Prop) : Go δ A (fun _ => False) I I :=
  fun _ hI => ⟨[], trivial, hI, fun _ h => h.elim, by simp⟩

/-- The abbreviation for a passage in which both robots complete a move. -/
abbrev GoB (δ : ℝ) (A : Algorithm) (I J : Config → Prop) : Prop := Go δ A (fun _ => True) I J

/-- The abbreviation for a passage with no claim on completed moves. -/
abbrev Go0 (δ : ℝ) (A : Algorithm) (I J : Config → Prop) : Prop := Go δ A (fun _ => False) I J

lemma Go.weak {E : Fin 2 → Prop} {I J : Config → Prop} (h : Go δ A E I J) : Go0 δ A I J :=
  h.mono fun _ h => h.elim

lemma eq_or_other (i r : Fin 2) : r = i ∨ r = other i := by
  fin_cases i <;> fin_cases r <;> decide

/-! ## The two forms -/

/-- Robot `i` is idle with colour `c` at distance `d / 2 ^ t` from the other robot,
which is frozen in its write window from `κ` to `!κ` and owes a move of signed
length `w`, positive towards robot `i`. -/
def Fz (d : ℝ) (i : Fin 2) (κ c : Colour) (t : ℕ) (w : ℝ) (cf : Config) : Prop :=
  ∃ (q u : ℝ) (n0 : Colour) (d0 l0 l1 : ℝ), |u| = 1 ∧
    cf = cfg2 i ⟨q + u * (d / 2 ^ t), c, .look, n0, d0, l0⟩ ⟨q, κ, .ew, !κ, q + u * w, l1⟩

/-- Both robots are idle with colour `c` at distance `d / 2 ^ t`. -/
def Nd (d : ℝ) (i : Fin 2) (c : Colour) (t : ℕ) (cf : Config) : Prop :=
  ∃ (q u : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), |u| = 1 ∧
    cf = cfg2 i ⟨q + u * (d / 2 ^ t), c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩

lemma Nd.swap {d : ℝ} {i : Fin 2} {c : Colour} {t : ℕ} {cf : Config} (h : Nd d i c t cf) :
    Nd d (other i) c t cf := by
  obtain ⟨q, u, n0, n1, d0, l0, d1, l1, hu, rfl⟩ := h
  refine ⟨q + u * (d / 2 ^ t), -u, n1, n0, d1, l1, d0, l0, by rwa [abs_neg], ?_⟩
  rw [cfg2_swap, show q + u * (d / 2 ^ t) + -u * (d / 2 ^ t) = q by ring]

lemma Nd.any {d : ℝ} {i : Fin 2} (j : Fin 2) {c : Colour} {t : ℕ} {cf : Config}
    (h : Nd d i c t cf) : Nd d j c t cf := by
  rcases eq_or_other i j with rfl | rfl
  exacts [h, h.swap]

/-- The length of the move `m` read at distance `d / 2 ^ f`. -/
def plen (d : ℝ) (m : Mv) (f : ℕ) : ℝ := d / 2 ^ f * lamOf m

lemma plen_S (d : ℝ) (f : ℕ) : plen d .S f = 0 := by simp [plen, lamOf]
lemma plen_H (d : ℝ) (f : ℕ) : plen d .H f = d / 2 ^ (f + 1) := by
  simp only [plen, lamOf]; rw [← half_pow]; ring
lemma plen_O (d : ℝ) (f : ℕ) : plen d .O f = d / 2 ^ f := by simp [plen, lamOf]

/-! ## The passages -/

section passages

variable {d : ℝ} {M : Colour → ℕ → Mv}

/-- One robot Looks and freezes. -/
lemma go_freeze (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (c : Colour) (n : ℕ) :
    Go0 δ A (Nd d i c n) (Fz d i c c n (plen d (M c n) n)) := by
  rintro cf ⟨q, u, n0, n1, d0, l0, d1, l1, hu, rfl⟩
  have X : 0 < d / 2 ^ n := by positivity
  have hpq : q + u * (d / 2 ^ n) ≠ q := lat_ne_self hu X.ne'
  have hx : |q + u * (d / 2 ^ n) - q| = d / 2 ^ n := by rw [abs_sub_comm]; exact lat_abs hu X.le
  have hn := (hP c n).1
  have hl := (hP c n).2
  have hdst : q + (q + u * (d / 2 ^ n) - q) * lamOf (M c n) = q + u * plen d (M c n) n := by
    unfold plen; ring
  refine ⟨[(other i, unitLook c (q + u * (d / 2 ^ n)) q), (other i, .bw)], ?_,
    ⟨q, u, n0, d0, l0, l1, hu, ?_⟩, fun _ h => h.elim, ?_⟩
  · simp only [segsimp, hpq, hx, hn, hl, hdst]
  · simp only [segsimp, hpq, hx, hn, hl, hdst]
  · simp [unitFrame_unitLook_iff, hpq]

/-- A step that halves, next to a frozen robot. -/
lemma go_half (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (κ : Colour) {c : Colour} {t : ℕ}
    (hm : M c t = .H) (w : ℝ) :
    Go δ A (fun r => r = i) (Fz d i κ c t w) (Fz d i κ (!c) (t + 1) w) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (X t).ne'
  have hpq' : q + u * (d / 2 ^ (t + 1)) ≠ q := lat_ne_self hu (X _).ne'
  have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu (X t).le
  have hn := (hP c t).1
  have hl : lamU A c (d / 2 ^ t) = 1 / 2 := by rw [(hP c t).2, hm]; rfl
  have hdst : q + u * (d / 2 ^ t) + (q - (q + u * (d / 2 ^ t))) * (1 / 2) =
      q + u * (d / 2 ^ (t + 1)) := by rw [← half_pow]; ring
  have hrc : c = κ ∨ c = !κ := by cases c <;> cases κ <;> simp
  refine ⟨cyc i c q (q + u * (d / 2 ^ t)) (q + u * (d / 2 ^ (t + 1))), ?_,
    ⟨q, u, !c, q + u * (d / 2 ^ (t + 1)), q + u * (d / 2 ^ (t + 1)), l1, hu, ?_⟩, ?_,
    cyc_frames i c _ hpq.symm⟩
  · simp only [cyc, segsimp, hpq, hpq.symm, hpq', hx, hn, hl, hdst, hrc]
  · simp only [cyc, segsimp, hpq.symm, hx, hn, hl, hdst]
  · rintro r rfl; simp [cyc]

/-- A step that stays, next to a frozen robot. -/
lemma go_stay (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (κ : Colour) {c : Colour} {t : ℕ}
    (hm : M c t = .S) (w : ℝ) :
    Go δ A (fun r => r = i) (Fz d i κ c t w) (Fz d i κ (!c) t w) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have X : 0 < d / 2 ^ t := by positivity
  have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu X.ne'
  have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu X.le
  have hn := (hP c t).1
  have hl : lamU A c (d / 2 ^ t) = 0 := by rw [(hP c t).2, hm]; rfl
  have hdst : q + u * (d / 2 ^ t) + (q - (q + u * (d / 2 ^ t))) * 0 = q + u * (d / 2 ^ t) := by
    ring
  have hrc : c = κ ∨ c = !κ := by cases c <;> cases κ <;> simp
  refine ⟨cyc i c q (q + u * (d / 2 ^ t)) (q + u * (d / 2 ^ t)), ?_,
    ⟨q, u, !c, q + u * (d / 2 ^ t), q + u * (d / 2 ^ t), l1, hu, ?_⟩, ?_,
    cyc_frames i c _ hpq.symm⟩
  · simp only [cyc, segsimp, hpq, hpq.symm, hx, hn, hl, hdst, hrc]
  · simp only [cyc, segsimp, hpq.symm, hx, hn, hl, hdst]
  · rintro r rfl; simp [cyc]

/-- The frozen robot completes its move. -/
lemma go_release (hd : 0 < d) (i : Fin 2) {κ : Colour} {t n : ℕ} {w σ : ℝ} (hσ : |σ| = 1)
    (hw : d / 2 ^ t - w = σ * (d / 2 ^ n)) :
    Go δ A (fun r => r = other i) (Fz d i κ (!κ) t w) (Nd d i (!κ) n) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (X t).ne'
  have hus : |u * σ| = 1 := by rw [abs_mul, hu, hσ, one_mul]
  have e1 : q + u * (d / 2 ^ t) = q + u * w + u * σ * (d / 2 ^ n) := by
    have : u * (d / 2 ^ t - w) = u * (σ * (d / 2 ^ n)) := by rw [hw]
    linarith
  have hne : q + u * (d / 2 ^ t) ≠ q + u * w := by rw [e1]; exact lat_ne_self hus (X n).ne'
  refine ⟨[(other i, .ew), (other i, .bm (q + u * w)), (other i, .em)], ?_,
    ⟨q + u * w, u * σ, n0, !κ, d0, l0, q + u * w, q + u * w, hus, ?_⟩, ?_, by simp⟩
  · simp only [segsimp, hpq, hne]
  · simp only [segsimp, ← e1]
  · rintro r rfl; simp

/-- The walker Looks and freezes, and the frozen robot completes its move: the
roles change. -/
lemma go_swap (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (κ c : Colour) {t n : ℕ} {w σ : ℝ}
    (hσ : |σ| = 1) (hw : d / 2 ^ t - w = σ * (d / 2 ^ n)) :
    Go δ A (fun r => r = other i) (Fz d i κ c t w)
      (Fz d (other i) c (!κ) n (σ * plen d (M c t) t)) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (X t).ne'
  have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu (X t).le
  have hus : |-(u * σ)| = 1 := by rw [abs_neg, abs_mul, hu, hσ, one_mul]
  have hss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hn := (hP c t).1
  have hl := (hP c t).2
  set p := q + u * (d / 2 ^ t) with hp
  have e1 : q + u * w = p + -(u * σ) * (d / 2 ^ n) := by
    have : u * (d / 2 ^ t - w) = u * (σ * (d / 2 ^ n)) := by rw [hw]
    rw [hp]; linarith
  have hne : p ≠ q + u * w := by rw [e1]; exact (lat_ne_self hus (X n).ne').symm
  have hdst : p + (q - p) * lamOf (M c t) = p + -(u * σ) * (σ * plen d (M c t) t) := by
    have : -(u * σ) * (σ * plen d (M c t) t) = -(u * plen d (M c t) t) * (σ * σ) := by ring
    rw [this, hss, hp]; unfold plen; ring
  have hrc : c = κ ∨ c = !κ := by cases c <;> cases κ <;> simp
  refine ⟨[(i, unitLook c q p), (i, .bw), (other i, .ew), (other i, .bm (q + u * w)),
    (other i, .em)], ?_, ⟨p, -(u * σ), !κ, q + u * w, q + u * w, l0, hus, ?_⟩, ?_, ?_⟩
  · simp only [segsimp, hpq, hpq.symm, hne, hx, hn, hl, hdst, hrc]
  · rw [← e1]
    refine Eq.trans ?_ (cfg2_swap i _ _)
    simp only [segsimp, hpq.symm, hx, hn, hl, hdst]
  · rintro r rfl; simp
  · simp [unitFrame_unitLook_iff, hpq.symm]

/-- The walker lands on the frozen robot, reads it in flight at `d / 2 ^ f` and
freezes; the other robot lands. Both robots now have colour `!κ`. -/
lemma go_land (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (κ : Colour) {t g f : ℕ}
    (hm : M κ t = .O) (hf : g ≤ f) :
    Go δ A (fun _ => True) (Fz d i κ κ t (d / 2 ^ g))
      (Fz d (other i) (!κ) (!κ) g (plen d (M (!κ) f) f)) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (X t).ne'
  have hgq : q + u * (d / 2 ^ g) ≠ q := lat_ne_self hu (X g).ne'
  have hfq : q + u * (d / 2 ^ f) ≠ q := lat_ne_self hu (X f).ne'
  have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu (X t).le
  have hxf : |q + u * (d / 2 ^ f) - q| = d / 2 ^ f := by rw [abs_sub_comm]; exact lat_abs hu (X f).le
  have hn := (hP κ t).1
  have hl : lamU A κ (d / 2 ^ t) = 1 := by rw [(hP κ t).2, hm]; rfl
  have hnf := (hP (!κ) f).1
  have hlf := (hP (!κ) f).2
  have hdst : q + u * (d / 2 ^ t) + (q - (q + u * (d / 2 ^ t))) * 1 = q := by ring
  have hdf : q + (q + u * (d / 2 ^ f) - q) * lamOf (M (!κ) f) = q + u * plen d (M (!κ) f) f := by
    unfold plen; ring
  have bet := lat_between (q := q) hu (X f).le (pow_le_pow_dist hd hf)
  refine ⟨cyc i κ q (q + u * (d / 2 ^ t)) q ++ [(other i, .ew), (other i, .bm (q + u * (d / 2 ^ g))),
    (i, unitLook (!κ) (q + u * (d / 2 ^ f)) q), (i, .bw), (other i, .em)], ?_,
    ⟨q, u, !κ, q + u * (d / 2 ^ g), q + u * (d / 2 ^ g), q, hu, ?_⟩, ?_, ?_⟩
  · simp only [cyc, List.cons_append, List.nil_append, segsimp, hpq, hpq.symm, hgq, hgq.symm, hfq,
      hx, hxf, hn, hl, hnf, hlf, hdst, hdf, bet.1, bet.2]
  · refine Eq.trans ?_ (cfg2_swap i _ _)
    simp only [cyc, List.cons_append, List.nil_append, segsimp, hpq.symm, hfq, hx, hxf, hn, hl,
      hnf, hlf, hdst, hdf]
  · intro r _
    rcases eq_or_other i r with rfl | rfl <;> simp [cyc]
  · intro x hx'
    rcases List.mem_append.1 hx' with h | h
    · exact cyc_frames i κ _ hpq.symm x h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [unitFrame_unitLook_iff, hfq]

/-- The walker stands where the frozen robot is heading, Looks, halves and
freezes; the other robot lands on it, reads it in flight at `d / 2 ^ f` and
freezes; the first robot lands. Both robots now have colour `!κ`. -/
lemma go_cross (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (κ : Colour) {t f : ℕ}
    (hm : M κ t = .H) (hf : t + 1 ≤ f) :
    Go δ A (fun _ => True) (Fz d i κ κ t (d / 2 ^ t))
      (Fz d i (!κ) (!κ) (t + 1) (plen d (M (!κ) f) f)) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  have hu' : |-u| = 1 := by rwa [abs_neg]
  have hpq : q + u * (d / 2 ^ t) ≠ q := lat_ne_self hu (X t).ne'
  have hx : |q - (q + u * (d / 2 ^ t))| = d / 2 ^ t := lat_abs hu (X t).le
  have hn := (hP κ t).1
  have hl : lamU A κ (d / 2 ^ t) = 1 / 2 := by rw [(hP κ t).2, hm]; rfl
  have hnf := (hP (!κ) f).1
  have hlf := (hP (!κ) f).2
  set p := q + u * (d / 2 ^ t) with hp
  have hdst : p + (q - p) * (1 / 2) = p + -u * (d / 2 ^ (t + 1)) := by
    rw [hp, ← half_pow]; ring
  have hmp : p + -u * (d / 2 ^ (t + 1)) ≠ p := lat_ne_self hu' (X _).ne'
  have hfp : p + -u * (d / 2 ^ f) ≠ p := lat_ne_self hu' (X f).ne'
  have hxf : |p + -u * (d / 2 ^ f) - p| = d / 2 ^ f := by
    rw [abs_sub_comm]; exact lat_abs hu' (X f).le
  have hdf : p + (p + -u * (d / 2 ^ f) - p) * lamOf (M (!κ) f) =
      p + -u * plen d (M (!κ) f) f := by unfold plen; ring
  have bet := lat_between (q := p) hu' (X f).le (pow_le_pow_dist hd hf)
  refine ⟨[(i, unitLook κ q p), (i, .bw), (other i, .ew), (other i, .bm p), (other i, .em),
    (i, .ew), (i, .bm (p + -u * (d / 2 ^ (t + 1)))),
    (other i, unitLook (!κ) (p + -u * (d / 2 ^ f)) p), (other i, .bw), (i, .em)], ?_,
    ⟨p, -u, !κ, p + -u * (d / 2 ^ (t + 1)), p + -u * (d / 2 ^ (t + 1)), p, hu', ?_⟩, ?_, ?_⟩
  · simp only [segsimp, hpq, hpq.symm, hmp, hfp, hx, hxf, hn, hl, hnf, hlf, hdst, hdf,
      bet.1, bet.2]
  · simp only [segsimp, hpq.symm, hfp, hx, hxf, hn, hl, hnf, hlf, hdst, hdf]
  · intro r _
    rcases eq_or_other i r with rfl | rfl <;> simp
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true,
      unitFrame_unitLook_iff, ne_eq, hpq.symm, hfp, not_false_eq_true]

/-! ## Partial walks -/

/-- `Vis M b t c h`: the walk from colour `b` at scale `t` passes through colour
`c` at scale `h`. -/
inductive Vis (M : Colour → ℕ → Mv) (b : Colour) (t : ℕ) : Colour → ℕ → Prop
  | refl : Vis M b t b t
  | half {c : Colour} {h : ℕ} : Vis M b t c h → M c h = .H → Vis M b t (!c) (h + 1)
  | stay {c : Colour} {h : ℕ} : Vis M b t c h → M c h = .S → Vis M b t (!c) h

omit A δ in
lemma Vis.head_half {b : Colour} {t : ℕ} (h : M b t = .H) {c : Colour} {n : ℕ}
    (v : Vis M (!b) (t + 1) c n) : Vis M b t c n := by
  induction v with
  | refl => exact .half .refl h
  | half _ hm ih => exact .half ih hm
  | stay _ hm ih => exact .stay ih hm

omit A δ in
lemma Vis.head_stay {b : Colour} {t : ℕ} (h : M b t = .S) {c : Colour} {n : ℕ}
    (v : Vis M (!b) t c n) : Vis M b t c n := by
  induction v with
  | refl => exact .stay .refl h
  | half _ hm ih => exact .half ih hm
  | stay _ hm ih => exact .stay ih hm

omit A δ in
lemma Walk.vis {b : Colour} {t : ℕ} {c : Colour} {e : ℕ} (h : Walk M b t c e) :
    Vis M b t c e := by
  induction h with
  | reach _ => exact .refl
  | half hm _ ih => exact ih.head_half hm
  | stay hm _ ih => exact ih.head_stay hm

omit A δ in
lemma Walk.of_half {b : Colour} {t : ℕ} {c : Colour} {e : ℕ} (h : Walk M b t c e)
    (hm : M b t = .H) : Walk M (!b) (t + 1) c e := by
  cases h with
  | reach h => rw [hm] at h; cases h
  | half _ h => exact h
  | stay h => rw [hm] at h; cases h

lemma go_vis (hd : 0 < d) (hP : OnLattice A d M) (i : Fin 2) (κ : Colour) {b : Colour} {t : ℕ}
    {c : Colour} {h : ℕ} (v : Vis M b t c h) (w : ℝ) :
    Go0 δ A (Fz d i κ b t w) (Fz d i κ c h w) := by
  induction v with
  | refl => exact Go.refl _
  | half _ hm ih => exact (ih.trans (go_half hd hP i κ hm w)).weak
  | stay _ hm ih => exact (ih.trans (go_stay hd hP i κ hm w)).weak

/-! ## The adversary's loops -/

omit M in
/-- A family of sets of configurations, reached from two idle robots of one
colour, each of which leads to another while both robots complete a move. -/
lemma no_of_loop (hd : 0 < d) {ι : Type} (P : ι → Prop) (I : ι → Config → Prop) {a₀ : ι}
    (h₀ : P a₀) {i : Fin 2} {c : Colour} {n : ℕ} (start : Go0 δ A (Nd d i c n) (I a₀))
    (next : ∀ a, P a → ∃ b, P b ∧ GoB δ A (I a) (I b)) : ¬ SolvesRendezvousUnitOne δ A := by
  have X : 0 < d / 2 ^ n := by positivity
  have hN : Nd d 0 c n (startAt c (d / 2 ^ n)) :=
    ⟨d / 2 ^ n, -1, c, c, 0, 0, _, _, by simp, by
      unfold startAt; rw [show d / 2 ^ n + -1 * (d / 2 ^ n) = 0 by ring]⟩
  obtain ⟨l, ok, hI, -, fr⟩ := start _ (hN.any i)
  refine not_unitOne_of_steps_pre (fun cf => ∃ a, P a ∧ I a cf) (startAt c (d / 2 ^ n))
    (initial_startAt c X) l ok fr ⟨a₀, h₀, hI⟩ ?_
  rintro cf ⟨a, ha, hcf⟩ r
  obtain ⟨b, hb, hgo⟩ := next a ha
  obtain ⟨l, ok, hI, em, fr⟩ := hgo cf hcf
  exact ⟨l, ok, ⟨b, hb, hI⟩, em r trivial, fr⟩

/-- Walks end: the case where, from `!γ` at the scales where `γ` reaches, they
all end with `γ`. -/
lemma loop_one (hd : 0 < d) (hP : OnLattice A d M) (γ : Colour) (T : ℕ)
    (hO : ∀ n, ∃ g, n ≤ g ∧ M γ g = .O) (hH : ∀ g, M γ g = .O → M (!γ) g = .H)
    (hφ : ∀ g, T ≤ g → M γ g = .O → ∃ e, Walk M (!γ) g γ e) : ¬ SolvesRendezvousUnitOne δ A := by
  obtain ⟨g₀, hg₀, hO₀⟩ := hO T
  refine no_of_loop hd (ι := Fin 2 × ℕ × ℕ)
    (fun a => T ≤ a.2.2 ∧ M γ a.2.2 = .O ∧ ∃ e, Walk M γ a.2.1 γ e)
    (fun a => Fz d a.1 γ γ a.2.1 (d / 2 ^ a.2.2)) (a₀ := (0, g₀, g₀))
    ⟨hg₀, hO₀, g₀, .reach hO₀⟩ (i := 0) (c := γ) (n := g₀) ?_ ?_
  · have := go_freeze (δ := δ) hd hP 0 γ g₀
    rwa [hO₀, plen_O] at this
  · rintro ⟨j, t, g⟩ ⟨hg, hOg, e₀, hw₀⟩
    obtain ⟨e, hw⟩ := hφ g hg hOg
    have hOe := hw.last
    have hHe := hH e hOe
    obtain ⟨e', hw'⟩ := hφ e (hg.trans hw.le) hOe
    refine ⟨(j, e + 1, e), ⟨hg.trans hw.le, hOe, e', ?_⟩, ?_⟩
    · have := hw'.of_half hHe
      rwa [Bool.not_not] at this
    · have g1 := go_vis (δ := δ) hd hP j γ hw₀.vis (d / 2 ^ g)
      have g2 := go_land (δ := δ) hd hP j γ hw₀.last hw.le
      rw [hHe, plen_H] at g2
      have g3 := go_vis (δ := δ) hd hP (other j) (!γ) hw.vis (d / 2 ^ (e + 1))
      have g4 := go_swap (δ := δ) hd hP (other j) (!γ) γ (t := e) (n := e + 1)
        (w := d / 2 ^ (e + 1)) (σ := 1) abs_one (by rw [← half_pow]; ring)
      rw [hOe, plen_O, one_mul, other_other, Bool.not_not] at g4
      exact (((g1.trans g2).trans g3).trans g4).mono fun r _ => .inl (.inl (.inr trivial))

/-- Walks end: the case where, for each colour `γ`, the walk from `!γ` ends with
`!γ` at infinitely many of the scales where `γ` reaches. -/
lemma loop_two (hd : 0 < d) (hP : OnLattice A d M)
    (hN : ∀ γ n, ∃ g, n ≤ g ∧ M γ g = .O ∧ ∃ e, Walk M (!γ) g (!γ) e) :
    ¬ SolvesRendezvousUnitOne δ A := by
  obtain ⟨g₀, -, hO₀, hN₀⟩ := hN false 0
  refine no_of_loop hd (ι := Fin 2 × Colour × ℕ × ℕ)
    (fun a => (∃ e, Walk M a.2.1 a.2.2.1 a.2.1 e) ∧ ∃ e, Walk M (!a.2.1) a.2.2.2 (!a.2.1) e)
    (fun a => Fz d a.1 a.2.1 a.2.1 a.2.2.1 (d / 2 ^ a.2.2.2)) (a₀ := (0, false, g₀, g₀))
    ⟨⟨g₀, .reach hO₀⟩, hN₀⟩ (i := 0) (c := false) (n := g₀) ?_ ?_
  · have := go_freeze (δ := δ) hd hP 0 false g₀
    rwa [hO₀, plen_O] at this
  · rintro ⟨i, γ, t, g⟩ ⟨⟨e, hw⟩, hg⟩
    obtain ⟨g', hgg', hO', hN'⟩ := hN (!γ) g
    refine ⟨(other i, !γ, g, g'), ⟨hg, hN'⟩, ?_⟩
    have g1 := go_vis (δ := δ) hd hP i γ hw.vis (d / 2 ^ g)
    have g2 := go_land (δ := δ) hd hP i γ hw.last hgg'
    rw [hO', plen_O] at g2
    exact (g1.trans g2).mono fun r _ => .inr trivial

/-- An endless walk: its colours `c n` on arrival at the scales `n ≥ T`. -/
def Trk (M : Colour → ℕ → Mv) (c : ℕ → Colour) (T : ℕ) : Prop :=
  ∀ n, T ≤ n → (M (c n) n = .H ∧ c (n + 1) = !c n) ∨
    (M (c n) n = .S ∧ M (!c n) n = .H ∧ c (n + 1) = c n)

omit A δ in
lemma Trk.vis {c : ℕ → Colour} {T : ℕ} (h : Trk M c T) {m n : ℕ} (hm : T ≤ m) (hn : m ≤ n) :
    Vis M (c m) m (c n) n := by
  induction n, hn using Nat.le_induction with
  | base => exact .refl
  | succ n hn ih =>
    rcases h n (hm.trans hn) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h2]; exact .half ih h1
    · rw [h3]
      have := Vis.half (.stay ih h1) h2
      rwa [Bool.not_not] at this

/-- The endless walk stays with colour `κ` at infinitely many scales. -/
lemma loop_hit (hd : 0 < d) (hP : OnLattice A d M) {c : ℕ → Colour} {T : ℕ} (hT : Trk M c T)
    (κ : Colour) (hS : ∀ n, ∃ s, n ≤ s ∧ c s = κ ∧ M κ s = .S) :
    ¬ SolvesRendezvousUnitOne δ A := by
  -- just before a hit, `!κ` is on the walk and halves
  have key : ∀ h, T ≤ h → c (h + 1) = κ → M (!κ) h = .H ∧ Vis M (c h) h (!κ) h := by
    intro h hh hc
    rcases hT h hh with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have : c h = !κ := by rw [← hc, h2, Bool.not_not]
      rw [← this]; exact ⟨h1, .refl⟩
    · have : c h = κ := by rw [← hc, h3]
      rw [← this]; exact ⟨h2, .stay .refl h1⟩
  have pick : ∀ n, ∃ h, n ≤ h ∧ c (h + 1) = κ ∧ M κ (h + 1) = .S := by
    intro n
    obtain ⟨s, hs, h1, h2⟩ := hS (n + 1)
    obtain ⟨h, rfl⟩ : ∃ h, s = h + 1 := ⟨s - 1, by omega⟩
    exact ⟨h, by omega, h1, h2⟩
  obtain ⟨h₀, hh₀, hc₀, hm₀⟩ := pick T
  refine no_of_loop hd (ι := Fin 2 × ℕ) (fun a => T ≤ a.2 ∧ c (a.2 + 1) = κ ∧ M κ (a.2 + 1) = .S)
    (fun a => Nd d a.1 (!κ) a.2) (a₀ := (0, h₀)) ⟨hh₀, hc₀, hm₀⟩ (Go.refl _) ?_
  rintro ⟨i, h⟩ ⟨hh, hc, hm⟩
  obtain ⟨h', hh', hc', hm'⟩ := pick (h + 2)
  refine ⟨(i, h'), ⟨by omega, hc', hm'⟩, ?_⟩
  have hc2 : c (h + 2) = κ ∧ M (!κ) (h + 1) = .H := by
    rcases hT (h + 1) (by omega) with ⟨h1, -⟩ | ⟨-, h2, h3⟩
    · rw [hc, hm] at h1; cases h1
    · rw [hc] at h2 h3; exact ⟨h3, h2⟩
  have g1 := go_freeze (δ := δ) hd hP i (!κ) h
  rw [(key h hh hc).1, plen_H] at g1
  have g2 := go_half (δ := δ) hd hP i (!κ) (key h hh hc).1 (d / 2 ^ (h + 1))
  rw [Bool.not_not] at g2
  have g3 := go_stay (δ := δ) hd hP i (!κ) hm (d / 2 ^ (h + 1))
  have g4 := go_cross (δ := δ) hd hP i (!κ) (f := h' + 1) hc2.2 (by omega)
  rw [Bool.not_not, hm', plen_S] at g4
  have v1 := hT.vis (m := h + 2) (n := h') (by omega) hh'
  rw [hc2.1] at v1
  have g5 := go_vis (δ := δ) hd hP i κ v1 0
  have v2 := (key h' (by omega) hc').2
  have g6 := go_vis (δ := δ) hd hP i κ v2 0
  have g7 := go_release (δ := δ) (A := A) hd i (κ := κ) (t := h') (n := h') (w := 0) (σ := 1)
    abs_one (by ring)
  exact ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).mono
    fun r _ => .inl (.inl (.inl (.inr trivial)))

/-- The endless walk halves at every scale, and the other colour `κ` stays at
infinitely many. -/
lemma loop_offstay (hd : 0 < d) (hP : OnLattice A d M) {c : ℕ → Colour} {T : ℕ}
    (hT : ∀ n, T ≤ n → M (c n) n = .H ∧ c (n + 1) = !c n) (κ : Colour)
    (hS : ∀ n, ∃ s, n ≤ s ∧ c s = !κ ∧ M κ s = .S) : ¬ SolvesRendezvousUnitOne δ A := by
  have trk : Trk M c T := fun n hn => .inl (hT n hn)
  have pick : ∀ n, ∃ p, n ≤ p ∧ c (p + 2) = !κ ∧ M κ (p + 2) = .S := by
    intro n
    obtain ⟨s, hs, h1, h2⟩ := hS (n + 2)
    obtain ⟨p, rfl⟩ : ∃ p, s = p + 2 := ⟨s - 2, by omega⟩
    exact ⟨p, by omega, h1, h2⟩
  obtain ⟨p₀, hp₀, hc₀, hm₀⟩ := pick T
  refine no_of_loop hd (ι := Fin 2 × ℕ) (fun a => T ≤ a.2 ∧ c (a.2 + 2) = !κ ∧ M κ (a.2 + 2) = .S)
    (fun a => Nd d a.1 (!κ) a.2) (a₀ := (0, p₀)) ⟨hp₀, hc₀, hm₀⟩ (Go.refl _) ?_
  rintro ⟨i, p⟩ ⟨hp, hc, hm⟩
  obtain ⟨p', hp', hc', hm'⟩ := pick (p + 2)
  refine ⟨(other i, p'), ⟨by omega, hc', hm'⟩, ?_⟩
  have c1 : c (p + 1) = κ := by
    have := (hT (p + 1) (by omega)).2
    rw [hc] at this; exact (Bool.not_inj this).symm
  have c0 : c p = !κ := by
    have := (hT p hp).2
    rw [c1] at this; rw [this, Bool.not_not]
  have cp' : c p' = !κ := by
    rw [← hc', (hT (p' + 1) (by omega)).2, (hT p' (by omega)).2, Bool.not_not]
  have m0 := (hT p hp).1
  have m2 := (hT (p + 2) (by omega)).1
  rw [c0] at m0; rw [hc] at m2
  -- to both idle with colour `κ` at scale `p + 2`
  have g1 := go_freeze (δ := δ) hd hP i (!κ) p
  rw [m0, plen_H] at g1
  have v1 := trk.vis hp (show p ≤ p + 2 by omega)
  rw [c0, hc] at v1
  have g2 := go_vis (δ := δ) hd hP i (!κ) v1 (d / 2 ^ (p + 1))
  have g3 := go_swap (δ := δ) hd hP i (!κ) (!κ) (t := p + 2) (n := p + 2) (w := d / 2 ^ (p + 1))
    (σ := -1) (by simp) (by rw [← half_pow d (p + 1)]; ring)
  rw [m2, plen_H, Bool.not_not] at g3
  have g4 := go_stay (δ := δ) hd hP (other i) (!κ) hm (-1 * (d / 2 ^ (p + 2 + 1)))
  have g5 := go_half (δ := δ) hd hP (other i) (!κ) m2 (-1 * (d / 2 ^ (p + 2 + 1)))
  have g6 := go_release (δ := δ) (A := A) hd (other i) (κ := !κ) (t := p + 2 + 1) (n := p + 2)
    (w := -1 * (d / 2 ^ (p + 2 + 1))) (σ := 1) abs_one (by rw [← half_pow]; ring)
  rw [Bool.not_not] at g5 g6
  -- and down the walk to both idle with colour `!κ` at scale `p'`
  have g7 := go_freeze (δ := δ) hd hP (other i) κ (p + 2)
  rw [hm, plen_S] at g7
  have g8 := go_stay (δ := δ) hd hP (other i) κ hm 0
  have v2 := trk.vis (show T ≤ p + 2 by omega) hp'
  rw [hc, cp'] at v2
  have g9 := go_vis (δ := δ) hd hP (other i) κ v2 0
  have g10 := go_release (δ := δ) (A := A) hd (other i) (κ := κ) (t := p') (n := p') (w := 0)
    (σ := 1) abs_one (by ring)
  refine (((((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).trans
    g9).trans g10).mono fun r _ => ?_
  rcases eq_or_other i r with rfl | rfl
  · simp
  · simp

/-- The endless walk halves at every scale, the other colour halves or reaches at
each, and each happens at infinitely many scales: infinitely often, then, with
some fixed colour `κ` of the walk, both halve and `κ` reaches at the next scale. -/
lemma loop_both (hd : 0 < d) (hP : OnLattice A d M) {c : ℕ → Colour} {T : ℕ}
    (hT : ∀ n, T ≤ n → M (c n) n = .H ∧ c (n + 1) = !c n) (κ : Colour)
    (hS : ∀ n, ∃ s, n ≤ s ∧ c s = κ ∧ M (!κ) s = .H ∧ M κ (s + 1) = .O) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have trk : Trk M c T := fun n hn => .inl (hT n hn)
  obtain ⟨s₀, hs₀, hc₀, hm₀, hO₀⟩ := hS T
  refine no_of_loop hd (ι := Fin 2 × ℕ) (fun a => T ≤ a.2 ∧ c a.2 = κ ∧ M κ (a.2 + 1) = .O)
    (fun a => Fz d a.1 κ κ (a.2 + 1) (d / 2 ^ (a.2 + 1))) (a₀ := (0, s₀)) ⟨hs₀, hc₀, hO₀⟩
    (i := 0) (c := κ) (n := s₀ + 1) ?_ ?_
  · have := go_freeze (δ := δ) hd hP 0 κ (s₀ + 1)
    rwa [hO₀, plen_O] at this
  · rintro ⟨i, s⟩ ⟨hs, hc, hO⟩
    obtain ⟨s', hs', hc', hm', hO'⟩ := hS (s + 1)
    refine ⟨(i, s'), ⟨by omega, hc', hO'⟩, ?_⟩
    have g1 := go_land (δ := δ) hd hP i κ hO hs'
    rw [hm', plen_H] at g1
    have v := trk.vis (show T ≤ s + 1 by omega) hs'
    rw [(hT s hs).2, hc, hc'] at v
    have g2 := go_vis (δ := δ) hd hP (other i) (!κ) v (d / 2 ^ (s' + 1))
    have g3 := go_swap (δ := δ) hd hP (other i) (!κ) κ (t := s') (n := s' + 1)
      (w := d / 2 ^ (s' + 1)) (σ := 1) abs_one (by rw [← half_pow]; ring)
    have mk := (hT s' (by omega)).1
    rw [hc'] at mk
    rw [mk, plen_H, one_mul, other_other, Bool.not_not] at g3
    exact ((g1.trans g2).trans g3).mono fun r _ => .inl (.inl trivial)

/-- Both colours halve at every scale from some point on. -/
lemma loop_halve (hd : 0 < d) (hP : OnLattice A d M) {T : ℕ}
    (hT : ∀ n, T ≤ n → ∀ γ, M γ n = .H) : ¬ SolvesRendezvousUnitOne δ A := by
  -- two steps next to a frozen robot
  have two : ∀ (i : Fin 2) (κ b : Colour) (t : ℕ) (w : ℝ), T ≤ t →
      Go0 δ A (Fz d i κ b t w) (Fz d i κ b (t + 2) w) := by
    intro i κ b t w ht
    have := (go_half (δ := δ) hd hP i κ (hT t ht b) w).trans
      (go_half (δ := δ) hd hP i κ (hT (t + 1) (by omega) (!b)) w)
    rw [Bool.not_not] at this
    exact this.weak
  refine no_of_loop hd (ι := Fin 2 × ℕ) (fun a => T ≤ a.2)
    (fun a => Fz d a.1 false true a.2 (-1 * (d / 2 ^ (a.2 + 1)))) (a₀ := (1, T + 2)) (by simp)
    (i := 0) (c := false) (n := T) ?_ ?_
  · have g1 := go_freeze (δ := δ) hd hP 0 false T
    rw [hT T le_rfl, plen_H] at g1
    have g3 := go_swap (δ := δ) hd hP 0 false false (t := T + 2) (n := T + 2)
      (w := d / 2 ^ (T + 1)) (σ := -1) (by simp) (by rw [← half_pow d (T + 1)]; ring)
    rw [hT (T + 2) (by omega), plen_H] at g3
    exact ((g1.trans (two 0 false false T _ le_rfl)).trans g3).weak
  · rintro ⟨i, t⟩ ht
    simp only at ht
    refine ⟨(i, t + 3), by simp only; omega, ?_⟩
    have g1 := go_half (δ := δ) hd hP i false (hT t ht true) (-1 * (d / 2 ^ (t + 1)))
    have g2 := go_swap (δ := δ) hd hP i false false (t := t + 1) (n := t)
      (w := -1 * (d / 2 ^ (t + 1))) (σ := 1) abs_one (by rw [← half_pow]; ring)
    rw [hT (t + 1) (by omega), plen_H, one_mul] at g2
    have g3 := go_half (δ := δ) hd hP (other i) false (hT t ht true) (d / 2 ^ (t + 1 + 1))
    have g4 := two (other i) false false (t + 1) (d / 2 ^ (t + 1 + 1)) (by omega)
    have g5 := go_swap (δ := δ) hd hP (other i) false false (t := t + 3) (n := t + 3)
      (w := d / 2 ^ (t + 1 + 1)) (σ := -1) (by simp) (by rw [← half_pow d (t + 1 + 1)]; ring)
    rw [hT (t + 3) (by omega), plen_H, other_other] at g5
    refine ((((g1.trans g2).trans g3).trans g4).trans g5).mono fun r _ => ?_
    rcases eq_or_other i r with rfl | rfl
    · simp
    · simp

/-! ## Every sequence of moves but one -/

/-- From scale `T` on, one colour halves and the other reaches, in turn. -/
def Alternates (M : Colour → ℕ → Mv) : Prop :=
  ∃ (c : ℕ → Colour) (T : ℕ), ∀ n, T ≤ n →
    c (n + 1) = !c n ∧ M (c n) n = .H ∧ M (!c n) n = .O

omit A δ in
/-- A property of colours and scales that holds at infinitely many scales holds
at infinitely many with one fixed colour. -/
lemma fix_colour {p : Colour → ℕ → Prop} (h : ∀ n, ∃ s, n ≤ s ∧ ∃ κ, p κ s) :
    ∃ κ, ∀ n, ∃ s, n ≤ s ∧ p κ s := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha⟩ := hc false
  obtain ⟨b, hb⟩ := hc true
  obtain ⟨s, hs, κ, hp⟩ := h (max a b)
  cases κ
  · exact ha s (le_trans (le_max_left _ _) hs) hp
  · exact hb s (le_trans (le_max_right _ _) hs) hp

/-- **The dyadic lattice.** Suppose that every entry flips at the distances
`d / 2 ^ n`, with moves `M` among stay, midpoint and other robot. Unless, from
some scale on, one colour halves and the other reaches, in turn, the algorithm
does not solve rendezvous with a common known unit. Nothing is assumed at other
distances, nor on how often the moves recur. -/
theorem no_rendezvous_of_lattice_moves (hd : 0 < d) (hP : OnLattice A d M) (hne : ¬ Alternates M) :
    ¬ SolvesRendezvousUnitOne δ A := by
  -- a scale at which no colour halves loses on its own
  by_cases hH : ∃ n, ∀ γ, M γ n ≠ .H
  · obtain ⟨n, hn⟩ := hH
    refine no_rendezvous_of_stay_or_reach_at (x := d / 2 ^ n) (by positivity) fun κ => ?_
    rw [(hP κ n).2]
    have := hn κ
    cases h : M κ n with
    | S => exact .inl rfl
    | H => exact absurd h this
    | O => exact .inr rfl
  have hH' : ∀ n b, M b n ≠ .H → M (!b) n = .H := by
    intro n b hb
    by_contra h
    refine hH ⟨n, fun γ => ?_⟩
    rcases Bool.eq_or_eq_not γ b with rfl | rfl
    exacts [hb, h]
  by_cases hW : ∀ b t, ∃ c e, Walk M b t c e
  · -- every walk ends
    by_cases h1 : ∃ γ T, (∀ n, ∃ g, n ≤ g ∧ M γ g = .O) ∧
        ∀ g, T ≤ g → M γ g = .O → ∃ e, Walk M (!γ) g γ e
    · obtain ⟨γ, T, hO, hφ⟩ := h1
      exact loop_one hd hP γ T hO (fun g hg => hH' g γ (by rw [hg]; decide)) hφ
    · refine loop_two hd hP ?_
      have hOγ : ∀ γ, (∀ n, ∃ g, n ≤ g ∧ M γ g = .O) →
          ∀ n, ∃ g, n ≤ g ∧ M γ g = .O ∧ ∃ e, Walk M (!γ) g (!γ) e := by
        intro γ hO n
        by_contra hc
        refine h1 ⟨γ, n, hO, fun g hg hOg => ?_⟩
        obtain ⟨c, e, hw⟩ := hW (!γ) g
        rcases Bool.eq_or_eq_not c γ with rfl | rfl
        · exact ⟨e, hw⟩
        · exact absurd ⟨g, hg, hOg, e, hw⟩ hc
      obtain ⟨γ₀, hγ₀⟩ : ∃ γ, ∀ n, ∃ g, n ≤ g ∧ M γ g = .O := by
        refine fix_colour (p := fun γ g => M γ g = .O) fun n => ?_
        obtain ⟨c, e, hw⟩ := hW false n
        exact ⟨e, hw.le, c, hw.last⟩
      have hγ₁ : ∀ n, ∃ g, n ≤ g ∧ M (!γ₀) g = .O := by
        by_contra hc
        push_neg at hc
        obtain ⟨T, hT⟩ := hc
        refine h1 ⟨γ₀, T, hγ₀, fun g hg _ => ?_⟩
        obtain ⟨c, e, hw⟩ := hW (!γ₀) g
        rcases Bool.eq_or_eq_not c γ₀ with rfl | rfl
        · exact ⟨e, hw⟩
        · exact absurd hw.last (hT e (hg.trans hw.le))
      intro γ
      rcases Bool.eq_or_eq_not γ γ₀ with rfl | rfl
      exacts [hOγ _ hγ₀, hOγ _ hγ₁]
  · -- some walk is endless
    push_neg at hW
    obtain ⟨b, T, hb⟩ := hW
    let c : ℕ → Colour := fun n => Nat.rec b
      (fun k a => if M a (T + k) = .H then !a else a) (n - T)
    have c0 : c T = b := by simp [c]
    have cs : ∀ n, T ≤ n → c (n + 1) = if M (c n) n = .H then !c n else c n := by
      intro n hn
      have e1 : n + 1 - T = (n - T) + 1 := by omega
      have e2 : T + (n - T) = n := by omega
      simp only [c, e1, e2]
    have en : ∀ n, T ≤ n → ∀ a e, ¬ Walk M (c n) n a e := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rw [c0]; exact hb
      | succ n hn ih =>
        intro a e hw
        rw [cs n hn] at hw
        by_cases h : M (c n) n = .H
        · rw [if_pos h] at hw; exact ih a e (.half h hw)
        · rw [if_neg h] at hw
          cases h' : M (c n) n with
          | H => exact h h'
          | O => exact ih _ _ (.reach h')
          | S =>
            refine ih a e (.stay h' (.half (hH' n _ h) ?_))
            rwa [Bool.not_not]
    have trk : Trk M c T := by
      intro n hn
      cases h : M (c n) n with
      | H => exact .inl ⟨rfl, by rw [cs n hn, if_pos h]⟩
      | O => exact absurd (.reach h) (en n hn _ _)
      | S =>
        have hnH : M (c n) n ≠ .H := by rw [h]; decide
        exact .inr ⟨rfl, hH' n _ hnH, by rw [cs n hn, if_neg hnH]⟩
    by_cases hS : ∀ n, ∃ s, n ≤ s ∧ M (c s) s = .S
    · obtain ⟨κ, hκ⟩ := fix_colour (p := fun κ s => c s = κ ∧ M κ s = .S) fun n => by
        obtain ⟨s, hs, h⟩ := hS n
        exact ⟨s, hs, c s, rfl, h⟩
      exact loop_hit hd hP trk κ hκ
    push_neg at hS
    obtain ⟨T₁, hT₁⟩ := hS
    have alt : ∀ n, max T T₁ ≤ n → M (c n) n = .H ∧ c (n + 1) = !c n := by
      intro n hn
      rcases trk n ((le_max_left _ _).trans hn) with h | h
      · exact h
      · exact absurd h.1 (hT₁ n ((le_max_right _ _).trans hn))
    by_cases hS' : ∀ n, ∃ s, n ≤ s ∧ M (!c s) s = .S
    · obtain ⟨κ, hκ⟩ := fix_colour (p := fun κ s => c s = !κ ∧ M κ s = .S) fun n => by
        obtain ⟨s, hs, h⟩ := hS' n
        exact ⟨s, hs, !c s, (Bool.not_not _).symm, h⟩
      exact loop_offstay hd hP alt κ hκ
    push_neg at hS'
    obtain ⟨T₂, hT₂⟩ := hS'
    by_cases hO : ∀ n, ∃ s, n ≤ s ∧ M (!c s) s = .O
    swap
    · -- both colours halve from some scale on
      push_neg at hO
      obtain ⟨T₃, hT₃⟩ := hO
      refine loop_halve hd hP (T := max (max T T₁) (max T₂ T₃)) fun n hn γ => ?_
      have h1 := alt n ((le_max_left _ _).trans hn)
      have h2 := hT₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      have h3 := hT₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      rcases Bool.eq_or_eq_not γ (c n) with rfl | rfl
      · exact h1.1
      · cases h : M (!c n) n with
        | S => exact absurd h h2
        | H => rfl
        | O => exact absurd h h3
    by_cases hHH : ∀ n, ∃ s, n ≤ s ∧ M (!c s) s = .H
    · obtain ⟨κ, hκ⟩ := fix_colour
        (p := fun κ s => c s = κ ∧ M (!κ) s = .H ∧ M κ (s + 1) = .O) fun n => by
          -- the last scale of a run at which both halve
          obtain ⟨s, hs, h⟩ := hHH (max n (max (max T T₁) T₂))
          have hns := (le_max_left _ _).trans hs
          have hTs := (le_max_right _ _).trans hs
          obtain ⟨r, hr, hOr⟩ := hO s
          have : ∃ q, s ≤ q ∧ M (!c q) q = .H ∧ M (!c (q + 1)) (q + 1) = .O := by
            by_contra hc
            push_neg at hc
            have all : ∀ q, s ≤ q → M (!c q) q = .H := by
              intro q hq
              induction q, hq using Nat.le_induction with
              | base => exact h
              | succ q hq ih =>
                cases h' : M (!c (q + 1)) (q + 1) with
                | H => rfl
                | O => exact absurd h' (hc q hq ih)
                | S => exact absurd h' (hT₂ (q + 1) (((le_max_right _ _).trans hTs).trans
                    (hq.trans (Nat.le_succ q))))
            rw [all r hr] at hOr; cases hOr
          obtain ⟨q, hq, h1, h2⟩ := this
          refine ⟨q, hns.trans hq, c q, rfl, h1, ?_⟩
          rwa [(alt q (((le_max_left _ _).trans hTs).trans hq)).2, Bool.not_not] at h2
      exact loop_both hd hP alt κ hκ
    · -- the alternation
      push_neg at hHH
      obtain ⟨T₃, hT₃⟩ := hHH
      refine absurd ⟨c, max (max T T₁) (max T₂ T₃), fun n hn => ?_⟩ hne
      have h1 := alt n ((le_max_left _ _).trans hn)
      have h2 := hT₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      have h3 := hT₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      refine ⟨h1.2, h1.1, ?_⟩
      cases h : M (!c n) n with
      | S => exact absurd h h2
      | H => exact absurd h h3
      | O => rfl

theorem no_rendezvous_fixedUnit_of_lattice_moves (hd : 0 < d) (hP : OnLattice A d M)
    (hne : ¬ Alternates M) : ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_lattice_moves hd hP hne h.unitOne

/-- In particular, one colour that stays at infinitely many scales is enough. -/
theorem no_rendezvous_of_lattice_stays (hd : 0 < d) (hP : OnLattice A d M)
    (hS : ∀ n, ∃ s, n ≤ s ∧ ∃ γ, M γ s = .S) : ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_lattice_moves hd hP ?_
  rintro ⟨c, T, h⟩
  obtain ⟨s, hs, γ, hγ⟩ := hS T
  obtain ⟨-, h1, h2⟩ := h s hs
  rcases Bool.eq_or_eq_not γ (c s) with rfl | rfl
  · rw [h1] at hγ; cases hγ
  · rw [h2] at hγ; cases hγ

theorem no_rendezvous_fixedUnit_of_lattice_stays (hd : 0 < d) (hP : OnLattice A d M)
    (hS : ∀ n, ∃ s, n ≤ s ∧ ∃ γ, M γ s = .S) : ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_lattice_stays hd hP hS h.unitOne

/-! ## Any next colours -/

/-- Three moves at the distances `d / 2 ^ n`: from some scale on, both colours
flip, one halves and the other reaches, in turn. -/
def AlternatesAt (A : Algorithm) (d : ℝ) : Prop :=
  ∃ (c : ℕ → Colour) (T : ℕ), ∀ n, T ≤ n → c (n + 1) = (!c n) ∧
    (∀ γ, ncU A γ (d / 2 ^ n) = !γ) ∧
    lamU A (c n) (d / 2 ^ n) = 1 / 2 ∧ lamU A (!c n) (d / 2 ^ n) = 1

omit M in
/-- An entry that keeps its colour and stays or reaches loses on its own. -/
lemma no_rendezvous_of_keep_at {κ : Colour} {x : ℝ} (hx : 0 < x) (hk : ncU A κ x = κ)
    (hl : lamU A κ x = 0 ∨ lamU A κ x = 1) : ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (fun cf => ∃ (a b : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ),
      a ≠ b ∧ |b - a| = x ∧ cf = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
    (startAt κ x) (initial_startAt κ hx)
    ⟨0, x, κ, κ, 0, 0, x, x, hx.ne, by simp [abs_of_pos hx], rfl⟩ ?_
  rintro cf ⟨a, b, n0, n1, d0, l0, d1, l1, hab, hd, rfl⟩ r
  have hl' : lamU A κ |b - a| ≠ 1 / 2 := by
    rw [hd]; rcases hl with h | h <;> rw [h] <;> norm_num
  obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl'
  refine ⟨syncU A κ a b, ok, ?_, by fin_cases r <;> simp [syncU], frames_syncU κ a b hab⟩
  rw [hend, hd, hk]
  rw [hd] at hl'
  refine ⟨_, _, _, _, _, _, _, _, ?_, ?_, rfl⟩
  · have := fsync_sep hab (by rw [hd]; exact hl' : lamU A κ |b - a| ≠ 1 / 2)
    rwa [hd] at this
  · have := abs_sync a b (lamU A κ x)
    rw [this, hd]
    rcases hl with h | h <;> rw [h] <;> norm_num

omit M in
/-- **Three moves on the dyadic lattice.** Suppose that, at the distances
`d / 2 ^ n`, every robot that reads its own colour stays, heads for the midpoint
or heads for the other robot, with any next colour. The algorithm fails with a
common known unit, unless from some scale on both colours flip, one of them
halves and the other reaches, in turn. Nothing is assumed at other distances. -/
theorem no_rendezvous_of_lattice_three (hd : 0 < d)
    (hL : ∀ γ (n : ℕ), lamU A γ (d / 2 ^ n) = 0 ∨ lamU A γ (d / 2 ^ n) = 1 / 2 ∨
      lamU A γ (d / 2 ^ n) = 1) (hne : ¬ AlternatesAt A d) : ¬ SolvesRendezvousUnitOne δ A := by
  have X : ∀ k : ℕ, 0 < d / 2 ^ k := fun k => by positivity
  by_cases hk : ∀ n, ∃ s, n ≤ s ∧ ∃ κ, ncU A κ (d / 2 ^ s) = κ
  · obtain ⟨κ, hκ⟩ := fix_colour hk
    by_cases h1 : ∃ s : ℕ, ncU A κ (d / 2 ^ s) = κ ∧ lamU A κ (d / 2 ^ s) ≠ 1 / 2
    · obtain ⟨s, hs, hl⟩ := h1
      exact no_rendezvous_of_keep_at (X s) hs (by
        rcases hL κ s with h | h | h
        exacts [.inl h, absurd h hl, .inr h])
    · push_neg at h1
      refine no_rendezvous_of_keep_halve_nearby (κ := κ) fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (d / x)
      obtain ⟨s, hs, hks⟩ := hκ n
      refine ⟨d / 2 ^ s, X s, ?_, hks, h1 s hks⟩
      have h2 : (n : ℝ) ≤ 2 ^ s := by
        calc (n : ℝ) ≤ s := by exact_mod_cast hs
          _ ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self).le
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hx] at hn
      nlinarith
  · push_neg at hk
    obtain ⟨T, hT⟩ := hk
    have hdT : ∀ n : ℕ, d / 2 ^ T / 2 ^ n = d / 2 ^ (T + n) := fun n => by
      rw [pow_add, div_div]
    have hflip : ∀ γ (n : ℕ), ncU A γ (d / 2 ^ (T + n)) = !γ := by
      intro γ n
      have := hT (T + n) (by omega) γ
      exact Bool.eq_not_of_ne this
    let M : Colour → ℕ → Mv := fun γ n =>
      if lamU A γ (d / 2 ^ (T + n)) = 0 then .S
      else if lamU A γ (d / 2 ^ (T + n)) = 1 / 2 then .H else .O
    have hM : ∀ γ n, lamU A γ (d / 2 ^ (T + n)) = lamOf (M γ n) := by
      intro γ n
      rcases hL γ (T + n) with h | h | h
      · simp [M, h, lamOf]
      · simp [M, h, lamOf]
      · rw [h]; simp only [M, h]; norm_num [lamOf]
    refine no_rendezvous_of_lattice_moves (d := d / 2 ^ T) (M := M) (X T)
      (fun γ n => by rw [hdT]; exact ⟨hflip γ n, hM γ n⟩) ?_
    rintro ⟨c, T', h⟩
    refine hne ⟨fun n => c (n - T), T + T', fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = T + m := ⟨n - T, by omega⟩
    obtain ⟨h1, h2, h3⟩ := h m (by omega)
    have e1 : T + m - T = m := by omega
    have e2 : T + m + 1 - T = m + 1 := by omega
    simp only [e1, e2]
    exact ⟨h1, fun γ => hflip γ m, by rw [hM, h2]; rfl, by rw [hM, h3]; rfl⟩

omit M d in
/-- **Quantized moves, any table by octaves.** A robot that reads its own colour
stays, heads for the midpoint, heads for the other robot, or moves towards it by
`2 ^ ⌊log₂ x⌋` or half of it, with any next colour, in any combination depending
on the colour and the distance, as long as a colour that stays at `x` also stays
at `2 ^ ⌊log₂ x⌋`. This holds when the entry depends on the colour and on
`⌊log₂ x⌋` only, periodically or not. Then the algorithm fails. -/
theorem no_rendezvous_of_quantized_octaves
    (hent : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1 ∨
      x * lamU A κ x = 2 ^ Int.log 2 x ∨ x * lamU A κ x = 2 ^ (Int.log 2 x - 1))
    (hoct : ∀ κ x, 0 < x → lamU A κ x = 0 → lamU A κ (2 ^ Int.log 2 x) = 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have pw : ∀ n : ℕ, (1 : ℝ) / 2 ^ n = (2 : ℝ) ^ (-(n : ℤ)) := fun n => by
    rw [zpow_neg, zpow_natCast, one_div]
  have lg : ∀ k : ℤ, Int.log 2 ((2 : ℝ) ^ k) = k := fun k => by
    exact_mod_cast Int.log_zpow (R := ℝ) (b := 2) (by norm_num) k
  by_cases halt : AlternatesAt A 1
  swap
  · refine no_rendezvous_of_lattice_three (d := 1) one_pos (fun γ n => ?_) halt
    have hx : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have h2 : (2 : ℝ) ^ (Int.log 2 ((1 : ℝ) / 2 ^ n)) = 1 / 2 ^ n := by rw [pw, lg]
    have h3 : (2 : ℝ) ^ (Int.log 2 ((1 : ℝ) / 2 ^ n) - 1) = 1 / 2 ^ n * (1 / 2) := by
      rw [zpow_sub_one₀ (by norm_num), h2]; norm_num
    rcases hent γ _ hx with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · rw [h2] at h; exact .inr (.inr (mul_left_cancel₀ hx.ne' (h.trans (mul_one _).symm)))
    · rw [h3] at h; exact .inr (.inl (mul_left_cancel₀ hx.ne' h))
  · obtain ⟨c, T, hT⟩ := halt
    have hX : (0 : ℝ) < 1 / 2 ^ T := by positivity
    have h2K : (2 : ℝ) ∈ ratField := RingHom.mem_fieldRange.2 ⟨2, by norm_num⟩
    have lo : ∀ x : ℝ, 0 < x → (2 : ℝ) ^ Int.log 2 x ≤ x := fun x hx => by
      exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hx
    refine no_rendezvous_of_field_reach_near (K := ratField) hX ratField_countable
      (fun κ x hx _ => ?_) (fun κ x hx _ _ => ?_) (fun κ x y _ _ _ hy hyX _ _ _ _ h0 => ?_)
    · have hl := lo x hx
      have hp : (0 : ℝ) < 2 ^ Int.log 2 x := by positivity
      have hq : (2 : ℝ) ^ (Int.log 2 x - 1) = 2 ^ Int.log 2 x / 2 := by
        rw [zpow_sub_one₀ (by norm_num)]; rfl
      rcases hent κ x hx with h | h | h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]; norm_num
      · constructor <;> nlinarith
      · rw [hq] at h; constructor <;> nlinarith
    · rcases hent κ x hx with h | h | h | h | h
      · exact .inl (by rw [h]; exact zero_mem _)
      · exact .inl (RingHom.mem_fieldRange.2 ⟨1 / 2, by rw [h]; norm_num⟩)
      · exact .inl (by rw [h]; exact one_mem _)
      · exact .inr (by rw [h]; exact zpow_mem h2K _)
      · exact .inr (by rw [h]; exact zpow_mem h2K _)
    · -- near `0` no colour stays at a power of `2`
      have hs := hoct κ y hy h0
      have hle : Int.log 2 y ≤ -(T : ℤ) := by
        have := (lo y hy).trans hyX
        rw [pw] at this
        exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      obtain ⟨n, hn⟩ : ∃ n : ℕ, Int.log 2 y = -(n : ℤ) := ⟨(-Int.log 2 y).toNat, by omega⟩
      rw [hn, ← pw] at hs
      obtain ⟨-, -, h1, h2⟩ := hT n (by omega)
      rcases Bool.eq_or_eq_not κ (c n) with rfl | rfl
      · rw [h1] at hs; norm_num at hs
      · rw [h2] at hs; norm_num at hs

omit M in
theorem no_rendezvous_fixedUnit_of_lattice_three (hd : 0 < d)
    (hL : ∀ γ (n : ℕ), lamU A γ (d / 2 ^ n) = 0 ∨ lamU A γ (d / 2 ^ n) = 1 / 2 ∨
      lamU A γ (d / 2 ^ n) = 1) (hne : ¬ AlternatesAt A d) : ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_lattice_three hd hL hne h.unitOne

omit M d in
theorem no_rendezvous_fixedUnit_of_quantized_octaves
    (hent : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1 ∨
      x * lamU A κ x = 2 ^ Int.log 2 x ∨ x * lamU A κ x = 2 ^ (Int.log 2 x - 1))
    (hoct : ∀ κ x, 0 < x → lamU A κ x = 0 → lamU A κ (2 ^ Int.log 2 x) = 0) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun h => no_rendezvous_of_quantized_octaves hent hoct h.unitOne

end passages

end

end RegularLights
