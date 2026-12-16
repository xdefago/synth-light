import RegularLights.LatticeAll
import RegularLights.Zones

/-!
# Fixed units: moves between the two robots

If, at every distance up to some `X`, a robot that reads its own colour heads for
a point between itself and the other robot, both included, the algorithm fails,
even with a common known unit (`no_rendezvous_of_convex_near`). The fraction of
the way and the next colour depend on the distance in any way: unlike in
`Fractions.lean`, a length of move may be used at uncountably many distances, as
steps of fixed length are.

## The form and the passages

One robot is frozen in its write window, from `κ` to `!κ`, and owes a move of
signed length `w` towards the other robot, which is idle with colour `c` at
distance `y` (`Fr i κ c y w`). The frozen robot shows both colours, so the idle
one can read its own. With `g c y = y * lamU A c y`:

* `fr_step`: the idle robot completes a cycle;
* `fr_swap`: it Looks, flips and freezes, and the frozen robot completes its move:
  the roles change;
* `fr_land`: it heads for the frozen robot and lands on it; that robot takes off,
  is read in flight at a distance that the adversary chooses, and lands;
* `fr_escape`: it stands where the frozen robot is heading, with the colour that
  this robot is about to take. It reads it in flight, at a distance where it keeps
  its colour; the other lands on it, reads it in flight in turn, and freezes.

## The states to avoid

When the idle robot stands where the frozen one is heading, has the colour
`!κ`, reaches, and flips at all smaller distances, the adversary is stuck. It
meets this in one way only, from a state where both the step and the swap lead
there (`Fatal`). The other states are `Good`, and from a good state the adversary
reaches a good state in which the frozen robot has completed its move
(`prog_good`); if it is still the frozen one, so has the idle robot. Two facts are
used throughout: the walk of a robot that keeps its colour ends (`reach`), and at
no distance do both colours stay or reach (`part`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## The form and the passages -/

/-- Robot `i` is idle with colour `c` at distance `y` from the other robot, which
is frozen in its write window from `κ` to `!κ` and owes a move of signed length
`w`, positive towards robot `i`. -/
def Fr (i : Fin 2) (κ c : Colour) (y w : ℝ) (cf : Config) : Prop :=
  ∃ (q u : ℝ) (n0 : Colour) (d0 l0 l1 : ℝ), |u| = 1 ∧
    cf = cfg2 i ⟨q + u * y, c, .look, n0, d0, l0⟩ ⟨q, κ, .ew, !κ, q + u * w, l1⟩

/-- Both robots are idle with colour `c` at distance `y`. -/
def Idl (i : Fin 2) (c : Colour) (y : ℝ) (cf : Config) : Prop :=
  ∃ (q u : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), |u| = 1 ∧
    cf = cfg2 i ⟨q + u * y, c, .look, n0, d0, l0⟩ ⟨q, c, .look, n1, d1, l1⟩

lemma fr_freeze (i : Fin 2) {c : Colour} {y : ℝ} (hy : 0 < y) (hf : ncU A c y = !c) :
    Go0 δ A (Idl i c y) (Fr i c c y (y * lamU A c y)) := by
  rintro cf ⟨q, u, n0, n1, d0, l0, d1, l1, hu, rfl⟩
  have hpq : q + u * y ≠ q := lat_ne_self hu hy.ne'
  have hx : |q + u * y - q| = y := by rw [abs_sub_comm]; exact lat_abs hu hy.le
  have hdst : q + (q + u * y - q) * lamU A c y = q + u * (y * lamU A c y) := by ring
  refine ⟨[(other i, unitLook c (q + u * y) q), (other i, .bw)], ?_,
    ⟨q, u, n0, d0, l0, l1, hu, ?_⟩, fun _ h => h.elim, ?_⟩
  · simp only [segsimp, hpq, hx, hf, hdst]
  · simp only [segsimp, hpq, hx, hf, hdst]
  · simp [unitFrame_unitLook_iff, hpq]

/-- The idle robot completes a cycle, reading its own colour off the frozen one. -/
lemma fr_step (i : Fin 2) (κ : Colour) {c : Colour} {y : ℝ} (hy : 0 < y)
    (h1 : lamU A c y ≠ 1) (w : ℝ) :
    Go δ A (fun r => r = i) (Fr i κ c y w) (Fr i κ (ncU A c y) (y * (1 - lamU A c y)) w) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have hpq : q + u * y ≠ q := lat_ne_self hu hy.ne'
  have hpq' : q + u * (y * (1 - lamU A c y)) ≠ q :=
    lat_ne_self hu (mul_ne_zero hy.ne' (sub_ne_zero.2 h1.symm))
  have hx : |q - (q + u * y)| = y := lat_abs hu hy.le
  have hdst : q + u * y + (q - (q + u * y)) * lamU A c y = q + u * (y * (1 - lamU A c y)) := by
    ring
  have hrc : c = κ ∨ c = !κ := by cases c <;> cases κ <;> simp
  refine ⟨cyc i c q (q + u * y) (q + u * (y * (1 - lamU A c y))), ?_,
    ⟨q, u, ncU A c y, q + u * (y * (1 - lamU A c y)), q + u * (y * (1 - lamU A c y)), l1, hu, ?_⟩,
    ?_, cyc_frames i c _ hpq.symm⟩
  · simp only [cyc, segsimp, hpq, hpq.symm, hpq', hx, hdst, hrc]
  · simp only [cyc, segsimp, hpq.symm, hx, hdst]
  · rintro r rfl; simp [cyc]

/-- The idle robot Looks, flips and freezes, and the frozen one completes its
move: the roles change. -/
lemma fr_swap (i : Fin 2) (κ : Colour) {c : Colour} {y w s σ : ℝ} (hy : 0 < y)
    (hf : ncU A c y = !c) (hσ : |σ| = 1) (hs : 0 < s) (hw : y - w = σ * s) :
    Go δ A (fun r => r = other i) (Fr i κ c y w)
      (Fr (other i) c (!κ) s (σ * (y * lamU A c y))) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have hpq : q + u * y ≠ q := lat_ne_self hu hy.ne'
  have hx : |q - (q + u * y)| = y := lat_abs hu hy.le
  have hus : |-(u * σ)| = 1 := by rw [abs_neg, abs_mul, hu, hσ, one_mul]
  have hss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  set p := q + u * y with hp
  have e1 : q + u * w = p + -(u * σ) * s := by
    have : u * (y - w) = u * (σ * s) := by rw [hw]
    rw [hp]; linarith
  have hne : p ≠ q + u * w := by rw [e1]; exact (lat_ne_self hus hs.ne').symm
  have hdst : p + (q - p) * lamU A c y = p + -(u * σ) * (σ * (y * lamU A c y)) := by
    have : -(u * σ) * (σ * (y * lamU A c y)) = -(u * (y * lamU A c y)) * (σ * σ) := by ring
    rw [this, hss, hp]; ring
  have hrc : c = κ ∨ c = !κ := by cases c <;> cases κ <;> simp
  refine ⟨[(i, unitLook c q p), (i, .bw), (other i, .ew), (other i, .bm (q + u * w)),
    (other i, .em)], ?_, ⟨p, -(u * σ), !κ, q + u * w, q + u * w, l0, hus, ?_⟩, ?_, ?_⟩
  · simp only [segsimp, hpq, hpq.symm, hne, hx, hf, hdst, hrc]
  · rw [← e1]
    refine Eq.trans ?_ (cfg2_swap i _ _)
    simp only [segsimp, hpq.symm, hx, hf, hdst]
  · rintro r rfl; simp
  · simp [unitFrame_unitLook_iff, hpq.symm]

/-- The idle robot lands on the frozen one, reads it in flight at distance `z`,
flips and freezes; the other robot lands. -/
lemma fr_land (i : Fin 2) {κ : Colour} {y w z : ℝ} (hy : 0 < y) (hl : lamU A κ y = 1)
    (hf : ncU A κ y = !κ) (hz : 0 < z) (hzw : z ≤ w) (hfz : ncU A (!κ) z = !!κ) :
    Go δ A (fun _ => True) (Fr i κ κ y w) (Fr (other i) (!κ) (!κ) w (z * lamU A (!κ) z)) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have hw : 0 < w := hz.trans_le hzw
  have hpq : q + u * y ≠ q := lat_ne_self hu hy.ne'
  have hgq : q + u * w ≠ q := lat_ne_self hu hw.ne'
  have hfq : q + u * z ≠ q := lat_ne_self hu hz.ne'
  have hx : |q - (q + u * y)| = y := lat_abs hu hy.le
  have hxf : |q + u * z - q| = z := by rw [abs_sub_comm]; exact lat_abs hu hz.le
  have hdst : q + u * y + (q - (q + u * y)) * 1 = q := by ring
  have hdf : q + (q + u * z - q) * lamU A (!κ) z = q + u * (z * lamU A (!κ) z) := by ring
  have bet := lat_between (q := q) hu hz.le hzw
  refine ⟨cyc i κ q (q + u * y) q ++ [(other i, .ew), (other i, .bm (q + u * w)),
    (i, unitLook (!κ) (q + u * z) q), (i, .bw), (other i, .em)], ?_,
    ⟨q, u, !κ, q + u * w, q + u * w, q, hu, ?_⟩, ?_, ?_⟩
  · simp only [cyc, List.cons_append, List.nil_append, segsimp, hpq, hpq.symm, hgq, hgq.symm, hfq,
      hx, hxf, hf, hl, hfz, hdst, hdf, bet.1, bet.2]
  · refine Eq.trans ?_ (cfg2_swap i _ _)
    simp only [cyc, List.cons_append, List.nil_append, segsimp, hpq.symm, hfq, hx, hxf, hf, hl,
      hfz, hdst, hdf]
  · intro r _
    rcases eq_or_other i r with rfl | rfl <;> simp [cyc]
  · intro x hx'
    rcases List.mem_append.1 hx' with h | h
    · exact cyc_frames i κ _ hpq.symm x h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [unitFrame_unitLook_iff, hfq]

/-- The idle robot stands where the frozen one is heading, with the colour that
the frozen one is about to take, and keeps that colour at some distance `z`: it
reads the other robot in flight at `z`, and the other robot lands on it; it
leaves, and the other robot reads it in flight at `z'`, flips and freezes. -/
lemma fr_escape (i : Fin 2) {κ : Colour} {w z z' : ℝ} (hz : 0 < z) (hzw : z ≤ w)
    (hk : ncU A (!κ) z = !κ) (hz' : 0 < z') (hzp : z' ≤ z * lamU A (!κ) z)
    (hf : ncU A (!κ) z' = !!κ) :
    Go δ A (fun _ => True) (Fr i κ (!κ) w w)
      (Fr i (!κ) (!κ) (z * lamU A (!κ) z) (z' * lamU A (!κ) z')) := by
  rintro cf ⟨q, u, n0, d0, l0, l1, hu, rfl⟩
  have hw : 0 < w := hz.trans_le hzw
  have hp : 0 < z * lamU A (!κ) z := hz'.trans_le hzp
  set r := z * lamU A (!κ) z with hr
  have hu' : |-u| = 1 := by rwa [abs_neg]
  have hvq : q + u * w ≠ q := lat_ne_self hu hw.ne'
  have hzq : q + u * w + -u * z = q + u * (w - z) := by ring
  set v := q + u * w with hv
  have hzv : v + -u * z ≠ v := lat_ne_self hu' hz.ne'
  have hrv : v + -u * r ≠ v := lat_ne_self hu' hp.ne'
  have hz'v : v + -u * z' ≠ v := lat_ne_self hu' hz'.ne'
  have hx : |v + -u * z - v| = z := by rw [abs_sub_comm]; exact lat_abs hu' hz.le
  have hx' : |v + -u * z' - v| = z' := by rw [abs_sub_comm]; exact lat_abs hu' hz'.le
  have hd : v + (v + -u * z - v) * lamU A (!κ) z = v + -u * r := by rw [hr]; ring
  have hd' : v + (v + -u * z' - v) * lamU A (!κ) z' = v + -u * (z' * lamU A (!κ) z') := by ring
  have bet := lat_between (q := q) hu (show 0 ≤ w - z by linarith) (show w - z ≤ w by linarith)
  rw [← hv, ← hzq] at bet
  have bet' := lat_between (q := v) hu' hz'.le hzp
  refine ⟨[(other i, .ew), (other i, .bm v), (i, unitLook (!κ) (v + -u * z) v), (i, .bw),
    (other i, .em), (i, .ew), (i, .bm (v + -u * r)),
    (other i, unitLook (!κ) (v + -u * z') v), (other i, .bw), (i, .em)], ?_,
    ⟨v, -u, !κ, v + -u * r, v + -u * r, v, hu', ?_⟩, ?_, ?_⟩
  · simp only [segsimp, hvq, hzv, hrv, hz'v, hx, hx', hk, hf, hd, hd', bet.1, bet.2, bet'.1,
      bet'.2]
  · simp only [segsimp, hzv, hz'v, hx, hx', hk, hf, hd, hd']
  · intro r _
    rcases eq_or_other i r with rfl | rfl <;> simp
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true,
      unitFrame_unitLook_iff, ne_eq, hzv, hz'v, not_false_eq_true]

/-! ## The good states -/

/-- What an algorithm that solves the problem satisfies at the distances up to
`X`, where its own-colour moves stay between the two robots. -/
structure NearConv (A : Algorithm) (X : ℝ) : Prop where
  pos : 0 < X
  conv : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1
  reach : ∀ κ x, 0 < x → Reach A κ x
  part : ∀ x, 0 < x → ∃ κ, lamU A κ x ≠ 0 ∧ lamU A κ x ≠ 1
  zone : ∀ κ, FlipZone A κ X ∨ ∀ ε, 0 < ε → ∃ z, 0 < z ∧ z ≤ ε ∧ ncU A κ z = κ

lemma ncU_of_ne {c : Colour} {x : ℝ} (h : ncU A c x ≠ c) : ncU A c x = !c := by
  cases h' : ncU A c x <;> cases c <;> simp_all

/-- The move of the frozen robot and the two moves that would follow trap the
adversary: both ways out lead to a robot that stands where the other is heading
and reaches. -/
def Fatal (A : Algorithm) (X : ℝ) (κ c : Colour) (y w : ℝ) : Prop :=
  c = κ ∧ 0 < w ∧ w < y ∧ w = y - y * lamU A κ y ∧ lamU A (!κ) w = 1 ∧
    lamU A (!κ) (y - w) = 1 ∧ FlipZone A (!κ) X

/-- The states between which the adversary travels. -/
structure Good (A : Algorithm) (X : ℝ) (κ c : Colour) (y w : ℝ) : Prop where
  y0 : 0 < y
  yX : y ≤ X
  wX : w ≤ X
  sX : y - w ≤ X
  ne : y ≠ w
  flip : ncU A c y = !c
  nf : ¬ Fatal A X κ c y w

/-- From a state of the form the adversary reaches a good one; the frozen robot
completes a move, and if it is still the frozen one, so does the idle robot. -/
def Prog (δ : ℝ) (A : Algorithm) (X : ℝ) (i : Fin 2) (κ c : Colour) (y w : ℝ) : Prop :=
  ∃ (j : Fin 2) (κ' c' : Colour) (y' w' : ℝ) (E : Fin 2 → Prop),
    Go δ A E (Fr i κ c y w) (Fr j κ' c' y' w') ∧ Good A X κ' c' y' w' ∧ E (other i) ∧
      (j = other i ∨ E i)

variable {X : ℝ}

/-- A passage that keeps the roles may come first. -/
lemma Prog.pre {i : Fin 2} {κ c c₁ : Colour} {y w y₁ w₁ : ℝ} {E : Fin 2 → Prop}
    (h : Go δ A E (Fr i κ c y w) (Fr i κ c₁ y₁ w₁)) (hp : Prog δ A X i κ c₁ y₁ w₁) :
    Prog δ A X i κ c y w := by
  obtain ⟨j, κ', c', y', w', E', hgo, hg, he, hj⟩ := hp
  exact ⟨j, κ', c', y', w', _, h.trans hgo, hg, Or.inr he, hj.imp id Or.inr⟩

/-- The walk of the idle robot ends where it flips. -/
lemma run (hN : NearConv A X) (c : Colour) {y : ℝ} (hy : 0 < y) (hyX : y ≤ X) :
    ∃ r, 0 < r ∧ r ≤ y ∧ ncU A c r = !c ∧ (ncU A c y = !c → r = y) ∧
      ∀ (i : Fin 2) (κ : Colour) (w : ℝ), Go0 δ A (Fr i κ c y w) (Fr i κ c r w) := by
  have hR := hN.reach c y hy
  induction hR with
  | flip x hf => exact ⟨x, hy, le_rfl, ncU_of_ne hf, fun _ => rfl, fun _ _ _ => Go.refl _⟩
  | keep x hk h1 _ ih =>
    obtain ⟨l0, l1⟩ := hN.conv c x hy hyX
    have hlt : 0 < 1 - lamU A c x := by
      rcases lt_or_eq_of_le l1 with h | h
      · linarith
      · exact absurd h h1
    have hab : |1 - lamU A c x| * x = x * (1 - lamU A c x) := by
      rw [abs_of_pos hlt]; ring
    rw [hab] at ih
    have hle : x * (1 - lamU A c x) ≤ x := by nlinarith
    obtain ⟨r, r0, r1, hf, -, hgo⟩ := ih (mul_pos hy hlt) (hle.trans hyX)
    refine ⟨r, r0, r1.trans hle, hf, fun h => ?_, fun i κ w => ?_⟩
    · rw [hk] at h; cases c <;> simp at h
    · have := fr_step (δ := δ) i κ hy h1 w
      rw [hk] at this
      exact (this.trans (hgo i κ w)).weak

/-- The case where the frozen robot is to go past the idle one. -/
lemma prog_lt (hN : NearConv A X) (i : Fin 2) (κ c : Colour) {y w : ℝ} (hy : 0 < y) (hyw : y < w)
    (hwX : w ≤ X) : Prog δ A X i κ c y w := by
  obtain ⟨r, r0, r1, hf, -, hgo⟩ := run (δ := δ) hN c hy (hyw.le.trans hwX)
  refine Prog.pre (hgo i κ w) ?_
  have hrw : r < w := r1.trans_lt hyw
  have hs : 0 < w - r := by linarith
  obtain ⟨l0, l1⟩ := hN.conv c r r0 (hrw.le.trans hwX)
  have g0 : 0 ≤ r * lamU A c r := by positivity
  have g1 : r * lamU A c r ≤ r := by nlinarith
  have sw := fr_swap (δ := δ) i κ (w := w) (s := w - r) (σ := -1) r0 hf (by simp) hs (by ring)
  obtain ⟨r', r0', r1', hf', -, hgo'⟩ := run (δ := δ) hN (!κ) hs (by linarith)
  refine ⟨other i, c, !κ, r', -1 * (r * lamU A c r), _, sw.trans (hgo' _ _ _), ?_,
    Or.inl rfl, Or.inl rfl⟩
  refine ⟨r0', by linarith, by linarith [hN.pos], by linarith, by linarith, hf', ?_⟩
  rintro ⟨-, h, -⟩
  linarith

/-- A short move makes the state good. -/
lemma small (hN : NearConv A X) (κ : Colour) {y : ℝ} (hy : 0 < y) (hyX : y ≤ X) :
    ∃ r ε, 0 < ε ∧ (∀ (i : Fin 2) (w : ℝ), Go0 δ A (Fr i κ κ y w) (Fr i κ κ r w)) ∧
      ∀ w, 0 ≤ w → w < ε → Good A X κ κ r w := by
  obtain ⟨r, r0, r1, hf, -, hgo⟩ := run (δ := δ) hN κ hy hyX
  by_cases hm : 0 < r - r * lamU A κ r
  · refine ⟨r, min r (r - r * lamU A κ r), lt_min r0 hm, fun i w => hgo i κ w, fun w w0 w1 => ?_⟩
    obtain ⟨h1, h2⟩ := lt_min_iff.1 w1
    refine ⟨r0, by linarith, by linarith, by linarith, h1.ne', hf, ?_⟩
    rintro ⟨-, -, -, h, -⟩
    linarith
  · refine ⟨r, r, r0, fun i w => hgo i κ w, fun w w0 w1 => ?_⟩
    refine ⟨r0, by linarith, by linarith, by linarith, w1.ne', hf, ?_⟩
    rintro ⟨-, h0, -, h, -⟩
    linarith

/-- A colour flips at arbitrarily small distances. -/
lemma flips_small (hN : NearConv A X) (κ : Colour) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, 0 < z ∧ z ≤ ε ∧ z ≤ X ∧ ncU A κ z = !κ := by
  obtain ⟨r, r0, r1, hf, -⟩ := run (δ := 0) hN κ (lt_min hε hN.pos) (min_le_right _ _)
  exact ⟨r, r0, r1.trans (min_le_left _ _), r1.trans (min_le_right _ _), hf⟩

/-- The idle robot stands where the frozen one is heading. -/
lemma prog_on (hN : NearConv A X) (i : Fin 2) (κ c : Colour) {d : ℝ} (hd : 0 < d) (hdX : d ≤ X)
    (hnd : ¬ (c = !κ ∧ lamU A (!κ) d = 1 ∧ FlipZone A (!κ) X)) : Prog δ A X i κ c d d := by
  obtain ⟨r, r0, r1, hf, hr, hgo⟩ := run (δ := δ) hN c hd hdX
  rcases lt_or_eq_of_le r1 with hrd | rfl
  · exact Prog.pre (hgo i κ d) (prog_lt hN i κ c r0 hrd hdX)
  obtain ⟨l0, l1⟩ := hN.conv c r hd hdX
  -- after a partial step, the frozen robot goes past the idle one
  have partial_step : ∀ c', lamU A c' r ≠ 0 → lamU A c' r ≠ 1 → Prog δ A X i κ c' r r := by
    intro c' h0 h1
    obtain ⟨m0, m1⟩ := hN.conv c' r hd hdX
    have m0' : 0 < lamU A c' r := lt_of_le_of_ne m0 (Ne.symm h0)
    have m1' : lamU A c' r < 1 := lt_of_le_of_ne m1 h1
    exact Prog.pre (fr_step i κ hd h1 r)
      (prog_lt hN i κ _ (mul_pos hd (by linarith)) (by nlinarith) hdX)
  by_cases h1 : lamU A c r = 1
  · by_cases hck : c = κ
    · -- it lands on the frozen robot
      subst hck
      obtain ⟨r', ε, hε, hgo', hgood⟩ := small (δ := δ) hN (!c) hd hdX
      obtain ⟨z, z0, z1, zX, hz⟩ := flips_small hN (!c) (lt_min (half_pos hε) hd)
      obtain ⟨z1, z2⟩ := le_min_iff.1 z1
      obtain ⟨p0, p1⟩ := hN.conv (!c) z z0 zX
      refine ⟨other i, !c, !c, r', z * lamU A (!c) z, _,
        (fr_land i hd h1 hf z0 z2 hz).trans (hgo' _ _), hgood _ (by positivity) (by nlinarith),
        Or.inl trivial, Or.inl rfl⟩
    · -- the frozen robot lands on it
      have hck : c = !κ := by cases c <;> cases κ <;> simp_all
      subst hck
      obtain hZ | hK := hN.zone (!κ)
      · exact absurd ⟨rfl, h1, hZ⟩ hnd
      obtain ⟨z, z0, z1, hk⟩ := hK r hd
      obtain ⟨p0, p1⟩ := hN.conv (!κ) z z0 (z1.trans hdX)
      have p0' : 0 < lamU A (!κ) z :=
        lt_of_le_of_ne p0 (Ne.symm ((hN.reach _ z z0).lam_ne_zero hk))
      have hp : 0 < z * lamU A (!κ) z := mul_pos z0 p0'
      have hpX : z * lamU A (!κ) z ≤ X := by nlinarith
      obtain ⟨r', ε, hε, hgo', hgood⟩ := small (δ := δ) hN (!κ) hp hpX
      obtain ⟨z', z0', z1', zX', hz'⟩ := flips_small hN (!κ) (lt_min (half_pos hε) hp)
      obtain ⟨z1', z2'⟩ := le_min_iff.1 z1'
      obtain ⟨q0, q1⟩ := hN.conv (!κ) z' z0' zX'
      exact ⟨i, !κ, !κ, r', z' * lamU A (!κ) z', _,
        (fr_escape i z0 z1 hk z0' z2' hz').trans (hgo' _ _), hgood _ (by positivity)
          (by nlinarith), Or.inl trivial, Or.inr (Or.inl trivial)⟩
  · by_cases h0 : lamU A c r = 0
    · -- it stays, and the other colour takes a partial step
      have st := fr_step (δ := δ) i κ hd h1 r
      rw [hf, h0, sub_zero, mul_one] at st
      obtain ⟨c', a0, a1⟩ := hN.part r hd
      have : c' = !c := by
        cases c <;> cases c' <;> simp_all
      subst this
      exact Prog.pre st (partial_step _ a0 a1)
    · exact partial_step c h0 h1

/-- The main step, with one case left open: the swap leads to a fatal state. -/
lemma prog_core (hN : NearConv A X) (i : Fin 2) (κ c : Colour) {y w : ℝ} (hg : Good A X κ c y w)
    (hF : ∀ r, 0 < r → r ≤ y - w → (ncU A (!κ) (y - w) = !!κ → r = y - w) →
      Fatal A X c (!κ) r (y * lamU A c y) → Prog δ A X i κ c y w) : Prog δ A X i κ c y w := by
  obtain ⟨y0, yX, wX, sX, hne, hf, hnf⟩ := hg
  rcases lt_or_gt_of_ne hne with h | h
  · exact prog_lt hN i κ c y0 h wX
  have hs : 0 < y - w := by linarith
  obtain ⟨l0, l1⟩ := hN.conv c y y0 yX
  have g0 : 0 ≤ y * lamU A c y := by positivity
  have g1 : y * lamU A c y ≤ y := by nlinarith
  have sw := fr_swap (δ := δ) i κ (w := w) (s := y - w) (σ := 1) y0 hf (by simp) hs (by ring)
  rw [one_mul] at sw
  obtain ⟨r, r0, r1, hr, hrs, hgo⟩ := run (δ := δ) hN (!κ) hs sX
  have sw' := sw.trans (hgo (other i) c (y * lamU A c y))
  by_cases hrg : r = y * lamU A c y
  · by_cases hdead : (!κ) = !c ∧ lamU A (!c) r = 1 ∧ FlipZone A (!c) X
    · -- stepping instead of swapping
      obtain ⟨hc, hd1, hZ⟩ := hdead
      have hcκ : c = κ := by cases c <;> cases κ <;> simp_all
      subst hcκ
      have hrw : r = y - w := hrs (ncU_of_ne (hZ _ hs sX))
      have hwm : w = y - y * lamU A c y := by linarith
      have hw0 : 0 ≤ w := by linarith
      obtain ⟨c', a0, a1⟩ := hN.part y y0
      have hw0' : 0 < w := by
        refine lt_of_le_of_ne hw0 fun h0 => ?_
        have hry : r = y := by linarith
        rw [hry] at hd1
        have hl : lamU A c y = 1 := by
          have : y * lamU A c y = y * 1 := by linarith
          exact mul_left_cancel₀ y0.ne' this
        have : c' = c ∨ c' = !c := by cases c <;> cases c' <;> simp
        rcases this with rfl | rfl
        exacts [a1 hl, a1 hd1]
      have hl1 : lamU A c y ≠ 1 := fun h => by rw [h] at hwm; linarith
      have hlw : lamU A (!c) w ≠ 1 := fun h' =>
        hnf ⟨rfl, hw0', h, hwm, h', by rw [← hrw]; exact hd1, hZ⟩
      have st := fr_step (δ := δ) i c y0 hl1 w
      rw [hf, show y * (1 - lamU A c y) = w by linarith] at st
      exact Prog.pre st (prog_on hN i c (!c) hw0' wX fun h => hlw h.2.1)
    · -- the other robot now stands where this one is heading
      rw [← hrg] at sw'
      obtain ⟨j, κ', c', y', w', E, hgo', hg', he, hj⟩ :=
        prog_on (δ := δ) hN (other i) c (!κ) r0 (r1.trans sX) hdead
      rw [other_other] at he hj
      refine ⟨j, κ', c', y', w', _, sw'.trans hgo', hg', Or.inl (Or.inl rfl), Or.inr (Or.inr he)⟩
  · by_cases hfat : Fatal A X c (!κ) r (y * lamU A c y)
    · exact hF r r0 r1 hrs hfat
    · exact ⟨other i, c, !κ, r, y * lamU A c y, _, sw',
        ⟨r0, r1.trans sX, g1.trans yX, by linarith, hrg, hr, hfat⟩, Or.inl rfl, Or.inl rfl⟩

/-- From a good state the adversary reaches a good state. -/
lemma prog_good (hN : NearConv A X) (i : Fin 2) (κ c : Colour) {y w : ℝ} (hg : Good A X κ c y w) :
    Prog δ A X i κ c y w := by
  refine prog_core hN i κ c hg fun r r0 r1 hrs hfat => ?_
  obtain ⟨hc, f0, f1, -, f3, f4, hZ⟩ := hfat
  subst hc
  rw [Bool.not_not] at f3 f4 hZ
  obtain ⟨y0, yX, wX, sX, hne, hf, hnf⟩ := hg
  obtain ⟨l0, l1⟩ := hN.conv (!κ) y y0 yX
  -- the adversary avoids the fatal state by a step of the idle robot
  have hl1 : lamU A (!κ) y ≠ 1 := by
    intro h1
    rw [h1, mul_one] at f3
    obtain ⟨c', a0, a1⟩ := hN.part y y0
    have : c' = κ ∨ c' = !κ := by cases κ <;> cases c' <;> simp
    rcases this with rfl | rfl
    exacts [a1 f3, a1 h1]
  have hm0 : 0 < y * (1 - lamU A (!κ) y) := mul_pos y0 (by
    have := lt_of_le_of_ne l1 hl1; linarith)
  have hmX : y * (1 - lamU A (!κ) y) ≤ X := by nlinarith
  have st := fr_step (δ := δ) i κ y0 hl1 w
  rw [hf, Bool.not_not] at st
  refine Prog.pre st (prog_core hN i κ κ ⟨hm0, hmX, wX, by linarith, ?_, ncU_of_ne (hZ _ hm0 hmX),
    ?_⟩ fun r' _ _ _ h => ?_)
  · intro h; linarith
  · rintro ⟨-, -, -, -, -, g4, hZ'⟩
    have hrw : r = y - w := hrs (ncU_of_ne (hZ' _ (by linarith) sX))
    have e : y * (1 - lamU A (!κ) y) - w = r - y * lamU A (!κ) y := by rw [hrw]; ring
    rw [e] at g4
    obtain ⟨c', a0, a1⟩ := hN.part (r - y * lamU A (!κ) y) (by linarith)
    have : c' = κ ∨ c' = !κ := by cases κ <;> cases c' <;> simp
    rcases this with rfl | rfl
    exacts [a1 f4, a1 g4]
  · exact absurd h.1 (by simp)

/-! ## The start and the theorem -/

/-- From two idle robots the adversary reaches a good state. -/
lemma start_good (hN : NearConv A X) (hB : ∃ B, FlipZone A B X) :
    ∃ (c : Colour) (x : ℝ), 0 < x ∧ ∃ (j : Fin 2) (κ' c' : Colour) (y' w' : ℝ),
      Go0 δ A (Idl 0 c x) (Fr j κ' c' y' w') ∧ Good A X κ' c' y' w' := by
  by_cases h : ∃ B y, FlipZone A B X ∧ 0 < y ∧ y ≤ X ∧ lamU A B y = 1
  · obtain ⟨B, y, hZ, y0, yX, h1⟩ := h
    have fz := fr_freeze (δ := δ) 0 y0 (ncU_of_ne (hZ y y0 yX))
    rw [h1, mul_one] at fz
    obtain ⟨j, κ', c', y', w', E, hgo, hg, -⟩ :=
      prog_on (δ := δ) hN 0 B B y0 yX (fun h => absurd h.1 (by simp))
    exact ⟨B, y, y0, j, κ', c', y', w', (fz.trans hgo).weak, hg⟩
  · push_neg at h
    obtain ⟨B, hZ⟩ := hB
    have hf := ncU_of_ne (hZ X hN.pos le_rfl)
    obtain ⟨l0, l1⟩ := hN.conv B X hN.pos le_rfl
    have l1' := lt_of_le_of_ne l1 (h B X hZ hN.pos le_rfl)
    have hX := hN.pos
    refine ⟨B, X, hX, 0, B, B, X, _, fr_freeze 0 hX hf, hX, le_rfl, by nlinarith,
      by nlinarith [mul_nonneg hX.le l0], fun e => by nlinarith, hf, ?_⟩
    rintro ⟨-, w0, w1, -, h1, -, hZ'⟩
    exact h _ _ hZ' w0 w1.le h1

/-- **Moves between the two robots, near zero.** Suppose that, at every distance
up to some `X`, a robot that reads its own colour heads for a point between
itself and the other robot, both included. Then the algorithm fails, even with a
common known unit. Nothing is assumed of its moves at larger distances, of its
moves when it reads the other colour, or of the next colours; and the moves may
depend on the distance in any way. -/
theorem no_rendezvous_of_convex_near (hX : 0 < X)
    (h : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  -- each colour flips up to some distance, or keeps at arbitrarily small ones
  have hz : ∀ κ, ∃ Y, 0 < Y ∧ ∀ Z, Z ≤ Y →
      FlipZone A κ Z ∨ ∀ ε, 0 < ε → ∃ z, 0 < z ∧ z ≤ ε ∧ ncU A κ z = κ := by
    intro κ
    by_cases hk : ∀ ε, 0 < ε → ∃ z, 0 < z ∧ z ≤ ε ∧ ncU A κ z = κ
    · exact ⟨1, one_pos, fun _ _ => Or.inr hk⟩
    · push_neg at hk
      obtain ⟨Y, hY, hk⟩ := hk
      exact ⟨Y, hY, fun Z hZ => Or.inl fun y y0 y1 => hk y y0 (y1.trans hZ)⟩
  obtain ⟨Y, Y0, hY⟩ := hz true
  obtain ⟨Y', Y0', hY'⟩ := hz false
  set Z := min X (min Y Y') with hZdef
  have hZ : 0 < Z := lt_min hX (lt_min Y0 Y0')
  have zone : ∀ κ, FlipZone A κ Z ∨ ∀ ε, 0 < ε → ∃ z, 0 < z ∧ z ≤ ε ∧ ncU A κ z = κ := by
    intro κ
    cases κ
    · exact hY' Z ((min_le_right _ _).trans (min_le_right _ _))
    · exact hY Z ((min_le_right _ _).trans (min_le_left _ _))
  have hN : NearConv A Z :=
    ⟨hZ, fun κ x x0 x1 => h κ x x0 (x1.trans (min_le_left _ _)),
      fun κ x x0 => (reach_noSR_of_solves hsolve x0).1 κ,
      fun x x0 => (reach_noSR_of_solves hsolve x0).2, zone⟩
  have hB : ∃ B, FlipZone A B Z := by
    by_contra hB
    push_neg at hB
    exact no_rendezvous_of_keeps_nearby (δ := δ) (A := A)
      (fun κ x hx => (zone κ).resolve_left (hB κ) x hx) hsolve
  obtain ⟨c, x, hx, j, κ', c', y', w', hgo, hg⟩ := start_good (δ := δ) hN hB
  have h0 : Idl 0 c x (startAt c x) :=
    ⟨x, -1, c, c, 0, 0, _, _, by simp, by
      unfold startAt; rw [show x + -1 * x = 0 by ring]⟩
  obtain ⟨l, ok, hI, -, fr⟩ := hgo _ h0
  refine not_unitOne_of_steps_pre
    (fun cf => ∃ (i : Fin 2) (κ c : Colour) (y w : ℝ), Good A Z κ c y w ∧ Fr i κ c y w cf)
    (startAt c x) (initial_startAt c hx) l ok fr ⟨j, κ', c', y', w', hg, hI⟩ ?_ hsolve
  rintro cf ⟨i, κ, c, y, w, hg, hcf⟩ r
  obtain ⟨j, κ', c', y', w', E, hgo, hg', he, hj⟩ := prog_good (δ := δ) hN i κ c hg
  by_cases hr : E r
  · obtain ⟨l, ok, hI, em, fr⟩ := hgo cf hcf
    exact ⟨l, ok, ⟨j, κ', c', y', w', hg', hI⟩, em r hr, fr⟩
  · -- the robot that has not completed a move is now the frozen one
    have hri : r = i := (eq_or_other i r).resolve_right fun h => hr (h ▸ he)
    subst hri
    obtain rfl := hj.resolve_right hr
    obtain ⟨j', κ₂, c₂, y₂, w₂, E', hgo₂, hg₂, he₂, -⟩ := prog_good (δ := δ) hN (other r) κ' c' hg'
    rw [other_other] at he₂
    obtain ⟨l, ok, hI, em, fr⟩ := (hgo.trans hgo₂) cf hcf
    exact ⟨l, ok, ⟨j', κ₂, c₂, y₂, w₂, hg₂, hI⟩, em r (Or.inr he₂), fr⟩

/-- The same with fixed units that are not known. -/
theorem no_rendezvous_fixedUnit_of_convex_near (hX : 0 < X)
    (h : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1) :
    ¬ SolvesRendezvousFixedUnit δ A :=
  fun hs => no_rendezvous_of_convex_near hX h hs.unitOne

/-- The three moves are a special case (`no_rendezvous_threeMoves_near`). -/
example (hX : 0 < X) (hL : ∀ κ x, 0 < x → x ≤ X →
    lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) : ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_convex_near hX fun κ x h0 h1 => by
    rcases hL κ x h0 h1 with h | h | h <;> rw [h] <;> norm_num

end

end RegularLights
