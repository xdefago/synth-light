import RegularLights.Uniform

/-!
# Fixed units: two more adversaries, and what a three-move solution must look like

* **Endless simple run.** The adaptive adversary of `FixedUnit.lean` only needs
  the halve-and-flip entries to be absent *along its own run*: a synchronous
  step when the entry does not head for the midpoint, a solo step when the
  entry keeps the colour. `Halts A κ x` says that every such run from both
  robots idle with colour `κ` at distance `x` meets a halve-and-flip entry.
* **Keep-and-halve chain.** If a robot of some colour, on reading its own
  colour, keeps it and heads for the midpoint at arbitrarily small distances,
  the adversary never lets that colour change: both robots head for the
  midpoint, and the first to arrive sidesteps twice while it sees the other in
  flight. The two Looks read the same flight, and the second sees the flying
  robot farther from its destination than the first: `ReadablePos` lets every
  Look see a robot in flight at any point of its path. This is the only place
  in the development where one flight is read twice.
* `threeMoves_necessary` collects what is left for algorithms whose same-colour
  moves are `Stay`, `ToHalf` or `ToOther`, chosen as any function of the
  colours and the measured distance.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-! ## Endless simple run -/

/-- Every run of synchronous steps (entry not heading for the midpoint) and solo
steps (entry keeping the colour, not heading for the other robot) from both
robots idle with colour `κ` at distance `x` reaches a halve-and-flip entry. -/
inductive Halts (A : Algorithm) : Colour → ℝ → Prop
  | mk (κ : Colour) (x : ℝ) :
      (ncU A κ x = κ → lamU A κ x ≠ 1 → Halts A κ (|1 - lamU A κ x| * x)) →
      (lamU A κ x ≠ 1 / 2 → Halts A (ncU A κ x) (|1 - 2 * lamU A κ x| * x)) →
      Halts A κ x

/-- Both robots idle with one colour, at a distance from which some simple run
never ends. -/
def SimpleIdle (A : Algorithm) (c : Config) : Prop :=
  ∃ (a b : ℝ) (κ n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), a ≠ b ∧ ¬ Halts A κ |b - a| ∧
    c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

lemma abs_sync (a b lam : ℝ) :
    |b + (a - b) * lam - (a + (b - a) * lam)| = |1 - 2 * lam| * |b - a| := by
  have : b + (a - b) * lam - (a + (b - a) * lam) = (1 - 2 * lam) * (b - a) := by ring
  rw [this, abs_mul]

lemma simple_step (c : Config) (hc : SimpleIdle A c) (r : Fin 2) :
    ∃ l : Seg, SegOK δ A c l ∧ SimpleIdle A (segEnd A c l) ∧ (r, Event.em) ∈ l ∧
      ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
  obtain ⟨a, b, κ, n0, n1, d0, l0, d1, l1, hab, hnh, rfl⟩ := hc
  by_cases hsolo : ncU A κ |b - a| = κ ∧ lamU A κ |b - a| ≠ 1 ∧
      ¬ Halts A κ (abs (1 - lamU A κ |b - a|) * |b - a|)
  · -- a solo step by `r`
    obtain ⟨hk, h1, hnext⟩ := hsolo
    fin_cases r
    · obtain ⟨ok, hend⟩ := soloU0_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab h1
      refine ⟨soloU0 A κ a b, ok, ?_, by simp [soloU0], frames_soloU0 κ a b hab⟩
      rw [hend, hk]
      refine ⟨_, _, κ, _, _, _, _, _, _, ?_, ?_, rfl⟩
      · intro h
        have h3 : (b - a) * (lamU A κ |b - a| - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact hab (by linarith)
        · exact h1 (by linarith)
      · rw [abs_solo0]; exact hnext
    · obtain ⟨ok, hend⟩ := soloU1_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab h1
      refine ⟨soloU1 A κ a b, ok, ?_, by simp [soloU1], frames_soloU1 κ a b hab⟩
      rw [hend, hk]
      refine ⟨_, _, κ, _, _, _, _, _, _, ?_, ?_, rfl⟩
      · intro h
        have h3 : (a - b) * (lamU A κ |b - a| - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact hab (by linarith)
        · exact h1 (by linarith)
      · rw [abs_solo1]; exact hnext
  · -- a synchronous step
    have hsync : lamU A κ |b - a| ≠ 1 / 2 ∧
        ¬ Halts A (ncU A κ |b - a|) (abs (1 - 2 * lamU A κ |b - a|) * |b - a|) := by
      by_contra hcon
      refine hnh (Halts.mk _ _ (fun hk h1 => ?_) (fun hl => ?_))
      · by_contra hn
        exact hsolo ⟨hk, h1, hn⟩
      · by_contra hn
        exact hcon ⟨hl, hn⟩
    obtain ⟨hl, hnext⟩ := hsync
    obtain ⟨ok, hend⟩ := syncU_ok (δ := δ) (A := A) κ n0 n1 a b d0 l0 d1 l1 hab hl
    refine ⟨syncU A κ a b, ok, ?_, by fin_cases r <;> simp [syncU], frames_syncU κ a b hab⟩
    rw [hend]
    refine ⟨_, _, _, _, _, _, _, _, _, fsync_sep hab hl, ?_, rfl⟩
    rw [abs_sync]; exact hnext

/-- **Endless simple run.** If from some distance and colour the adversary can
go on for ever with synchronous and solo steps without meeting a halve-and-flip
entry, the algorithm fails, even with a common known unit. -/
theorem no_rendezvous_of_endless_simple_run {κ : Colour} {x : ℝ} (hx : 0 < x)
    (h : ¬ Halts A κ x) : ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (SimpleIdle A) (startAt κ x) (initial_startAt κ hx) ?_
    (fun c hc r => simple_step c hc r)
  refine ⟨0, x, κ, κ, κ, 0, 0, x, x, hx.ne, ?_, rfl⟩
  simpa [abs_of_pos hx] using h

/-- A simple run that always halts contains no endless keep-run. -/
lemma Halts.reach {κ : Colour} {x : ℝ} (h : Halts A κ x) : Reach A κ x := by
  induction h with
  | mk κ x _ _ ih1 ih2 =>
    by_cases hk : ncU A κ x = κ
    · by_cases h1 : lamU A κ x = 1
      · have hl : lamU A κ x ≠ 1 / 2 := by rw [h1]; norm_num
        have := ih2 hl
        rw [hk, h1] at this
        have hx : |1 - 2 * (1 : ℝ)| * x = x := by norm_num
        rwa [hx] at this
      · exact Reach.keep x hk h1 (ih1 hk h1)
    · exact Reach.flip x hk

/-! ## Keep-and-halve chain -/

/-- One round. Both robots Look and head for the midpoint `m`. Robot `0` lands
there; while robot `1` is in flight towards `m`, robot `0` sees it at `p1`,
moves to `q1`, sees it at `p2` and moves to `q2`. Then robot `1` lands on `m`. -/
def chainSeg (κ : Colour) (a b m p1 q1 p2 q2 : ℝ) : Seg :=
  [(0, unitLook κ b a), (1, unitLook κ a b), (0, .bw), (0, .ew), (0, .bm m), (0, .em),
   (1, .bw), (1, .ew), (1, .bm m),
   (0, unitLook κ p1 m), (0, .bw), (0, .ew), (0, .bm q1), (0, .em),
   (0, unitLook κ p2 q1), (0, .bw), (0, .ew), (0, .bm q2), (0, .em),
   (1, .em)]

lemma chain_ok (κ n0 n1 : Colour) (a b m p1 q1 p2 q2 d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hk : ncU A κ |b - a| = κ) (hl : lamU A κ |b - a| = 1 / 2)
    (hm0 : a + (b - a) * (1 / 2) = m) (hm1 : b + (a - b) * (1 / 2) = m)
    (hk1 : ncU A κ |p1 - m| = κ) (hl1 : lamU A κ |p1 - m| = 1 / 2)
    (hq1 : m + (p1 - m) * (1 / 2) = q1)
    (hk2 : ncU A κ |p2 - q1| = κ) (hl2 : lamU A κ |p2 - q1| = 1 / 2)
    (hq2 : q1 + (p2 - q1) * (1 / 2) = q2)
    (hmin1 : min b m ≤ p1) (hmax1 : p1 ≤ max b m) (hmin2 : min b m ≤ p2) (hmax2 : p2 ≤ max b m)
    (hp1 : p1 ≠ m) (hp2 : p2 ≠ q1) (hmb : m ≠ b) (hq1b : q1 ≠ b) (hq2b : q2 ≠ b)
    (hq2m : q2 ≠ m) :
    SegOK δ A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
        (chainSeg κ a b m p1 q1 p2 q2) ∧
      segEnd A (cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩)
          (chainSeg κ a b m p1 q1 p2 q2) =
        cfg2 0 ⟨q2, κ, .look, κ, q2, q2⟩ ⟨m, κ, .look, κ, m, m⟩ := by
  have hba : b ≠ a := hab.symm
  have hx : |a - b| = |b - a| := abs_sub_comm a b
  simp only [segsimp, chainSeg, hab, hba, hx, hk, hl, hm0, hm1, hk1, hl1, hq1, hk2, hl2, hq2,
    hmin1, hmax1, hmin2, hmax2, hp1, hp2, hmb, hq1b, hq2b, hq2m, hq2m.symm]

lemma frames_chainSeg (κ : Colour) (a b m p1 q1 p2 q2 : ℝ) (hab : a ≠ b) (hp1 : p1 ≠ m)
    (hp2 : p2 ≠ q1) : ∀ x ∈ chainSeg κ a b m p1 q1 p2 q2, UnitFrame (fun _ => 1) x := by
  simp only [chainSeg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, true_and]
  exact ⟨unitFrame_unitLook _ _ _ _ hab.symm, unitFrame_unitLook _ _ _ _ hab,
    unitFrame_unitLook _ _ _ _ hp1, unitFrame_unitLook _ _ _ _ hp2⟩

/-- Both robots idle with colour `κ`, at a distance where `κ` is kept and the
robot heads for the midpoint. -/
def KeepHalveIdle (A : Algorithm) (κ : Colour) (c : Config) : Prop :=
  ∃ (a b : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), a ≠ b ∧ ncU A κ |b - a| = κ ∧
    lamU A κ |b - a| = 1 / 2 ∧ c = cfg2 0 ⟨a, κ, .look, n0, d0, l0⟩ ⟨b, κ, .look, n1, d1, l1⟩

/-- **Keep-and-halve chain.** If at arbitrarily small distances a robot of
colour `κ` that reads `κ` keeps its colour and heads for the midpoint, the
algorithm fails, even with a common known unit. Nothing is assumed about the
other entries. -/
theorem no_rendezvous_of_keep_halve_nearby {κ : Colour}
    (h : ∀ x, 0 < x → ∃ y, 0 < y ∧ y ≤ x ∧ ncU A κ y = κ ∧ lamU A κ y = 1 / 2) :
    ¬ SolvesRendezvousUnitOne δ A := by
  obtain ⟨x₀, hx₀, -, hk₀, hl₀⟩ := h 1 one_pos
  refine not_unitOne_of_steps (KeepHalveIdle A κ) (startAt κ x₀) (initial_startAt κ hx₀)
    ⟨0, x₀, κ, κ, 0, 0, x₀, x₀, hx₀.ne, by simpa [abs_of_pos hx₀] using hk₀,
      by simpa [abs_of_pos hx₀] using hl₀, rfl⟩ ?_
  rintro c ⟨a, b, n0, n1, d0, l0, d1, l1, hab, hk, hl, rfl⟩ r
  have hd : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨k, hk0, hk3, hkk, hkl⟩ := h (|b - a| / 3) (by linarith)
  set t := k / |b - a| with ht
  have ht0 : 0 < t := div_pos hk0 hd
  have ht3 : t ≤ 1 / 3 := by
    rw [ht, div_le_iff₀ hd]; linarith
  have hdt : |b - a| * t = k := by rw [ht]; field_simp
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  -- the points
  set m := (a + b) / 2 with hm
  set p1 := m + (b - a) * t with hp1
  set q1 := m + (b - a) * (t / 2) with hq1
  set p2 := m + (b - a) * (3 * t / 2) with hp2
  set q2 := m + (b - a) * t with hq2
  have abs1 : |p1 - m| = k := by
    have : p1 - m = (b - a) * t := by rw [hp1]; ring
    rw [this, abs_mul, abs_of_pos ht0, hdt]
  have abs2 : |p2 - q1| = k := by
    have : p2 - q1 = (b - a) * t := by rw [hp2, hq1]; ring
    rw [this, abs_mul, abs_of_pos ht0, hdt]
  have abs3 : |m - q2| = k := by
    have : m - q2 = -((b - a) * t) := by rw [hq2]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos ht0, hdt]
  have seg1 : min b m ≤ p1 ∧ p1 ≤ max b m := by
    have h1 := between b m (2 * t) (by linarith) (by linarith)
    have : m + (b - m) * (2 * t) = p1 := by rw [hp1, hm]; ring
    rwa [this] at h1
  have seg2 : min b m ≤ p2 ∧ p2 ≤ max b m := by
    have h1 := between b m (3 * t) (by linarith) (by linarith)
    have : m + (b - m) * (3 * t) = p2 := by rw [hp2, hm]; ring
    rwa [this] at h1
  have ne_of : ∀ s : ℝ, s ≠ 0 → (b - a) * s ≠ 0 := fun s hs => mul_ne_zero hba hs
  have hp1m : p1 ≠ m := fun h => ne_of t ht0.ne' (by rw [hp1] at h; linarith)
  have hp2q : p2 ≠ q1 := fun h => ne_of t ht0.ne' (by rw [hp2, hq1] at h; linarith)
  have hmb : m ≠ b := fun h => hab (by rw [hm] at h; linarith)
  have hq1b : q1 ≠ b := by
    intro h
    refine ne_of (t / 2 - 1 / 2) (by linarith) ?_
    rw [hq1, hm] at h; linarith
  have hq2b : q2 ≠ b := by
    intro h
    refine ne_of (t - 1 / 2) (by linarith) ?_
    rw [hq2, hm] at h; linarith
  have hq2m : q2 ≠ m := fun h => ne_of t ht0.ne' (by rw [hq2] at h; linarith)
  obtain ⟨ok, hend⟩ := chain_ok (δ := δ) (A := A) κ n0 n1 a b m p1 q1 p2 q2 d0 l0 d1 l1 hab hk hl
    (by rw [hm]; ring) (by rw [hm]; ring) (by rw [abs1]; exact hkk) (by rw [abs1]; exact hkl)
    (by rw [hp1, hq1]; ring) (by rw [abs2]; exact hkk) (by rw [abs2]; exact hkl)
    (by rw [hp2, hq1, hq2]; ring) seg1.1 seg1.2 seg2.1 seg2.2 hp1m hp2q hmb hq1b hq2b hq2m
  refine ⟨chainSeg κ a b m p1 q1 p2 q2, ok, ?_, by fin_cases r <;> simp [chainSeg],
    frames_chainSeg κ a b m p1 q1 p2 q2 hab hp1m hp2q⟩
  rw [hend]
  exact ⟨q2, m, κ, κ, q2, q2, m, m, hq2m, by rw [abs3]; exact hkk, by rw [abs3]; exact hkl, rfl⟩

/-! ## What a three-move solution must look like -/

/-- If the same-colour moves are `Stay`, `ToHalf` or `ToOther` and the algorithm
solves rendezvous with a common known unit, colour `κ` flips at every small
enough distance. -/
lemma threeMoves_flips_nearby
    (hL : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1)
    (hsolve : SolvesRendezvousUnitOne δ A) (κ : Colour) :
    ∃ ε, 0 < ε ∧ ∀ x, 0 < x → x ≤ ε → ncU A κ x ≠ κ := by
  by_contra hcon
  push_neg at hcon
  refine no_rendezvous_of_keep_halve_nearby (κ := κ) (fun x hx => ?_) hsolve
  obtain ⟨y, hy0, hy1, hk⟩ := hcon x hx
  refine ⟨y, hy0, hy1, hk, ?_⟩
  rcases hL κ y hy0 with h0 | hh | h1
  · exact absurd hsolve
      (no_rendezvous_of_endless_keep_run hy0 (fun h => h.lam_ne_zero hk h0))
  · exact hh
  · refine absurd hsolve (no_rendezvous_of_endless_keep_run (κ := κ) hy0 (fun h => ?_))
    cases h with
    | flip _ hf => exact hf hk
    | keep _ _ hl _ => exact hl h1

/-- **Three moves with distance-dependent rules.** Suppose that on reading its own
colour a robot always stays, heads for the midpoint, or heads for the other
robot — the choice, and the next colour, depending arbitrarily on the colour and
on the measured distance. If such an algorithm solves rendezvous with a common
known unit, then

* at every small enough distance, both colours flip;
* some colour flips at every distance up to some `x`, and at `x` heads for the
  other robot;
* some entry flips and heads for the midpoint.

The mixed-colour entries are unrestricted. -/
theorem threeMoves_necessary
    (hL : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1)
    (hsolve : SolvesRendezvousUnitOne δ A) :
    (∃ ε, 0 < ε ∧ ∀ κ x, 0 < x → x ≤ ε → ncU A κ x ≠ κ) ∧
    (∃ κ x, 0 < x ∧ FlipZone A κ x ∧ lamU A κ x = 1) ∧
    (∃ κ x, 0 < x ∧ lamU A κ x = 1 / 2 ∧ ncU A κ x ≠ κ) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e0, he0, h0⟩ := threeMoves_flips_nearby hL hsolve false
    obtain ⟨e1, he1, h1⟩ := threeMoves_flips_nearby hL hsolve true
    refine ⟨min e0 e1, lt_min he0 he1, fun κ x hx hxe => ?_⟩
    cases κ
    · exact h0 x hx (hxe.trans (min_le_left _ _))
    · exact h1 x hx (hxe.trans (min_le_right _ _))
  · by_contra hcon
    push_neg at hcon
    refine no_rendezvous_of_convex (fun κ x hx => ?_) hcon hsolve
    rcases hL κ x hx with h | h | h <;> rw [h] <;> norm_num
  · by_contra hcon
    push_neg at hcon
    exact no_rendezvous_of_no_halve_flip hcon hsolve

end

end RegularLights
