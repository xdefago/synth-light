import RegularLights.LatticeAll
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Fixed units: arbitrary moves, the tools

Tools for the theorem of `AnyMoves.lean`, which makes no assumption on the moves.

* **One countable field.** A countable set of real numbers lies in a countable
  subfield `K` that contains every length of move at every distance of `K`
  (`exists_closed`). The adversary starts at a distance outside `K` and keeps the
  differences that matter outside `K`.
* **Choosing a read point.** Sort the entries of a colour by their next colour and by
  whether they stay. The set `exc A` collects the distances close to which, on one
  side, the entries of the same sort take countably many lengths of move, with those
  lengths, and the distances close to which, on one side, there are countably many
  entries of the same sort. It is countable (`exc_countable`). When `K` contains it,
  then close to any distance `e ∉ K`, on either side, some distance has an entry of
  the same sort as at `e`, with a length of move that avoids given classes modulo `K`
  (`exists_near`). So a robot that reads the other one in flight close to its start,
  or close to its landing point, does there what it does at the end itself, up to a
  length that the adversary chooses (`pick`).
* **States and steps.** `RS` describes what the adversary knows of one robot, `Cf i P
  Q` a configuration, and `st_look`, `st_off`, `st_land`, `st_cyc` the steps.
* **The snare** (`Snare`), the hypotheses on `K` (`Gen`), and the keep-runs whose steps
  have their length in `K` (`KRun`).
* **Solo runs.** A robot runs next to a frozen robot that shows both colours
  (`soloStep`, `soloRun`). The run is astray (`Astray`) when it never reaches the frozen
  robot, and, wherever it has its first colour, it stands at a length of `K` from its
  start and stays or moves by a length of `K`. It is blind to the flight
  (`FlightBlind`) when, wherever it has its first colour, it reads the flight of the
  frozen robot at no distance outside `K` where that colour moves by a length outside
  `K` (at its start, where it would land on the other robot, the colour may also flip
  there). It is blind to its own flights (`RevBlind`) when, at each step whose flight
  shows its first colour and does not end at its start, no point of that flight is at a
  distance outside `K` from its start where that colour moves by a length outside `K`:
  the frozen robot, which lands at that start, reads it there. A snare is bad
  (`BadSnare`) when the run of the other colour from the point where it closes is
  astray, blind to the flight and blind to its own flights.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {K : Subfield ℝ}

/-! ## Countable exceptional sets -/

/-- The values that `f` takes at the points of `S` just to the left of which it
takes countably many values on `S` are countably many. -/
lemma countable_poor_left (S : Set ℝ) (f : ℝ → ℝ) :
    (f '' {e | e ∈ S ∧ ∃ q < e, (f '' (S ∩ Set.Ioo q e)).Countable}).Countable := by
  set W : ℚ → Set ℝ := fun q => {e | e ∈ S ∧ (q : ℝ) < e ∧ (f '' (S ∩ Set.Ioo (q : ℝ) e)).Countable}
    with hW
  have hWc : ∀ q, (f '' W q).Countable := by
    intro q
    set R : Set ℚ := {r | (f '' (S ∩ Set.Ioo (q : ℝ) r)).Countable}
    set M : Set ℝ := {e | e ∈ W q ∧ ∀ e' ∈ W q, e' ≤ e}
    have hM : M.Subsingleton := fun a ha b hb => le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
    refine (((Set.to_countable R).biUnion fun r hr => hr).union
      (hM.countable.image f)).mono ?_
    rintro _ ⟨e, he, rfl⟩
    by_cases hm : ∀ e' ∈ W q, e' ≤ e
    · exact Or.inr ⟨e, ⟨he, hm⟩, rfl⟩
    · push_neg at hm
      obtain ⟨e', he', hlt⟩ := hm
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn hlt
      refine Or.inl (Set.mem_iUnion₂.2 ⟨r, ?_, e, ⟨he.1, he.2.1, h1⟩, rfl⟩)
      have hsub : S ∩ Set.Ioo (q : ℝ) r ⊆ S ∩ Set.Ioo (q : ℝ) e' :=
        fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans h2⟩
      exact he'.2.2.mono (Set.image_mono hsub)
  refine (Set.countable_iUnion hWc).mono ?_
  rintro _ ⟨e, ⟨heS, q, hq, hc⟩, rfl⟩
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hq
  refine Set.mem_iUnion.2 ⟨r, e, ⟨heS, h2, ?_⟩, rfl⟩
  have hsub : S ∩ Set.Ioo (r : ℝ) e ⊆ S ∩ Set.Ioo q e :=
    fun x hx => ⟨hx.1, h1.trans hx.2.1, hx.2.2⟩
  exact hc.mono (Set.image_mono hsub)

/-- The same to the right. -/
lemma countable_poor_right (S : Set ℝ) (f : ℝ → ℝ) :
    (f '' {e | e ∈ S ∧ ∃ q > e, (f '' (S ∩ Set.Ioo e q)).Countable}).Countable := by
  refine (countable_poor_left {x | -x ∈ S} (fun x => f (-x))).mono ?_
  rintro _ ⟨e, ⟨heS, q, hq, hc⟩, rfl⟩
  refine ⟨-e, ⟨by simpa using heS, -q, by linarith, hc.mono ?_⟩, by simp⟩
  rintro _ ⟨x, ⟨hx, h1, h2⟩, rfl⟩
  exact ⟨-x, ⟨hx, by linarith, by linarith⟩, rfl⟩

/-- The signed length of the move of a robot of colour `c` that reads `c` at
offset `o`, towards the robot that it reads. -/
def len (A : Algorithm) (c : Colour) (o : ℝ) : ℝ := o * lamU A c |o|

lemma len_neg (c : Colour) (o : ℝ) : len A c (-o) = -len A c o := by
  unfold len; rw [abs_neg]; ring

lemma len_abs_or (c : Colour) (o : ℝ) : len A c |o| = len A c o ∨ len A c |o| = -len A c o := by
  rcases abs_choice o with h | h
  · left; rw [h]
  · right; rw [h, len_neg]

/-- Countable subfields growing under the map `Φ`. -/
def grow (Φ : ℝ → Set ℝ) (B₀ : Set ℝ) : ℕ → Subfield ℝ
  | 0 => Subfield.closure B₀
  | n + 1 => Subfield.closure ((grow Φ B₀ n : Set ℝ) ∪ ⋃ x ∈ (grow Φ B₀ n : Set ℝ), Φ x)

lemma closure_countable {s : Set ℝ} (hs : s.Countable) :
    ((Subfield.closure s : Subfield ℝ) : Set ℝ).Countable := by
  have h : Cardinal.mk (Subfield.closure s) ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.2 hs) le_rfl)
  exact Cardinal.le_aleph0_iff_set_countable.1 h

lemma grow_countable {Φ : ℝ → Set ℝ} (hΦ : ∀ x, (Φ x).Countable) {B₀ : Set ℝ} (hB : B₀.Countable)
    (n : ℕ) : (grow Φ B₀ n : Set ℝ).Countable := by
  induction n with
  | zero => exact closure_countable hB
  | succ n ih => exact closure_countable (ih.union (ih.biUnion fun x _ => hΦ x))

/-- A countable set lies in a countable subfield that contains `Φ x` for each of its
elements `x`, when `Φ` takes countable values. -/
lemma exists_closed {Φ : ℝ → Set ℝ} (hΦ : ∀ x, (Φ x).Countable) {B₀ : Set ℝ} (hB : B₀.Countable) :
    ∃ K : Subfield ℝ, (K : Set ℝ).Countable ∧ B₀ ⊆ K ∧ ∀ x ∈ K, Φ x ⊆ K := by
  have hmono : Monotone (grow Φ B₀) := monotone_nat_of_le_succ fun n x hx =>
    Subfield.subset_closure (Or.inl hx)
  have hcoe : ((⨆ n, grow Φ B₀ n : Subfield ℝ) : Set ℝ) = ⋃ n, (grow Φ B₀ n : Set ℝ) :=
    Subfield.coe_iSup_of_directed hmono.directed_le
  refine ⟨⨆ n, grow Φ B₀ n, ?_, ?_, ?_⟩
  · rw [hcoe]; exact Set.countable_iUnion (grow_countable hΦ hB)
  · rw [hcoe]; exact fun x hx => Set.mem_iUnion.2 ⟨0, Subfield.subset_closure hx⟩
  · intro x hx y hy
    have hx' : x ∈ ((⨆ n, grow Φ B₀ n : Subfield ℝ) : Set ℝ) := hx
    rw [hcoe] at hx' ⊢
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx'
    exact Set.mem_iUnion.2 ⟨n + 1, Subfield.subset_closure (Or.inr (Set.mem_biUnion hn hy))⟩

/-! ## Choosing a distance -/

/-- The distances at which colour `c` takes the colour `φ`, staying (`b`) or not. -/
def ty (A : Algorithm) (c φ : Colour) (b : Bool) : Set ℝ :=
  {v | ncU A c v = φ ∧ (lamU A c v = 0 ↔ b = true)}

/-- The exceptional distances and lengths. -/
def exc (A : Algorithm) : Set ℝ :=
  ⋃ c, ⋃ φ, ⋃ b, ((len A c '' {e | e ∈ ty A c φ b ∧ ∃ q < e, (len A c '' (ty A c φ b ∩ Set.Ioo q e)).Countable} ∪
    len A c '' {e | e ∈ ty A c φ b ∧ ∃ q > e, (len A c '' (ty A c φ b ∩ Set.Ioo e q)).Countable}) ∪
    (id '' {e | e ∈ ty A c φ b ∧ ∃ q < e, (id '' (ty A c φ b ∩ Set.Ioo q e)).Countable} ∪
    id '' {e | e ∈ ty A c φ b ∧ ∃ q > e, (id '' (ty A c φ b ∩ Set.Ioo e q)).Countable}))

lemma exc_countable (A : Algorithm) : (exc A).Countable :=
  Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
    ((countable_poor_left _ _).union (countable_poor_right _ _)).union
      ((countable_poor_left _ _).union (countable_poor_right _ _))

lemma cosets_countable (hK : (K : Set ℝ).Countable) (z₁ z₂ : ℝ) :
    {ℓ : ℝ | ℓ - z₁ ∈ K ∨ ℓ + z₁ ∈ K ∨ ℓ - z₂ ∈ K ∨ ℓ + z₂ ∈ K}.Countable := by
  refine (((hK.image (fun k => k + z₁)).union (hK.image (fun k => k - z₁))).union
    ((hK.image (fun k => k + z₂)).union (hK.image (fun k => k - z₂)))).mono ?_
  rintro ℓ (h | h | h | h)
  · exact Or.inl (Or.inl ⟨_, h, by ring⟩)
  · exact Or.inl (Or.inr ⟨_, h, by ring⟩)
  · exact Or.inr (Or.inl ⟨_, h, by ring⟩)
  · exact Or.inr (Or.inr ⟨_, h, by ring⟩)

/-- Near a distance `e ∉ K`, on the side of `q`, some distance `v` outside a given
countable set has an entry of the same kind, with a length of move that avoids
four classes modulo `K`. -/
lemma exists_near (hK : (K : Set ℝ).Countable) (hE : exc A ⊆ K) (c : Colour) {e q : ℝ}
    (heK : e ∉ K) (hq : q ≠ e) {N : Set ℝ} (hN : N.Countable) {z₁ z₂ : ℝ}
    (hz : len A c e ∈ K → z₁ ∉ K ∧ z₂ ∉ K) :
    ∃ v, v ∉ N ∧ min q e < v ∧ v < max q e ∧ ncU A c v = ncU A c e ∧
      (lamU A c v = 0 ↔ lamU A c e = 0) ∧
      len A c v - z₁ ∉ K ∧ len A c v + z₁ ∉ K ∧ len A c v - z₂ ∉ K ∧ len A c v + z₂ ∉ K := by
  set b : Bool := decide (lamU A c e = 0) with hb
  set T := ty A c (ncU A c e) b with hT
  have heT : e ∈ T := ⟨rfl, by simp [hb]⟩
  set J := Set.Ioo (min q e) (max q e) with hJ
  have hexc : ∀ x, x ∈ len A c '' {e | e ∈ T ∧ ∃ q < e, (len A c '' (T ∩ Set.Ioo q e)).Countable} ∨
      x ∈ len A c '' {e | e ∈ T ∧ ∃ q > e, (len A c '' (T ∩ Set.Ioo e q)).Countable} ∨
      x ∈ id '' {e | e ∈ T ∧ ∃ q < e, (id '' (T ∩ Set.Ioo q e)).Countable} ∨
      x ∈ id '' {e | e ∈ T ∧ ∃ q > e, (id '' (T ∩ Set.Ioo e q)).Countable} → x ∈ K := by
    intro x hx
    refine hE (Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨ncU A c e, Set.mem_iUnion.2 ⟨b, ?_⟩⟩⟩)
    rcases hx with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have out : ∀ v ∈ T ∩ J, v ∉ N → (len A c v - z₁ ∉ K ∧ len A c v + z₁ ∉ K ∧
      len A c v - z₂ ∉ K ∧ len A c v + z₂ ∉ K) → _ := fun v hv hvN h =>
    (⟨v, hvN, hv.2.1, hv.2.2, hv.1.1, by rw [hv.1.2]; simp [hb], h⟩ : ∃ v, v ∉ N ∧
      min q e < v ∧ v < max q e ∧
      ncU A c v = ncU A c e ∧ (lamU A c v = 0 ↔ lamU A c e = 0) ∧
      len A c v - z₁ ∉ K ∧ len A c v + z₁ ∉ K ∧ len A c v - z₂ ∉ K ∧ len A c v + z₂ ∉ K)
  by_cases hc : (len A c '' (T ∩ J)).Countable
  · -- countably many lengths near `e`: they all lie in `K`
    have he : len A c e ∈ K := by
      rcases lt_or_gt_of_ne hq with h | h
      · refine hexc _ (Or.inl ⟨e, ⟨heT, q, h, hc.mono (Set.image_mono ?_)⟩, rfl⟩)
        rw [hJ, min_eq_left h.le, max_eq_right h.le]
      · refine hexc _ (Or.inr (Or.inl ⟨e, ⟨heT, q, h, hc.mono (Set.image_mono ?_)⟩, rfl⟩))
        rw [hJ, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    obtain ⟨v, hv, hvN⟩ : ((T ∩ J) \ N).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hne
      have hTJ : (id '' (T ∩ J)).Countable := (hN.mono hne).image _
      apply heK
      rcases lt_or_gt_of_ne hq with h | h
      · refine hexc _ (Or.inr (Or.inr (Or.inl ⟨e, ⟨heT, q, h, ?_⟩, rfl⟩)))
        rwa [hJ, min_eq_left h.le, max_eq_right h.le] at hTJ
      · refine hexc _ (Or.inr (Or.inr (Or.inr ⟨e, ⟨heT, q, h, ?_⟩, rfl⟩)))
        rwa [hJ, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] at hTJ
    have hvK : len A c v ∈ K := by
      refine hexc _ (Or.inl ⟨v, ⟨hv.1, min q e, hv.2.1, hc.mono (Set.image_mono ?_)⟩, rfl⟩)
      exact fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hv.2.2⟩
    obtain ⟨h1, h2⟩ := hz he
    refine out v hv hvN ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h2 ?_, fun h => h2 ?_⟩
    · simpa using K.sub_mem hvK h
    · simpa using K.sub_mem h hvK
    · simpa using K.sub_mem hvK h
    · simpa using K.sub_mem h hvK
  · obtain ⟨_, ⟨v, ⟨hv, hvN⟩, rfl⟩, hnot⟩ : ((len A c '' ((T ∩ J) \ N)) \
        {ℓ : ℝ | ℓ - z₁ ∈ K ∨ ℓ + z₁ ∈ K ∨ ℓ - z₂ ∈ K ∨ ℓ + z₂ ∈ K}).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hne
      refine hc ((((cosets_countable hK z₁ z₂).mono hne).union (hN.image (len A c))).mono ?_)
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvN : v ∈ N
      · exact Or.inr ⟨v, hvN, rfl⟩
      · exact Or.inl ⟨v, ⟨hv, hvN⟩, rfl⟩
    simp only [Set.mem_setOf_eq, not_or] at hnot
    exact out v hv hvN hnot

/-- If uncountably many distances of an interval have an entry that takes the
colour `φ` and does not stay, one of them has a length of move that avoids two
classes modulo `K`. -/
lemma exists_moving (hK : (K : Set ℝ).Countable) (hE : exc A ⊆ K) (c φ : Colour) {p q z : ℝ}
    (hz : z ∉ K) (hT : ¬ (ty A c φ false ∩ Set.Ioo p q).Countable) :
    ∃ v, p < v ∧ v < q ∧ ncU A c v = φ ∧ lamU A c v ≠ 0 ∧ len A c v - z ∉ K ∧
      len A c v + z ∉ K := by
  set T := ty A c φ false with hTdef
  set J := Set.Ioo p q with hJ
  have out : ∀ v ∈ T ∩ J, (len A c v - z ∉ K ∧ len A c v + z ∉ K) → _ := fun v hv h =>
    (⟨v, hv.2.1, hv.2.2, hv.1.1, fun h0 => by simpa using hv.1.2.1 h0, h⟩ : ∃ v, p < v ∧ v < q ∧
      ncU A c v = φ ∧ lamU A c v ≠ 0 ∧ len A c v - z ∉ K ∧ len A c v + z ∉ K)
  by_cases hc : (len A c '' (T ∩ J)).Countable
  · obtain ⟨v, hv⟩ : (T ∩ J).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact hT (by rw [hne]; exact Set.countable_empty)
    have hvK : len A c v ∈ K := by
      refine hE (Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨φ, Set.mem_iUnion.2 ⟨false, Or.inl (Or.inl
        ⟨v, ⟨hv.1, p, hv.2.1, hc.mono (Set.image_mono ?_)⟩, rfl⟩)⟩⟩⟩)
      exact fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hv.2.2⟩
    refine out v hv ⟨fun h => hz ?_, fun h => hz ?_⟩
    · simpa using K.sub_mem hvK h
    · simpa using K.sub_mem h hvK
  · obtain ⟨_, ⟨v, hv, rfl⟩, hnot⟩ : ((len A c '' (T ∩ J)) \
        {ℓ : ℝ | ℓ - z ∈ K ∨ ℓ + z ∈ K ∨ ℓ - z ∈ K ∨ ℓ + z ∈ K}).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hne
      exact hc ((cosets_countable hK z z).mono hne)
    simp only [Set.mem_setOf_eq, not_or] at hnot
    exact out v hv ⟨hnot.1, hnot.2.1⟩

/-! ## States of a robot, and steps -/

/-- What the adversary knows of a robot: idle at `x` with colour `c`; in its write
window at `a`, from colour `f` to `g`, with destination `D`; or in flight from `a`
to `D` with colour `c`. -/
inductive RS
  | idle (x : ℝ) (c : Colour)
  | win (a : ℝ) (f g : Colour) (D : ℝ)
  | fly (a : ℝ) (c : Colour) (D : ℝ)

def RS.holds : RS → Robot → Prop
  | .idle x c, r => r.pos = x ∧ r.col = c ∧ r.phase = .look
  | .win a f g D, r => r.pos = a ∧ r.col = f ∧ r.phase = .ew ∧ r.ncol = g ∧ r.dest = D
  | .fly a c D, r => r.pos = a ∧ r.col = c ∧ r.phase = .em ∧ r.land = D

/-- Robot `i` is in state `P` and the other one in state `Q`. -/
def Cf (i : Fin 2) (P Q : RS) (cf : Config) : Prop := P.holds (cf i) ∧ Q.holds (cf (other i))

lemma Cf_swap (i : Fin 2) (P Q : RS) : Cf i P Q = Cf (other i) Q P := by
  funext cf
  simp only [Cf, other_other, and_comm]

/-- The colours and positions that a Look may read. -/
def RS.reads : RS → Colour → ℝ → Prop
  | .idle x c, c', p => c' = c ∧ p = x
  | .win a f g _, c', p => (c' = f ∨ c' = g) ∧ p = a
  | .fly a c D, c', p => c' = c ∧ min a D ≤ p ∧ p ≤ max a D

/-- A robot that stands at `x` is not gathered with this one. -/
def RS.free : RS → ℝ → Prop
  | .idle y _, x => x ≠ y
  | .win a _ _ D, x => x ≠ a ∨ D ≠ a
  | .fly a _ D, x => x ≠ a ∨ D ≠ a

lemma cf_eq (i : Fin 2) (cf : Config) : cf = cfg2 i (cf i) (cf (other i)) := by
  funext k
  rcases eq_or_other i k with rfl | rfl
  · simp
  · simp

lemma gathered_iff (i : Fin 2) (cf : Config) : Gathered cf ↔ (cf i).pos = (cf (other i)).pos ∧
    Settled (cf i) (cf i).pos ∧ Settled (cf (other i)) (cf i).pos := by
  conv_lhs => rw [cf_eq i cf]
  exact gathered_cfg2 i _ _

lemma ng_of_free {i : Fin 2} {cf : Config} {Q : RS} (hQ : Q.holds (cf (other i)))
    (h : Q.free (cf i).pos) : ¬ Gathered cf := by
  rw [gathered_iff i]
  rintro ⟨h1, -, h3⟩
  cases Q with
  | idle y c => exact h (h1.trans hQ.1)
  | win a f g D =>
    obtain ⟨q1, -, q3, -, q5⟩ := hQ
    unfold Settled at h3
    rw [q3] at h3
    rcases h with h | h
    · exact h (h1.trans q1)
    · exact h (q5 ▸ h3.trans (h1.trans q1))
  | fly a c D =>
    obtain ⟨q1, -, q3, q4⟩ := hQ
    unfold Settled at h3
    rw [q3] at h3
    rcases h with h | h
    · exact h (h1.trans q1)
    · exact h (q4 ▸ h3.trans (h1.trans q1))

lemma exec_self (cf : Config) (i : Fin 2) (e : Event) : exec A cf i e i = (cf i).after A e := by
  simp [exec]

lemma exec_other (cf : Config) (i : Fin 2) (e : Event) :
    exec A cf i e (other i) = cf (other i) := by
  simp [exec, Function.update_of_ne (other_ne i)]

lemma reads_col {Q : RS} {r : Robot} (hQ : Q.holds r) {c : Colour} {p : ℝ} (h : Q.reads c p) :
    ReadableCol r c ∧ ReadablePos r p := by
  cases Q with
  | idle y c' => exact ⟨Or.inl (h.1.trans hQ.2.1.symm), Or.inl (h.2.trans hQ.1.symm)⟩
  | win a f g D =>
    obtain ⟨q1, q2, q3, q4, -⟩ := hQ
    refine ⟨?_, Or.inl (h.2.trans q1.symm)⟩
    rcases h.1 with h | h
    · exact Or.inl (h.trans q2.symm)
    · exact Or.inr ⟨q3, h.trans q4.symm⟩
  | fly a c' D =>
    obtain ⟨q1, q2, q3, q4⟩ := hQ
    refine ⟨Or.inl (h.1.trans q2.symm), Or.inr ⟨q3, ?_⟩⟩
    rw [q1, q4]; exact h.2

/-- Destination of a robot of colour `c` at `x` that reads `c` at `p`. -/
def dst (A : Algorithm) (c : Colour) (x p : ℝ) : ℝ := x + (p - x) * lamU A c |p - x|

/-- A Look and the begin of the write. -/
lemma st_look (i : Fin 2) {x : ℝ} {c n : Colour} {Q : RS} {p d : ℝ} (hr : Q.reads c p)
    (hp : p ≠ x) (hf : Q.free x) (hn : ncU A c |p - x| = n) (hd : dst A c x p = d) :
    Go δ A (fun _ => False) (Cf i (.idle x c) Q) (Cf i (.win x c n d) Q) := by
  subst hn hd
  rintro cf ⟨⟨h1, h2, h3⟩, hQ⟩
  obtain ⟨rc, rp⟩ := reads_col hQ hr
  have haft : (cf i).after A (unitLook c p x) =
      ⟨x, c, .bw, ncU A c |p - x|, dst A c x p, (cf i).land⟩ := by
    have : cf i = ⟨x, c, (cf i).phase, (cf i).ncol, (cf i).dest, (cf i).land⟩ := by
      rw [← h1, ← h2]
    rw [this, after_unitLook _ _ _ _ _ _ _ _ hp]; rfl
  have e1 : exec A cf i (unitLook c p x) i = ⟨x, c, .bw, ncU A c |p - x|, dst A c x p, (cf i).land⟩ := by
    rw [exec_self, haft]
  have e2 : exec A (exec A cf i (unitLook c p x)) i .bw i =
      ⟨x, c, .ew, ncU A c |p - x|, dst A c x p, (cf i).land⟩ := by
    rw [exec_self, e1]; rfl
  refine ⟨[(i, unitLook c p x), (i, .bw)], ⟨?_, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_⟩,
    fun _ h => h.elim, ?_⟩
  · rw [enabled_unitLook]; exact ⟨h3, rc, rp, sub_ne_zero.2 hp⟩
  · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other]; exact hQ) ?_
    rw [e1]; exact hf
  · show (exec A cf i (unitLook c p x) i).phase = .bw
    rw [e1]
  · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other, exec_other]; exact hQ) ?_
    rw [e2]; exact hf
  · show RS.holds _ (exec A (exec A cf i (unitLook c p x)) i .bw i)
    rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · show RS.holds _ (exec A (exec A cf i (unitLook c p x)) i .bw (other i))
    rw [exec_other, exec_other]; exact hQ
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      unitFrame_bw, and_true]
    exact unitFrame_unitLook _ _ _ _ hp

/-- The end of the write, and the take-off. -/
lemma st_off (i : Fin 2) {a : ℝ} {f g : Colour} {D : ℝ} {Q : RS} (hf : Q.free a ∨ D ≠ a) :
    Go δ A (fun _ => False) (Cf i (.win a f g D) Q) (Cf i (.fly a g D) Q) := by
  rintro cf ⟨⟨h1, h2, h3, h4, h5⟩, hQ⟩
  have e1 : exec A cf i .ew i = ⟨a, g, .bm, g, D, (cf i).land⟩ := by
    rw [exec_self]
    have : cf i = ⟨a, (cf i).col, (cf i).phase, g, D, (cf i).land⟩ := by rw [← h1, ← h4, ← h5]
    rw [this]; rfl
  have e2 : exec A (exec A cf i .ew) i (.bm D) i = ⟨a, g, .em, g, D, D⟩ := by
    rw [exec_self, e1]; rfl
  refine ⟨[(i, .ew), (i, .bm D)], ⟨h3, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_⟩, fun _ h => h.elim, by simp⟩
  · rcases hf with hf | hf
    · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other]; exact hQ) ?_
      rw [e1]; exact hf
    · rw [gathered_iff i, e1]
      rintro ⟨-, h, -⟩
      exact hf h
  · rw [enabled_bm, e1]
    exact ⟨rfl, min_le_right _ _, le_max_right _ _, min_le_right _ _⟩
  · rcases hf with hf | hf
    · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other, exec_other]; exact hQ) ?_
      rw [e2]; exact hf
    · rw [gathered_iff i, e2]
      rintro ⟨-, h, -⟩
      exact hf h
  · show RS.holds _ (exec A (exec A cf i .ew) i (.bm D) i)
    rw [e2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · show RS.holds _ (exec A (exec A cf i .ew) i (.bm D) (other i))
    rw [exec_other, exec_other]; exact hQ

/-- The landing. -/
lemma st_land (i : Fin 2) {a : ℝ} {g : Colour} {D : ℝ} {Q : RS} (hf : Q.free D) :
    Go δ A (fun r => r = i) (Cf i (.fly a g D) Q) (Cf i (.idle D g) Q) := by
  rintro cf ⟨⟨h1, h2, h3, h4⟩, hQ⟩
  have e1 : exec A cf i .em i = ⟨D, g, .look, (cf i).ncol, (cf i).dest, D⟩ := by
    rw [exec_self]
    have : cf i = ⟨(cf i).pos, g, (cf i).phase, (cf i).ncol, (cf i).dest, D⟩ := by rw [← h2, ← h4]
    rw [this]; rfl
  refine ⟨[(i, .em)], ⟨h3, ?_, trivial⟩, ⟨?_, ?_⟩, ?_, by simp⟩
  · refine ng_of_free (i := i) (Q := Q) (by rw [exec_other]; exact hQ) ?_
    rw [e1]; exact hf
  · show RS.holds _ (exec A cf i .em i)
    rw [e1]; exact ⟨rfl, rfl, rfl⟩
  · show RS.holds _ (exec A cf i .em (other i))
    rw [exec_other]; exact hQ
  · rintro r rfl; simp

/-- A whole cycle. -/
lemma st_cyc (i : Fin 2) {x : ℝ} {c n : Colour} {Q : RS} {p d : ℝ} (hr : Q.reads c p)
    (hp : p ≠ x) (hf : Q.free x) (hf' : Q.free d) (hn : ncU A c |p - x| = n)
    (hd : dst A c x p = d) :
    Go δ A (fun r => r = i) (Cf i (.idle x c) Q) (Cf i (.idle d n) Q) :=
  ((st_look i hr hp hf hn hd).trans ((st_off i (Or.inl hf)).trans (st_land i hf'))).mono
    fun _ h => Or.inr (Or.inr h)

/-! The same steps by the other robot. -/

lemma st_look' (i : Fin 2) {x : ℝ} {c n : Colour} {P : RS} {p d : ℝ} (hr : P.reads c p)
    (hp : p ≠ x) (hf : P.free x) (hn : ncU A c |p - x| = n) (hd : dst A c x p = d) :
    Go δ A (fun _ => False) (Cf i P (.idle x c)) (Cf i P (.win x c n d)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact st_look (other i) hr hp hf hn hd

lemma st_off' (i : Fin 2) {a : ℝ} {f g : Colour} {D : ℝ} {P : RS} (hf : P.free a ∨ D ≠ a) :
    Go δ A (fun _ => False) (Cf i P (.win a f g D)) (Cf i P (.fly a g D)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact st_off (other i) hf

lemma st_land' (i : Fin 2) {a : ℝ} {g : Colour} {D : ℝ} {P : RS} (hf : P.free D) :
    Go δ A (fun r => r = other i) (Cf i P (.fly a g D)) (Cf i P (.idle D g)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact st_land (other i) hf

lemma st_cyc' (i : Fin 2) {x : ℝ} {c n : Colour} {P : RS} {p d : ℝ} (hr : P.reads c p)
    (hp : p ≠ x) (hf : P.free x) (hf' : P.free d) (hn : ncU A c |p - x| = n)
    (hd : dst A c x p = d) :
    Go δ A (fun r => r = other i) (Cf i P (.idle x c)) (Cf i P (.idle d n)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact st_cyc (other i) hr hp hf hf' hn hd

/-! ## The snare -/

/-- Colour `c` flips in place at distance `x`. -/
def InPlace (A : Algorithm) (c : Colour) (x : ℝ) : Prop := ncU A c x = !c ∧ lamU A c x = 0

/-- The snare of colour `c` at distance `x`. There `c` flips in place, and the other
colour flips, with a move of some length `h`. From the distance `x - h` where that
leaves the robot, the keep-run of colour `c` ends at distance `h`, at an entry that
flips and heads exactly for the other robot. The simplest case is `h = x / 2`, with
an empty keep-run. -/
def Snare (A : Algorithm) (c : Colour) (x : ℝ) : Prop :=
  InPlace A c x ∧ ncU A (!c) x = c ∧
    KeepRun A c 0 (x - x * lamU A (!c) x) (x * lamU A (!c) x) ∧
    lamU A c |x * lamU A (!c) x| = 1

/-- On some interval of distances, colour `c` flips in place at all distances but
countably many. -/
def Plateau (A : Algorithm) (c : Colour) : Prop :=
  ∃ p q : ℝ, 0 ≤ p ∧ p < q ∧ {x | p < x ∧ x < q ∧ ¬ InPlace A c x}.Countable

/-- Outside `K`, colour `c` always flips, and the other colour flips too wherever
`c` flips in place. -/
def Flips (A : Algorithm) (K : Subfield ℝ) (c : Colour) : Prop :=
  ∀ x, 0 < x → x ∉ K → ncU A c x = !c ∧ (InPlace A c x → ncU A (!c) x = c)

/-- One cycle of a robot next to a frozen robot that shows both colours: from the
offset and the colour before the cycle to those after it. -/
def soloStep (A : Algorithm) (p : ℝ × Colour) : ℝ × Colour := (p.1 - len A p.2 p.1, ncU A p.2 |p.1|)

/-- The offset and the colour after `n` cycles. -/
def soloRun (A : Algorithm) (p : ℝ × Colour) (n : ℕ) : ℝ × Colour := (soloStep A)^[n] p

/-- The run never reaches the frozen robot. -/
def SoloEndless (A : Algorithm) (p : ℝ × Colour) : Prop := ∀ n, (soloRun A p n).1 ≠ 0

/-- The run of a robot of colour `c` that starts at offset `β` from a frozen robot is
astray: it never reaches the frozen robot, and where it has colour `c` it stands at a
length of `K` from its starting point, and is there or moves by a length of `K`. -/
def Astray (A : Algorithm) (K : Subfield ℝ) (c : Colour) (β : ℝ) : Prop :=
  ∀ n, (soloRun A (β, c) n).1 ≠ 0 ∧ ((soloRun A (β, c) n).2 = c →
    β - (soloRun A (β, c) n).1 ∈ K ∧
      ((soloRun A (β, c) n).1 = β ∨ len A c (soloRun A (β, c) n).1 ∈ K))

/-- The run of a robot of colour `c` that starts at offset `β` from a frozen robot is
blind to the flight of that robot, from its place to the offset `β`: where the run
has colour `c`, no point of the flight is at a distance outside `K` where `c` moves by
a length outside `K`, unless the run stands at `β` and flips at that distance. -/
def FlightBlind (A : Algorithm) (K : Subfield ℝ) (c : Colour) (β : ℝ) : Prop :=
  ∀ n, (soloRun A (β, c) n).2 = c → ∀ t ∈ Set.uIcc 0 β, |(soloRun A (β, c) n).1 - t| ∉ K →
    len A c |(soloRun A (β, c) n).1 - t| ∈ K ∨
      ((soloRun A (β, c) n).1 = β ∧ ncU A c |(soloRun A (β, c) n).1 - t| = !c)

/-- The run of a robot of colour `c` that starts at offset `β` from a frozen robot is
blind to its own flights, as seen from `β`: at each step whose flight shows `c` and
does not end at `β`, no point of the flight is at a distance from `β` outside `K` where
`c` moves by a length outside `K`. The frozen robot owes a move to `β`; landing there
while the run flies with colour `c`, it would read that flight with colour `c`. -/
def RevBlind (A : Algorithm) (K : Subfield ℝ) (c : Colour) (β : ℝ) : Prop :=
  ∀ n, (soloRun A (β, c) (n + 1)).2 = c → (soloRun A (β, c) (n + 1)).1 ≠ β →
    ∀ p ∈ Set.uIcc (soloRun A (β, c) n).1 (soloRun A (β, c) (n + 1)).1,
      |β - p| ∉ K → len A c |β - p| ∈ K

/-- The snare of `c` is set at `x`, and the run of the other colour that starts where
the snare closes is astray, blind to the flight and blind to its own flights. -/
def BadSnare (A : Algorithm) (K : Subfield ℝ) (c : Colour) (x : ℝ) : Prop :=
  Snare A c x ∧ x * lamU A (!c) x ∉ K ∧ Astray A K (!c) (x * lamU A (!c) x) ∧
    FlightBlind A K (!c) (x * lamU A (!c) x) ∧ RevBlind A K (!c) (x * lamU A (!c) x)

/-- If colour `c` flips in place on an interval, it has no bad snare outside `K`. -/
def Tame (A : Algorithm) (K : Subfield ℝ) (c : Colour) : Prop :=
  Plateau A c → ∀ x, 0 < x → x ∉ K → ¬ BadSnare A K c x

/-- What the adversary uses of a countable subfield `K`. -/
structure Gen (A : Algorithm) (K : Subfield ℝ) : Prop where
  count : (K : Set ℝ).Countable
  exc : exc A ⊆ K
  clo : ∀ c o, o ∈ K → len A c o ∈ K
  halts : ∀ c x, 0 < x → Halts A c x
  part : ∀ x, 0 < x → ∃ κ, lamU A κ x ≠ 0 ∧ lamU A κ x ≠ 1
  side : ∀ c, Tame A K c ∨ Flips A K c

lemma Gen.reach (hG : Gen A K) (c : Colour) (x : ℝ) (hx : 0 < x) : Reach A c x :=
  (hG.halts c x hx).reach

/-- Where a colour stays or reaches, the other one does neither. -/
lemma Gen.other (hG : Gen A K) {c : Colour} {x : ℝ} (hx : 0 < x)
    (h : lamU A c x = 0 ∨ lamU A c x = 1) : lamU A (!c) x ≠ 0 ∧ lamU A (!c) x ≠ 1 := by
  obtain ⟨κ, h0, h1⟩ := hG.part x hx
  rcases Bool.eq_or_eq_not κ c with rfl | rfl
  · exact (h.elim h0 h1).elim
  · exact ⟨h0, h1⟩

/-- A colour that keeps outside `K` is tame. -/
lemma Gen.tame_of_keep (hG : Gen A K) {c : Colour} {x : ℝ} (hx : 0 < x) (hxK : x ∉ K)
    (hk : ncU A c x = c) : Tame A K c := by
  refine (hG.side c).resolve_right fun h => ?_
  have := (h x hx hxK).1
  rw [hk] at this
  exact bool_not_ne c this.symm

/-! ## Arithmetic modulo `K` -/

lemma comb {a b x : ℝ} (ha : a ∈ K) (hb : b ∈ K) (p q : ℚ) (hx : x = p * a + q * b) : x ∈ K := by
  rw [hx]
  exact K.add_mem (K.mul_mem (SubfieldClass.ratCast_mem K p) ha)
    (K.mul_mem (SubfieldClass.ratCast_mem K q) hb)

lemma sig_nmem {σ x y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : y ∉ K) (hx : x = σ * y) : x ∉ K := by
  rcases hσ with rfl | rfl
  · rw [hx, one_mul]; exact hy
  · rw [hx, neg_one_mul]; exact neg_nmem hy

lemma sig_ne {σ t a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : a ≠ b) : t + σ * a ≠ t + σ * b := by
  intro h'
  rcases hσ with rfl | rfl
  · exact h (by linarith)
  · exact h (by linarith)

lemma sig_ne_self {σ t a : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : a ≠ 0) : t + σ * a ≠ t := by
  simpa using sig_ne (t := t) hσ h

lemma nmem_ne_zero {x : ℝ} (h : x ∉ K) : x ≠ 0 := fun h0 => h (h0 ▸ K.zero_mem)

lemma exists_sig (u w : ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ w = u + σ * |u - w| ∧ u = w + -σ * |u - w| := by
  rcases le_total u w with h' | h'
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> rw [abs_of_nonpos (by linarith)] <;> ring
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> ring

lemma abs_nmem {x : ℝ} (h : x ∉ K) : |x| ∉ K := by
  rcases abs_choice x with h' | h' <;> rw [h']
  · exact h
  · exact neg_nmem h

lemma neg_sig {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by
  rcases hσ with rfl | rfl <;> simp

lemma sig_abs {σ t o : ℝ} (hσ : σ = 1 ∨ σ = -1) : |t - (t + σ * o)| = |o| := by
  rw [show t - (t + σ * o) = -(σ * o) by ring, abs_neg, abs_mul]
  rcases hσ with rfl | rfl <;> simp

/-- A robot at offset `o` from the robot that it reads. -/
lemma dst_off {σ t o : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : Colour) :
    dst A c (t + σ * o) t = t + σ * (o - len A c o) := by
  unfold dst len
  rw [sig_abs hσ]; ring

/-- A robot at `x` that reads a robot at `x + σ v`. -/
lemma dst_fwd {σ x v : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : Colour) :
    dst A c x (x + σ * v) = x + σ * len A c v := by
  unfold dst len
  rw [abs_sub_comm, sig_abs hσ]; ring

/-! ## Reading a flight -/

/-- A robot at `x` reads a robot that flies between `a` and `b` near `a`, at
distance about `e = |a - x|`: the entry is of the same kind as at distance `e`,
and the length of the move avoids four classes modulo `K`. -/
lemma pick (hG : Gen A K) (c : Colour) {x a b e σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : 0 < e)
    (heK : e ∉ K) (ha : a = x + σ * e) (hab : a ≠ b) {z₁ z₂ : ℝ}
    (hz : len A c e ∈ K → z₁ ∉ K ∧ z₂ ∉ K) :
    ∃ p m, p ≠ x ∧ min a b ≤ p ∧ p ≤ max a b ∧ ncU A c |p - x| = ncU A c e ∧
      (m = 0 ↔ lamU A c e = 0) ∧ dst A c x p = x + σ * m ∧
      m - z₁ ∉ K ∧ m + z₁ ∉ K ∧ m - z₂ ∉ K ∧ m + z₂ ∉ K := by
  set y := σ * (b - x) with hy
  have hb : b = x + σ * y := by
    rw [hy]; rcases hσ with rfl | rfl <;> ring
  have hye : y ≠ e := by
    rintro h; rw [h] at hb; exact hab (ha.trans hb.symm)
  have hq : max 0 y ≠ e := by
    rcases le_total 0 y with h | h
    · rw [max_eq_right h]; exact hye
    · rw [max_eq_left h]; exact he.ne
  obtain ⟨v, -, h1, h2, h3, h4, h5⟩ := exists_near hG.count hG.exc c heK hq Set.countable_empty hz
  have hv0 : 0 < v := (le_min (le_max_left _ _) he.le).trans_lt h1
  have hbt : min e y ≤ v ∧ v ≤ max e y := by
    constructor
    · refine le_trans ?_ h1.le
      exact le_min ((min_le_right _ _).trans (le_max_right _ _)) (min_le_left _ _)
    · rcases le_total 0 y with h | h
      · rw [max_eq_right h, max_comm] at h2; exact h2.le
      · rw [max_eq_left h, max_eq_right he.le] at h2; exact h2.le.trans (le_max_left _ _)
  refine ⟨x + σ * v, len A c v, sig_ne_self hσ hv0.ne', ?_, ?_, ?_, ?_, dst_fwd hσ c, h5⟩
  · rw [ha, hb]
    rcases hσ with rfl | rfl
    · rcases min_cases e y with h | h <;> rcases min_cases (x + 1 * e) (x + 1 * y) with h' | h' <;>
        linarith [hbt.1]
    · rcases max_cases e y with h | h <;>
        rcases min_cases (x + -1 * e) (x + -1 * y) with h' | h' <;> linarith [hbt.2]
  · rw [ha, hb]
    rcases hσ with rfl | rfl
    · rcases max_cases e y with h | h <;> rcases max_cases (x + 1 * e) (x + 1 * y) with h' | h' <;>
        linarith [hbt.2]
    · rcases min_cases e y with h | h <;>
        rcases max_cases (x + -1 * e) (x + -1 * y) with h' | h' <;> linarith [hbt.1]
  · rw [abs_sub_comm, sig_abs hσ, abs_of_pos hv0]; exact h3
  · rw [← h4]
    unfold len
    rw [abs_of_pos hv0, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hv0.ne', Or.inr⟩

/-! ## Runs next to a frozen robot -/

/-- A robot of colour `c` at offset `o` from a frozen robot completes cycles that
keep its colour and move it by lengths of `K`, up to the offset `o'`. -/
inductive KRun (A : Algorithm) (K : Subfield ℝ) (c : Colour) : ℝ → ℝ → Prop
  | nil (o : ℝ) : KRun A K c o o
  | step {o o' : ℝ} : ncU A c |o| = c → len A c o ∈ K → o - len A c o ≠ 0 →
      KRun A K c (o - len A c o) o' → KRun A K c o o'

lemma KRun.mem {c : Colour} {o o' : ℝ} (h : KRun A K c o o') : o' - o ∈ K := by
  induction h with
  | nil o => rw [sub_self]; exact K.zero_mem
  | step _ h2 _ _ ih => exact comb ih h2 1 (-1) (by push_cast; ring)

lemma KRun.ne {c : Colour} {o o' : ℝ} (h : KRun A K c o o') : o ≠ 0 → o' ≠ 0 := by
  induction h with
  | nil o => exact id
  | step _ _ h3 _ ih => exact fun _ => ih h3

lemma KRun.go (i : Fin 2) {c : Colour} {Q : RS} {t σ o o' : ℝ} (h : KRun A K c o o')
    (hσ : σ = 1 ∨ σ = -1) (hr : Q.reads c t) (hf : ∀ x, x ≠ t → Q.free x) : o ≠ 0 →
    Go δ A (fun _ => False) (Cf i (.idle (t + σ * o) c) Q) (Cf i (.idle (t + σ * o') c) Q) := by
  induction h with
  | nil o => exact fun _ => Go.refl _
  | step h1 _ h3 _ ih =>
    intro ho
    refine (((st_cyc i hr (sig_ne_self hσ ho).symm (hf _ (sig_ne_self hσ ho))
      (hf _ (sig_ne_self hσ h3)) (by rw [sig_abs hσ]; exact h1) (dst_off hσ c)).mono
        (E' := fun _ => False) (fun _ h => h.elim)).trans (ih h3)).mono fun _ h => h.elim

lemma KRun.go' (i : Fin 2) {c : Colour} {P : RS} {t σ o o' : ℝ} (h : KRun A K c o o')
    (hσ : σ = 1 ∨ σ = -1) (hr : P.reads c t) (hf : ∀ x, x ≠ t → P.free x) (ho : o ≠ 0) :
    Go δ A (fun _ => False) (Cf i P (.idle (t + σ * o) c)) (Cf i P (.idle (t + σ * o') c)) := by
  rw [Cf_swap i P, Cf_swap i P]; exact h.go (other i) hσ hr hf ho

lemma KRun.keepRun {c : Colour} {o o' : ℝ} (h : KRun A K c o o') :
    ncU A c |o'| ≠ c → KeepRun A c 0 o o' := by
  induction h with
  | nil o =>
    intro hf
    exact .stop o (by rw [zero_sub, abs_neg]; exact hf)
  | step h1 _ _ _ ih =>
    intro hf
    refine .step _ _ (by rw [zero_sub, abs_neg]; exact h1) ?_
    have e : ∀ o : ℝ, o + (0 - o) * lamU A c |0 - o| = o - len A c o := by
      intro o; unfold len; rw [zero_sub, abs_neg]; ring
    rw [e]
    exact ih hf

/-- In a snare whose keep-run is empty, the other colour heads for the midpoint. -/
lemma Snare.half {c : Colour} {x : ℝ} (h : Snare A c x)
    (hf : ncU A c |x - x * lamU A (!c) x| = !c) : x - x * lamU A (!c) x = x * lamU A (!c) x := by
  obtain ⟨-, -, hr, -⟩ := h
  revert hr
  generalize x - x * lamU A (!c) x = a at hf ⊢
  generalize x * lamU A (!c) x = b
  intro hr
  cases hr with
  | stop _ _ => rfl
  | step _ _ hk _ =>
    rw [zero_sub, abs_neg, hf] at hk
    exact absurd hk (bool_not_ne c)

/-- The run stops at an entry that flips, or at a length outside `K`. -/
lemma exists_krun (K : Subfield ℝ) {c : Colour} {x : ℝ} (h : Reach A c x) :
    ∀ o, |o| = x → o ≠ 0 → ∃ o', KRun A K c o o' ∧ (ncU A c |o'| = !c ∨ len A c o' ∉ K) := by
  induction h with
  | flip x hf =>
    rintro o rfl _
    exact ⟨o, .nil o, Or.inl (bool_eq_not_of_ne hf)⟩
  | keep x hk hl _ ih =>
    rintro o rfl ho
    by_cases hK : len A c o ∈ K
    · have hne : o - len A c o ≠ 0 := by
        unfold len
        rw [show o - o * lamU A c |o| = o * (1 - lamU A c |o|) by ring]
        exact mul_ne_zero ho (sub_ne_zero.2 (Ne.symm hl))
      obtain ⟨o', h1, h2⟩ := ih (o - len A c o) (by
        unfold len
        rw [show o - o * lamU A c |o| = (1 - lamU A c |o|) * o by ring, abs_mul]) hne
      exact ⟨o', .step hk hK hne h1, h2⟩
    · exact ⟨o, .nil o, Or.inr hK⟩

end

end RegularLights
