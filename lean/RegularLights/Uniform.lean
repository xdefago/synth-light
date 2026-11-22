import RegularLights.Zones

/-!
# Fixed units: the in-flight livelock, and distance-independent entries

`Zones.lean` leaves out the algorithms in which a colour flips at every small
distance and heads for the other robot. The simplest of them has, at every
distance up to some `X`, the shape `(o,o) ↦ (h, 1)`, `(h,h) ↦ (o, 1/2)`. The
in-flight livelock of `Strategies.lean` refutes it with unit Looks: it only
visits distances that shrink.

Together with `FixedUnit.lean` and `Zones.lean` this refutes, with a common
known unit, every algorithm whose same-colour entries do not depend on the
distance (`no_rendezvous_of_distance_independent`). The mixed-colour entries
are unrestricted, and may depend on the distance.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm}

/-- Both robots idle with colour `o`, at distance at most `X`. -/
def Near (o : Colour) (X : ℝ) (c : Config) : Prop :=
  ∃ (a b : ℝ) (n0 n1 : Colour) (d0 l0 d1 l1 : ℝ), a ≠ b ∧ |b - a| ≤ X ∧
    c = cfg2 0 ⟨a, o, .look, n0, d0, l0⟩ ⟨b, o, .look, n1, d1, l1⟩

/-- One period of the in-flight livelock, with unit Looks. -/
def flightU (o : Colour) (a b : ℝ) : Seg :=
  [(0, unitLook o b a), (1, unitLook o a b), (0, .bw), (0, .ew), (1, .bw), (1, .ew),
   (0, .bm b), (0, .em), (1, .bm a), (0, unitLook (!o) ((a + b) / 2) b), (1, .em),
   (1, unitLook (!o) b a), (0, .bw), (0, .ew), (0, .bm (b + ((a + b) / 2 - b) * (1 / 2))),
   (0, .em), (1, .bw), (1, .ew), (1, .bm (a + (b - a) * (1 / 2))), (1, .em)]

lemma flightU_ok (o n0 n1 : Colour) (a b d0 l0 d1 l1 : ℝ) (hab : a ≠ b)
    (hno : ncU A o |b - a| = !o) (hlo : lamU A o |b - a| = 1)
    (hnh2 : ncU A (!o) (|b - a| / 2) = o) (hlh2 : lamU A (!o) (|b - a| / 2) = 1 / 2)
    (hnh : ncU A (!o) |b - a| = o) (hlh : lamU A (!o) |b - a| = 1 / 2) :
    SegOK δ A (cfg2 0 ⟨a, o, .look, n0, d0, l0⟩ ⟨b, o, .look, n1, d1, l1⟩) (flightU o a b) ∧
    segEnd A (cfg2 0 ⟨a, o, .look, n0, d0, l0⟩ ⟨b, o, .look, n1, d1, l1⟩) (flightU o a b) =
      cfg2 0 ⟨b + ((a + b) / 2 - b) * (1 / 2), o, .look, o, b + ((a + b) / 2 - b) * (1 / 2),
          b + ((a + b) / 2 - b) * (1 / 2)⟩
        ⟨a + (b - a) * (1 / 2), o, .look, o, a + (b - a) * (1 / 2), a + (b - a) * (1 / 2)⟩ := by
  have hba : b ≠ a := hab.symm
  have hx : |a - b| = |b - a| := abs_sub_comm a b
  have hm : |(a + b) / 2 - b| = |b - a| / 2 := by
    have : (a + b) / 2 - b = -((b - a) / 2) := by ring
    rw [this, abs_neg, abs_div, abs_two]
  have hmb : (a + b) / 2 ≠ b := fun h => hab (by linarith)
  have hmin : min b a ≤ (a + b) / 2 := by
    rcases le_total a b with h | h
    · exact min_le_iff.2 (Or.inr (by linarith))
    · exact min_le_iff.2 (Or.inl (by linarith))
  have hmax : (a + b) / 2 ≤ max b a := by
    rcases le_total a b with h | h
    · exact le_max_iff.2 (Or.inl (by linarith))
    · exact le_max_iff.2 (Or.inr (by linarith))
  have he0b : b + ((a + b) / 2 - b) * (1 / 2) ≠ b := fun h => hab (by linarith)
  have he0a : b + ((a + b) / 2 - b) * (1 / 2) ≠ a := fun h => hab (by linarith)
  have he01 : b + ((a + b) / 2 - b) * (1 / 2) ≠ a + (b - a) * (1 / 2) :=
    fun h => hab (by linarith)
  have hd0 : a + (b - a) * 1 = b := by ring
  have hd1 : b + (a - b) * 1 = a := by ring
  simp only [segsimp, flightU, hab, hba, hx, hm, hmb, hmin, hmax, he0b, he0a, he01, he01.symm,
    hno, hnh2, hnh, hlo, hlh2, hlh, hd0, hd1]

lemma frames_flightU (o : Colour) (a b : ℝ) (hab : a ≠ b) :
    ∀ x ∈ flightU o a b, UnitFrame (fun _ => 1) x := by
  have hmb : (a + b) / 2 ≠ b := fun h => hab (by linarith)
  simp only [flightU, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    unitFrame_bw, unitFrame_ew, unitFrame_bm, unitFrame_em, and_true, true_and]
  exact ⟨unitFrame_unitLook _ _ _ _ hab.symm, unitFrame_unitLook _ _ _ _ hab,
    unitFrame_unitLook _ _ _ _ hmb, unitFrame_unitLook _ _ _ _ hab.symm⟩

/-- **Reach and halve (the in-flight livelock, distance by distance).** Suppose
that at every distance up to `X` a robot of colour `o` reading `o` flips and
heads for the other robot, and a robot of the other colour reading its own
colour flips and heads for the midpoint. Then the algorithm fails, even with a
common known unit. -/
theorem no_rendezvous_of_reach_and_halve {o : Colour} {X : ℝ} (hX : 0 < X)
    (ho : ∀ x, 0 < x → x ≤ X → ncU A o x = !o ∧ lamU A o x = 1)
    (hh : ∀ x, 0 < x → x ≤ X → ncU A (!o) x = o ∧ lamU A (!o) x = 1 / 2) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine not_unitOne_of_steps (Near o X) (startAt o X) (initial_startAt o hX)
    ⟨0, X, o, o, 0, 0, X, X, hX.ne, by simp [abs_of_pos hX], rfl⟩ ?_
  rintro c ⟨a, b, n0, n1, d0, l0, d1, l1, hab, hd, rfl⟩ r
  have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨hno, hlo⟩ := ho _ hpos hd
  obtain ⟨hnh, hlh⟩ := hh _ hpos hd
  obtain ⟨hnh2, hlh2⟩ := hh (|b - a| / 2) (by linarith) (by linarith)
  obtain ⟨ok, hend⟩ := flightU_ok (δ := δ) (A := A) o n0 n1 a b d0 l0 d1 l1 hab hno hlo hnh2 hlh2
    hnh hlh
  refine ⟨flightU o a b, ok, ?_, by fin_cases r <;> simp [flightU], frames_flightU o a b hab⟩
  rw [hend]
  refine ⟨_, _, _, _, _, _, _, _, fun h => hab (by linarith), ?_, rfl⟩
  have : a + (b - a) * (1 / 2) - (b + ((a + b) / 2 - b) * (1 / 2)) = -((b - a) / 4) := by ring
  rw [this, abs_neg, abs_div]
  have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  rw [h4]
  linarith

/-- A keep-run through entries that do not depend on the distance never ends. -/
lemma not_reach_of_const {κ : Colour} (hk : ∀ x, 0 < x → ncU A κ x = κ) :
    ∀ x, Reach A κ x → 0 < x → False := by
  intro x h
  induction h with
  | flip x hf => exact fun hx => hf (hk x hx)
  | keep x _ hl _ ih =>
    intro hx
    exact ih (mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hl))) hx)

/-- **Distance-independent same-colour entries.** If what a robot does on
reading its own colour does not depend on the distance, the algorithm does not
solve rendezvous, even with a common known unit. What it does on reading the
other colour is unrestricted and may depend on the distance. -/
theorem no_rendezvous_of_distance_independent
    (hc : ∀ κ x y, 0 < x → 0 < y → ncU A κ x = ncU A κ y ∧ lamU A κ x = lamU A κ y) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have hn : ∀ κ x, 0 < x → ncU A κ x = ncU A κ 1 := fun κ x hx => (hc κ x 1 hx one_pos).1
  have hlam : ∀ κ x, 0 < x → lamU A κ x = lamU A κ 1 := fun κ x hx => (hc κ x 1 hx one_pos).2
  by_cases hk : ∃ κ, ncU A κ 1 = κ
  · -- some colour is kept: an endless keep-run
    obtain ⟨κ, hκ⟩ := hk
    exact no_rendezvous_of_endless_keep_run one_pos
      (fun h => not_reach_of_const (fun x hx => (hn κ x hx).trans hκ) 1 h one_pos)
  · push_neg at hk
    by_cases hH : ∃ κ, lamU A κ 1 = 1 / 2
    · obtain ⟨h, hh⟩ := hH
      by_cases hO : lamU A (!h) 1 = 1
      · -- reach and halve: the in-flight livelock
        refine no_rendezvous_of_reach_and_halve (o := !h) one_pos ?_ ?_
        · intro x hx _
          exact ⟨by rw [hn _ x hx]; exact bool_eq_not_of_ne (hk _), by rw [hlam _ x hx]; exact hO⟩
        · intro x hx _
          rw [Bool.not_not]
          exact ⟨by rw [hn _ x hx]; exact bool_eq_not_of_ne (hk _), by rw [hlam _ x hx]; exact hh⟩
      · -- always flip, never all the way: the write window
        refine no_rendezvous_of_always_flip ?_ ?_ ?_
        · intro κ x hx
          rw [hn κ x hx]; exact hk κ
        · intro κ x hx
          rw [hlam κ x hx]
          rcases Bool.eq_or_eq_not κ h with rfl | rfl
          · rw [hh]; norm_num
          · exact hO
        · intro κ x hx h0
          rw [hlam κ x hx] at h0
          rw [hlam _ x hx]
          rcases Bool.eq_or_eq_not κ h with rfl | rfl
          · rw [hh] at h0; norm_num at h0
          · rw [Bool.not_not, hh]; norm_num
    · -- no halve-and-flip entry
      push_neg at hH
      exact no_rendezvous_of_no_halve_flip
        (fun κ x hx hl => absurd ((hlam κ x hx).symm.trans hl) (hH κ))

end

end RegularLights
