import RegularLights.AnyMovesBase

/-!
# Fixed units: solo runs

One robot is frozen in its write window and shows both colours; the other one runs
next to it. `soloRun` gives its offset and its colour after each cycle.

* `soloRun_go`: the adversary plays such a run, as long as it does not reach the
  frozen robot.
* `soloRun_flip`: an endless run changes its colour again and again, since the runs
  that keep the colour end.
* `no_rendezvous_of_repeat`: an endless run in which a colour flips infinitely often
  with one signed length makes the algorithm fail. The robots take turns at being
  frozen at such a phase, while the other one runs along the same orbit.
* `Astray.repeats`: a run that is astray (`Astray`) repeats a length, when its colour
  moves by finitely many lengths of `K` while it flips at the distances outside `K`.
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {K : Subfield ℝ}

lemma soloRun_zero (p : ℝ × Colour) : soloRun A p 0 = p := rfl

lemma soloRun_succ (p : ℝ × Colour) (n : ℕ) : soloRun A p (n + 1) = soloStep A (soloRun A p n) :=
  Function.iterate_succ_apply' _ _ _

/-- A robot runs next to the frozen one. -/
lemma soloRun_go (i : Fin 2) {Q : RS} {t σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : ∀ κ, Q.reads κ t)
    (hf : ∀ x, x ≠ t → Q.free x) (p : ℝ × Colour) (m : ℕ) : ∀ n, (∀ k, k ≤ m + n → (soloRun A p k).1 ≠ 0) →
    Go δ A (fun _ => False) (Cf i (.idle (t + σ * (soloRun A p m).1) (soloRun A p m).2) Q)
      (Cf i (.idle (t + σ * (soloRun A p (m + n)).1) (soloRun A p (m + n)).2) Q) := by
  intro n
  induction n with
  | zero => exact fun _ => Go.refl _
  | succ n ih =>
    intro h
    have h1 := h (m + n) (by omega)
    have h2 := h (m + n + 1) (by omega)
    rw [← add_assoc]
    refine ((ih fun k hk => h k (by omega)).trans (E' := fun _ => False)
      ((st_cyc i (Q := Q) (p := t) (hr _) (sig_ne_self hσ h1).symm (hf _ (sig_ne_self hσ h1))
        (hf _ (sig_ne_self hσ h2)) ?_ ?_).mono fun _ h => h.elim)).mono fun _ h => h.elim
    · rw [sig_abs hσ, soloRun_succ]; rfl
    · rw [soloRun_succ]; exact dst_off hσ _

/-- Keep-runs end, so an endless run changes its colour again and again. -/
lemma soloRun_flip (hR : ∀ c x, 0 < x → Reach A c x) {p : ℝ × Colour} (h : SoloEndless A p) (N : ℕ) :
    ∃ n, N ≤ n ∧ (soloRun A p n).2 = (soloRun A p N).2 ∧
      ncU A (soloRun A p n).2 |(soloRun A p n).1| = !(soloRun A p n).2 := by
  have key : ∀ c x, Reach A c x → ∀ N, (soloRun A p N).2 = c → |(soloRun A p N).1| = x →
      ∃ n, N ≤ n ∧ (soloRun A p n).2 = c ∧ ncU A (soloRun A p n).2 |(soloRun A p n).1| = !(soloRun A p n).2 := by
    intro c x hx
    induction hx with
    | flip x hf =>
      intro N h1 h2
      exact ⟨N, le_rfl, h1, by rw [h1, h2]; exact bool_eq_not_of_ne hf⟩
    | keep x hk hl _ ih =>
      intro N h1 h2
      obtain ⟨n, g1, g2, g3⟩ := ih (N + 1) (by rw [soloRun_succ]; unfold soloStep; rw [h1, h2]; exact hk) (by
        rw [soloRun_succ]; unfold soloStep len
        rw [h1, h2, ← h2, show (soloRun A p N).1 - (soloRun A p N).1 * lamU A c |(soloRun A p N).1| =
          (1 - lamU A c |(soloRun A p N).1|) * (soloRun A p N).1 by ring, abs_mul])
      exact ⟨n, by omega, g2, g3⟩
  exact key _ _ (hR _ _ (abs_pos.2 (h N))) N rfl rfl

/-- The phases of the run at which colour `κ` flips with the signed length `s`. -/
def Beat (A : Algorithm) (p : ℝ × Colour) (κ : Colour) (s : ℝ) (n : ℕ) : Prop :=
  (soloRun A p n).2 = κ ∧ ncU A κ |(soloRun A p n).1| = !κ ∧ len A κ (soloRun A p n).1 = s

/-- **An endless run that repeats a length.** -/
theorem no_rendezvous_of_repeat {p : ℝ × Colour} (h : SoloEndless A p) {κ : Colour} {s : ℝ}
    (hs : ∀ N, ∃ n, N ≤ n ∧ Beat A p κ s n) : ¬ SolvesRendezvousUnitOne δ A := by
  -- robot `i` is frozen at a phase, the other robot is idle at the next one
  set J : Fin 2 → Config → Prop := fun i cf => ∃ (t σ : ℝ) (n : ℕ), (σ = 1 ∨ σ = -1) ∧
    Beat A p κ s n ∧ Cf i (.win t κ (!κ) (t + σ * s)) (.idle (t + σ * (soloRun A p n).1) κ) cf with hJ
  have step : ∀ i cf, J i cf → ∃ l : Seg, SegOK δ A cf l ∧ J (other i) (segEnd A cf l) ∧
      (∀ r, r = i → (r, Event.em) ∈ l) ∧ ∀ x ∈ l, UnitFrame (fun _ => 1) x := by
    rintro i cf ⟨t, σ, n, hσ, ⟨a1, a2, a3⟩, hcf⟩
    have hσ' := neg_sig hσ
    set u := t + σ * (soloRun A p n).1 with hu
    have hut : u ≠ t := sig_ne_self hσ (h n)
    obtain ⟨m, hm, b1, b2, b3⟩ := hs (n + 1)
    have hn1 : soloRun A p (n + 1) = ((soloRun A p n).1 - s, !κ) := by
      rw [soloRun_succ]; unfold soloStep; rw [a1, a2, a3]
    have hne : t + σ * s ≠ u := by
      have := h (n + 1)
      rw [hn1] at this
      exact sig_ne hσ fun h' => this (by rw [← h']; ring)
    have hback : t + σ * s = u + -σ * (soloRun A p (n + 1)).1 := by rw [hn1, hu]; ring
    have hrun := soloRun_go (δ := δ) (A := A) i (Q := .win u κ (!κ) (t + σ * ((soloRun A p n).1 - s))) (t := u)
      hσ' (fun κ' => ⟨Bool.eq_or_eq_not κ' κ, rfl⟩) (fun _ h => Or.inl h) p (n + 1) (m - (n + 1))
      (fun k _ => h k)
    rw [← hback, show n + 1 + (m - (n + 1)) = m by omega, b1, hn1] at hrun
    have hdest : t + σ * ((soloRun A p n).1 - s) = u + -σ * s := by rw [hu]; ring
    have hlook : Go δ A (fun _ => False) (Cf i (.win t κ (!κ) (t + σ * s)) (.idle u κ))
        (Cf i (.win t κ (!κ) (t + σ * s)) (.win u κ (!κ) (t + σ * ((soloRun A p n).1 - s)))) :=
      st_look' i (P := .win t κ (!κ) (t + σ * s)) (p := t)
        ⟨Or.inl rfl, rfl⟩ hut.symm (Or.inl hut) (by rw [sig_abs hσ]; exact a2)
        (by rw [← a3]; exact dst_off hσ κ)
    obtain ⟨l, ok, hl, em, fr⟩ := (hlook.trans
      ((st_off i (Q := .win u κ (!κ) _) (Or.inl (Or.inl hut.symm))).trans
      ((st_land i (Q := .win u κ (!κ) _) (Or.inl hne)).trans hrun))) cf hcf
    refine ⟨l, ok, ⟨u, -σ, m, hσ', ⟨b1, b2, b3⟩, ?_⟩, fun r hr => em r (Or.inr (Or.inr (Or.inl hr))), fr⟩
    rw [Cf_swap, other_other, ← hdest]
    exact hl
  obtain ⟨n, -, a1, a2, a3⟩ := hs 0
  set o := (soloRun A p n).1 with ho
  have ho0 : o ≠ 0 := h n
  obtain ⟨σ, hσ, hσo⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 + σ * o = |o| := by
    rcases abs_choice o with h' | h' <;> rw [h']
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr rfl, by ring⟩
  have hab : |o| ≠ 0 := abs_ne_zero.2 ho0
  have hgo : Go δ A (fun _ => False) (Cf 0 (.idle 0 κ) (.idle |o| κ))
      (Cf 0 (.win 0 κ (!κ) (0 + σ * s)) (.idle |o| κ)) :=
    st_look 0 (Q := .idle |o| κ) (p := |o|) ⟨rfl, rfl⟩ hab (Ne.symm hab)
      (by rw [sub_zero, abs_abs]; exact a2) (by rw [← hσo, ← a3]; exact dst_fwd hσ κ)
  obtain ⟨l, ok, hl, -, fr⟩ := hgo (startAt κ |o|) ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  refine not_unitOne_of_steps_pre (fun cf => ∃ i, J i cf) (startAt κ |o|)
    (initial_startAt κ (abs_pos.2 ho0)) l ok fr ⟨0, 0, σ, n, hσ, ⟨a1, a2, a3⟩, ?_⟩ ?_
  · rw [← ho, hσo]; exact hl
  · rintro cf ⟨i, hcf⟩ r
    obtain ⟨l, ok, hl, em, fr⟩ := step i cf hcf
    rcases eq_or_other i r with rfl | rfl
    · exact ⟨l, ok, ⟨_, hl⟩, em _ rfl, fr⟩
    · obtain ⟨l', ok', hl', em', fr'⟩ := step _ _ hl
      refine ⟨l ++ l', (SegOK_append _ _ _).2 ⟨ok, ok'⟩, ⟨_, by rw [segEnd_append]; exact hl'⟩,
        List.mem_append_right _ (em' _ rfl), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h | h
      exacts [fr x h, fr' x h]

/-- A run that is astray repeats a length, when the lengths of `K` by which its first
colour moves while it flips, at the distances outside `K`, are finitely many. -/
lemma Astray.repeats (hR : ∀ c x, 0 < x → Reach A c x) {c : Colour} {β : ℝ} (hβ : β ∉ K)
    (h : Astray A K c β)
    (hfin : {s | s ∈ K ∧ ∃ x, 0 < x ∧ x ∉ K ∧ ncU A c x = !c ∧ len A c x = s}.Finite) :
    ∃ s, ∀ N, ∃ n, N ≤ n ∧ Beat A (β, c) c s n := by
  have hE : SoloEndless A (β, c) := fun n => (h n).1
  set V := {s | s ∈ K ∧ ∃ x, 0 < x ∧ x ∉ K ∧ ncU A c x = !c ∧ len A c x = s} with hV
  -- colour `c` flips again and again
  have hflip : ∀ N, ∃ n, N ≤ n ∧ (soloRun A (β, c) n).2 = c ∧
      ncU A c |(soloRun A (β, c) n).1| = !c := by
    intro N
    obtain ⟨n, h1, h2, h3⟩ := soloRun_flip hR hE N
    rcases Bool.eq_or_eq_not (soloRun A (β, c) n).2 c with h4 | h4
    · exact ⟨n, h1, h4, by rw [h4] at h3; exact h3⟩
    · obtain ⟨m, g1, g2, g3⟩ := soloRun_flip hR hE (n + 1)
      have h5 : (soloRun A (β, c) (n + 1)).2 = c := by
        rw [soloRun_succ]; unfold soloStep
        show ncU A (soloRun A (β, c) n).2 |(soloRun A (β, c) n).1| = c
        rw [h3, h4, Bool.not_not]
      rw [h5] at g2
      exact ⟨m, by omega, g2, by rw [g2] at g3; exact g3⟩
  choose f hf1 hf2 hf3 using hflip
  have hmem : ∀ N, len A c (soloRun A (β, c) (f N)).1 ∈ insert (len A c β) (V ∪ (fun s => -s) '' V) := by
    intro N
    obtain ⟨h1, h2⟩ := h (f N)
    obtain ⟨h3, h4⟩ := h2 (hf2 N)
    rcases h4 with h4 | h4
    · exact Or.inl (by rw [h4])
    · refine Or.inr ?_
      have hoK : (soloRun A (β, c) (f N)).1 ∉ K := fun h' => hβ (by simpa using K.add_mem h3 h')
      have h5 := hf3 N
      set o := (soloRun A (β, c) (f N)).1
      have hV' : ∀ s, len A c |o| = s → s ∈ K → s ∈ V := fun s hs hsK =>
        ⟨hsK, |o|, abs_pos.2 h1, abs_nmem hoK, h5, hs⟩
      rcases len_abs_or (A := A) c o with h6 | h6
      · exact Or.inl (hV' _ h6 h4)
      · exact Or.inr ⟨-len A c o, hV' _ h6 (K.neg_mem h4), neg_neg _⟩
  have hFin : (insert (len A c β) (V ∪ (fun s => -s) '' V)).Finite :=
    (hfin.union (hfin.image _)).insert _
  haveI := hFin.to_subtype
  obtain ⟨⟨s, _⟩, hs⟩ := Finite.exists_infinite_fiber
    (fun N => (⟨_, hmem N⟩ : ↥(insert (len A c β) (V ∪ (fun s => -s) '' V))))
  refine ⟨s, fun N => ?_⟩
  obtain ⟨k, hk, hNk⟩ := (Set.infinite_coe_iff.1 hs).exists_gt N
  exact ⟨f k, hNk.le.trans (hf1 k), hf2 k, hf3 k, congrArg Subtype.val hk⟩

end

end RegularLights
