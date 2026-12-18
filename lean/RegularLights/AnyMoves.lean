import RegularLights.SoloRuns

/-!
# Fixed units: arbitrary moves

`no_rendezvous_of_no_snare`: an algorithm fails with a common known unit, whatever its
moves, unless some colour `c` has all of the following:

* on some interval of distances, countably many aside, `c` flips in place
  (`Plateau`);
* its snare is set at distances (`Snare`) where the run of the other colour from the
  point where the snare closes never ends (`SoloEndless`), and the other colour moves
  there by uncountably many lengths, the offsets `h` where the snare closes. The snare:
  `c` flips in place at `x`, the other colour flips at `x` and leaves the robot at an
  offset `x - h`, and a run of colour `c` from there keeps the colour up to the offset
  `h`, where `c` flips and heads exactly for the other robot;
* at uncountably many distances `c` is kept, or the other colour is kept where `c`
  flips in place;
* the other colour, while it flips, moves by infinitely many lengths, each of them at
  uncountably many distances;
* for some `r > 0`, where the other colour keeps itself at a distance below `r`, it
  moves by countably many lengths only;
* on some interval of distances the other colour moves by countably many lengths
  only;
* for some `r > 0`, at distances below `r` the other colour moves by countably many
  lengths only, or it flips at uncountably many of the offsets `h` above.

So an algorithm fails when its entries that change the colour move by fractions of the
way from a countable set, or by lengths from a finite set, whatever its entries that
keep the colour (`no_rendezvous_of_fractions_or_lengths`); when each colour, in every
interval `(0, r)`, keeps itself and moves at uncountably many distances, by fractions
from a countable set (`no_rendezvous_of_keep_fractions`); when each colour takes each
length of move other than `0` at countably many distances only and moves, in every
interval, at uncountably many distances, whatever its fractions
(`no_rendezvous_of_countable_lengths_any`); when the length of move of each colour is a
continuous function of the distance, constant on no interval
(`no_rendezvous_of_continuous_lengths`); and when it always changes its colour on
reading its own colour (`no_rendezvous_of_always_flips`).

## The forms

The adversary comes back to one of three forms (`Lv`), with `x - l ∉ K` or `u - w ∉ K`:

* `fly`: one robot flies from `s` to `l`, the other is idle at `x` with the same
  colour;
* `opn`: the same, but the robot has not left its write window at `s`;
* `nul`: one robot is frozen at `u` while it flips `c` in place, the other is idle at
  `w` with the new colour, and no bad snare of `c` (`BadSnare`) is set at that
  distance.

From each of them it reaches another one after both robots have completed a move, or
the robot that was frozen or flying has and the roles are exchanged (`Pr`, `lv_step`).

## Where the snare matters

A robot that reads a flight gets a move whose length avoids what the adversary wants
to avoid, unless it flips in place at all the distances that it can read but
countably many. Then it flips in place, and the adversary uses the form `nul`, which
needs that no bad snare is set at the distance of the landing point. When the snare
closes, that is when a robot is about to land exactly on the frozen one, the other
robot runs next to it, and the adversary gets a form unless this run is astray and
blind to the flight (`run_exit`). The run sees the flight of the frozen robot at a
good distance when it reads it there, with the colour of the flight: if it keeps the
colour, it flies off (`s2_keep_at`); if it flips, it freezes on its way, and the other
robot lands next to it with its old colour and runs there by lengths of `K`
(`s2_flip_at`). The frozen robot owes a move to the start of the run; it may also land
there while the run flies with its first colour, and read that flight (`s2_rev`, the
reverse read), so the run must also be blind to its own flights (`run_exit'`). A run
that is astray comes back to its start (`repeat_of_return`), or has its first colour
again at another offset, where it reads the flight at every distance of an interval
(`exists_dist_interval`). If it keeps its first colour at its start, the frozen robot
reads its first flight at every distance from `0` to the length of that step
(`not_revBlind_of_keep`). The remaining case is `Dead`. For a
colour that always flips it is never reached for good: the idle robot moves before
the other one takes off, by lengths of `K` (`walk_K`), or to the midpoint
(`snare_start`). And an astray run repeats a length when the other colour moves by
finitely many lengths, each at uncountably many distances, while it flips
(`Astray.repeats`); the algorithm then fails (`no_rendezvous_of_repeat`).
-/

namespace RegularLights

noncomputable section

variable {δ : ℝ} {A : Algorithm} {K : Subfield ℝ}

/-! ## The three forms -/

/-- `fly`: robot `i` is in flight, and the other robot is idle with the same colour
at an offset outside `K` from the landing point. `opn`: the same, but robot `i` is
still frozen in its write window, with its old colour readable too. `nul`: robot `i`
is frozen in its write window while it flips its colour `c` in place, and the other
robot is idle with the colour that robot `i` is taking, at a distance outside `K`
where the snare is not set. -/
inductive Lv (A : Algorithm) (K : Subfield ℝ) (i : Fin 2) : (Config → Prop) → Prop
  | fly (c : Colour) {s l x : ℝ} : Tame A K c → s ≠ l → x - l ∉ K →
      Lv A K i (Cf i (.fly s c l) (.idle x c))
  | opn {b : Colour} (c : Colour) {s l x : ℝ} : b = !c → s ≠ l → x - l ∉ K →
      Lv A K i (Cf i (.win s b c l) (.idle x c))
  | nul (c : Colour) {u w : ℝ} : u - w ∉ K → InPlace A c |u - w| → ¬ BadSnare A K c |u - w| →
      Plateau A c ∨ Flips A K c → Lv A K i (Cf i (.win u c (!c) u) (.idle w (!c)))

lemma Lv.fly' (i : Fin 2) (c : Colour) {s l x : ℝ} (h0 : Tame A K c) (h1 : s ≠ l)
    (h2 : x - l ∉ K) : Lv A K (other i) (Cf i (.idle x c) (.fly s c l)) := by
  rw [Cf_swap]; exact .fly c h0 h1 h2

lemma Lv.opn' (i : Fin 2) {b : Colour} (c : Colour) {s l x : ℝ} (h0 : b = !c) (h1 : s ≠ l)
    (h2 : x - l ∉ K) : Lv A K (other i) (Cf i (.idle x c) (.win s b c l)) := by
  rw [Cf_swap]; exact .opn c h0 h1 h2

lemma Lv.nul' (i : Fin 2) (c : Colour) {u w : ℝ} (h1 : u - w ∉ K) (h2 : InPlace A c |u - w|)
    (h3 : ¬ BadSnare A K c |u - w|) (h4 : Plateau A c ∨ Flips A K c) :
    Lv A K (other i) (Cf i (.idle w (!c)) (.win u c (!c) u)) := by
  rw [Cf_swap]; exact .nul c h1 h2 h3 h4

/-- From `I` the adversary reaches one of the three forms; if robot `i` is again the
frozen or the flying one, then the other robot has completed a cycle. -/
def Pr0 (δ : ℝ) (A : Algorithm) (K : Subfield ℝ) (i : Fin 2) (I : Config → Prop) : Prop :=
  ∃ (E : Fin 2 → Prop) (j : Fin 2) (J : Config → Prop), Go δ A E I J ∧ Lv A K j J ∧
    (j = other i ∨ E (other i))

/-- The same, and robot `i` has completed a cycle. -/
def Pr (δ : ℝ) (A : Algorithm) (K : Subfield ℝ) (i : Fin 2) (I : Config → Prop) : Prop :=
  ∃ (E : Fin 2 → Prop) (j : Fin 2) (J : Config → Prop), Go δ A E I J ∧ Lv A K j J ∧ E i ∧
    (j = other i ∨ E (other i))

lemma Pr0.pre {i : Fin 2} {E : Fin 2 → Prop} {I J : Config → Prop} (h : Go δ A E I J)
    (hP : Pr0 δ A K i J) : Pr0 δ A K i I := by
  obtain ⟨E', j, J', h1, h2, h3⟩ := hP
  exact ⟨_, j, J', h.trans h1, h2, h3.imp id Or.inr⟩

lemma Pr0.pr {i : Fin 2} {E : Fin 2 → Prop} {I J : Config → Prop} (h : Go δ A E I J) (hi : E i)
    (hP : Pr0 δ A K i J) : Pr δ A K i I := by
  obtain ⟨E', j, J', h1, h2, h3⟩ := hP
  exact ⟨_, j, J', h.trans h1, h2, Or.inl hi, h3.imp id Or.inr⟩

/-! ## From a flight -/

/-- The idle robot reads the flight and keeps its colour. -/
lemma fly_keep (i : Fin 2) (c : Colour) {s l x p d : ℝ} (hT : Tame A K c) (hsl : s ≠ l) (hxl : x ≠ l) (hp : p ≠ x)
    (h1 : min s l ≤ p) (h2 : p ≤ max s l) (hk : ncU A c |p - x| = c) (hd : dst A c x p = d)
    (hxd : x ≠ d) (hld : l - d ∉ K) : Pr δ A K i (Cf i (.fly s c l) (.idle x c)) :=
  ⟨_, _, _, ((st_look' i (P := .fly s c l) ⟨rfl, h1, h2⟩ hp (Or.inr hsl.symm) hk hd).trans
    ((st_land i (Q := .win x c c d) (Or.inl hxl.symm)).trans
      (st_off' i (P := .idle l c) (Or.inl hxl)))), .fly' i c hT hxd hld,
    Or.inr (Or.inl rfl), Or.inl rfl⟩

/-- The one case where the idle robot gets nothing from the flight: at the distance
`e` of the landing point its snare is set, and it flips in place at all the distances
that it can read but countably many. -/
def Dead (A : Algorithm) (K : Subfield ℝ) (c : Colour) (s l x : ℝ) : Prop :=
  InPlace A c |x - l| ∧ BadSnare A K c |x - l| ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ l = x + σ * |x - l| ∧
    {v | min (max 0 (σ * (s - x))) |x - l| < v ∧ v < max (max 0 (σ * (s - x))) |x - l| ∧
      ¬ InPlace A c v}.Countable

lemma fly_core (hG : Gen A K) (i : Fin 2) (c : Colour) {s l x : ℝ} (hsl : s ≠ l)
    (hxlK : x - l ∉ K) (hdead : ¬ Dead A K c s l x) :
    Pr δ A K i (Cf i (.fly s c l) (.idle x c)) := by
  have hxl : x ≠ l := ne_of_sub_nmem hxlK
  obtain ⟨σ, hσ, hl, hx⟩ := exists_sig x l
  set e := |x - l| with he
  have he0 : 0 < e := abs_pos.2 (sub_ne_zero.2 hxl)
  have heK : e ∉ K := abs_nmem hxlK
  have hdl : |l - x| = e := abs_sub_comm _ _
  have key : ∀ m, m - e ∉ K → l - (x + σ * m) ∉ K := fun m hm =>
    sig_nmem hσ (neg_nmem hm) (by rw [hl]; ring)
  have hxd : ∀ m : ℝ, m ≠ 0 → x ≠ x + σ * m := fun m hm => (sig_ne_self hσ hm).symm
  by_cases hk : ncU A c e = c
  · -- it keeps its colour
    have h0 := (hG.reach c e he0).lam_ne_zero hk
    obtain ⟨p, m, g1, g2, g3, g4, g5, g6, g7, -⟩ :=
      pick hG c hσ he0 heK hl hsl.symm (z₁ := e) (z₂ := e) (fun _ => ⟨heK, heK⟩)
    rw [min_comm] at g2
    rw [max_comm] at g3
    exact fly_keep i c (hG.tame_of_keep he0 heK hk) hsl hxl g1 g2 g3 (g4.trans hk) g6 (hxd m fun h => h0 (g5.1 h)) (key m g7)
  have hf : ncU A c e = !c := bool_eq_not_of_ne hk
  by_cases h0 : lamU A c e = 0
  · -- it flips in place at `e`
    have hlen : len A c e = 0 := by unfold len; rw [abs_of_pos he0, h0, mul_zero]
    set q := max 0 (σ * (s - x)) with hq
    have hqe : q ≠ e := by
      intro h
      rcases le_total 0 (σ * (s - x)) with h' | h'
      · rw [hq, max_eq_right h'] at h
        apply hsl
        rw [hl, ← h]
        rcases hσ with rfl | rfl <;> ring
      · rw [hq, max_eq_left h'] at h
        exact he0.ne h
    have hq0 : 0 ≤ q := le_max_left _ _
    -- a distance strictly between `q` and `e` is read on the path
    have path : ∀ v, min q e < v → v < max q e → 0 < v ∧ x + σ * v ≠ x ∧
        min s l ≤ x + σ * v ∧ x + σ * v ≤ max s l ∧ |x + σ * v - x| = v := by
      intro v h1 h2
      have hv0 : 0 < v := (le_min hq0 he0.le).trans_lt h1
      have hs : s = x + σ * (σ * (s - x)) := by rcases hσ with rfl | rfl <;> ring
      refine ⟨hv0, sig_ne_self hσ hv0.ne', ?_, ?_, by rw [abs_sub_comm, sig_abs hσ, abs_of_pos hv0]⟩
      · set y := σ * (s - x)
        rw [hs, hl]
        rcases hσ with rfl | rfl
        · rw [min_le_iff]
          rcases min_lt_iff.1 h1 with h | h
          · exact Or.inl (by linarith [le_max_right 0 y])
          · exact Or.inr (by linarith)
        · rw [min_le_iff]
          rcases lt_max_iff.1 h2 with h | h
          · rcases le_total 0 y with h' | h'
            · rw [hq, max_eq_right h'] at h; exact Or.inl (by linarith)
            · rw [hq, max_eq_left h'] at h; linarith
          · exact Or.inr (by linarith)
      · set y := σ * (s - x)
        rw [hs, hl]
        rcases hσ with rfl | rfl
        · rw [le_max_iff]
          rcases lt_max_iff.1 h2 with h | h
          · rcases le_total 0 y with h' | h'
            · rw [hq, max_eq_right h'] at h; exact Or.inl (by linarith)
            · rw [hq, max_eq_left h'] at h; linarith
          · exact Or.inr (by linarith)
        · rw [le_max_iff]
          rcases min_lt_iff.1 h1 with h | h
          · exact Or.inl (by linarith [le_max_right 0 y])
          · exact Or.inr (by linarith)
    by_cases hP : {v | min q e < v ∧ v < max q e ∧ ¬ InPlace A c v}.Countable
    · -- an interval where the colour flips in place: the second form
      have hplat : Plateau A c := ⟨min q e, max q e, le_min hq0 he0.le, min_lt_max.2 hqe, hP⟩
      obtain ⟨p, m, g1, g2, g3, g4, g5, g6, -⟩ :=
        pick hG c hσ he0 heK hl hsl.symm (z₁ := e) (z₂ := e) (fun _ => ⟨heK, heK⟩)
      rw [min_comm] at g2
      rw [max_comm] at g3
      have hd : dst A c x p = x := by rw [g6, g5.2 h0, mul_zero, add_zero]
      have hd' : dst A c l x = l := by
        unfold dst; rw [← he, h0, mul_zero, add_zero]
      refine ⟨_, _, _, (st_look' i (P := .fly s c l) ⟨rfl, g2, g3⟩ g1 (Or.inr hsl.symm)
        (g4.trans hf) hd).trans ((st_land i (Q := .win x c (!c) x) (Or.inl hxl.symm)).trans
          (st_cyc i (Q := .win x c (!c) x) (p := x) ⟨Or.inl rfl, rfl⟩ hxl (Or.inl hxl.symm)
            (Or.inl hxl.symm) hf hd')), .nul' i c hxlK ⟨hf, h0⟩
            (fun ht => hdead ⟨⟨hf, h0⟩, ht, σ, hσ, hl, hP⟩) (Or.inl hplat), Or.inr (Or.inl rfl),
            Or.inl rfl⟩
    · -- some distance on the path has an entry that moves
      have hex : ∃ φ, ¬ (ty A c φ false ∩ Set.Ioo (min q e) (max q e)).Countable := by
        by_contra hno
        push_neg at hno
        refine hP (((hno c).union (hno (!c))).mono ?_)
        rintro v ⟨h1, h2, h3⟩
        have hv0 := (path v h1 h2).1
        by_cases hkv : ncU A c v = c
        · exact Or.inl ⟨⟨hkv, by simp [(hG.reach c v hv0).lam_ne_zero hkv]⟩, h1, h2⟩
        · have hfv : ncU A c v = !c := bool_eq_not_of_ne hkv
          exact Or.inr ⟨⟨hfv, by simpa using fun h => h3 ⟨hfv, h⟩⟩, h1, h2⟩
      obtain ⟨φ, hφ⟩ := hex
      have hT : φ = c → Tame A K c := by
        rintro rfl
        refine (hG.side φ).resolve_right fun h => hφ (hG.count.mono ?_)
        rintro v ⟨⟨h3, -⟩, h1, h2⟩
        by_contra hvK
        have := (h v (path v h1 h2).1 hvK).1
        rw [h3] at this
        exact bool_not_ne φ this.symm
      obtain ⟨v, h1, h2, h3, h4, h5, -⟩ := exists_moving hG.count hG.exc c φ heK hφ
      obtain ⟨hv0, g1, g2, g3, g4⟩ := path v h1 h2
      have hm : len A c v ≠ 0 := by
        unfold len; rw [abs_of_pos hv0]; exact mul_ne_zero hv0.ne' h4
      by_cases hφc : φ = c
      · subst hφc
        exact fly_keep i φ (hT rfl) hsl hxl g1 g2 g3 (by rw [g4]; exact h3) (dst_fwd hσ φ) (hxd _ hm)
          (key _ h5)
      · have hφ' : φ = !c := bool_eq_not_of_ne hφc
        subst hφ'
        have hd' : dst A c l x = l := by
          unfold dst; rw [← he, h0, mul_zero, add_zero]
        exact ⟨_, _, _, (st_look' i (P := .fly s c l) ⟨rfl, g2, g3⟩ g1 (Or.inr hsl.symm)
          (by rw [g4]; exact h3) (dst_fwd hσ c)).trans
          ((st_land i (Q := .win x c (!c) _) (Or.inl hxl.symm)).trans
          (st_cyc i (Q := .win x c (!c) _) (p := x) ⟨Or.inl rfl, rfl⟩ hxl (Or.inl hxl.symm)
            (Or.inl hxl.symm) hf hd')),
          .opn' i (!c) (Bool.not_not c).symm (hxd _ hm) (key _ h5), Or.inr (Or.inl rfl), Or.inl rfl⟩
  · -- it flips and moves at `e`
    have hlen : len A c e ≠ 0 := by
      unfold len; rw [abs_of_pos he0]; exact mul_ne_zero he0.ne' h0
    obtain ⟨p, m, g1, g2, g3, g4, g5, g6, -, -, g7, -⟩ :=
      pick hG c hσ he0 heK hl hsl.symm (z₁ := e) (z₂ := e - len A c e)
        (fun h => ⟨heK, fun h' => heK (by simpa using K.add_mem h' h)⟩)
    rw [min_comm] at g2
    rw [max_comm] at g3
    have hd' : dst A c l x = x + σ * (e - len A c e) := by
      conv_lhs => rw [hl]
      exact dst_off hσ c
    have hD : x + σ * (e - len A c e) ≠ l := by
      rw [hl]; exact sig_ne hσ (by intro h; exact hlen (by linarith))
    refine ⟨_, _, _, (st_look' i (P := .fly s c l) ⟨rfl, g2, g3⟩ g1 (Or.inr hsl.symm)
      (g4.trans hf) g6).trans ((st_land i (Q := .win x c (!c) _) (Or.inl hxl.symm)).trans
      ((st_look i (Q := .win x c (!c) _) (p := x) ⟨Or.inl rfl, rfl⟩ hxl (Or.inl hxl.symm) hf
        hd').trans
      ((st_off' i (P := .win l c (!c) _) (Or.inl (Or.inl hxl))).trans
      (st_land' i (P := .win l c (!c) _) (Or.inr hD))))), .opn (!c) (Bool.not_not c).symm hD.symm
        (sig_nmem hσ g7 (by ring)), Or.inr (Or.inl rfl), Or.inr ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- A flight with a tame colour always gives something. -/
lemma fly_step (hG : Gen A K) (i : Fin 2) (c : Colour) {s l x : ℝ} (hT : Tame A K c)
    (hsl : s ≠ l) (hxlK : x - l ∉ K) : Pr δ A K i (Cf i (.fly s c l) (.idle x c)) := by
  refine fly_core hG i c hsl hxlK ?_
  rintro ⟨-, ht, σ, hσ, hl, hP⟩
  have he0 : 0 < |x - l| := abs_pos.2 (nmem_ne_zero hxlK)
  have hqe : max 0 (σ * (s - x)) ≠ |x - l| := by
    intro h
    rcases le_total 0 (σ * (s - x)) with h' | h'
    · rw [max_eq_right h'] at h
      apply hsl
      rw [hl, ← h]
      rcases hσ with rfl | rfl <;> ring
    · rw [max_eq_left h'] at h
      exact he0.ne h
  exact hT ⟨_, _, le_min (le_max_left _ _) he0.le, min_lt_max.2 hqe, hP⟩ _ he0 (abs_nmem hxlK) ht

/-! ## What the dead case implies for a colour that always flips -/

lemma KeepRun.mem_K (hG : Gen A K) {c : Colour} {o o' : ℝ} (h : KeepRun A c 0 o o') :
    o ∈ K → o' ∈ K := by
  induction h with
  | stop _ _ => exact id
  | step w w' _ _ ih =>
    intro hw
    apply ih
    have e : w + (0 - w) * lamU A c |0 - w| = w - len A c w := by
      unfold len; rw [zero_sub, abs_neg]; ring
    rw [e]
    exact K.sub_mem hw (hG.clo c w hw)

/-- The snare of a colour that always flips: the other colour heads for the midpoint,
and from there this colour reaches the other robot. -/
lemma Snare.mid (hG : Gen A K) {c : Colour} (hF : Flips A K c) {x : ℝ} (hx : 0 < x) (hxK : x ∉ K)
    (h : Snare A c x) : x * lamU A (!c) x = x / 2 ∧ ncU A c (x / 2) = !c ∧
      lamU A c (x / 2) = 1 := by
  have hK : x - x * lamU A (!c) x ∉ K := fun h' =>
    hxK (by simpa using K.add_mem h' (h.2.2.1.mem_K hG h'))
  have hm := h.half (hF _ (abs_pos.2 (nmem_ne_zero hK)) (abs_nmem hK)).1
  have hm' : x * lamU A (!c) x = x / 2 := by linarith
  have h2 : 0 < x / 2 := by linarith
  have h2K : x / 2 ∉ K := fun h' => hxK (comb h' h' 2 0 (by push_cast; ring))
  refine ⟨hm', (hF _ h2 h2K).1, ?_⟩
  have := h.2.2.2
  rwa [hm', abs_of_pos h2] at this

/-- In the dead case, robot `i` started from the side of its landing point, at a
distance from the idle robot where, if it is outside `K`, colour `c` flips in place. -/
lemma Dead.start (hG : Gen A K) {c : Colour} (hF : Flips A K c) {s l x : ℝ} (hsl : s ≠ l)
    (hxlK : x - l ∉ K) (h : Dead A K c s l x) : x ≠ s ∧ (x - s ∉ K → InPlace A c |x - s|) := by
  obtain ⟨-, ht, σ, hσ, hl, hP⟩ := h
  set e := |x - l| with he
  have he0 : 0 < e := abs_pos.2 (nmem_ne_zero hxlK)
  have heK : e ∉ K := abs_nmem hxlK
  set y := σ * (s - x) with hy
  -- an entry that moves, at a distance outside `K` next to the interval
  have near : ∀ d q, d ∉ K → q ≠ d → min (max 0 y) e ≤ min q d → max q d ≤ max (max 0 y) e →
      InPlace A c d := by
    intro d q hdK hq h1 h2
    by_contra hno
    obtain ⟨v, hv, h3, h4, h5, h6, -⟩ := exists_near hG.count hG.exc c hdK hq hP
      (z₁ := d) (z₂ := d) (fun _ => ⟨hdK, hdK⟩)
    have hin : InPlace A c v := by
      by_contra h'
      exact hv ⟨h1.trans_lt h3, h4.trans_le h2, h'⟩
    exact hno ⟨h5.symm.trans hin.1, h6.1 hin.2⟩
  have hy0 : 0 < y := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨-, -, h1⟩ := ht.1.mid hG hF he0 heK
    have h2K : e / 2 ∉ K := fun h' => heK (comb h' h' 2 0 (by push_cast; ring))
    rw [max_eq_left hneg] at near
    have := (near (e / 2) e h2K (by linarith) (by rw [min_eq_left he0.le]; exact le_min he0.le (by linarith))
      (by rw [max_eq_right he0.le]; exact max_le le_rfl (by linarith))).2
    rw [h1] at this
    exact one_ne_zero this
  have hys : |x - s| = y := by
    rw [abs_sub_comm]
    rw [hy] at hy0 ⊢
    rcases hσ with rfl | rfl
    · rw [one_mul] at hy0 ⊢; exact abs_of_pos hy0
    · rw [neg_one_mul] at hy0 ⊢; exact abs_of_neg (by linarith)
  refine ⟨fun h => by rw [h, sub_self, abs_zero] at hys; exact hy0.ne hys, fun hK => ?_⟩
  have hyK : y ∉ K := by rw [← hys]; exact abs_nmem hK
  have hye : e ≠ y := by
    intro h
    apply hsl
    rw [hl, h, hy]
    rcases hσ with rfl | rfl <;> ring
  rw [hys]
  rw [max_eq_right hy0.le] at near
  exact near y e hyK hye (by rw [min_comm]) (by rw [max_comm])

/-! ## From two idle robots -/

/-- Both robots are idle with colour `b`, at a distance `e ∉ K` where `b` does not
stay, and does not both flip and head for the midpoint modulo `K`. -/
lemma both_step (hG : Gen A K) (i : Fin 2) (b : Colour) {u w : ℝ} (huw : u - w ∉ K)
    (h0 : lamU A b |u - w| ≠ 0)
    (hh : ¬ (ncU A b |u - w| = !b ∧ |u - w| - 2 * len A b |u - w| ∈ K)) :
    Pr0 δ A K i (Cf i (.idle u b) (.idle w b)) := by
  have hne : u ≠ w := ne_of_sub_nmem huw
  obtain ⟨σ, hσ, hw, -⟩ := exists_sig u w
  set e := |u - w| with he
  have he0 : 0 < e := abs_pos.2 (sub_ne_zero.2 hne)
  have heK : e ∉ K := abs_nmem huw
  set β := len A b e with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ]; unfold len; rw [abs_of_pos he0]; exact mul_ne_zero he0.ne' h0
  have hD : dst A b w u = u + σ * (e - β) := by
    conv_lhs => rw [hw]
    exact dst_off hσ b
  have hD' : dst A b u w = u + σ * β := by
    conv_lhs => rw [hw]
    exact dst_fwd hσ b
  have hwD : w ≠ u + σ * (e - β) := by
    conv_lhs => rw [hw]
    exact sig_ne hσ fun h => hβ0 (by linarith)
  have huD' : u ≠ u + σ * β := (sig_ne_self hσ hβ0).symm
  by_cases hk : ncU A b e = b
  · have hT := hG.tame_of_keep he0 heK hk
    by_cases hK : e - β ∈ K
    · -- the robot that stays reads the other one in flight, near its start
      have hβK : β ∉ K := fun h => heK (by simpa using K.add_mem hK h)
      obtain ⟨p, m, g1, g2, g3, g4, g5, g6, g7, -⟩ :=
        pick hG b hσ he0 heK hw hwD (z₁ := e - β) (z₂ := e - β) (fun h => absurd h hβK)
      have hm : m ≠ 0 := fun h => h0 (g5.1 h)
      have hd : u ≠ u + σ * m := (sig_ne_self hσ hm).symm
      exact ⟨_, _, _, (st_look' i (P := .idle u b) ⟨rfl, rfl⟩ hne hne.symm hk hD).trans
        ((st_off' i (P := .idle u b) (Or.inl hne.symm)).trans
        ((st_look i (Q := .fly w b _) ⟨rfl, g2, g3⟩ g1 (Or.inl hne) (g4.trans hk) g6).trans
        ((st_off i (Q := .fly w b _) (Or.inr hd.symm)).trans
          (st_land' i (P := .fly u b _) (Or.inr hd.symm))))),
        .fly b hT hd (sig_nmem hσ (neg_nmem g7) (by ring)),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
    · exact ⟨_, _, _, (st_look' i (P := .idle u b) ⟨rfl, rfl⟩ hne hne.symm hk hD).trans
        (st_off' i (P := .idle u b) (Or.inl hne.symm)),
        .fly' i b hT hwD (sig_nmem hσ (neg_nmem hK) (by ring)), Or.inl rfl⟩
  · have hf : ncU A b e = !b := bool_eq_not_of_ne hk
    have hK : e - 2 * β ∉ K := fun h => hh ⟨hf, h⟩
    have hwu : |w - u| = e := abs_sub_comm _ _
    exact ⟨_, _, _, (st_look' i (P := .idle u b) ⟨rfl, rfl⟩ hne hne.symm hf hD).trans
      ((st_look i (Q := .win w b (!b) _) (p := w) ⟨Or.inl rfl, rfl⟩ hne.symm (Or.inl hne)
        (by rw [hwu]; exact hf) hD').trans
      ((st_off' i (P := .win u b (!b) _) (Or.inr hwD.symm)).trans
      (st_land' i (P := .win u b (!b) _) (Or.inr huD'.symm)))),
      .opn (!b) (Bool.not_not b).symm huD' (sig_nmem hσ hK (by ring)),
      Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-! ## Next to a frozen robot that owes a move

Robot `i` is idle with colour `c` at offset `o` from a robot frozen at `w`, which
leaves the colour `b = !c` and owes a move to the offset `β`, on the same line. -/

lemma len_abs_nmem {c : Colour} {o : ℝ} (h : len A c o ∉ K) : len A c |o| ∉ K := by
  rcases len_abs_or (A := A) c o with h' | h' <;> rw [h']
  · exact h
  · exact neg_nmem h

/-- The entry at `o` moves by a length outside `K`: robot `i` reads the other one
in flight near its start, and heads for a point outside `K` modulo everything. -/
lemma read_start (hG : Gen A K) (c : Colour) {w σ o β : ℝ} (hσ : σ = 1 ∨ σ = -1) (hβ : β ≠ 0)
    (ho : o ∉ K) (hγ : len A c o ∉ K) :
    ∃ p d τ m, p ≠ w + σ * o ∧ min w (w + σ * β) ≤ p ∧ p ≤ max w (w + σ * β) ∧
      ncU A c |p - (w + σ * o)| = ncU A c |o| ∧ dst A c (w + σ * o) p = d ∧
      (τ = 1 ∨ τ = -1) ∧ d = w + σ * o + τ * m ∧ m ∉ K := by
  obtain ⟨τ, hτ, hw, -⟩ := exists_sig (w + σ * o) w
  have hab : |w + σ * o - w| = |o| := by rw [abs_sub_comm, sig_abs hσ]
  rw [hab] at hw
  have hlen := len_abs_nmem hγ
  obtain ⟨p, m, g1, g2, g3, g4, -, g6, g7, -⟩ :=
    pick hG c (b := w + σ * β) hτ (abs_pos.2 (nmem_ne_zero ho)) (abs_nmem ho) hw
      (sig_ne_self hσ hβ).symm (z₁ := 0) (z₂ := 0) (fun h => absurd h hlen)
  exact ⟨p, _, τ, m, g1, g2, g3, g4, g6, hτ, rfl, by simpa using g7⟩

lemma off_nmem {w σ o τ m y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hm : m ∉ K)
    (hy : y - o ∈ K) : w + σ * y - (w + σ * o + τ * m) ∉ K := by
  intro h
  refine sig_nmem hτ hm rfl ?_
  have hs : σ * (y - o) ∈ K := by
    rcases hσ with rfl | rfl
    · simpa using hy
    · simpa using K.neg_mem hy
  exact comb hs h 1 (-1) (by push_cast; ring)

/-- The same for a point at offset `t` from the start of the flight, on its way: the
distance `|o - t|` is outside `K`, and the entry there moves by a length outside `K`. -/
lemma read_seg (hG : Gen A K) (c : Colour) {w σ o β t : ℝ} (hσ : σ = 1 ∨ σ = -1) (hβ : β ≠ 0)
    (ht : t ∈ Set.uIcc 0 β) (he : |o - t| ∉ K) (hγ : len A c |o - t| ∉ K) :
    ∃ p d τ m, p ≠ w + σ * o ∧ min w (w + σ * β) ≤ p ∧ p ≤ max w (w + σ * β) ∧
      ncU A c |p - (w + σ * o)| = ncU A c |o - t| ∧ dst A c (w + σ * o) p = d ∧
      (τ = 1 ∨ τ = -1) ∧ d = w + σ * o + τ * m ∧ m ∉ K := by
  set x := w + σ * o with hx
  set a := w + σ * t with ha
  obtain ⟨τ, hτ, hax, -⟩ := exists_sig x a
  have hxa : |x - a| = |o - t| := by
    rw [hx, ha, show w + σ * o - (w + σ * t) = σ * (o - t) by ring, abs_mul]
    rcases hσ with rfl | rfl <;> simp
  rw [hxa] at hax
  have hD : w + σ * β ≠ w := sig_ne_self hσ hβ
  have hin : min w (w + σ * β) ≤ a ∧ a ≤ max w (w + σ * β) := by
    rw [ha]
    rcases le_total 0 β with h | h
    · rw [Set.uIcc_of_le h] at ht
      rcases hσ with rfl | rfl
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor <;> linarith [ht.1, ht.2]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        constructor <;> linarith [ht.1, ht.2]
    · rw [Set.uIcc_of_ge h] at ht
      rcases hσ with rfl | rfl
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        constructor <;> linarith [ht.1, ht.2]
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor <;> linarith [ht.1, ht.2]
  obtain ⟨b', hab, hb1, hb2⟩ : ∃ b', a ≠ b' ∧ min w (w + σ * β) ≤ b' ∧ b' ≤ max w (w + σ * β) := by
    by_cases haw : a = w
    · exact ⟨w + σ * β, fun h => hD (h.symm.trans haw), min_le_right _ _, le_max_right _ _⟩
    · exact ⟨w, haw, min_le_left _ _, le_max_left _ _⟩
  obtain ⟨p, m, g1, g2, g3, g4, -, g6, g7, -⟩ :=
    pick hG c (x := x) (a := a) (b := b') hτ
      (lt_of_le_of_ne (abs_nonneg _) (Ne.symm (nmem_ne_zero he))) he hax hab
      (z₁ := 0) (z₂ := 0) (fun h => absurd h hγ)
  exact ⟨p, _, τ, m, g1, le_trans (le_min hin.1 hb1) g2, le_trans g3 (max_le hin.2 hb2), g4, g6,
    hτ, rfl, by simpa using g7⟩

/-- Robot `i` reads the other robot in flight, keeps the colour, and heads for a
point outside `K` modulo everything. -/
lemma s2_keep_at (i : Fin 2) {b c : Colour} {w σ o β p d τ m : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hβ : β ≠ 0) (hoβ : β - o ∈ K) (hT : Tame A K c) (g1 : p ≠ w + σ * o)
    (g2 : min w (w + σ * β) ≤ p) (g3 : p ≤ max w (w + σ * β))
    (g4 : ncU A c |p - (w + σ * o)| = c) (g5 : dst A c (w + σ * o) p = d) (hτ : τ = 1 ∨ τ = -1)
    (hd : d = w + σ * o + τ * m) (hm : m ∉ K) :
    Pr0 δ A K i (Cf i (.idle (w + σ * o) c) (.win w b c (w + σ * β))) := by
  have hDw : w + σ * β ≠ w := sig_ne_self hσ hβ
  have hdx : d ≠ w + σ * o := by rw [hd]; exact sig_ne_self hτ (nmem_ne_zero hm)
  exact ⟨_, _, _, (st_off' i (P := .idle (w + σ * o) c) (Or.inr hDw)).trans
    ((st_look i (Q := .fly w c _) ⟨rfl, g2, g3⟩ g1 (Or.inr hDw) g4 g5).trans
    ((st_off i (Q := .fly w c _) (Or.inr hdx)).trans
      (st_land' i (P := .fly (w + σ * o) c d) (Or.inr hdx)))),
    .fly c hT hdx.symm (by rw [hd]; exact off_nmem hσ hτ hm hoβ),
    Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- The entry at `o` keeps the colour. -/
lemma s2_keep (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ o β : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hβ : β ≠ 0) (ho : o ∉ K) (hoβ : β - o ∈ K) (hk : ncU A c |o| = c) (hγ : len A c o ∉ K) :
    Pr0 δ A K i (Cf i (.idle (w + σ * o) c) (.win w b c (w + σ * β))) := by
  obtain ⟨p, d, τ, m, g1, g2, g3, g4, g5, hτ, hd, hm⟩ := read_start (w := w) hG c hσ hβ ho hγ
  exact s2_keep_at i hσ hβ hoβ (hG.tame_of_keep (abs_pos.2 (nmem_ne_zero ho)) (abs_nmem ho) hk)
    g1 g2 g3 (g4.trans hk) g5 hτ hd hm

/-- A run between distances of `K` ends at an entry that flips. -/
lemma run_in_K (hG : Gen A K) (c : Colour) {ρ : ℝ} (hρ : ρ ≠ 0) (hρK : ρ ∈ K) :
    ∃ ρ', KRun A K c ρ ρ' ∧ ρ' ≠ 0 ∧ ρ' ∈ K ∧ len A c ρ' ∈ K ∧ ncU A c |ρ'| = !c := by
  obtain ⟨ρ', h1, h2⟩ := exists_krun K (hG.reach c |ρ| (abs_pos.2 hρ)) ρ rfl hρ
  have hK : ρ' ∈ K := by simpa using K.add_mem h1.mem hρK
  have hl := hG.clo c ρ' hK
  exact ⟨ρ', h1, h1.ne hρ, hK, hl, h2.resolve_right fun h => h hl⟩

/-- Robot `i`, at an offset `o ≠ β` of `K` from the destination of the other robot,
reads it in flight and flips: it freezes on its way to a point outside `K` modulo
everything, while the other robot lands and runs next to it by lengths of `K`. -/
lemma s2_flip_at (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ o β p d τ m : ℝ} (hb : b = !c)
    (hσ : σ = 1 ∨ σ = -1) (hβ : β ≠ 0) (hoβ : β - o ∈ K) (hne : β - o ≠ 0) (g1 : p ≠ w + σ * o)
    (g2 : min w (w + σ * β) ≤ p) (g3 : p ≤ max w (w + σ * β))
    (g4 : ncU A c |p - (w + σ * o)| = !c) (g5 : dst A c (w + σ * o) p = d) (hτ : τ = 1 ∨ τ = -1)
    (hd : d = w + σ * o + τ * m) (hm : m ∉ K) :
    Pr0 δ A K i (Cf i (.idle (w + σ * o) c) (.win w b c (w + σ * β))) := by
  have hDw : w + σ * β ≠ w := sig_ne_self hσ hβ
  have hcb : c = !b := by rw [hb, Bool.not_not]
  set x := w + σ * o with hx
  have hdx : d ≠ x := by rw [hd]; exact sig_ne_self hτ (nmem_ne_zero hm)
  have hy : w + σ * β = x + σ * (β - o) := by rw [hx]; ring
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := run_in_K hG c hne hoβ
  -- the other robot lands and runs, up to the offset `ρ` from robot `i`
  have pre : Go δ A (fun _ => False) (Cf i (.idle x c) (.win w b c (w + σ * β)))
      (Cf i (.win x c b d) (.win (x + σ * ρ) c b (x + σ * (ρ - len A c ρ)))) := by
    refine ((st_off' i (P := .idle x c) (Or.inr hDw)).trans
      ((st_look i (Q := .fly w c _) ⟨rfl, g2, g3⟩ g1 (Or.inr hDw) (by rw [g4, hb]) g5).trans
      ((st_land' i (P := .win x c b d) (Or.inr hdx)).trans ?_))).mono
        (E := fun r => False ∨ False ∨ r = other i ∨ False) (fun _ h => h.elim)
    rw [hy]
    exact ((r1.go' i (P := .win x c b d) hσ ⟨Or.inl rfl, rfl⟩ (fun _ h => Or.inl h) hne).trans
      (st_look' i (P := .win x c b d) (p := x) ⟨Or.inl rfl, rfl⟩ (sig_ne_self hσ r2).symm
        (Or.inl (sig_ne_self hσ r2)) (by rw [sig_abs hσ, r5, hb]) (dst_off hσ c))).mono
        fun _ h => h.elim
  refine Pr0.pre pre ?_
  by_cases hz : len A c ρ = 0
  · rw [hz, sub_zero]
    refine ⟨_, _, _, (st_off' i (P := .win x c b d) (Or.inl (Or.inr hdx))).trans
      (st_land' i (P := .win x c b d) (Or.inr hdx)), .opn b hcb hdx.symm ?_,
        Or.inr (Or.inr rfl)⟩
    rw [hd]
    simpa using off_nmem (w := x) (o := 0) hσ hτ hm (by simpa using r3)
  · have hDa : x + σ * (ρ - len A c ρ) ≠ x + σ * ρ :=
      sig_ne hσ fun h => hz (by linarith)
    refine ⟨_, _, _, (st_off i (Q := .win (x + σ * ρ) c b _) (Or.inr hdx)).trans
      (st_land i (Q := .win (x + σ * ρ) c b _) (Or.inr hDa)), .opn' i b hcb hDa.symm ?_,
      Or.inl rfl⟩
    have := off_nmem (w := x) (o := 0) hσ hτ hm
      (y := ρ - len A c ρ) (by simpa using K.sub_mem r3 r4)
    rw [hd]
    apply sub_nmem_comm
    simpa using this

/-- The entry at `o ≠ β` flips. -/
lemma s2_flip (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ o β : ℝ} (hb : b = !c)
    (hσ : σ = 1 ∨ σ = -1) (hβ : β ≠ 0) (ho : o ∉ K) (hoβ : β - o ∈ K) (hne : β - o ≠ 0)
    (hf : ncU A c |o| = !c) (hγ : len A c o ∉ K) :
    Pr0 δ A K i (Cf i (.idle (w + σ * o) c) (.win w b c (w + σ * β))) := by
  obtain ⟨p, d, τ, m, g1, g2, g3, g4, g5, hτ, hd, hm⟩ := read_start (w := w) hG c hσ hβ ho hγ
  exact s2_flip_at hG i hb hσ hβ hoβ hne g1 g2 g3 (g4.trans hf) g5 hτ hd hm

/-- Robot `i` stands on the destination of the other one, its entry flips, and
leads to an offset of `K`, not `0`, from the place of the other robot. -/
lemma s2_end (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ β : ℝ} (hb : b = !c)
    (hσ : σ = 1 ∨ σ = -1) (hβ : β ∉ K) (hf : ncU A c |β| = !c) (hK : β - len A c β ∈ K)
    (h0 : β - len A c β ≠ 0) :
    Pr0 δ A K i (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β))) := by
  have hβ0 := nmem_ne_zero hβ
  have hDw : w + σ * β ≠ w := sig_ne_self hσ hβ0
  have hc : c = !b := by rw [hb, Bool.not_not]
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := run_in_K hG b h0 hK
  have pre : Go δ A (fun _ => False) (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β)))
      (Cf i (.win (w + σ * ρ) b c (w + σ * (ρ - len A b ρ))) (.win w b c (w + σ * β))) :=
    ((st_cyc i (Q := .win w b c _) (p := w) ⟨Or.inr rfl, rfl⟩ hDw.symm (Or.inl hDw)
      (Or.inr hDw) (by rw [sig_abs hσ, hf, hb]) (dst_off hσ c)).trans
      ((r1.go i (Q := .win w b c _) hσ ⟨Or.inl rfl, rfl⟩ (fun _ h => Or.inl h) h0).trans
      (st_look i (Q := .win w b c _) (p := w) ⟨Or.inl rfl, rfl⟩ (sig_ne_self hσ r2).symm
        (Or.inr hDw) (by rw [sig_abs hσ, r5, ← hc]) (dst_off hσ b)))).mono fun _ h => h.elim
  refine Pr0.pre pre ?_
  by_cases hz : len A b ρ = 0
  · rw [hz, sub_zero]
    refine ⟨_, _, _, (st_off i (Q := .win w b c _) (Or.inl (Or.inr hDw))).trans
      (st_land i (Q := .win w b c _) (Or.inr hDw)), .opn' i c hb hDw.symm ?_, Or.inl rfl⟩
    exact sig_nmem hσ (fun h => hβ (by simpa using K.sub_mem r3 h)) (y := ρ - β) (by ring)
  · have hDa : w + σ * (ρ - len A b ρ) ≠ w + σ * ρ :=
      sig_ne hσ fun h => hz (by linarith)
    refine ⟨_, _, _, (st_off' i (P := .win (w + σ * ρ) b c _) (Or.inr hDw)).trans
      (st_land' i (P := .win (w + σ * ρ) b c _) (Or.inr hDa)), .opn c hb hDa.symm ?_,
      Or.inr (Or.inr rfl)⟩
    exact sig_nmem hσ (fun h => hβ (by simpa using K.add_mem h (K.sub_mem r3 r4)))
      (y := β - (ρ - len A b ρ)) (by ring)

/-! ## Where the snare closes

Robot `i` stands on the destination of the other one, which is frozen. It runs next to
it, with both colours. When the run reaches the frozen robot, or leaves the class of
its starting point, or moves by a length outside `K`, the adversary gets something. -/

lemma run_exit (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ β : ℝ} (hb : b = !c)
    (hσ : σ = 1 ∨ σ = -1) (hβ : β ∉ K) (h1 : lamU A c |β| ≠ 1)
    (h : ¬ (Astray A K c β ∧ FlightBlind A K c β)) :
    Pr0 δ A K i (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β))) := by
  have hβ0 := nmem_ne_zero hβ
  have hDw : w + σ * β ≠ w := sig_ne_self hσ hβ0
  have hcb : c = !b := by rw [hb, Bool.not_not]
  have hreads : ∀ κ, RS.reads (.win w b c (w + σ * β)) κ w := fun κ =>
    ⟨(Bool.eq_or_eq_not κ c).elim Or.inr fun h => Or.inl (h.trans hb.symm), rfl⟩
  have hfree : ∀ x, RS.free (.win w b c (w + σ * β)) x := fun _ => Or.inr hDw
  have go : ∀ m, (∀ k, k ≤ m → (soloRun A (β, c) k).1 ≠ 0) →
      Go δ A (fun _ => False) (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β)))
        (Cf i (.idle (w + σ * (soloRun A (β, c) m).1) (soloRun A (β, c) m).2)
          (.win w b c (w + σ * β))) := by
    intro m hm
    have := soloRun_go (δ := δ) (A := A) i (t := w) hσ hreads (fun x _ => hfree x) (β, c) 0 m
      (fun k hk => hm k (by omega))
    rwa [soloRun_zero, zero_add] at this
  by_cases ha : Astray A K c β
  · -- the run is astray but sees the flight of the frozen robot at a good distance
    have hbl : ¬ FlightBlind A K c β := fun h' => h ⟨ha, h'⟩
    unfold FlightBlind at hbl
    push_neg at hbl
    obtain ⟨n, hn, t, ht, he, hγ, hfl⟩ := hbl
    have hoβ := ((ha n).2 hn).1
    refine Pr0.pre (go n fun k _ => (ha k).1) ?_
    rw [hn]
    set o := (soloRun A (β, c) n).1
    obtain ⟨p, d, τ, m, g1, g2, g3, g4, g5, hτ, hd, hm⟩ := read_seg (w := w) hG c hσ hβ0 ht he hγ
    by_cases hk : ncU A c |o - t| = c
    · exact s2_keep_at i hσ hβ0 hoβ
        (hG.tame_of_keep (lt_of_le_of_ne (abs_nonneg _) (Ne.symm (nmem_ne_zero he))) he hk)
        g1 g2 g3 (g4.trans hk) g5 hτ hd hm
    · have hf := bool_eq_not_of_ne hk
      have hne : β - o ≠ 0 := fun h0 => hfl (by linarith) hf
      exact s2_flip_at hG i hb hσ hβ0 hoβ hne g1 g2 g3 (g4.trans hf) g5 hτ hd hm
  have h := ha
  unfold Astray at h
  push_neg at h
  classical
  set n := Nat.find h with hn
  have hspec := Nat.find_spec h
  rw [← hn] at hspec
  have hmin : ∀ k, k < n → (soloRun A (β, c) k).1 ≠ 0 ∧ ((soloRun A (β, c) k).2 = c →
      β - (soloRun A (β, c) k).1 ∈ K ∧
        ((soloRun A (β, c) k).1 = β ∨ len A c (soloRun A (β, c) k).1 ∈ K)) := by
    intro k hk
    have := Nat.find_min h hk
    push_neg at this
    exact ⟨this.1, fun h' => ⟨(this.2 h').1, or_iff_not_imp_left.2 (this.2 h').2⟩⟩
  by_cases h0 : (soloRun A (β, c) n).1 = 0
  · -- the run reaches the frozen robot
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h' => hβ0 ?_
      rw [h', soloRun_zero] at h0
      exact h0
    obtain ⟨g1, g2⟩ := hmin m (by omega)
    have hgo := go m fun k hk => (hmin k (by omega)).1
    rw [hm, soloRun_succ] at h0
    unfold soloStep at h0
    set o := (soloRun A (β, c) m).1
    set κ := (soloRun A (β, c) m).2
    have hlen : len A κ o = o := by
      have : o - len A κ o = 0 := h0
      linarith
    have hlam : lamU A κ |o| = 1 := by
      unfold len at hlen
      exact mul_left_cancel₀ g1 (by rw [hlen, mul_one])
    have hfl : ncU A κ |o| = !κ := by
      cases hG.reach κ _ (abs_pos.2 g1) with
      | flip _ hf => exact bool_eq_not_of_ne hf
      | keep _ _ h' _ => exact absurd hlam h'
    refine Pr0.pre hgo ?_
    rcases Bool.eq_or_eq_not κ c with hκ | hκ
    · -- with the first colour, at a point of `K`: impossible
      exfalso
      obtain ⟨g3, g4⟩ := g2 hκ
      rcases g4 with g4 | g4
      · rw [hκ, g4] at hlam; exact h1 hlam
      · rw [← hκ, hlen] at g4; exact hβ (by simpa using K.add_mem g3 g4)
    · -- with the other colour: the frozen robot moves, and keeps the form
      have hκb : κ = b := hκ.trans hb.symm
      rw [hκb] at hfl hlam ⊢
      refine ⟨_, _, _, (st_look i (Q := .win w b c _) (p := w) (d := w) (n := c) (hreads _)
        (sig_ne_self hσ g1).symm (hfree _) (by rw [sig_abs hσ, hfl, ← hcb]) ?_).trans
        ((st_off' i (P := .win (w + σ * o) b c w) (Or.inr hDw)).trans
        (st_land' i (P := .win (w + σ * o) b c w) (Or.inr (sig_ne_self hσ g1).symm))),
        .opn c hb (sig_ne_self hσ g1) (sig_nmem hσ hβ (by ring)), Or.inr (Or.inr (Or.inr rfl))⟩
      rw [dst_off hσ]; unfold len; rw [hlam]; ring
  -- the first colour, at a point or with a length that gives something
  obtain ⟨g1, g2⟩ := hspec h0
  refine Pr0.pre (go n fun k hk => ?_) ?_
  · rcases hk.lt_or_eq with hk | rfl
    exacts [(hmin k hk).1, h0]
  rw [g1]
  set o := (soloRun A (β, c) n).1
  by_cases hK : β - o ∈ K
  swap
  · exact ⟨_, _, _, Go.refl _, .opn' i c hb hDw.symm (sig_nmem hσ (neg_nmem hK) (by ring)), Or.inl rfl⟩
  obtain ⟨g3, g4⟩ := g2 hK
  have hoK : o ∉ K := fun h' => hβ (by simpa using K.add_mem hK h')
  by_cases hk : ncU A c |o| = c
  · exact s2_keep hG i hσ hβ0 hoK hK hk g4
  · exact s2_flip hG i hb hσ hβ0 hoK hK (sub_ne_zero.2 (Ne.symm g3)) (bool_eq_not_of_ne hk) g4

/-! ## The reverse read

The frozen robot owes a move exactly to the point where the run starts. If the run
flies with its first colour when the frozen robot lands there, the latter, which now
has that colour too, reads the flight with it. -/

lemma abs_mem_K {x : ℝ} (h : x ∈ K) : |x| ∈ K := by
  rcases abs_choice x with h' | h' <;> rw [h']
  · exact h
  · exact K.neg_mem h

lemma mem_uIcc_sig {σ w o o' p : ℝ} (hσ : σ = 1 ∨ σ = -1) (hp : p ∈ Set.uIcc o o') :
    min (w + σ * o) (w + σ * o') ≤ w + σ * p ∧ w + σ * p ≤ max (w + σ * o) (w + σ * o') := by
  rw [Set.mem_uIcc] at hp
  rcases hσ with rfl | rfl <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;>
    simp only [min_le_iff, le_max_iff, one_mul, neg_one_mul] <;>
    first | (left; linarith) | (right; linarith)

/-- A passage in which the other robot completes a move, followed by any passage to a
form. -/
lemma Pr0.of_go {i : Fin 2} {E E' : Fin 2 → Prop} {I J J' : Config → Prop} {j : Fin 2}
    (h : Go δ A E I J) (hE : E (other i)) (h' : Go δ A E' J J') (hl : Lv A K j J') :
    Pr0 δ A K i I :=
  ⟨_, j, J', h.trans h', hl, Or.inr (Or.inl hE)⟩

/-- **The reverse read.** The run of colour `c` from `β` is astray, but not blind to its
own flights: robot `i` runs up to that flight and takes off; the frozen robot completes
its move to `β`, and reads the flight there with colour `c`. If it keeps the colour, it
flies off; if it flips, it freezes on its way, and robot `i` lands at a length of `K`
from it and runs there by lengths of `K`. -/
lemma s2_rev (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ β : ℝ} (hb : b = !c)
    (hσ : σ = 1 ∨ σ = -1) (hβ : β ∉ K) (ha : Astray A K c β) (hrb : ¬ RevBlind A K c β) :
    Pr0 δ A K i (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β))) := by
  have hβ0 := nmem_ne_zero hβ
  have hDw : w + σ * β ≠ w := sig_ne_self hσ hβ0
  have hcb : c = !b := by rw [hb, Bool.not_not]
  have hreads : ∀ κ, RS.reads (.win w b c (w + σ * β)) κ w := fun κ =>
    ⟨(Bool.eq_or_eq_not κ c).elim Or.inr fun h => Or.inl (h.trans hb.symm), rfl⟩
  have hfree : ∀ x, RS.free (.win w b c (w + σ * β)) x := fun _ => Or.inr hDw
  unfold RevBlind at hrb
  push_neg at hrb
  obtain ⟨n, hn1, hnβ, p, hp, hpK, hlK⟩ := hrb
  -- the step `n` of the run
  have hstep : soloRun A (β, c) (n + 1) =
      ((soloRun A (β, c) n).1 - len A (soloRun A (β, c) n).2 (soloRun A (β, c) n).1,
        ncU A (soloRun A (β, c) n).2 |(soloRun A (β, c) n).1|) := by
    rw [soloRun_succ]; rfl
  have hgo : Go δ A (fun _ => False) (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β)))
      (Cf i (.idle (w + σ * (soloRun A (β, c) n).1) (soloRun A (β, c) n).2)
        (.win w b c (w + σ * β))) := by
    have := soloRun_go (δ := δ) (A := A) i (t := w) hσ hreads (fun x _ => hfree x) (β, c) 0 n
      (fun k _ => (ha k).1)
    rwa [soloRun_zero, zero_add] at this
  have ho'K : β - (soloRun A (β, c) (n + 1)).1 ∈ K := ((ha (n + 1)).2 hn1).1
  have ho0 : (soloRun A (β, c) n).1 ≠ 0 := (ha n).1
  rw [hstep] at hn1 hnβ hp ho'K
  set o := (soloRun A (β, c) n).1 with ho
  set κ := (soloRun A (β, c) n).2 with hκ
  set o' := o - len A κ o with ho'
  -- the flight moves: otherwise the point read is `o'`, at a distance of `K` from `β`
  have hoo' : o' ≠ o := by
    intro h
    rw [h, Set.uIcc_self, Set.mem_singleton_iff] at hp
    rw [hp, ← h] at hpK
    exact hpK (abs_mem_K ho'K)
  have hpβ : p ≠ β := by
    rintro rfl
    exact hpK (by rw [sub_self, abs_zero]; exact K.zero_mem)
  -- the length by which the frozen robot moves, once it reads the flight at `p`
  set ℓ := len A c (p - β) with hℓdef
  have hℓ : ℓ ∉ K := by
    have hab : |β - p| = |p - β| := abs_sub_comm _ _
    rw [hab] at hlK
    rcases len_abs_or (A := A) c (p - β) with h' | h' <;> rw [h'] at hlK
    · exact hlK
    · exact fun h => hlK (K.neg_mem h)
  set y := w + σ * β with hy
  set DR := y + σ * ℓ with hDRdef
  have hDR : DR ≠ y := sig_ne_self hσ (nmem_ne_zero hℓ)
  have hdist : |(w + σ * p) - y| = |β - p| := by
    rw [hy, show w + σ * p - (w + σ * β) = -(σ * (β - p)) by ring, abs_neg, abs_mul]
    rcases hσ with rfl | rfl <;> simp
  have hdst : dst A c y (w + σ * p) = DR := by
    rw [show w + σ * p = y + σ * (p - β) by rw [hy]; ring, dst_fwd hσ]
  have hfreeF : RS.free (.fly (w + σ * o) c (w + σ * o')) y := Or.inr (sig_ne hσ hoo')
  have hpy : w + σ * p ≠ y := sig_ne hσ hpβ
  have hrd : RS.reads (.fly (w + σ * o) c (w + σ * o')) c (w + σ * p) :=
    ⟨rfl, mem_uIcc_sig hσ hp⟩
  -- robot `i` runs up to step `n` and takes off; the frozen robot lands at `β`
  have pre : Go δ A (fun r => r = other i) (Cf i (.idle y c) (.win w b c y))
      (Cf i (.fly (w + σ * o) c (w + σ * o')) (.idle y c)) := by
    refine (hgo.trans ((st_look i (Q := .win w b c y) (p := w) (hreads κ)
      (sig_ne_self hσ ho0).symm (hfree _) (by rw [sig_abs hσ]; exact hn1) (dst_off hσ κ)).trans
      ((st_off i (Q := .win w b c y) (Or.inl (hfree _))).trans
      ((st_off' i (P := .fly (w + σ * o) c (w + σ * o')) (Or.inr hDw)).trans
      (st_land' i (P := .fly (w + σ * o) c (w + σ * o')) hfreeF))))).mono ?_
    intro r hr
    simp [hr]
  have hρ0 : o' - β ∈ K := by simpa using K.neg_mem ho'K
  have hρne : o' - β ≠ 0 := sub_ne_zero.2 hnβ
  have hx : w + σ * o' = y + σ * (o' - β) := by rw [hy]; ring
  by_cases hk : ncU A c |β - p| = c
  · -- the frozen robot keeps its colour and flies off; robot `i` lands: a flight
    refine Pr0.of_go pre rfl ((st_look' i (P := .fly (w + σ * o) c (w + σ * o')) hrd hpy hfreeF
      (by rw [hdist]; exact hk) hdst).trans
      ((st_off' i (P := .fly (w + σ * o) c (w + σ * o')) (Or.inl hfreeF)).trans
      (st_land i (Q := .fly y c DR) (Or.inr hDR)))) (Lv.fly' i c ?_ hDR.symm ?_)
    · exact hG.tame_of_keep (lt_of_le_of_ne (abs_nonneg _) (Ne.symm (nmem_ne_zero hpK))) hpK hk
    · rw [hx, hDRdef]
      refine sig_nmem hσ (fun h => hℓ ?_) (y := (o' - β) - ℓ) (by ring)
      simpa using K.sub_mem hρ0 h
  · -- the frozen robot flips, with a length outside `K`; robot `i` lands and runs
    have hf : ncU A c |β - p| = b := by rw [hb]; exact bool_eq_not_of_ne hk
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := run_in_K hG c hρne hρ0
    have hrun : Go δ A (fun _ => False) (Cf i (.idle (w + σ * o') c) (.win y c b DR))
        (Cf i (.win (y + σ * ρ) c b (y + σ * (ρ - len A c ρ))) (.win y c b DR)) := by
      rw [hx]
      exact ((r1.go i (Q := .win y c b DR) hσ ⟨Or.inl rfl, rfl⟩ (fun _ h => Or.inl h) hρne).trans
        (st_look i (Q := .win y c b DR) (p := y) ⟨Or.inl rfl, rfl⟩ (sig_ne_self hσ r2).symm
          (Or.inl (sig_ne_self hσ r2)) (by rw [sig_abs hσ, r5, hb]) (dst_off hσ c))).mono
          fun _ h => h.elim
    have mid := (st_look' i (P := .fly (w + σ * o) c (w + σ * o')) hrd hpy hfreeF
      (by rw [hdist]; exact hf) hdst).trans
      ((st_land i (Q := .win y c b DR) (Or.inr hDR)).trans hrun)
    by_cases hz : len A c ρ = 0
    · rw [hz, sub_zero] at mid
      refine Pr0.of_go pre rfl (mid.trans ((st_off i (Q := .win y c b DR)
        (Or.inl (Or.inl (sig_ne_self hσ r2)))).trans
        (st_land i (Q := .win y c b DR) (Or.inl (sig_ne_self hσ r2)))))
        (Lv.opn' i b hcb hDR.symm ?_)
      rw [hDRdef]
      exact sig_nmem hσ (fun h => hℓ (by simpa using K.sub_mem r3 h)) (y := ρ - ℓ) (by ring)
    · have hDa : y + σ * (ρ - len A c ρ) ≠ y + σ * ρ := sig_ne hσ fun h => hz (by linarith)
      refine Pr0.of_go pre rfl (mid.trans
        ((st_off' i (P := .win (y + σ * ρ) c b (y + σ * (ρ - len A c ρ))) (Or.inr hDR)).trans
        (st_land' i (P := .win (y + σ * ρ) c b (y + σ * (ρ - len A c ρ))) (Or.inr hDa))))
        (Lv.opn b hcb hDa.symm ?_)
      rw [hDRdef]
      refine sig_nmem hσ (fun h => hℓ ?_) (y := ℓ - (ρ - len A c ρ)) (by ring)
      simpa using K.add_mem h (K.sub_mem r3 r4)

/-- Where the snare closes, with the reverse read as one more way out: the adversary
gets a form unless the run is astray, blind to the flight and blind to its own flights. -/
lemma run_exit' (hG : Gen A K) (i : Fin 2) {b c : Colour} {w σ β : ℝ} (hb : b = !c)
    (hσ : σ = 1 ∨ σ = -1) (hβ : β ∉ K) (h1 : lamU A c |β| ≠ 1)
    (h : ¬ (Astray A K c β ∧ FlightBlind A K c β ∧ RevBlind A K c β)) :
    Pr0 δ A K i (Cf i (.idle (w + σ * β) c) (.win w b c (w + σ * β))) := by
  by_cases h2 : Astray A K c β ∧ FlightBlind A K c β
  · exact s2_rev hG i hb hσ hβ h2.1 fun h3 => h ⟨h2.1, h2.2, h3⟩
  · exact run_exit hG i hb hσ hβ h1 h2

/-! ## From an open window, for a colour that always flips -/

/-- From an open window, the robot takes off. -/
lemma opn_core (hG : Gen A K) (i : Fin 2) {b : Colour} (c : Colour) {s l x : ℝ} (hsl : s ≠ l)
    (hxlK : x - l ∉ K) (hdead : ¬ Dead A K c s l x) :
    Pr δ A K i (Cf i (.win s b c l) (.idle x c)) := by
  obtain ⟨E, j, J, h1, h2, h3, h4⟩ := fly_core (δ := δ) hG i c hsl hxlK hdead
  exact ⟨_, j, J, (st_off i (Q := .idle x c) (Or.inr hsl.symm)).trans h1, h2, Or.inr h3,
    h4.imp id Or.inr⟩

lemma Pr.pr0' {i : Fin 2} {P Q : RS} (h : Pr δ A K (other i) (Cf (other i) P Q)) :
    Pr0 δ A K i (Cf i Q P) := by
  obtain ⟨E, j, J, h1, h2, h3, -⟩ := h
  refine ⟨E, j, J, ?_, h2, Or.inr h3⟩
  rw [Cf_swap i Q P]; exact h1

/-- The idle robot stands at a distance from the frozen one where its snare is set. It
goes to the midpoint, and it is never dead there. -/
lemma snare_start (hG : Gen A K) (i : Fin 2) {b c : Colour} (hb : b = !c) (hF : Flips A K c)
    {s l x : ℝ} (hsl : s ≠ l) (hxsK : x - s ∉ K) (ht : Snare A c |x - s|) :
    Pr0 δ A K i (Cf i (.idle x c) (.win s b c l)) := by
  have hcb : c = !b := by rw [hb, Bool.not_not]
  have hxs : x ≠ s := ne_of_sub_nmem hxsK
  obtain ⟨σ, hσ, hs, hx⟩ := exists_sig x s
  have hσ' := neg_sig hσ
  have hT0 : 0 < |x - s| := abs_pos.2 (nmem_ne_zero hxsK)
  have hTK : |x - s| ∉ K := abs_nmem hxsK
  have hsx : |s - x| = |x - s| := abs_sub_comm _ _
  obtain ⟨hm, hfm, h1m⟩ := ht.mid hG hF hT0 hTK
  have hin := ht.1
  have hfb := ht.2.1
  rw [← hb] at hm hfb
  set T := |x - s| with hTdef
  set β := T / 2 with hβ
  have hTβ : T = 2 * β := by rw [hβ]; ring
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβK : β ∉ K := fun h => hTK (comb h h 2 0 (by rw [hTβ]; push_cast; ring))
  have hβabs : |β| = β := abs_of_pos hβ0
  -- the midpoint
  set z := s + -σ * β with hz
  have hzs : |z - s| = β := by rw [abs_sub_comm, hz, sig_abs hσ', hβabs]
  have hzne : z ≠ s := sig_ne_self hσ' hβ0.ne'
  have hgo : Go δ A (fun r => r = i) (Cf i (.idle x c) (.win s b c l))
      (Cf i (.idle z c) (.win s b c l)) := by
    refine ((st_cyc i (Q := .win s b c l) (p := s) (d := x) (n := b) ⟨Or.inr rfl, rfl⟩ hxs.symm
      (Or.inl hxs) (Or.inl hxs) (by rw [hsx, hin.1, hb]) ?_).trans
      (st_cyc i (Q := .win s b c l) (p := s) (d := z) (n := c) ⟨Or.inl rfl, rfl⟩ hxs.symm
      (Or.inl hxs) (Or.inl hzne) (by rw [hsx, hfb]) ?_)).mono fun _ h => Or.inl h
    · unfold dst; rw [hsx, hin.2, mul_zero, add_zero]
    · have e1 : len A b T = β := by unfold len; rw [abs_of_pos hT0, hm]
      conv_lhs => rw [hx]
      rw [dst_off hσ' b, e1, hz, hTβ]; ring
  have hlenβ : len A c β = β := by unfold len; rw [hβabs, h1m, mul_one]
  by_cases hK : z - l ∈ K
  swap
  · -- the flight of the other robot is rich for the robot at the midpoint
    refine Pr0.pre hgo (Pr.pr0' (opn_core hG (other i) c hsl hK fun hd => ?_))
    have h := (hd.start hG hF hsl hK).2 (by rw [← hzs] at hβK; exact fun h => hβK (by
      rcases abs_choice (z - s) with h' | h' <;> rw [h']
      · exact h
      · exact K.neg_mem h))
    rw [hzs] at h
    rw [h.2] at h1m
    exact zero_ne_one h1m
  by_cases hzl : z = l
  · -- the midpoint is the destination of the other robot
    have hxl' : x - l = -σ * β := by
      rw [← hzl, hz]
      conv_lhs => rw [hx, hTβ]
      ring
    have hxl : |x - l| = β := by
      rw [hxl', abs_mul, hβabs]
      rcases hσ with rfl | rfl <;> simp
    refine Pr.pr0' (opn_core hG (other i) c hsl (sig_nmem hσ' hβK hxl') fun hd => ?_)
    have := hd.1.2
    rw [hxl, h1m] at this
    exact one_ne_zero this
  · -- the two points differ by a length of `K`
    set β' := -σ * (l - s) with hβ'
    have hl : l = s + -σ * β' := by rw [hβ']; rcases hσ with rfl | rfl <;> ring
    have hβ'0 : β' ≠ 0 := by
      intro h; rw [h, mul_zero, add_zero] at hl; exact hsl hl.symm
    have hne : β' - β ≠ 0 := by
      intro h
      apply hzl
      rw [hl, show β' = β by linarith]
    have hβ'K : β' - β ∈ K := by
      have : z - l = -σ * (β - β') := by
        conv_lhs => rw [hl, hz]
        ring
      rw [this] at hK
      rcases hσ with rfl | rfl
      · simpa using hK
      · have := K.neg_mem hK; simpa using this
    refine Pr0.pre hgo ?_
    rw [hl]
    exact s2_flip hG i hb hσ' hβ'0 hβK hβ'K hne (by rw [hβabs]; exact hfm)
      (by rw [hlenβ]; exact hβK)

/-- The idle robot stands at a distance of `K` from the frozen one. It moves by
lengths of `K` until an entry flips and moves. -/
lemma walk_K (hG : Gen A K) (i : Fin 2) {b c : Colour} (hb : b = !c) (hF : Flips A K c)
    {s l : ℝ} (hsl : s ≠ l) {κ : Colour} {y : ℝ} (h : Halts A κ y) :
    ∀ x, |x - s| = y → x ≠ s → x - s ∈ K → x - l ∉ K →
      Pr δ A K i (Cf i (.win s b c l) (.idle x κ)) := by
  induction h with
  | mk κ y _ _ ih1 ih2 =>
    rintro x rfl hxs hxsK hxlK
    have hcb : c = !b := by rw [hb, Bool.not_not]
    have hy0 : 0 < |x - s| := abs_pos.2 (sub_ne_zero.2 hxs)
    have hsx : |s - x| = |x - s| := abs_sub_comm _ _
    have hsh : dst A κ x s - x = -len A κ (x - s) := by
      unfold dst len; rw [hsx]; ring
    have hshK : dst A κ x s - x ∈ K := by rw [hsh]; exact K.neg_mem (hG.clo κ _ hxsK)
    have hr : RS.reads (.win s b c l) κ s := by
      refine ⟨?_, rfl⟩
      rcases Bool.eq_or_eq_not κ c with h | h
      · exact Or.inr h
      · exact Or.inl (h.trans hb.symm)
    have hfree : ∀ z, RS.free (.win s b c l) z := fun _ => Or.inr hsl.symm
    by_cases hk : ncU A κ |x - s| = κ
    · -- it keeps its colour
      obtain ⟨h1, hd⟩ : lamU A κ |x - s| ≠ 1 ∧ dst A κ x s - s =
          (1 - lamU A κ |x - s|) * (x - s) := by
        constructor
        · have := hG.reach κ _ hy0
          cases this with
          | flip _ hf => exact absurd hk hf
          | keep _ _ h1 _ => exact h1
        · unfold dst; rw [hsx]; ring
      have hnz : dst A κ x s ≠ s := by
        rw [← sub_ne_zero, hd]
        exact mul_ne_zero (sub_ne_zero.2 h1.symm) (sub_ne_zero.2 hxs)
      have := ih1 hk h1 (dst A κ x s) (by rw [hd, abs_mul]) hnz
        (comb hshK hxsK 1 1 (by push_cast; ring))
        (fun h => hxlK (comb h hshK 1 (-1) (by push_cast; ring)))
      obtain ⟨E, j, J, g1, g2, g3, g4⟩ := this
      exact ⟨_, j, J, (st_cyc' i (P := .win s b c l) hr hxs.symm (hfree _) (hfree _)
        (by rw [hsx]; exact hk) rfl).trans g1, g2, Or.inr g3, g4.imp id Or.inr⟩
    have hf : ncU A κ |x - s| = !κ := bool_eq_not_of_ne hk
    by_cases h0 : lamU A κ |x - s| = 0
    · -- it flips in place
      have := ih2 (by rw [h0]; norm_num) x (by rw [h0]; simp) hxs hxsK hxlK
      rw [hf] at this
      obtain ⟨E, j, J, g1, g2, g3, g4⟩ := this
      exact ⟨_, j, J, (st_cyc' i (P := .win s b c l) hr hxs.symm (hfree _) (hfree _)
        (by rw [hsx]; exact hf) (by unfold dst; rw [hsx, h0, mul_zero, add_zero])).trans g1, g2,
        Or.inr g3, g4.imp id Or.inr⟩
    -- it flips and moves
    set D := dst A κ x s with hD
    have hDx : D ≠ x := by
      rw [← sub_ne_zero, hsh, neg_ne_zero]
      unfold len
      exact mul_ne_zero (sub_ne_zero.2 hxs) h0
    have hDlK : l - D ∉ K := fun h => hxlK (by
      have := K.add_mem h hshK
      have := K.neg_mem this
      rwa [show -(l - D + (D - x)) = x - l by ring] at this)
    have hxl : x ≠ l := ne_of_sub_nmem hxlK
    have hlook : Go δ A (fun _ => False) (Cf i (.win s b c l) (.idle x κ))
        (Cf i (.win s b c l) (.win x κ (!κ) D)) :=
      st_look' i (P := .win s b c l) hr hxs.symm (hfree _) (by rw [hsx]; exact hf) rfl
    have hland : Go δ A (fun r => False ∨ r = i) (Cf i (.win s b c l) (.win x κ (!κ) D))
        (Cf i (.idle l c) (.win x κ (!κ) D)) :=
      (st_off i (Q := .win x κ (!κ) D) (Or.inr hsl.symm)).trans
        (st_land i (Q := .win x κ (!κ) D) (Or.inr hDx))
    rcases Bool.eq_or_eq_not κ c with rfl | hκ
    · -- with the colour that robot `i` is taking
      have he0 : 0 < |x - l| := abs_pos.2 (nmem_ne_zero hxlK)
      have hfe := (hF _ he0 (abs_nmem hxlK)).1
      by_cases hin : lamU A κ |x - l| = 0
      · refine ⟨_, _, _, hlook.trans (hland.trans (st_cyc i (Q := .win x κ (!κ) D) (p := x)
          (d := l) (n := !κ) ⟨Or.inl rfl, rfl⟩ hxl (Or.inr hDx) (Or.inr hDx) hfe ?_)),
          .opn' i (!κ) (Bool.not_not κ).symm hDx.symm hDlK, Or.inr (Or.inr rfl), Or.inl rfl⟩
        unfold dst; rw [hin, mul_zero, add_zero]
      · exact opn_core hG i κ hsl hxlK fun hd => hin hd.1.2
    · -- with the other colour
      have hcκ : c = !κ := by rw [hκ, Bool.not_not]
      refine ⟨_, _, _, hlook.trans hland, ?_, Or.inr (Or.inr rfl), Or.inl rfl⟩
      rw [← hcκ]
      exact .opn' i c hκ hDx.symm hDlK

/-- From an open window the adversary always gets something. -/
lemma opn_step (hG : Gen A K) (i : Fin 2) {b : Colour} (c : Colour) {s l x : ℝ} (hb : b = !c)
    (hsl : s ≠ l) (hxlK : x - l ∉ K) : Pr δ A K i (Cf i (.win s b c l) (.idle x c)) := by
  rcases hG.side c with hT | hF
  · obtain ⟨E, j, J, h1, h2, h3, h4⟩ := fly_step (δ := δ) hG i c hT hsl hxlK
    exact ⟨_, j, J, (st_off i (Q := .idle x c) (Or.inr hsl.symm)).trans h1, h2, Or.inr h3,
      h4.imp id Or.inr⟩
  by_cases hdead : Dead A K c s l x
  swap
  · exact opn_core hG i c hsl hxlK hdead
  obtain ⟨hxs, hinp⟩ := hdead.start hG hF hsl hxlK
  by_cases hxsK : x - s ∈ K
  · exact walk_K hG i hb hF hsl (hG.halts c _ (abs_pos.2 (sub_ne_zero.2 hxs))) x rfl hxs hxsK hxlK
  -- colour `c` flips in place at the distance of the window too
  have hin := hinp hxsK
  have hy0 : 0 < |x - s| := abs_pos.2 (sub_ne_zero.2 hxs)
  have hsx : |s - x| = |x - s| := abs_sub_comm _ _
  have hfb : ncU A b |x - s| = c := by
    rw [hb]; exact (hF _ hy0 (abs_nmem hxsK)).2 hin
  have hlb : lamU A b |x - s| ≠ 0 := by
    rw [hb]; exact (hG.other hy0 (Or.inl hin.2)).1
  have hDx : dst A b x s ≠ x := by
    rw [← sub_ne_zero]; unfold dst
    rw [hsx, add_sub_cancel_left]
    exact mul_ne_zero (sub_ne_zero.2 hxs.symm) hlb
  have hxl : x ≠ l := ne_of_sub_nmem hxlK
  have hcb : c = !b := by rw [hb, Bool.not_not]
  set D := dst A b x s with hD
  have hgo : Go δ A (fun r => r = other i ∨ False ∨ False ∨ r = i)
      (Cf i (.win s b c l) (.idle x c)) (Cf i (.idle l c) (.win x b c D)) :=
    (st_cyc' i (P := .win s b c l) (p := s) (d := x) (n := b) ⟨Or.inr rfl, rfl⟩ hxs.symm
      (Or.inl hxs) (Or.inl hxs) (by rw [hsx, hin.1, hb])
      (by unfold dst; rw [hsx, hin.2, mul_zero, add_zero])).trans
    ((st_look' i (P := .win s b c l) (p := s) ⟨Or.inl rfl, rfl⟩ hxs.symm (Or.inl hxs)
      (by rw [hsx]; exact hfb) rfl).trans
    ((st_off i (Q := .win x b c D) (Or.inr hsl.symm)).trans
      (st_land i (Q := .win x b c D) (Or.inr hDx))))
  have hlx : |l - x| = |x - l| := abs_sub_comm _ _
  have hlxK : l - x ∉ K := sub_nmem_comm hxlK
  refine Pr0.pr hgo (Or.inr (Or.inr (Or.inr rfl))) ?_
  exact snare_start hG i hb hF hDx.symm hlxK (by rw [hlx]; exact hdead.2.1.1)

/-! ## From a robot that flips in place -/

lemma nul_step (hG : Gen A K) (i : Fin 2) (c : Colour) {u w : ℝ} (huw : u - w ∉ K)
    (hin : InPlace A c |u - w|) (hnt : ¬ BadSnare A K c |u - w|) (hpf : Plateau A c ∨ Flips A K c) :
    Pr δ A K i (Cf i (.win u c (!c) u) (.idle w (!c))) := by
  have hne : u ≠ w := ne_of_sub_nmem huw
  have he0 : 0 < |u - w| := abs_pos.2 (sub_ne_zero.2 hne)
  have heK : |u - w| ∉ K := abs_nmem huw
  have h0 : lamU A (!c) |u - w| ≠ 0 := (hG.other he0 (Or.inl hin.2)).1
  -- robot `i` completes its cycle in place
  have fin : Go δ A (fun r => False ∨ r = i) (Cf i (.win u c (!c) u) (.idle w (!c)))
      (Cf i (.idle u (!c)) (.idle w (!c))) :=
    (st_off i (Q := .idle w (!c)) (Or.inl hne)).trans (st_land i (Q := .idle w (!c)) hne)
  by_cases hh : ncU A (!c) |u - w| = !(!c) ∧ |u - w| - 2 * len A (!c) |u - w| ∈ K
  swap
  · exact Pr0.pr fin (Or.inr rfl) (both_step hG i (!c) huw h0 hh)
  -- the other colour flips and heads for the midpoint, modulo `K`
  obtain ⟨hf, hhK⟩ := hh
  rw [Bool.not_not] at hf
  obtain ⟨σ, hσ, hw, hu⟩ := exists_sig u w
  have hwu : |w - u| = |u - w| := abs_sub_comm _ _
  have hflips : ∀ x, 0 < x → x ∉ K → BadSnare A K c x → Flips A K c := fun x h1 h2 h3 =>
    hpf.elim (fun hp => (hG.side c).resolve_left fun hT => hT hp x h1 h2 h3) id
  generalize hbdef : (!c) = b at *
  set e := |u - w| with he
  set β := len A b e with hβ
  have hβe : β = e * lamU A b e := by rw [hβ]; unfold len; rw [abs_of_pos he0]
  have hb : b = !c := hbdef.symm
  have hβK : β ∉ K := fun h => heK (comb hhK h 1 2 (by push_cast; ring))
  have hβ0 : β ≠ 0 := nmem_ne_zero hβK
  have ho0 : e - β ∉ K := fun h => hβK (comb h hhK 1 (-1) (by push_cast; ring))
  have ho00 := nmem_ne_zero ho0
  have hσ' := neg_sig hσ
  obtain ⟨o, r1, r2⟩ := exists_krun K (hG.reach c |e - β| (abs_pos.2 ho00)) (e - β) rfl ho00
  have hoK : o ∉ K := fun h => ho0 (comb h r1.mem 1 (-1) (by push_cast; ring))
  have ho : o ≠ 0 := nmem_ne_zero hoK
  have hoβ : β - o ∈ K := comb r1.mem hhK (-1) (-1) (by push_cast; ring)
  have hdw : dst A b w u = u + σ * (e - β) := by
    conv_lhs => rw [hw]
    exact dst_off hσ b
  have hdw' : u + σ * (e - β) = w + -σ * β := by
    have : w + -σ * β = u + σ * e + -σ * β := by rw [← hw]
    rw [this]; ring
  have hdu : dst A b u w = w + -σ * (e - β) := by
    conv_lhs => rw [hu]
    exact dst_off hσ' b
  have hDw : w + -σ * β ≠ w := sig_ne_self hσ' hβ0
  -- first way: the other robot goes to the offset `o` from `u`, robot `i` stays frozen
  have way1 : Go δ A (fun _ => False) (Cf i (.win u c b u) (.idle w b))
      (Cf i (.win u c b u) (.idle (u + σ * o) c)) :=
    ((st_cyc' i (P := .win u c b u) (p := u) ⟨Or.inr rfl, rfl⟩ hne (Or.inl hne.symm)
      (Or.inl (sig_ne_self hσ ho00)) hf hdw).trans
      (r1.go' i (P := .win u c b u) hσ ⟨Or.inl rfl, rfl⟩ (fun _ h => Or.inl h) ho00)).mono
      fun _ h => h.elim
  -- second way: the other robot freezes, and robot `i` goes to the offset `o` from `w`
  have way2 : Go δ A (fun r => r = i) (Cf i (.win u c b u) (.idle w b))
      (Cf i (.idle (w + -σ * o) c) (.win w b c (w + -σ * β))) :=
    ((st_look' i (P := .win u c b u) (p := u) ⟨Or.inr rfl, rfl⟩ hne (Or.inl hne.symm) hf
      (hdw.trans hdw')).trans
      ((st_off i (Q := .win w b c _) (Or.inl (Or.inl hne))).trans
      ((st_land i (Q := .win w b c _) (Or.inl hne)).trans
      ((st_cyc i (Q := .win w b c _) (p := w) ⟨Or.inl rfl, rfl⟩ hne.symm (Or.inl hne)
        (Or.inr hDw) (by rw [hwu]; exact hf) hdu).trans
        (r1.go i (Q := .win w b c _) hσ' ⟨Or.inr rfl, rfl⟩ (fun _ h => Or.inl h) ho00))))).mono
      fun _ h => Or.inr (Or.inr (Or.inl h))
  by_cases hk : ncU A c |o| = c
  · -- the run ends at an entry that keeps the colour
    exact Pr0.pr way2 rfl (s2_keep hG i hσ' hβ0 hoK hoβ hk
      (r2.resolve_left (by rw [hk]; exact (bool_not_ne c).symm)))
  have hfo : ncU A c |o| = !c := bool_eq_not_of_ne hk
  by_cases hr : o - len A c o ∈ K
  swap
  · -- it flips, and does not head for robot `i` modulo `K`
    have hau : u + σ * o ≠ u := sig_ne_self hσ ho
    have hlook : Go δ A (fun _ => False) (Cf i (.win u c b u) (.idle (u + σ * o) c))
        (Cf i (.win u c b u) (.win (u + σ * o) c b (u + σ * (o - len A c o)))) :=
      st_look' i (P := .win u c b u) (p := u) ⟨Or.inl rfl, rfl⟩ hau.symm (Or.inl hau)
        (by rw [sig_abs hσ, hfo, hb]) (dst_off hσ c)
    have hland : Go δ A (fun r => False ∨ r = i)
        (Cf i (.win u c b u) (.win (u + σ * o) c b (u + σ * (o - len A c o))))
        (Cf i (.idle u b) (.win (u + σ * o) c b (u + σ * (o - len A c o)))) :=
      (st_off i (Q := .win (u + σ * o) c b _) (Or.inl (Or.inl hau.symm))).trans
        (st_land i (Q := .win (u + σ * o) c b _) (Or.inl hau.symm))
    by_cases hz : len A c o = 0
    · rw [hz, sub_zero] at hland hlook
      have hlam : lamU A c |o| = 0 := by
        unfold len at hz
        exact (mul_eq_zero.1 hz).resolve_left ho
      have habs : |u + σ * o - u| = |o| := by rw [abs_sub_comm, sig_abs hσ]
      by_cases hto : BadSnare A K c |o|
      · -- the snare is set there: the second way leads to the midpoint
        have habs' : |w + -σ * o - w| = |o| := by rw [abs_sub_comm, sig_abs hσ']
        exact Pr0.pr way2 rfl (snare_start hG i hb (hflips _ (abs_pos.2 ho) (abs_nmem hoK) hto)
          hDw.symm (sig_nmem hσ' hoK (by ring)) (by rw [habs']; exact hto.1))
      refine ⟨_, _, _, way1.trans (hlook.trans hland), ?_, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
      subst hb
      exact .nul' i c (sig_nmem hσ hoK (by ring)) ⟨by rw [habs]; exact hfo, by rw [habs]; exact hlam⟩
        (by rw [habs]; exact hto) hpf
    · have hDa : u + σ * (o - len A c o) ≠ u + σ * o := sig_ne hσ fun h => hz (by linarith)
      exact ⟨_, _, _, way1.trans (hlook.trans hland), .opn' i b (by rw [hb, Bool.not_not]) hDa.symm
          (sig_nmem hσ (neg_nmem hr) (by ring)), Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
  · -- it flips and heads for robot `i` modulo `K`
    have hγ : len A c o ∉ K := fun h => hoK (by simpa using K.add_mem hr h)
    by_cases hoo : β - o = 0
    · have hoe : o = β := by linarith
      rw [hoe] at way1 way2 hfo hr
      by_cases h1 : β - len A c β = 0
      · -- the snare: the other robot freezes on its way to robot `i`, which runs next to it
        have hl1 : lamU A c |β| = 1 := by
          unfold len at h1
          have : β * (1 - lamU A c |β|) = 0 := by linarith
          have := (mul_eq_zero.1 this).resolve_left hβ0
          linarith
        have hS : Snare A c e := by
          refine ⟨hin, by rw [hbdef]; exact hf, ?_, ?_⟩
          · rw [hbdef, ← hβe]
            have := r1.keepRun (by rw [hoe, hfo]; exact bool_not_ne c)
            rwa [hoe] at this
          · rw [hbdef, ← hβe]; exact hl1
        have hna : ¬ (Astray A K b β ∧ FlightBlind A K b β ∧ RevBlind A K b β) := by
          intro h'
          refine hnt ⟨hS, ?_, ?_, ?_, ?_⟩ <;> rw [hbdef, ← hβe]
          exacts [hβK, h'.1, h'.2.1, h'.2.2]
        have hpu : u + σ * β ≠ u := sig_ne_self hσ hβ0
        have hgo := way1.trans ((st_look' i (P := .win u c b u) (p := u) (d := u) (n := b)
          ⟨Or.inl rfl, rfl⟩ hpu.symm (Or.inl hpu) (by rw [sig_abs hσ, hfo, hb])
          (by rw [dst_off hσ, h1, mul_zero, add_zero])).trans
          ((st_off i (Q := .win (u + σ * β) c b u) (Or.inl (Or.inl hpu.symm))).trans
          (st_land i (Q := .win (u + σ * β) c b u) (Or.inl hpu.symm))))
        have hbl : lamU A b |β| ≠ 1 := by
          rw [← hbdef]; exact (hG.other (abs_pos.2 hβ0) (Or.inr hl1)).2
        refine Pr0.pr hgo (Or.inr (Or.inr (Or.inr rfl))) ?_
        have := run_exit' (δ := δ) hG i (w := u + σ * β) (b := c) (c := b) (by rw [hb, Bool.not_not]) hσ' hβK hbl hna
        rwa [show u + σ * β + -σ * β = u by ring] at this
      · exact Pr0.pr way2 rfl (s2_end hG i hb hσ' hβK hfo hr h1)
    · exact Pr0.pr way2 rfl (s2_flip hG i hb hσ' hβ0 hoK hoβ hoo hfo hγ)

/-! ## The start -/

lemma len_half {c : Colour} {o : ℝ} (h : |o| - 2 * len A c |o| ∈ K) : o - 2 * len A c o ∈ K := by
  rcases abs_choice o with h' | h'
  · rwa [h'] at h
  · rw [h', len_neg] at h
    have := K.neg_mem h
    rwa [show -(-o - 2 * -len A c o) = o - 2 * len A c o by ring] at this

/-- From two idle robots, for a good choice of the colour and the distance, one of
the three forms is reached. -/
lemma start_step (hG : Gen A K) : ∃ (b : Colour) (x : ℝ), 0 < x ∧ ∃ (E : Fin 2 → Prop) (j : Fin 2)
    (J : Config → Prop), Go δ A E (Cf 0 (.idle 0 b) (.idle x b)) J ∧ Lv A K j J := by
  obtain ⟨x, hx0, hxK⟩ : ∃ x : ℝ, 0 < x ∧ x ∉ K := by
    by_contra h
    push_neg at h
    have hc := hG.count.mono (s₁ := Set.Ioo 0 1) (fun d hd => h d hd.1)
    rw [Cardinal.Real.Ioo_countable_iff] at hc
    linarith
  by_cases hS : ∃ (b : Colour) (x : ℝ), 0 < x ∧ x ∉ K ∧ lamU A b x ≠ 0 ∧
      ¬ (ncU A b x = !b ∧ x - 2 * len A b x ∈ K)
  · obtain ⟨b, x, hx, hxK, h0, hh⟩ := hS
    have habs : |0 - x| = x := by rw [zero_sub, abs_neg, abs_of_pos hx]
    obtain ⟨E, j, J, h1, h2, -⟩ := both_step (δ := δ) hG 0 b (u := 0) (w := x)
      (by rw [zero_sub]; exact neg_nmem hxK) (by rw [habs]; exact h0) (by rw [habs]; exact hh)
    exact ⟨b, x, hx, E, j, J, h1, h2⟩
  -- at every distance outside `K`, each colour stays or flips and heads for the midpoint
  push_neg at hS
  have flips : ∀ (b : Colour) (y : ℝ), 0 < y → y ∉ K → ncU A b y = !b := by
    intro b y hy hyK
    by_contra hk
    have hk : ncU A b y = b := by
      by_contra h; exact hk (bool_eq_not_of_ne h)
    exact (bool_not_ne b) ((hS b y hy hyK ((hG.reach b y hy).lam_ne_zero hk)).1.symm.trans hk)
  have half : ∀ (b : Colour) (o : ℝ), o ∉ K → lamU A b |o| ≠ 0 → o - 2 * len A b o ∈ K :=
    fun b o ho h => len_half (hS b |o| (abs_pos.2 (nmem_ne_zero ho)) (abs_nmem ho) h).2
  have flipo : ∀ (b : Colour) (o : ℝ), o ∉ K → ncU A b |o| = !b :=
    fun b o ho => flips b |o| (abs_pos.2 (nmem_ne_zero ho)) (abs_nmem ho)
  obtain ⟨b, hb0, -⟩ := hG.part x hx0
  have hxabs : |x| = x := abs_of_pos hx0
  set β := len A b x with hβ
  have h1 : x - 2 * β ∈ K := half b x hxK (by rw [hxabs]; exact hb0)
  have hβK : β ∉ K := fun h => hxK (comb h1 h 1 2 (by push_cast; ring))
  have hβ0 := nmem_ne_zero hβK
  have hoK : x - β ∉ K := fun h => hβK (comb h h1 1 (-1) (by push_cast; ring))
  have ho0 := nmem_ne_zero hoK
  have hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hσ1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have e0 : (0 : ℝ) = x + -1 * x := by ring
  have hbx : ncU A b x = !b := flips b x hx0 hxK
  have hDw : x + -1 * β ≠ x := sig_ne_self hσ hβ0
  have hx0' : (0 : ℝ) ≠ x := hx0.ne
  -- robot `1` is frozen; robot `0` goes to the offset `x - β` from it
  have hpre : Go δ A (fun _ => False) (Cf 0 (.idle 0 b) (.idle x b))
      (Cf 0 (.idle (x + -1 * (x - β)) (!b)) (.win x b (!b) (x + -1 * β))) := by
    refine ((st_look' 0 (P := .idle 0 b) (p := 0) ⟨rfl, rfl⟩ hx0' hx0'.symm
      (by rw [zero_sub, abs_neg, hxabs]; exact hbx) ?_).trans
      (st_cyc 0 (Q := .win x b (!b) _) (p := x) ⟨Or.inl rfl, rfl⟩ hx0'.symm (Or.inl hx0')
        (Or.inr hDw) (by rw [sub_zero, hxabs]; exact hbx) ?_)).mono fun _ h => h.elim
    · have := dst_off (A := A) (t := 0) (o := x) hσ1 b
      rw [zero_add, one_mul] at this
      rw [this]; ring
    · have := dst_off (A := A) (t := x) (o := x) hσ b
      rw [← e0] at this
      rw [this]
  have hc : b = !(!b) := (Bool.not_not b).symm
  set o₀ := x - β with ho₀
  set γ := len A (!b) o₀ with hγ
  have hβo : β - o₀ ∈ K := comb h1 h1 (-1) 0 (by rw [ho₀]; push_cast; ring)
  -- after one more cycle it has colour `b`, at the offset `o`
  obtain ⟨o, hoK, hgo, hz0, hz1⟩ : ∃ o, o ∉ K ∧
      Go δ A (fun _ => False) (Cf 0 (.idle (x + -1 * o₀) (!b)) (.win x b (!b) (x + -1 * β)))
        (Cf 0 (.idle (x + -1 * o) b) (.win x b (!b) (x + -1 * β))) ∧
      (len A b o = 0 → β - o ∉ K) ∧ (len A b o ≠ 0 → β - (o - len A b o) ∉ K) := by
    have go1 : Go δ A (fun _ => False)
        (Cf 0 (.idle (x + -1 * o₀) (!b)) (.win x b (!b) (x + -1 * β)))
        (Cf 0 (.idle (x + -1 * (o₀ - γ)) b) (.win x b (!b) (x + -1 * β))) :=
      (st_cyc 0 (Q := .win x b (!b) _) (p := x) ⟨Or.inr rfl, rfl⟩ (sig_ne_self hσ ho0).symm
        (Or.inr hDw) (Or.inr hDw) (by rw [sig_abs hσ, flipo _ _ hoK, ← hc])
        (dst_off hσ (!b))).mono fun _ h => h.elim
    have lam0 : ∀ o, o ≠ 0 → len A b o ≠ 0 → lamU A b |o| ≠ 0 := by
      intro o _ h h'
      apply h; unfold len; rw [h', mul_zero]
    by_cases hl : lamU A (!b) |o₀| = 0
    · have hγ0 : γ = 0 := by rw [hγ]; unfold len; rw [hl, mul_zero]
      rw [hγ0, sub_zero] at go1
      have hl' : lamU A b |o₀| ≠ 0 := by
        obtain ⟨κ, h2, -⟩ := hG.part |o₀| (abs_pos.2 ho0)
        rcases Bool.eq_or_eq_not κ b with rfl | rfl
        · exact h2
        · exact absurd hl h2
      have hζ := half b o₀ hoK hl'
      refine ⟨o₀, hoK, go1, fun h => ?_, fun _ h => ?_⟩
      · rw [h, mul_zero, sub_zero] at hζ
        exact absurd hζ hoK
      · have : len A b o₀ ∈ K := comb h hβo 1 (-1) (by push_cast; ring)
        exact hoK (comb hζ this 1 2 (by push_cast; ring))
    · have hr := half (!b) o₀ hoK hl
      rw [← hγ] at hr
      have hγK : γ ∉ K := fun h => hoK (comb hr h 1 2 (by push_cast; ring))
      have hoK' : o₀ - γ ∉ K := fun h => hγK (comb h hr 1 (-1) (by push_cast; ring))
      refine ⟨o₀ - γ, hoK', go1, fun _ h => ?_, fun hz h => ?_⟩
      · exact hγK (comb h hβo 1 (-1) (by push_cast; ring))
      · have ht := half b (o₀ - γ) hoK' (lam0 _ (nmem_ne_zero hoK') hz)
        set ζ := len A b (o₀ - γ)
        have hs : γ + ζ ∈ K := comb h hβo 1 (-1) (by push_cast; ring)
        have h3 : o₀ + γ ∈ K := comb hs ht 2 1 (by push_cast; ring)
        exact hoK (comb h3 hr (2 / 3) (1 / 3) (by push_cast; ring))
  have ho : o ≠ 0 := nmem_ne_zero hoK
  have hlook : Go δ A (fun _ => False)
      (Cf 0 (.idle (x + -1 * o) b) (.win x b (!b) (x + -1 * β)))
      (Cf 0 (.win (x + -1 * o) b (!b) (x + -1 * (o - len A b o))) (.win x b (!b) (x + -1 * β))) :=
    st_look 0 (Q := .win x b (!b) _) (p := x) ⟨Or.inl rfl, rfl⟩ (sig_ne_self hσ ho).symm
      (Or.inr hDw) (by rw [sig_abs hσ]; exact flipo _ _ hoK) (dst_off hσ b)
  refine ⟨b, x, hx0, ?_⟩
  by_cases hz : len A b o = 0
  · have hK := hz0 hz
    rw [hz, sub_zero] at hlook
    exact ⟨_, _, _, hpre.trans (hgo.trans (hlook.trans
      ((st_off 0 (Q := .win x b (!b) _) (Or.inl (Or.inr hDw))).trans
      (st_land 0 (Q := .win x b (!b) _) (Or.inr hDw))))),
      .opn' 0 (!b) hc hDw.symm (sig_nmem hσ (neg_nmem hK) (by ring))⟩
  · have hK := hz1 hz
    have hDa : x + -1 * (o - len A b o) ≠ x + -1 * o := sig_ne hσ fun h => hz (by linarith)
    exact ⟨_, _, _, hpre.trans (hgo.trans (hlook.trans
      ((st_off' 0 (P := .win (x + -1 * o) b (!b) _) (Or.inr hDw)).trans
      (st_land' 0 (P := .win (x + -1 * o) b (!b) _) (Or.inr hDa))))),
      .opn (!b) hc hDa.symm (sig_nmem hσ hK (by ring))⟩

/-! ## The theorem -/

lemma lv_step (hG : Gen A K) (i : Fin 2) {I : Config → Prop} (h : Lv A K i I) : Pr δ A K i I := by
  cases h with
  | fly c h0 h1 h2 => exact fly_step hG i c h0 h1 h2
  | opn c h0 h1 h2 => exact opn_step hG i c h0 h1 h2
  | nul c h1 h2 h3 h4 => exact nul_step hG i c h1 h2 h3 h4

lemma no_rendezvous_of_gen (hG : Gen A K) : ¬ SolvesRendezvousUnitOne δ A := by
  obtain ⟨b, x, hx, E, j, J, hgo, hJ⟩ := start_step (δ := δ) hG
  obtain ⟨l, ok, hI, -, fr⟩ := hgo (startAt b x)
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  refine not_unitOne_of_steps_pre (fun cf => ∃ i I, Lv A K i I ∧ I cf) (startAt b x)
    (initial_startAt b hx) l ok fr ⟨j, J, hJ, hI⟩ ?_
  rintro cf ⟨i, I, hI, hcf⟩ r
  obtain ⟨E, j, J, hgo, hJ, he, hj⟩ := lv_step (δ := δ) hG i hI
  by_cases hr : E r
  · obtain ⟨l, ok, hl, em, fr⟩ := hgo cf hcf
    exact ⟨l, ok, ⟨j, J, hJ, hl⟩, em r hr, fr⟩
  · have hri : r = other i := (eq_or_other i r).resolve_left fun h => hr (h ▸ he)
    subst hri
    obtain rfl := hj.resolve_right hr
    obtain ⟨E', j', J', hgo', hJ', he', -⟩ := lv_step (δ := δ) hG (other i) hJ
    obtain ⟨l, ok, hl, em, fr⟩ := (hgo.trans hgo') cf hcf
    exact ⟨l, ok, ⟨j', J', hJ', hl⟩, em _ (Or.inr he'), fr⟩

/-- The simple runs of a solution end. -/
lemma halts_of_solves (h : SolvesRendezvousUnitOne δ A) {x : ℝ} (hx : 0 < x) (c : Colour) :
    Halts A c x := by
  by_contra hn
  exact no_rendezvous_of_endless_simple_run hx hn h

/-- The distances from a point at offset `o` to the points between the offsets `0` and
`β` fill an interval. -/
lemma exists_dist_interval {o β : ℝ} (hβ : β ≠ 0) :
    ∃ p q, 0 ≤ p ∧ p < q ∧ ∀ e, p < e → e < q → ∃ t ∈ Set.uIcc 0 β, |o - t| = e := by
  have hc : ∀ a b : ℝ, ContinuousOn (fun t => |o - t|) (Set.uIcc a b) :=
    fun a b => (continuous_const.sub continuous_id).abs.continuousOn
  by_cases h : |o - 0| = |o - β|
  · have ho : o = β / 2 := by
      rw [sub_zero, abs_eq_abs] at h
      rcases h with h | h
      · exact absurd (by linarith : β = 0) hβ
      · linarith
    have hsub : Set.uIcc 0 (β / 2) ⊆ Set.uIcc 0 β := by
      refine Set.uIcc_subset_uIcc Set.left_mem_uIcc ?_
      rw [Set.mem_uIcc]
      rcases lt_or_gt_of_ne hβ with h' | h'
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    refine ⟨0, |o - 0|, le_refl _, ?_, fun e he1 he2 => ?_⟩
    · rw [sub_zero, ho]
      exact abs_pos.2 fun h' => hβ (by linarith)
    · obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc (hc 0 (β / 2))
        (show e ∈ Set.uIcc (|o - 0|) (|o - β / 2|) by
          rw [ho, sub_self, abs_zero, Set.mem_uIcc]
          right
          exact ⟨he1.le, by rw [← ho]; exact he2.le⟩)
      exact ⟨t, hsub ht, hte⟩
  · refine ⟨min |o - 0| |o - β|, max |o - 0| |o - β|, le_min (abs_nonneg _) (abs_nonneg _),
      min_lt_max.2 h, fun e he1 he2 => ?_⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc (hc 0 β)
      (show e ∈ Set.uIcc (|o - 0|) (|o - β|) by
        rw [Set.mem_uIcc]
        rcases le_total |o - 0| |o - β| with h' | h'
        · rw [min_eq_left h'] at he1; rw [max_eq_right h'] at he2
          left; exact ⟨he1.le, he2.le⟩
        · rw [min_eq_right h'] at he1; rw [max_eq_left h'] at he2
          right; exact ⟨he1.le, he2.le⟩)
    exact ⟨t, ht, hte⟩

/-- A map that takes uncountably many values on a set takes one outside a countable
subfield `K`, at a point outside `K`. -/
lemma exists_gen_of_image {f : ℝ → ℝ} {S : Set ℝ} (hK : (K : Set ℝ).Countable)
    (h : ¬ (f '' S).Countable) : ∃ e ∈ S, e ∉ K ∧ f e ∉ K := by
  by_contra hno
  push_neg at hno
  refine h (((hK.image f).union hK).mono ?_)
  rintro _ ⟨e, he, rfl⟩
  by_cases heK : e ∈ K
  · exact Or.inl ⟨e, heK, rfl⟩
  · exact Or.inr (hno e he heK)

/-- **Keep first.** A run of colour `c` from `β` that is astray and keeps its colour at
its start, where it moves, flies from `β` by a length `g` of `K`; seen from `β`, its
flight is at every distance in `(0, |g|)`. If the entries of `c` take uncountably many
lengths in every interval `(0, r)`, the run is not blind to its own flights. -/
lemma not_revBlind_of_keep (hKc : (K : Set ℝ).Countable) {c : Colour} {β : ℝ}
    (hβK : β ∉ K) (ha : Astray A K c β) (hk : ncU A c |β| = c) (hl0 : lamU A c |β| ≠ 0)
    (hunc : ∀ r, 0 < r → ¬ (len A c '' Set.Ioo 0 r).Countable) :
    ¬ RevBlind A K c β := by
  set g := len A c β with hg
  have hg0 : g ≠ 0 := by
    rw [hg]; unfold len
    exact mul_ne_zero (nmem_ne_zero hβK) hl0
  have h1 : soloRun A (β, c) 1 = (β - g, c) := by
    rw [soloRun_succ, soloRun_zero]; unfold soloStep; dsimp only; rw [hk]
  have hgK : g ∈ K := by
    have := ((ha 1).2 (by rw [h1])).1
    rw [h1] at this
    simpa using this
  intro hrb
  obtain ⟨e, ⟨he0, heg⟩, heK, hlK⟩ := exists_gen_of_image hKc (hunc |g| (abs_pos.2 hg0))
  obtain ⟨p, hp, hpe⟩ : ∃ p ∈ Set.uIcc β (β - g), |β - p| = e := by
    rcases lt_or_gt_of_ne hg0 with hn | hpos
    · refine ⟨β + e, ?_, by rw [show β - (β + e) = -e by ring, abs_neg, abs_of_pos he0]⟩
      rw [abs_of_neg hn] at heg
      rw [Set.uIcc_of_le (by linarith)]
      constructor <;> linarith
    · refine ⟨β - e, ?_, by rw [sub_sub_cancel, abs_of_pos he0]⟩
      rw [abs_of_pos hpos] at heg
      rw [Set.uIcc_of_ge (by linarith)]
      constructor <;> linarith
  have := hrb 0 (by rw [h1]) (by rw [h1]; exact fun h => hg0 (by linarith)) p
    (by rw [soloRun_zero, h1]; exact hp) (by rw [hpe]; exact heK)
  rw [hpe] at this
  exact hlK this

/-- **Arbitrary moves.** Suppose that each colour `c` satisfies one of seven
conditions: there is no interval of distances on which, countably many distances
aside, `c` flips in place; or, at the distances where the snare of `c` is set and the
run of the other colour from where it closes never ends, the other colour moves by
countably many lengths only (the offsets where the snare closes); or,
countably many distances aside, `c` flips everywhere, and the other colour flips too
wherever `c` flips in place; or finitely many lengths only are those by which the
other colour moves, while it flips, at uncountably many distances; or in every interval
of distances `(0, r)` the other colour, where it keeps itself, moves by uncountably
many lengths; or in every interval of distances the other colour moves by uncountably
many lengths; or in every interval of distances `(0, r)` the other colour moves by
uncountably many lengths, and it flips at countably many of the offsets where the
snare closes only (elsewhere it keeps there, and the frozen robot reads its first
flight). Then the algorithm
does not solve rendezvous, even when both robots measure distances in one common unit
that the algorithm knows. The fraction of the way and the next colour are arbitrary
functions of the colour and the distance: a robot may stay, step by a fixed length,
reach the other robot, pass it, or move away. -/
theorem no_rendezvous_of_no_snare
    (h : ∀ c, ¬ Plateau A c ∨
      ((fun x => x * lamU A (!c) x) ''
        {x | 0 < x ∧ Snare A c x ∧ SoloEndless A (x * lamU A (!c) x, !c)}).Countable ∨
      ({x | 0 < x ∧ ncU A c x = c}.Countable ∧
        {x | 0 < x ∧ InPlace A c x ∧ ncU A (!c) x = !c}.Countable) ∨
      {s | ¬ {x | 0 < x ∧ ncU A (!c) x = c ∧ len A (!c) x = s}.Countable}.Finite ∨
      (∀ r, 0 < r → ¬ (len A (!c) '' {e | 0 < e ∧ e < r ∧ ncU A (!c) e = !c}).Countable) ∨
      (∀ p q, 0 ≤ p → p < q → ¬ (len A (!c) '' Set.Ioo p q).Countable) ∨
      ((∀ r, 0 < r → ¬ (len A (!c) '' Set.Ioo 0 r).Countable) ∧
        ((fun x => x * lamU A (!c) x) '' {x | 0 < x ∧ Snare A c x ∧
          SoloEndless A (x * lamU A (!c) x, !c) ∧ ncU A (!c) |x * lamU A (!c) x| = c}).Countable)) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  -- the lengths of move, and the distances of a length taken at countably many of them
  set D : Colour → Colour → ℝ → Set ℝ :=
    fun κ φ s => {x | 0 < x ∧ ncU A κ x = φ ∧ len A κ x = s} with hD
  set Φ : ℝ → Set ℝ := fun s => (⋃ c, {len A c s}) ∪
    ⋃ κ, ⋃ φ, {x | (D κ φ s).Countable ∧ x ∈ D κ φ s} with hΦ
  have hΦc : ∀ s, (Φ s).Countable := by
    intro s
    refine (Set.countable_iUnion fun c => Set.countable_singleton _).union
      (Set.countable_iUnion fun κ => Set.countable_iUnion fun φ => ?_)
    by_cases hc : (D κ φ s).Countable
    · exact hc.mono fun x hx => hx.2
    · exact Set.countable_empty.mono fun x hx => hc hx.1
  have hS : ∀ c, ∃ S : Set ℝ, S.Countable ∧ ∀ K : Subfield ℝ, (K : Set ℝ).Countable → S ⊆ K →
      (∀ s ∈ K, Φ s ⊆ K) → Tame A K c ∨ Flips A K c := by
    intro c
    rcases h c with h | h | ⟨h1, h2⟩ | h | h | h | ⟨hg1, hg2⟩
    · exact ⟨∅, Set.countable_empty, fun K _ _ _ => Or.inl fun hp => absurd hp h⟩
    · exact ⟨_, h, fun K _ hK _ => Or.inl fun _ x hx _ ht =>
        ht.2.1 (hK ⟨x, ⟨hx, ht.1, fun n => (ht.2.2.1 n).1⟩, rfl⟩)⟩
    · refine ⟨_, h1.union h2, fun K _ hK _ => Or.inr fun x hx hxK => ⟨?_, fun hin => ?_⟩⟩
      · exact bool_eq_not_of_ne fun hk => hxK (hK (Or.inl ⟨hx, hk⟩))
      · by_contra hk
        exact hxK (hK (Or.inr ⟨hx, hin, (bool_eq_not_of_ne hk)⟩))
    · refine ⟨∅, Set.countable_empty, fun K _ _ hcl => Or.inl fun _ x hx hxK ht => ?_⟩
      obtain ⟨s, hs⟩ := ht.2.2.1.repeats (fun c x hx => (reach_noSR_of_solves hsolve hx).1 c) ht.2.1
        (h.subset (by
          rintro s ⟨hsK, y, hy, hyK, hf, hl⟩ hc
          rw [Bool.not_not] at hf
          refine hyK (hcl s hsK (Or.inr (Set.mem_iUnion.2 ⟨!c, Set.mem_iUnion.2 ⟨c, ?_, hy, hf, hl⟩⟩)))
          simpa only [hD] using hc))
      exact no_rendezvous_of_repeat (fun n => (ht.2.2.1 n).1) hs hsolve
    · -- the run from where the snare closes sees the flight at a good distance
      refine ⟨∅, Set.countable_empty, fun K hKc _ _ => Or.inl fun _ x hx hxK ht => ?_⟩
      obtain ⟨-, hhK, -, hbl, -⟩ := ht
      set β := x * lamU A (!c) x
      have hβ0 : 0 < |β| := abs_pos.2 (nmem_ne_zero hhK)
      obtain ⟨e, ⟨he0, her, hek⟩, heK, hlK⟩ := exists_gen_of_image hKc (h |β| hβ0)
      obtain ⟨t, ht, hte⟩ : ∃ t ∈ Set.uIcc 0 β, |β - t| = e := by
        rcases le_or_gt 0 β with hp | hn
        · refine ⟨β - e, ?_, by rw [sub_sub_cancel, abs_of_pos he0]⟩
          rw [abs_of_nonneg hp] at her
          rw [Set.uIcc_of_le hp]
          constructor <;> linarith
        · refine ⟨β + e, ?_, by rw [show β - (β + e) = -e by ring, abs_neg, abs_of_pos he0]⟩
          rw [abs_of_neg hn] at her
          rw [Set.uIcc_of_ge hn.le]
          constructor <;> linarith
      have := hbl 0 rfl t ht (by rw [soloRun_zero]; exact hte ▸ heK)
      rw [soloRun_zero] at this
      dsimp only at this
      rw [hte] at this
      rcases this with hl | ⟨-, hf⟩
      · exact hlK hl
      · rw [hek] at hf
        exact bool_not_ne (!c) hf.symm
    · -- the run comes back to its start, or sees the flight at a later phase
      refine ⟨∅, Set.countable_empty, fun K hKc _ _ => Or.inl fun _ x hx hxK ht => ?_⟩
      obtain ⟨-, hhK, hast, hbl, -⟩ := ht
      set β := x * lamU A (!c) x
      have hR : ∀ c x, 0 < x → Reach A c x := fun c x hx => (reach_noSR_of_solves hsolve hx).1 c
      have hE : SoloEndless A (β, !c) := fun n => (hast n).1
      obtain ⟨n, hn1, hnc⟩ : ∃ n, 1 ≤ n ∧ (soloRun A (β, !c) n).2 = !c := by
        obtain ⟨m, hm, -, hf⟩ := soloRun_flip hR hE 1
        rcases Bool.eq_or_eq_not (soloRun A (β, !c) m).2 (!c) with h1 | h1
        · exact ⟨m, hm, h1⟩
        · refine ⟨m + 1, by omega, ?_⟩
          rw [soloRun_succ]; unfold soloStep
          show ncU A (soloRun A (β, !c) m).2 |(soloRun A (β, !c) m).1| = !c
          rw [hf, h1, Bool.not_not]
      by_cases hnb : (soloRun A (β, !c) n).1 = β
      · obtain ⟨κ, s, hs⟩ := repeat_of_return hR hE hn1 (Prod.ext hnb hnc)
        exact no_rendezvous_of_repeat hE hs hsolve
      obtain ⟨p, q, hp, hpq, hI⟩ :=
        exists_dist_interval (o := (soloRun A (β, !c) n).1) (nmem_ne_zero hhK)
      obtain ⟨e, ⟨hep, heq⟩, heK, hlK⟩ := exists_gen_of_image hKc (h p q hp hpq)
      obtain ⟨t, ht, hte⟩ := hI e hep heq
      have := hbl n hnc t ht (by rw [hte]; exact heK)
      rw [hte] at this
      rcases this with hl | ⟨h', -⟩
      · exact hlK hl
      · exact hnb h'
    · -- the other colour keeps where the snare closes, and the frozen robot reads its
      -- first flight
      refine ⟨_, hg2, fun K hKc hK _ => Or.inl fun _ x hx hxK ht => ?_⟩
      obtain ⟨hsn, hhK, hast, -, hrb⟩ := ht
      set β := x * lamU A (!c) x
      by_cases hf : ncU A (!c) |β| = c
      · exact hhK (hK ⟨x, ⟨hx, hsn, fun n => (hast n).1, hf⟩, rfl⟩)
      have hl0 : lamU A (!c) |β| ≠ 0 := by
        obtain ⟨κ, h0, h1⟩ := (reach_noSR_of_solves hsolve (abs_pos.2 (nmem_ne_zero hhK))).2
        rcases Bool.eq_or_eq_not κ c with rfl | rfl
        · exact absurd hsn.2.2.2 h1
        · exact h0
      exact not_revBlind_of_keep hKc hhK hast (bool_eq_not_of_ne hf) hl0 hg1 hrb
  choose S hSc hSs using hS
  obtain ⟨K, hK, hBK, hclo⟩ := exists_closed hΦc
    ((exc_countable A).union (Set.countable_iUnion hSc))
  exact no_rendezvous_of_gen (δ := δ) (K := K) ⟨hK, Set.subset_union_left.trans hBK,
    fun c o ho => hclo o ho (Or.inl (Set.mem_iUnion.2 ⟨c, rfl⟩)),
    fun c x hx => halts_of_solves hsolve hx c, fun x hx => (reach_noSR_of_solves hsolve hx).2,
    fun c => hSs c K hK ((Set.subset_iUnion S c).trans (Set.subset_union_right.trans hBK))
      hclo⟩ hsolve

/-- **Finitely many repeated lengths.** An algorithm does not solve rendezvous when,
for each colour, finitely many lengths only are taken, at entries that change the
colour, at uncountably many distances. -/
theorem no_rendezvous_of_finite_lengths
    (h : ∀ c, {s | ¬ {x | 0 < x ∧ ncU A c x = !c ∧ len A c x = s}.Countable}.Finite) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_no_snare fun c => Or.inr (Or.inr (Or.inr (Or.inl (by
    have := h (!c); rwa [Bool.not_not] at this))))

/-- **Countably many fractions and finitely many lengths.** Suppose that each entry that
changes the colour moves by a fraction of the way taken from a countable set, or by a
length taken from a finite set. Then the algorithm does not solve rendezvous. Which
fraction or length, and the next colour, depend in any way on the distance, and the
entries that keep the colour are arbitrary. -/
theorem no_rendezvous_of_fractions_or_lengths {F L : Set ℝ} (hF : F.Countable) (hL : L.Finite)
    (h : ∀ c x, 0 < x → ncU A c x = !c → lamU A c x ∈ F ∨ x * lamU A c x ∈ L) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_finite_lengths fun c => (hL.insert 0).subset ?_
  intro s hs
  by_contra hno
  rw [Set.mem_insert_iff, not_or] at hno
  obtain ⟨hs0, hsL⟩ := hno
  refine hs ((hF.image fun l => s / l).mono ?_)
  rintro x ⟨hx, hf, hl⟩
  have hl' : x * lamU A c x = s := by rw [← hl]; unfold len; rw [abs_of_pos hx]
  have hl0 : lamU A c x ≠ 0 := fun h0 => hs0 (by rw [← hl', h0, mul_zero])
  refine ⟨_, (h c x hx hf).resolve_right fun h' => hsL (hl' ▸ h'), ?_⟩
  show s / lamU A c x = x
  rw [← hl']; field_simp

/-- **Keeps near gathering, by countably many fractions.** Suppose that each colour,
in every interval of distances `(0, r)`, keeps its colour and moves at uncountably
many distances, and that where it keeps its colour it moves by a fraction of the way
taken from a countable set, or stays. Then the algorithm does not solve rendezvous,
whatever it does elsewhere. -/
theorem no_rendezvous_of_keep_fractions {F : Set ℝ} (hF : F.Countable)
    (h : ∀ c x, 0 < x → ncU A c x = c → lamU A c x ≠ 0 → lamU A c x ∈ F)
    (hu : ∀ c r, 0 < r → ¬ {x | 0 < x ∧ x < r ∧ ncU A c x = c ∧ lamU A c x ≠ 0}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_no_snare fun c => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun r hr hc =>
    hu (!c) r hr (((hc.prod hF).image fun p : ℝ × ℝ => p.1 / p.2).mono ?_)))))
  rintro x ⟨hx, hxr, hk, hl0⟩
  refine ⟨(len A (!c) x, lamU A (!c) x),
    Set.mk_mem_prod ⟨x, ⟨hx, hxr, hk⟩, rfl⟩ (h (!c) x hx hk hl0), ?_⟩
  show len A (!c) x / lamU A (!c) x = x
  unfold len; rw [abs_of_pos hx]; field_simp

/-- **Countably repeated lengths, any fractions.** Suppose that each colour takes each
length of move other than `0` at countably many distances only, and that it moves, in
every interval of distances, at uncountably many distances. Then the algorithm does not
solve rendezvous, whatever its fractions: it may move away from the other robot or past
it, by any amount. -/
theorem no_rendezvous_of_countable_lengths_any
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {x | 0 < x ∧ x * lamU A κ x = ℓ}.Countable)
    (hmove : ∀ κ p q, 0 ≤ p → p < q → ¬ {x | p < x ∧ x < q ∧ lamU A κ x ≠ 0}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A := by
  have hv : ∀ c v, Set.Countable {x | 0 < x ∧ x * lamU A c x = v ∧ v ≠ 0} := fun c v => by
    by_cases h0 : v = 0
    · exact Set.countable_empty.mono fun x hx => hx.2.2 h0
    · exact (hlevel c v h0).mono fun x hx => And.intro hx.1 hx.2.1
  refine no_rendezvous_of_no_snare fun c => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    fun p q hp hpq hc => hmove (!c) p q hp hpq ((hc.biUnion fun v _ => hv (!c) v).mono ?_))))))
  rintro x ⟨hpx, hxq, hl0⟩
  have hx : 0 < x := lt_of_le_of_lt hp hpx
  have hlen : len A (!c) x = x * lamU A (!c) x := by unfold len; rw [abs_of_pos hx]
  exact Set.mem_biUnion ⟨x, ⟨hpx, hxq⟩, rfl⟩ ⟨hx, hlen.symm, hlen ▸ mul_ne_zero hx.ne' hl0⟩

/-- **Continuous lengths.** Suppose that, for each colour, the length of move is a
continuous function of the distance, constant on no interval. Then the algorithm does
not solve rendezvous, whatever its fractions and its next colours. -/
theorem no_rendezvous_of_continuous_lengths
    (hc : ∀ c, ContinuousOn (fun x => x * lamU A c x) (Set.Ioi 0))
    (hn : ∀ c p q, 0 < p → p < q → ∃ x ∈ Set.Ioo p q, ∃ y ∈ Set.Ioo p q,
      x * lamU A c x ≠ y * lamU A c y) :
    ¬ SolvesRendezvousUnitOne δ A := by
  refine no_rendezvous_of_no_snare fun c => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    fun p q hp hpq hcount => ?_)))))
  have hm : 0 < (p + q) / 2 := by linarith
  have hsub : Set.Ioo ((p + q) / 2) q ⊆ Set.Ioo p q := Set.Ioo_subset_Ioo_left (by linarith)
  obtain ⟨x, hx, y, hy, hxy⟩ := hn (!c) _ q hm (by linarith)
  have hlen : ∀ z ∈ Set.Ioo ((p + q) / 2) q, len A (!c) z = z * lamU A (!c) z := fun z hz => by
    unfold len; rw [abs_of_pos (lt_trans hm hz.1)]
  have hpre : IsPreconnected (len A (!c) '' Set.Ioo ((p + q) / 2) q) :=
    isPreconnected_Ioo.image _ (((hc (!c)).mono fun z hz => lt_trans hm hz.1).congr hlen)
  rw [← hlen x hx, ← hlen y hy] at hxy
  have key : ∀ a b, a ∈ len A (!c) '' Set.Ioo ((p + q) / 2) q →
      b ∈ len A (!c) '' Set.Ioo ((p + q) / 2) q → a < b → False :=
    fun a b ha hb hab => absurd (Cardinal.Real.Icc_countable_iff.1
      (hcount.mono ((hpre.Icc_subset ha hb).trans (Set.image_mono hsub)))) (not_le.2 hab)
  rcases lt_or_gt_of_ne hxy with h' | h'
  · exact key _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h'
  · exact key _ _ ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ h'

/-- **No keeps.** An algorithm that always changes its colour on reading its own
colour, at all distances but countably many, does not solve rendezvous, whatever its
moves. -/
theorem no_rendezvous_of_always_flips (h : ∀ c, {x | 0 < x ∧ ncU A c x = c}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A :=
  no_rendezvous_of_no_snare fun c => Or.inr (Or.inr (Or.inl ⟨h c, (h (!c)).mono fun x hx =>
    show 0 < x ∧ ncU A (!c) x = !c from ⟨hx.1, hx.2.2⟩⟩))

/-- The two statements for robots that share one unit, the true distances. -/
theorem no_fixedUnit_of_always_flips (h : ∀ c, {x | 0 < x ∧ ncU A c x = c}.Countable) :
    ¬ SolvesRendezvousFixedUnit δ A := fun hs => no_rendezvous_of_always_flips h hs.unitOne

/-! ## The field theorems again -/

/-- When the fractions and lengths of move are in `K` at the distances outside `K`, a
run that starts at an offset outside `K` stays outside `K`. -/
lemma KeepRun.nmem_K (hsolve : SolvesRendezvousUnitOne δ A)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K) {c : Colour}
    {o o' : ℝ} (h : KeepRun A c 0 o o') : o ∉ K → o' ∉ K := by
  induction h with
  | stop _ _ => exact id
  | step w w' hk _ ih =>
    intro hw
    apply ih
    have hw0 : 0 < |0 - w| := by rw [zero_sub, abs_neg]; exact abs_pos.2 (nmem_ne_zero hw)
    have hwK : |0 - w| ∉ K := by rw [zero_sub, abs_neg]; exact abs_nmem hw
    have h1 : lamU A c |0 - w| ≠ 1 := by
      cases (reach_noSR_of_solves hsolve hw0).1 c with
      | flip _ hf => exact absurd hk hf
      | keep _ _ h1 _ => exact h1
    intro h'
    rcases hent c _ hw0 hwK with hl | hl
    · refine hw ?_
      have h2 : 1 - lamU A c |0 - w| ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      have e : w = (w + (0 - w) * lamU A c |0 - w|) / (1 - lamU A c |0 - w|) := by
        field_simp; ring
      rw [e]
      exact K.div_mem h' (K.sub_mem K.one_mem hl)
    · refine hw ?_
      have h2 : w * lamU A c |0 - w| ∈ K := by
        rcases abs_choice (0 - w) with h3 | h3
        · have := K.neg_mem hl
          rwa [show -(|0 - w| * lamU A c |0 - w|) = w * lamU A c |0 - w| by
            nth_rewrite 1 [h3]; ring] at this
        · rwa [show |0 - w| * lamU A c |0 - w| = w * lamU A c |0 - w| by
            nth_rewrite 1 [h3]; ring] at hl
      have := K.add_mem h' h2
      rwa [show w + (0 - w) * lamU A c |0 - w| + w * lamU A c |0 - w| = w by ring] at this

/-- `no_rendezvous_of_field_reach` (and so `no_rendezvous_of_field_lengths`) follows
from `no_rendezvous_of_no_snare`: there the snare is set at distances of `K` only. -/
theorem no_rendezvous_of_field_reach' (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hnostay : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  refine no_rendezvous_of_no_snare (fun c => Or.inr (Or.inl ((hK.mono ?_).image _))) hsolve
  rintro x ⟨hx, ⟨hin, -, hr, h1⟩, -⟩
  by_contra hxK
  have hlam : lamU A (!c) x ≠ 0 := by
    obtain ⟨κ, h0, -⟩ := (reach_noSR_of_solves hsolve hx).2
    rcases Bool.eq_or_eq_not κ c with rfl | rfl
    · exact absurd hin.2 h0
    · exact h0
  have hf := hr.flips
  rw [zero_sub, abs_neg] at hf
  have hxh := hr.nmem_K hsolve hent
  have hent' := hent (!c) x hx hxK
  set h := x * lamU A (!c) x with hh
  have hhK : h ∈ K := by
    by_contra hhK
    exact hnostay c |h| x (abs_pos.2 (nmem_ne_zero hhK)) (abs_nmem hhK) hx hxK hf h1 hin.1 hin.2
  exact hxh (fun h' => hxK (by simpa using K.add_mem h' hhK)) hhK

/-- `no_rendezvous_of_gen` with `K = ℚ` (the bottom subfield): if the poor distances and
lengths are rational, a rational distance gives a rational length, and each colour is tame
or flips with respect to `ℚ`, the algorithm fails. The fields `halts` and `part` of `Gen`
come from solving. The scale-invariant tables of `proof/octave_cegis.cpp` satisfy the
first two hypotheses; its `gen_check` decides the third. -/
theorem no_rendezvous_of_rational
    (hexc : exc A ⊆ ((⊥ : Subfield ℝ) : Set ℝ))
    (hclo : ∀ c o, o ∈ (⊥ : Subfield ℝ) → len A c o ∈ (⊥ : Subfield ℝ))
    (hside : ∀ c, Tame A ⊥ c ∨ Flips A ⊥ c) :
    ¬ SolvesRendezvousUnitOne δ A := by
  intro hsolve
  have hcount : ((⊥ : Subfield ℝ) : Set ℝ).Countable := by
    rw [← Subfield.closure_empty]
    exact closure_countable Set.countable_empty
  exact no_rendezvous_of_gen (δ := δ) (K := ⊥) ⟨hcount, hexc, hclo,
    fun c x hx => halts_of_solves hsolve hx c, fun x hx => (reach_noSR_of_solves hsolve hx).2,
    hside⟩ hsolve

end

end RegularLights

