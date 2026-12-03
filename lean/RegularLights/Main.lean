import RegularLights.Strategies

/-!
# Main theorem

No two-colour algorithm whatsoever solves rendezvous of two robots in ASYNC
with regular lights, for any value of the non-rigid parameter `δ`.

The proof is a case analysis on the two same-colour entries of the algorithm
under a standard Look (`Basic.lean`): the colour `nc A κ` and the fraction
`lam A κ` that a robot of colour `κ` adopts on reading `κ`.

* Some colour `κ` is kept (`nc A κ = κ`): sequential rounds if `lam A κ ≠ 1`,
  synchronous rounds otherwise.
* Both colours flip, and neither fraction is `1/2`: synchronous rounds.
* Both colours flip, `lam A κ = 1/2` and `lam A (!κ) = 1`: the in-flight
  livelock.
* Both colours flip, `lam A κ = 1/2` and `lam A (!κ) ≠ 1`: the write window.

The colours read off another robot's light and the positions read off a
moving robot are the only adversarial choices besides the schedule; only the
last two cases use them, and each uses one: the in-flight case reads a moving
robot, the write-window case reads a light that is being written.
-/

namespace RegularLights

theorem no_two_colour_algorithm (δ : ℝ) (A : Algorithm) : ¬ SolvesRendezvous δ A := by
  by_cases hNF : ∃ κ, nc A κ = κ
  · obtain ⟨κ, hκ⟩ := hNF
    by_cases h1 : lam A κ = 1
    · refine not_solves_fsync (fun κ' => κ' = κ) κ rfl ?_
      rintro κ' rfl
      exact ⟨by rw [h1]; norm_num, hκ⟩
    · exact not_solves_seq κ hκ h1
  · push_neg at hNF
    have hflip : ∀ κ, nc A κ = !κ := by
      intro κ
      have := hNF κ
      cases h : nc A κ <;> cases κ <;> simp_all
    by_cases hH : ∃ κ, lam A κ = 1 / 2
    · obtain ⟨κ, hκ⟩ := hH
      by_cases hO : lam A (!κ) = 1
      · exact not_solves_flight (!κ) κ (by rw [hflip, Bool.not_not]) (hflip κ) hO hκ
      · refine not_solves_window hflip ?_ ?_
        · intro κ'
          rcases Bool.eq_or_eq_not κ' κ with rfl | rfl
          · rw [hκ]; norm_num
          · exact hO
        · intro κ' h0
          rcases Bool.eq_or_eq_not κ' κ with rfl | rfl
          · rw [hκ] at h0; norm_num at h0
          · rw [Bool.not_not, hκ]; norm_num
    · push_neg at hH
      exact not_solves_fsync (fun _ => True) false trivial (fun κ _ => ⟨hH κ, trivial⟩)

end RegularLights
