import Games.Fortification.EdgeGame
import Probability.FDist.TotalVariation.Basic

/-!
# Rounding lists of answers in a hidden-edge game

With Alice's strategy fixed, Bob can choose an answer for each question
independently. Choosing a best answer in each nonempty list achieves at
least the average acceptance of those lists.
-/

namespace Games.Fortification.EGame

open scoped BigOperators Classical

noncomputable section

variable {Ω X Y A B : Type*}
variable [Fintype Ω] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The mass of accepting edges at one of Bob's questions with a fixed reply. -/
def rightReplyMass (E : EGame Ω X Y A B) (a : X → A) (y : Y) (j : B) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Ω => E.right e = y),
    if E.accept e (a (E.left e)) j then (E.q.p e : ℝ) else 0

theorem rightReplyMass_nonneg (E : EGame Ω X Y A B) (a : X → A) (y : Y) (j : B) :
    0 ≤ E.rightReplyMass a y j :=
  Finset.sum_nonneg fun e _ => ite_nonneg (E.q.p e).coe_nonneg le_rfl

theorem winProb_eq_sum_rightReplyMass (E : EGame Ω X Y A B) (a : X → A) (b : Y → B) :
    E.winProb (a, b) = ∑ y : Y, E.rightReplyMass a y (b y) := by
  classical
  rw [winProb, Probability.FDist.prob_eq_sum_filter, Finset.sum_filter,
    ← Finset.sum_fiberwise Finset.univ E.right]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e he => ?_
  simp only [Prod.fst, Prod.snd, (Finset.mem_filter.mp he).2]

/-- The edge-wise acceptance average can be computed one question at a time. -/
theorem sum_listAcceptance_eq_sum_rightReplyMass (E : EGame Ω X Y A B) (a : X → A)
    (L : Y → Finset B) :
    (∑ e : Ω, (E.q.p e : ℝ) *
        ((((L (E.right e)).filter fun j => E.accept e (a (E.left e)) j).card : ℝ) /
          ((L (E.right e)).card : ℝ))) =
      ∑ y : Y, (∑ j ∈ L y, E.rightReplyMass a y j) / ((L y).card : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ E.right]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold rightReplyMass
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.mp he).2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Bob can round question-dependent lists while preserving their average
acceptance. Empty lists contribute zero and may be answered arbitrarily. -/
theorem exists_right_reply_ge_list_average [Nonempty B] (E : EGame Ω X Y A B)
    (a : X → A) (L : Y → Finset B) :
    ∃ b : Y → B, (∀ y, (L y).Nonempty → b y ∈ L y) ∧
      (∑ e : Ω, (E.q.p e : ℝ) *
        ((((L (E.right e)).filter fun j => E.accept e (a (E.left e)) j).card : ℝ) /
          ((L (E.right e)).card : ℝ))) ≤ E.winProb (a, b) := by
  classical
  have hchoice (y : Y) : ∃ j : B,
      ((L y).Nonempty → j ∈ L y) ∧
        (∑ j ∈ L y, E.rightReplyMass a y j) / ((L y).card : ℝ) ≤ E.rightReplyMass a y j := by
    by_cases h : (L y).Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (L y) (E.rightReplyMass a y) h
      refine ⟨j, fun _ => hj, ?_⟩
      rw [div_le_iff₀ (by exact_mod_cast h.card_pos)]
      rw [mul_comm (E.rightReplyMass a y j), ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ hmax
    · obtain ⟨j⟩ := ‹Nonempty B›
      refine ⟨j, fun hy => (h hy).elim, ?_⟩
      simpa only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, zero_div] using
        E.rightReplyMass_nonneg a y j
  choose b hbmem hb using hchoice
  refine ⟨b, hbmem, ?_⟩
  rw [sum_listAcceptance_eq_sum_rightReplyMass, winProb_eq_sum_rightReplyMass]
  exact Finset.sum_le_sum fun y _ => hb y

end

end Games.Fortification.EGame
