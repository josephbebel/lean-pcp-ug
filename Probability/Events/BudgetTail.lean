import Probability.Average.Fubini
import Probability.Events.Logic

/-!
# Lower bounds on the density of samples within budget

The finite Markov inequality gives a lower bound on the probability that a nonnegative
cost stays within a positive budget. A finite union bound allows different budgets
for several costs measured on the same sample space.
-/

namespace Probability

open scoped BigOperators

/-- The probability of exceeding a positive budget is at most average cost divided by budget. -/
theorem eventProb_lt_le_div_avg {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {B : ℝ} (hB : 0 < B) :
    eventProb (fun ω => B < f ω) ≤ avg f / B :=
  (eventProb_mono (fun _ h => le_of_lt h)).trans (avg_indicator_ge_le_div_avg f hf B hB)

/-- A lower bound on the probability of staying within a positive budget. -/
theorem one_sub_div_le_eventProb_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {A B : ℝ} (hB : 0 < B) (havg : avg f ≤ A) :
    1 - A / B ≤ eventProb (fun ω => f ω ≤ B) := by
  have h := eventProb_lt_le_div_avg f hf hB
  rw [show (fun ω => B < f ω) = (fun ω => ¬ f ω ≤ B) by
    funext ω
    exact propext not_le.symm, eventProb_not_eq_one_sub] at h
  linarith [div_le_div_of_nonneg_right havg hB.le]

/-- A density bound for satisfying a finite family of budgets on the same sample. -/
theorem one_sub_sum_div_le_eventProb_forall_le {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (f : ι → Ω → ℝ) (hf : ∀ i ω, 0 ≤ f i ω) (A B : ι → ℝ)
    (hB : ∀ i, 0 < B i) (havg : ∀ i, avg (f i) ≤ A i) :
    1 - (∑ i, A i / B i) ≤ eventProb (fun ω => ∀ i, f i ω ≤ B i) := by
  classical
  have hbad : eventProb (fun ω => ∃ i, B i < f i ω) ≤ ∑ i, A i / B i :=
    (eventProb_exists_le_sum (fun i ω => B i < f i ω)).trans
      (Finset.sum_le_sum (fun i _ => (eventProb_lt_le_div_avg (f i) (hf i) (hB i)).trans
        (div_le_div_of_nonneg_right (havg i) (hB i).le)))
  rw [show (fun ω => ∃ i, B i < f i ω) = (fun ω => ¬ ∀ i, f i ω ≤ B i) by
    funext ω
    simp only [not_forall, not_le], eventProb_not_eq_one_sub] at hbad
  linarith

end Probability
