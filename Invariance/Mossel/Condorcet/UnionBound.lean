import Invariance.Mossel.Regularization.Finite

/-!
# Finite event union bounds

This file proves the finite-probability union bound used in the Condorcet application of
Mossel, "Gaussian bounds for noise correlation of functions" (section 7): the probability that
some candidate is the unique maximum is at most the sum of the probabilities that each fixed
candidate is the unique maximum.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω ι : Type*}

/-- Indicator of an event as a real-valued observable. -/
def eventIndicator (E : Ω → Prop) [DecidablePred E] : Ω → ℝ :=
  fun ω => if E ω then 1 else 0

theorem eventIndicator_nonneg [DecidablePred E] (ω : Ω) :
    0 ≤ eventIndicator E ω := by
  unfold eventIndicator
  split <;> norm_num

theorem eventIndicator_le_one [DecidablePred E] (ω : Ω) :
    eventIndicator E ω ≤ 1 := by
  unfold eventIndicator
  split <;> norm_num

/-- Pointwise finite union bound for event indicators. -/
theorem eventIndicator_exists_le_sum
    [Fintype ι] (E : ι → Ω → Prop)
    [∀ i : ι, DecidablePred (E i)]
    [DecidablePred fun ω : Ω => ∃ i : ι, E i ω]
    (ω : Ω) :
    eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω
      ≤ ∑ i : ι, eventIndicator (E i) ω := by
  classical
  by_cases hex : ∃ i : ι, E i ω
  · rcases hex with ⟨i, hi⟩
    have hsingle :
        eventIndicator (E i) ω ≤ ∑ j : ι, eventIndicator (E j) ω :=
      Finset.single_le_sum
        (fun j _hj => eventIndicator_nonneg (E := E j) ω)
        (Finset.mem_univ i)
    have hi_event : eventIndicator (E i) ω = 1 := by
      simp [eventIndicator, hi]
    have hunion :
        eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω = 1 := by
      simp [eventIndicator, show ∃ i : ι, E i ω from ⟨i, hi⟩]
    linarith
  · have hsum_nonneg :
        0 ≤ ∑ i : ι, eventIndicator (E i) ω :=
      Finset.sum_nonneg fun i _hi => eventIndicator_nonneg (E := E i) ω
    have hunion :
        eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω = 0 := by
      simp [eventIndicator, hex]
    linarith

/-- Finite weighted union bound. -/
theorem avg_eventIndicator_exists_le_sum
    [Fintype Ω] [Fintype ι] (P : FiniteProbabilityMass Ω)
    (E : ι → Ω → Prop)
    [∀ i : ι, DecidablePred (E i)]
    [DecidablePred fun ω : Ω => ∃ i : ι, E i ω] :
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
      ≤ ∑ i : ι, P.avg (eventIndicator (E i)) := by
  classical
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω,
        P.weight ω *
          eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω)
        ≤
      ∑ ω : Ω, P.weight ω *
        (∑ i : ι, eventIndicator (E i) ω) := by
        exact Finset.sum_le_sum fun ω _hω =>
          mul_le_mul_of_nonneg_left
            (eventIndicator_exists_le_sum E ω)
            (P.nonneg ω)
    _ = ∑ ω : Ω, ∑ i : ι,
        P.weight ω * eventIndicator (E i) ω := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ ω : Ω,
        P.weight ω * eventIndicator (E i) ω := by
        rw [Finset.sum_comm]

/--
Uniform form of the finite union bound: if every fixed event has probability at
most `U`, then their union has probability at most `|ι| U`.
-/
theorem avg_eventIndicator_exists_le_card_mul
    [Fintype Ω] [Fintype ι] (P : FiniteProbabilityMass Ω)
    (E : ι → Ω → Prop)
    [∀ i : ι, DecidablePred (E i)]
    [DecidablePred fun ω : Ω => ∃ i : ι, E i ω]
    {U : ℝ}
    (hU : ∀ i : ι, P.avg (eventIndicator (E i)) ≤ U) :
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
      ≤ (Fintype.card ι : ℝ) * U := by
  calc
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
        ≤ ∑ i : ι, P.avg (eventIndicator (E i)) :=
        avg_eventIndicator_exists_le_sum P E
    _ ≤ ∑ _i : ι, U := by
        exact Finset.sum_le_sum fun i _hi => hU i
    _ = (Fintype.card ι : ℝ) * U := by
        simp [Finset.sum_const, nsmul_eq_mul]

end FiniteProbabilityMass

end

end Invariance.Mossel
