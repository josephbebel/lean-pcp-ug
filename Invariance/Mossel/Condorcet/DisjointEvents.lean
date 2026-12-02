import Invariance.Mossel.Condorcet.UnionBound

/-!
# Finite disjoint event sums

This file proves the disjoint-event step of the Condorcet application in Mossel, "Gaussian bounds
for noise correlation of functions" (section 7): if the fixed-candidate maximality events are
pairwise disjoint, the probability of their union is the sum of their probabilities; if the
candidate law is symmetric, this is the number of candidates times the fixed-candidate
probability.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω ι : Type*}

/-- Pointwise exact sum of indicators for a pairwise-disjoint finite event family. -/
theorem eventIndicator_exists_eq_sum_of_pairwiseDisjoint
    [Fintype ι] (E : ι → Ω → Prop)
    [∀ i : ι, DecidablePred (E i)]
    [DecidablePred fun ω : Ω => ∃ i : ι, E i ω]
    (hdisjoint : ∀ ω : Ω, ∀ i j : ι, E i ω → E j ω → i = j)
    (ω : Ω) :
    eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω
      = ∑ i : ι, eventIndicator (E i) ω := by
  classical
  by_cases hex : ∃ i : ι, E i ω
  · rcases hex with ⟨i, hi⟩
    have hsum :
        (∑ j : ι, eventIndicator (E j) ω) = eventIndicator (E i) ω := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j _hj hji
        have hnot : ¬ E j ω := by
          intro hj
          exact hji (hdisjoint ω j i hj hi)
        simp [eventIndicator, hnot]
      · intro hi_not
        exact (hi_not (Finset.mem_univ i)).elim
    have hunion :
        eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω = 1 := by
      simp [eventIndicator, show ∃ i : ι, E i ω from ⟨i, hi⟩]
    have hi_event : eventIndicator (E i) ω = 1 := by
      simp [eventIndicator, hi]
    rw [hunion, hsum, hi_event]
  · have hzero :
        (∑ i : ι, eventIndicator (E i) ω) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _hi
      have hnot : ¬ E i ω := by
        intro hi
        exact hex ⟨i, hi⟩
      simp [eventIndicator, hnot]
    have hunion :
        eventIndicator (fun ω : Ω => ∃ i : ι, E i ω) ω = 0 := by
      simp [eventIndicator, hex]
    rw [hunion, hzero]

/-- Exact finite probability of a pairwise-disjoint event union. -/
theorem avg_eventIndicator_exists_eq_sum_of_pairwiseDisjoint
    [Fintype Ω] [Fintype ι] (P : FiniteProbabilityMass Ω)
    (E : ι → Ω → Prop)
    [∀ i : ι, DecidablePred (E i)]
    [DecidablePred fun ω : Ω => ∃ i : ι, E i ω]
    (hdisjoint : ∀ ω : Ω, ∀ i j : ι, E i ω → E j ω → i = j) :
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
      = ∑ i : ι, P.avg (eventIndicator (E i)) := by
  classical
  calc
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
        = P.avg (fun ω : Ω => ∑ i : ι, eventIndicator (E i) ω) := by
        refine congrArg P.avg ?_
        funext ω
        exact eventIndicator_exists_eq_sum_of_pairwiseDisjoint
          E hdisjoint ω
    _ = ∑ i : ι, P.avg (eventIndicator (E i)) := by
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ ω : Ω, P.weight ω *
              (∑ i : ι, eventIndicator (E i) ω))
              =
            ∑ ω : Ω, ∑ i : ι,
              P.weight ω * eventIndicator (E i) ω := by
              refine Finset.sum_congr rfl ?_
              intro ω _hω
              rw [Finset.mul_sum]
          _ = ∑ i : ι, ∑ ω : Ω,
              P.weight ω * eventIndicator (E i) ω := by
              rw [Finset.sum_comm]

/--
Symmetric pairwise-disjoint event family: if all event probabilities are the
same value `U`, the union probability is `|ι| * U`.
-/
theorem avg_eventIndicator_exists_eq_card_mul_of_pairwiseDisjoint_uniform
    [Fintype Ω] [Fintype ι] (P : FiniteProbabilityMass Ω)
    (E : ι → Ω → Prop)
    [∀ i : ι, DecidablePred (E i)]
    [DecidablePred fun ω : Ω => ∃ i : ι, E i ω]
    (hdisjoint : ∀ ω : Ω, ∀ i j : ι, E i ω → E j ω → i = j)
    {U : ℝ}
    (huniform : ∀ i : ι, P.avg (eventIndicator (E i)) = U) :
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
      = (Fintype.card ι : ℝ) * U := by
  calc
    P.avg (eventIndicator fun ω : Ω => ∃ i : ι, E i ω)
        = ∑ i : ι, P.avg (eventIndicator (E i)) :=
        avg_eventIndicator_exists_eq_sum_of_pairwiseDisjoint
          P E hdisjoint
    _ = ∑ _i : ι, U := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [huniform i]
    _ = (Fintype.card ι : ℝ) * U := by
        simp [Finset.sum_const, nsmul_eq_mul]

end FiniteProbabilityMass

end

end Invariance.Mossel
