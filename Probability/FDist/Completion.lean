import Probability.FDist.Basic

/-!
# Completing finite subprobabilities

Put the missing mass at a chosen point. The resulting probability distribution dominates
the original mass at every point.
-/

namespace Probability.FDist

variable {α : Type*} [Fintype α] [DecidableEq α]

def completeAt (w : α → NNReal) (hw : ∑ a, w a ≤ 1) (a₀ : α) : FDist α where
  p a := w a + if a = a₀ then 1 - ∑ x, w x else 0
  mass_one := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm, tsub_add_cancel_of_le hw]

theorem le_completeAt (w : α → NNReal) (hw : ∑ a, w a ≤ 1) (a₀ a : α) :
    w a ≤ (completeAt w hw a₀).p a := le_self_add

end Probability.FDist
