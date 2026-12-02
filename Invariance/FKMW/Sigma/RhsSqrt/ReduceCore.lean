import Invariance.FKMW.Sigma.RhsSqrt.BoundCutoffPow4

/-!
# Replacing a summand in an upper bound

`sigmaPaper_replace_En_over`: from `lhs ≤ prefactor + dTerm` with `dTerm = oldTerm + drepl` and
`oldTerm ≤ newTerm`, conclude `lhs ≤ prefactor + (newTerm + drepl)`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

lemma sigmaPaper_replace_En_over
    (lhs prefactor dTerm : ℝ)
    (hbound : lhs ≤ prefactor + dTerm)
    (drepl oldTerm newTerm : ℝ)
    (hdTerm : dTerm = oldTerm + drepl)
    (hreplace : oldTerm ≤ newTerm) :
    lhs ≤ prefactor + (newTerm + drepl) := by
  have hstep : prefactor + dTerm ≤ prefactor + (oldTerm + drepl) := by
    simp [hdTerm]
  have hmono : prefactor + (oldTerm + drepl) ≤ prefactor + (newTerm + drepl) := by
    gcongr
  exact le_trans hbound (le_trans hstep hmono)

end

end

end

end Invariance.FKMW
