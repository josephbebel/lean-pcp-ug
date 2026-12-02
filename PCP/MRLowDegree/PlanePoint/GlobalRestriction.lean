import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer
import Probability.Events.Basic

/-!
# Agreement rate on the full space as a probability

The point-set agreement rate `pointSetAgreementRate q b` is the uniform average of the indicator
of `q x = b x`.  Over the full space `Fin n → F` it equals `eventProb (fun x => q x = b x)`
(`pointSetAgreementRate_full_eq_eventProb_eq`).  This generalizes
`lowDegreeAgreementProb_eq_pointSetAgreementRate`, the case where `q` is the evaluation of a
polynomial.
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Probability Codes

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over the full space `Fin n → F`, the point-set agreement rate of `q` with `b` equals the
probability of `q x = b x`; both are the uniform average of the same indicator. -/
theorem pointSetAgreementRate_full_eq_eventProb_eq {n : ℕ}
    (q b : (Fin n → F) → F) :
    pointSetAgreementRate q b =
      eventProb (fun x : Fin n → F => q x = b x) := by
  unfold pointSetAgreementRate eventProb Agreement.propIndicator
  rfl

end
end PCP.MRLowDegree
