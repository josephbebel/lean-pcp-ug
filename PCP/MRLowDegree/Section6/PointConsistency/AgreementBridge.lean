import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer
import Codes.ReedMuller.LowDegreeAgreement

/-!
# Global point agreement as a point-set agreement rate

The `pointAgreement` of the surface `plowDimLemma9FixedCorePatchedSurface` is
`lowDegreeAgreementProb B P`, the probability over a uniform `x ∈ F^m` that `B x = P(x)`. This
file proves that it equals `pointSetAgreementRate (fun x => eval x P) B` over the full point set
`Fin m → F`; the two differ only in the orientation of the equation.

A conclusion `τ ≤ global i` of `subspaceLDT_pointConsistency_consolidation` can therefore be read
as `τ ≤ lowDegreeAgreementProb B (Q i)`, the form of the `goingUp` field (`GoingUpFor`).
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Probability Codes

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The global agreement probability `lowDegreeAgreementProb B P = Pr_x[B(x) = P(x)]` equals the
point-set agreement rate of `fun x => eval x P` against `B` over the full point set
`Fin m → F`. -/
theorem lowDegreeAgreementProb_eq_pointSetAgreementRate {m : ℕ}
    (B : (Fin m → F) → F) (P : MvPolynomial (Fin m) F) :
    Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) B P =
      pointSetAgreementRate (fun x : Fin m → F => MvPolynomial.eval x P) B := by
  classical
  unfold Codes.ReedMuller.lowDegreeAgreementProb pointSetAgreementRate eventProb
    Agreement.propIndicator
  congr 1
  funext x
  by_cases h : B x = MvPolynomial.eval x P
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun he => h he.symm)]

end
end PCP.MRLowDegree
