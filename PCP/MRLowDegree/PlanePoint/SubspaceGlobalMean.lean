import PCP.MRLowDegree.Section6.PointConsistency.AgreementBridge
import PCP.MRLowDegree.Section6.PointConsistency.LineVariance
import PCP.LDT.SamplerVariance

/-!
# Global low-degree agreement as the average of per-subspace agreement rates

When the ambient point set `Fin m → F` is presented (via an arbitrary `Equiv`
`e : (Fin m → F) ≃ S × M`) as a product of a *subspace index* `S` and a
*point-on-subspace index* `M`, the global low-degree agreement probability
`lowDegreeAgreementProb B P = Pr_x[B x = eval x P]` equals the average, over
subspaces `s : S`, of the **per-subspace point-set agreement rate** of the
restricted candidate `w ↦ eval (e.symm (s, w)) P` against the restricted prover
`w ↦ B (e.symm (s, w))`.

This is the *global-mean = average-of-subspace-means* identity.  It composes
three facts:

* `lowDegreeAgreementProb_eq_pointSetAgreementRate` turns the global event
  probability into a full-space `pointSetAgreementRate` over `Fin m → F`;
* `avg_equiv` reindexes that uniform average through the presenting `Equiv` `e`,
  rewriting it as an average over `S × M`;
* `avg_prod_eq_avg_right` folds the `S × M` average into `avg_S` of the per-fiber
  `avg_M`, which re-folds (definitionally) into the per-subspace
  `pointSetAgreementRate`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Global agreement = average of per-subspace agreement rates.**

For any presentation `e : (Fin m → F) ≃ S × M` of the ambient point set as a
product of a subspace index `S` and a point-on-subspace index `M`, the global
low-degree agreement probability equals the average over subspaces `s : S` of the
per-subspace point-set agreement rate of the restricted candidate
`w ↦ eval (e.symm (s, w)) P` against the restricted prover `w ↦ B (e.symm (s, w))`. -/
theorem lowDegreeAgreementProb_eq_avg_subspace_pointSetAgreementRate
    {m : ℕ} {S M : Type*} [Fintype S] [Fintype M]
    (B : (Fin m → F) → F) (P : MvPolynomial (Fin m) F)
    (e : (Fin m → F) ≃ S × M) :
    Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) B P =
      Probability.avg (fun s : S =>
        pointSetAgreementRate
          (fun w : M => MvPolynomial.eval (e.symm (s, w)) P)
          (fun w : M => B (e.symm (s, w)))) := by
  classical
  rw [lowDegreeAgreementProb_eq_pointSetAgreementRate]
  unfold pointSetAgreementRate
  rw [avg_equiv e (fun x : Fin m → F =>
    Agreement.propIndicator (MvPolynomial.eval x P = B x))]
  rw [avg_prod_eq_avg_right (fun p : S × M =>
    Agreement.propIndicator (MvPolynomial.eval (e.symm p) P = B (e.symm p)))]

end

end
end PCP.MRLowDegree
