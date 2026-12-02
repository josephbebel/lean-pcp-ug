import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer
import PCP.LDT.SamplerVariance

/-!
# Subspace agreement variance from line agreement variance

The point-consistency consolidation `subspaceLDT_pointConsistency_consolidation` takes, for each
candidate `i`, a variance bound

  `hvar : avg_ω (pointSetAgreementRate (qval i ω) (bval ω) − global i)² ≤ 1/H`.

When the points of each subspace `ω` form a product `L × M` of a line index and a point-on-line
index, the subspace agreement rate is the average of the per-line agreement rates
(`pointSetAgreementRate_prod_eq_avg_line`), so by Jensen
(`subspace_density_variance_le_line_density_variance`) the subspace variance is at most the
joint variance over pairs (subspace, line). This is
`pointSetAgreementRate_variance_le_of_lineProduct`. The line variance is bounded by Corollary 5.6
of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*
(`agreementHittingRate_variance_le` and its variants).
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Codes

variable {F : Type*} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- On a point set that is a product `L × M` (line index times point-on-line index), the
agreement rate equals the average over lines of the per-line agreement rate. -/
theorem pointSetAgreementRate_prod_eq_avg_line {L M : Type*} [Fintype L] [Fintype M]
    (q b : L × M → F) :
    pointSetAgreementRate q b =
      Probability.avg (fun ℓ : L =>
        pointSetAgreementRate (fun m : M => q (ℓ, m)) (fun m : M => b (ℓ, m))) := by
  unfold pointSetAgreementRate
  exact avg_prod_eq_avg_right
    (fun p : L × M => Agreement.propIndicator (q p = b p))

omit [Field F] [DecidableEq F] in
/-- If the points of each subspace `ω` form a product `L × M` and the joint variance over pairs
`(ω, ℓ)` of the per-line agreement rate about `global` is at most `κ`, then the variance of the
subspace agreement rate about `global` is at most `κ` (Jensen). With `κ = 1/H` this is the
hypothesis `hvar` of `subspaceLDT_pointConsistency_consolidation`. -/
theorem pointSetAgreementRate_variance_le_of_lineProduct
    {Ω L M : Type*} [Fintype Ω] [Nonempty Ω] [Fintype L] [Nonempty L] [Fintype M]
    (q b : Ω → L × M → F) (global : ℝ) {κ : ℝ}
    (hlinevar : Probability.avg (fun p : Ω × L =>
        (pointSetAgreementRate (fun m : M => q p.1 (p.2, m))
          (fun m : M => b p.1 (p.2, m)) - global) ^ (2 : ℕ)) ≤ κ) :
    Probability.avg (fun ω : Ω =>
      (pointSetAgreementRate (q ω) (b ω) - global) ^ (2 : ℕ)) ≤ κ := by
  refine le_trans ?_ hlinevar
  exact subspace_density_variance_le_line_density_variance
    (Subspace := Ω) (Line := L)
    (lineDensity := fun ω ℓ =>
      pointSetAgreementRate (fun m : M => q ω (ℓ, m)) (fun m : M => b ω (ℓ, m)))
    (subspaceDensity := fun ω => pointSetAgreementRate (q ω) (b ω))
    (globalDensity := global)
    (fun ω => pointSetAgreementRate_prod_eq_avg_line (q ω) (b ω))

end
end PCP.MRLowDegree
