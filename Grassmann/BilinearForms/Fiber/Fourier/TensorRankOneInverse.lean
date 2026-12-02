import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Fourier.RankOneDensitySensitive
import Grassmann.BilinearForms.Fiber.Fourier.RankOneInverse
import Grassmann.BilinearForms.PartitionRank.Energy

/-!
# Dense readout fibers above the tensor-walk threshold

The quadratic inverse bound gives estimates for the six matrix readouts
of the three tensor flattenings. This file does not package those fibers
as values of `TensorPartitionZoom`.
-/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- Above `9/16 + gamma`, the original tensor set has density at least
`gamma^2/8` on the whole space or one actual proper-cut readout fiber. -/
theorem tensorStability_dense_readout {p r q : ℕ}
    (S : TensorSpace p r q → Bool) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaOne : gamma ≤ 1)
    (hdensity : 0 < tensorSetDensity S)
    (hstability : 9 / 16 + gamma ≤ tensorSetRankOneWalkStability S) :
    gamma ^ 2 / 8 ≤ tensorSetDensity S ∨
      (∃ (a : NonzeroVector p) (z : Fin (r * q) → F2),
        gamma ^ 2 / 8 ≤ conditionalRowAverage a.1
          (fun M => tensorSetIndicator S ((tensorFlattenU p r q).symm M)) z) ∨
      (∃ (b : NonzeroVector (r * q)) (z : Fin p → F2),
        gamma ^ 2 / 8 ≤ conditionalRowAverage b.1
          (fun M : MatrixSpace (r * q) p =>
            tensorSetIndicator S ((tensorFlattenU p r q).symm M.transpose)) z) ∨
      (∃ (a : NonzeroVector r) (z : Fin (p * q) → F2),
        gamma ^ 2 / 8 ≤ conditionalRowAverage a.1
          (fun M => tensorSetIndicator S ((tensorFlattenV p r q).symm M)) z) ∨
      (∃ (b : NonzeroVector (p * q)) (z : Fin r → F2),
        gamma ^ 2 / 8 ≤ conditionalRowAverage b.1
          (fun M : MatrixSpace (p * q) r =>
            tensorSetIndicator S ((tensorFlattenV p r q).symm M.transpose)) z) ∨
      (∃ (a : NonzeroVector (p * r)) (z : Fin q → F2),
        gamma ^ 2 / 8 ≤ conditionalRowAverage a.1
          (fun M => tensorSetIndicator S ((tensorFlattenUV p r q).symm M)) z) ∨
      (∃ (b : NonzeroVector q) (z : Fin (p * r) → F2),
        gamma ^ 2 / 8 ≤ conditionalRowAverage b.1
          (fun M : MatrixSpace q (p * r) =>
            tensorSetIndicator S ((tensorFlattenUV p r q).symm M.transpose)) z) := by
  classical
  by_cases hhigh : gamma ≤ tensorSetDensity S
  · left
    have hsquare := mul_le_mul_of_nonneg_left hgammaOne hgamma.le
    nlinarith only [hsquare, hgamma, hhigh]
  have hlow : tensorSetDensity S < gamma := lt_of_not_ge hhigh
  rcases exists_flatteningRankOneEnergy_gt_gamma_density_of_stability
    S gamma hdensity hlow hstability with hU | hV | hW
  · have hmean : Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenU p r q).symm M))) = tensorSetDensity S :=
      avg_comp_tensorFlattenU_symm (tensorSetIndicator S)
    have henergy : gamma * Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenU p r q).symm M))) ≤
        projectionEnergy (rankOneFrequencies p (r * q))
          (Probability.boolIndicator (fun M => S ((tensorFlattenU p r q).symm M))) := by
      rw [hmean]
      rw [tensorUFlatteningRankOneEnergy_eq_matrixRankOneEnergy] at hU
      unfold projectionEnergy rankOneFrequencies
      rw [Finset.sum_filter]
      exact hU.le
    have hpositive : 0 < Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenU p r q).symm M))) := by
      rw [hmean]
      exact hdensity
    rcases rankOneEnergy_density_inverse_quadratic
      (fun M => S ((tensorFlattenU p r q).symm M)) gamma hgamma
      hpositive henergy with hwhole | hrow | hcol
    · rw [hmean] at hwhole
      exact Or.inl hwhole
    · exact Or.inr (Or.inl hrow)
    · exact Or.inr (Or.inr (Or.inl hcol))
  · have hmean : Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenV p r q).symm M))) = tensorSetDensity S :=
      avg_comp_tensorFlattenV_symm (tensorSetIndicator S)
    have henergy : gamma * Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenV p r q).symm M))) ≤
        projectionEnergy (rankOneFrequencies r (p * q))
          (Probability.boolIndicator (fun M => S ((tensorFlattenV p r q).symm M))) := by
      rw [hmean]
      rw [tensorVFlatteningRankOneEnergy_eq_matrixRankOneEnergy] at hV
      unfold projectionEnergy rankOneFrequencies
      rw [Finset.sum_filter]
      exact hV.le
    have hpositive : 0 < Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenV p r q).symm M))) := by
      rw [hmean]
      exact hdensity
    rcases rankOneEnergy_density_inverse_quadratic
      (fun M => S ((tensorFlattenV p r q).symm M)) gamma hgamma
      hpositive henergy with hwhole | hrow | hcol
    · rw [hmean] at hwhole
      exact Or.inl hwhole
    · exact Or.inr (Or.inr (Or.inr (Or.inl hrow)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcol))))
  · have hmean : Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenUV p r q).symm M))) = tensorSetDensity S :=
      avg_comp_tensorFlattenUV_symm (tensorSetIndicator S)
    have henergy : gamma * Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenUV p r q).symm M))) ≤
        projectionEnergy (rankOneFrequencies (p * r) q)
          (Probability.boolIndicator (fun M => S ((tensorFlattenUV p r q).symm M))) := by
      rw [hmean]
      rw [tensorWFlatteningRankOneEnergy_eq_matrixRankOneEnergy] at hW
      unfold projectionEnergy rankOneFrequencies
      rw [Finset.sum_filter]
      exact hW.le
    have hpositive : 0 < Probability.avg (Probability.boolIndicator
        (fun M => S ((tensorFlattenUV p r q).symm M))) := by
      rw [hmean]
      exact hdensity
    rcases rankOneEnergy_density_inverse_quadratic
      (fun M => S ((tensorFlattenUV p r q).symm M)) gamma hgamma
      hpositive henergy with hwhole | hrow | hcol
    · rw [hmean] at hwhole
      exact Or.inl hwhole
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcol)))))

end Grassmann.BilinearForms
