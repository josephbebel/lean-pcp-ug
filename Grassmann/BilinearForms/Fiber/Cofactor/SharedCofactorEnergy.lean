import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorOutput
import Grassmann.BilinearForms.Fiber.Family.NoncommonAggregate

/-! HR3.22: the actual softened coefficient budget across shared cofactors. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The original softened Fourier energy is charged at most32 times by all
actual rank-three common-P partner cofactors. This is an L2 incidence bound. -/
theorem tensorSoftCentered_sharedCofactor_energy_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    (∑ a : NonzeroVector p, ∑ b : NonzeroVector q, ∑ A : TensorSpace p q r,
      ∑ _ ∈ tensorSharedPCofactorsAtRankThreeOutputs a b A,
        (tensorFourierCoeff (softTensorProjection Finset.univ
          (tensorCenteredStripProjection a b f)) A)^2) ≤
      32 * ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, ∑ A : TensorSpace p q r,
        (tensorFourierCoeff (softTensorProjection Finset.univ
          (tensorCenteredStripProjection a b f)) A)^2 := by
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro A _
  by_cases hc : tensorFourierCoeff (softTensorProjection Finset.univ
      (tensorCenteredStripProjection a b f)) A = 0
  · simp [hc]
  · have hh := tensorSoftCentered_coefficient_ne_zero_support a b f A hc
    have hcard := tensorSharedPCofactorsAtRankThreeOutputs_card_le a b A
      (by omega) (by omega)
    have hcardR : ((tensorSharedPCofactorsAtRankThreeOutputs a b A).card : ℝ) ≤ 32 := by
      exact_mod_cast hcard
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)

end Grassmann.BilinearForms
