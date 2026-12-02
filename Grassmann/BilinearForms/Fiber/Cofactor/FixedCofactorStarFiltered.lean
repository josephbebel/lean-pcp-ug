import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorStarMoment
import Grassmann.BilinearForms.Fiber.Filter.ElevatedCutoffKernel

/-! Part I, Corollary 4.2: cutoff-five control retaining the original star energy. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- The actual eighteen-factor cutoff filter controls the entire fixed-cofactor
star, with the unfiltered window energy retained on the right. -/
theorem tensorFixedCofactorStar_filtered_squareFunction_le {n : ℕ}
    (B : MatrixSpace n n) (hB : 2 < B.rank)
    (f : TensorSpace n n n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hD0 : 0 ≤ Delta) (hD1 : Delta ≤ 1)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace f x ≤ Delta) :
    Probability.avg (fun x => (∑ b : NonzeroVector n,
      elevatedSoftTensorProjection 5 Finset.univ
        (tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f) x ^ 2)^2) ≤
      8 * (151470 : ℝ)^12 * Delta * ∑ b : NonzeroVector n, Probability.avg (fun x =>
        tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x ^ 2) := by
  have hK := elevatedSoftTensorProjection_five_squareFunction_le
    (fun b : NonzeroVector n =>
      tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f)
  have hstar := (tensorFixedCofactorStar_squareFunction_le B hB f hf
    Delta hD0 hD1 hAnchor).1
  calc
    _ ≤ _ := hK
    _ ≤ (151470 : ℝ)^12 * (8 * Delta * ∑ b : NonzeroVector n, Probability.avg (fun x =>
        tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x ^ 2)) :=
      mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = _ := by ring

end Grassmann.BilinearForms
