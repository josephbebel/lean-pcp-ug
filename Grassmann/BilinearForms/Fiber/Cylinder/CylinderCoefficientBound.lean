import Grassmann.BilinearForms.Fiber.Cylinder.CylinderUnionFourier
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderStripIntersections

/-!
# Diffuseness of the cross-cylinder union spectrum

Every nonzero Fourier
frequency belongs to at most two strips, so its signed coefficient has
magnitude at most twice one cylinder's density.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

theorem abs_tensorCharacter {n : ℕ} (A T : TensorSpace n n n) :
    |tensorCharacter A T| = 1 := by
  have hs : tensorCharacter A T ^ 2 = 1 := matrixCharacter_sq _ _
  rcases (sq_eq_one_iff).mp hs with h | h <;> simp [h]

/-- Equation (2.10), retaining the exact signed sum until the triangle
inequality is applied. -/
theorem abs_tensorFourierCoeff_crossCylinderUnion_le {n : ℕ}
    (t : BinaryVector n) (ht : t ≠ 0) (A : TensorSpace n n n) (hA : A ≠ 0) :
    |tensorFourierCoeff (crossCylinderUnionIndicator t) A| ≤
      2 * (1 / (2 : ℝ) ^ (n * (2 * n - 1))) := by
  rw [tensorFourierCoeff_crossCylinderUnion t ht A]
  let delta : ℝ := 1 / (2 : ℝ) ^ (n * (2 * n - 1))
  have hdelta : 0 ≤ delta := by positivity
  have habsDelta : |delta| = delta := abs_of_nonneg hdelta
  change |delta * ∑ i : Fin n, tensorCharacter A (cylinderOrigin i t) *
      (if A ∈ crossStrip i then 1 else 0)| ≤ 2 * delta
  rw [abs_mul, habsDelta]
  calc
    delta * |∑ i : Fin n, tensorCharacter A (cylinderOrigin i t) *
        (if A ∈ crossStrip i then 1 else 0)| ≤
        delta * ∑ i : Fin n, |tensorCharacter A (cylinderOrigin i t) *
          (if A ∈ crossStrip i then 1 else 0)| := by
      exact mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs
          (fun i : Fin n => tensorCharacter A (cylinderOrigin i t) *
            (if A ∈ crossStrip i then 1 else 0)) Finset.univ) hdelta
    _ = delta * (containingCrossStrips A).card := by
      congr 1
      rw [show ((containingCrossStrips A).card : ℝ) =
          ∑ i : Fin n, if A ∈ crossStrip i then 1 else 0 by
        simp [containingCrossStrips]]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : A ∈ crossStrip i
      · simp [hi, abs_tensorCharacter]
      · simp [hi]
    _ ≤ delta * 2 := by
      apply mul_le_mul_of_nonneg_left _ hdelta
      exact_mod_cast card_containingCrossStrips_le_two hA
    _ = 2 * delta := by ring

end Grassmann.BilinearForms.Cylinders
