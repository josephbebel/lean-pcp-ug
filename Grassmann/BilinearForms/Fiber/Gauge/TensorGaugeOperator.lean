import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Gauge.GaugeConvolution

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The weighted physical square is the exact subgroup coefficient quadratic form. -/
theorem tensorSubmodulePolynomial_weighted_second_moment {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (u : H → ℝ)
    (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => f x * (∑ z : H, u z * tensorCharacter z.1 x) ^ 2) =
      ∑ z : H, ∑ w : H, u z * u w * tensorFourierCoeff f (z + w).1 := by
  simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [tensorFourierCoeff_eq_avg_mul_character, ← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  simp only [Submodule.coe_add, tensorCharacter_add_frequency]
  ring

/-- Orthogonality preserves the energy of arbitrary coefficients on a subgroup. -/
theorem tensorSubmodulePolynomial_second_moment {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (u : H → ℝ) :
    Probability.avg (fun x => (∑ z : H, u z * tensorCharacter z.1 x) ^ 2) =
      ∑ z : H, u z ^ 2 := by
  have hchar (z w : H) :
      Probability.avg (fun x => tensorCharacter z.1 x * tensorCharacter w.1 x) =
        if z = w then 1 else 0 := by
    rw [← tensorFourierCoeff_eq_avg_mul_character]
    unfold tensorFourierCoeff tensorCharacter
    simp only [Equiv.apply_symm_apply]
    rw [matrixFourierCoeff_character]
    congr 1
    apply propext
    constructor
    · intro h
      apply Subtype.ext
      exact (tensorFlattenUV p q r).injective h
    · intro h
      rw [h]
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Probability.avg_sum_comm]
  have hterm (w : H) :
      Probability.avg (fun x => u z * tensorCharacter z.1 x * (u w * tensorCharacter w.1 x)) =
        u z * u w * (if z = w then 1 else 0) := by
    rw [← hchar, ← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro x
    ring
  simp_rw [hterm]
  simp

/-- Boolean multiplication has operator norm bounded by the actual conditional
density on the gauge fibers, for arbitrary signed input coefficients. -/
theorem tensorIndicator_gaugeOperator_le_density {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H : Submodule F2 (TensorSpace p q r))
    (u : H → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity H (Probability.boolIndicator S) x ≤ Delta) :
    (∑ B : TensorSpace p q r,
      (∑ z : H, u z * tensorFourierCoeff (Probability.boolIndicator S) (B + z.1)) ^ 2) ≤
      Delta * ∑ z : H, u z ^ 2 := by
  let f := Probability.boolIndicator S
  have hshift (z w : H) :
      (∑ B : TensorSpace p q r, tensorFourierCoeff f (B + z.1) *
        tensorFourierCoeff f (B + w.1)) = tensorFourierCoeff f (z + w).1 := by
    have hz : z.1 + z.1 = 0 := by ext i j k; exact f2_add_self _
    have he (B : TensorSpace p q r) : B + z.1 + (z.1 + w.1) = B + w.1 := by
      rw [add_assoc B z.1, ← add_assoc z.1 z.1 w.1, hz, zero_add]
    have ht := Equiv.sum_comp (Equiv.addRight z.1)
      (fun B => tensorFourierCoeff f B * tensorFourierCoeff f (B + (z.1 + w.1)))
    simp only [Equiv.coe_addRight, he] at ht
    rw [ht]
    exact tensorIndicator_fourier_convolution S (z + w).1
  have hgram : (∑ B : TensorSpace p q r,
      (∑ z : H, u z * tensorFourierCoeff f (B + z.1)) ^ 2) =
      ∑ z : H, ∑ w : H, u z * u w * tensorFourierCoeff f (z + w).1 := by
    simp_rw [pow_two, Finset.sum_mul_sum, mul_mul_mul_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.mul_sum, hshift]
  change (∑ B : TensorSpace p q r,
    (∑ z : H, u z * tensorFourierCoeff f (B + z.1)) ^ 2) ≤ _
  rw [hgram]
  have hcondition :
      (∑ z : H, ∑ w : H, u z * u w * tensorFourierCoeff f (z + w).1) =
      Probability.avg (fun x => tensorSubmoduleProjection H f x *
        (∑ z : H, u z * tensorCharacter z.1 x) ^ 2) := by
    rw [tensorSubmodulePolynomial_weighted_second_moment]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    rw [tensorFourierCoeff_tensorSubmoduleProjection, ite_eq_left (z + w).property]
  rw [hcondition]
  calc
    _ ≤ Probability.avg (fun x => Delta * (∑ z : H, u z * tensorCharacter z.1 x) ^ 2) := by
      apply Probability.avg_le_avg
      intro x
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [tensorSubmoduleProjection_eq_fiberDensity]
      exact hDelta x
    _ = _ := by rw [Probability.avg_mul_left, tensorSubmodulePolynomial_second_moment]

end Grassmann.BilinearForms
