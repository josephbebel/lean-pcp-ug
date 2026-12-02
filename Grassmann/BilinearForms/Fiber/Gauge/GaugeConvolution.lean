import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorObstruction
import Grassmann.BilinearForms.Fiber.TensorConvolution
import Grassmann.BilinearForms.Fiber.TensorSubmoduleProjection
import Grassmann.BilinearForms.Fiber.Fourier.TensorProjectionEnergy

/-! Signed convolution along complete binary frequency gauge orbits. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- The complete gauge square, with both outer frequencies retained, equals
the correlation energy on the gauge subspace times its cardinality. The
translation proof is valid for arbitrary coefficients. -/
theorem sum_gaugeConvolution_sq_eq_card_mul_correlationEnergy {p q r : ℕ}
    (c : TensorSpace p q r → ℝ) (H : Submodule F2 (TensorSpace p q r)) :
    (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
      (∑ z : H, c (A + z.val) * c (B + z.val)) ^ 2) =
      (Fintype.card H : ℝ) *
        ∑ d : H, (∑ A : TensorSpace p q r, c A * c (A + d.val)) ^ 2 := by
  classical
  have hgram :
      (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        (∑ z : H, c (A + z.val) * c (B + z.val)) ^ 2) =
      ∑ z : H, ∑ w : H,
        (∑ A : TensorSpace p q r, c (A + z.val) * c (A + w.val)) ^ 2 := by
    simp_rw [pow_two, Finset.sum_mul_sum]
    simp_rw [mul_mul_mul_comm]
    conv_lhs =>
      enter [2, A]
      rw [Finset.sum_comm]
      enter [2, z]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, z]
      rw [Finset.sum_comm]
  have hshift (z w : H) :
      (∑ A : TensorSpace p q r, c (A + z.val) * c (A + w.val)) =
      ∑ A : TensorSpace p q r, c A * c (A + (z + w).val) := by
    have hz : z.val + z.val = 0 := by ext i j k; exact f2_add_self _
    have he (A : TensorSpace p q r) :
        A + z.val + (z.val + w.val) = A + w.val := by
      rw [add_assoc A z.val, ← add_assoc z.val z.val w.val, hz, zero_add]
    have ht := Equiv.sum_comp (Equiv.addRight z.val)
      (fun A : TensorSpace p q r => c A * c (A + (z.val + w.val)))
    simp only [Equiv.coe_addRight, he] at ht
    exact ht
  rw [hgram]
  simp_rw [hshift]
  have hsum (z : H) :
      (∑ w : H, (∑ A : TensorSpace p q r, c A * c (A + (z + w).val)) ^ 2) =
        ∑ d : H, (∑ A : TensorSpace p q r, c A * c (A + d.val)) ^ 2 := by
    exact Equiv.sum_comp (Equiv.addLeft z)
      (fun d : H => (∑ A : TensorSpace p q r, c A * c (A + d.val)) ^ 2)
  simp_rw [hsum]
  simp

/-- The actual indicator's complete signed gauge quartic mass, counting each
simultaneous translation orbit once, is exactly its energy on the gauge
subspace. No pointwise coefficient-product invariance is assumed. -/
theorem tensorIndicator_gaugeConvolution_sq_eq_energy {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H : Submodule F2 (TensorSpace p q r)) :
    (1 / (Fintype.card H : ℝ)) *
      (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        (∑ z : H, tensorFourierCoeff (Probability.boolIndicator S) (A + z.val) *
          tensorFourierCoeff (Probability.boolIndicator S) (B + z.val)) ^ 2) =
      ∑ d : H, tensorFourierCoeff (Probability.boolIndicator S) d.val ^ 2 := by
  rw [sum_gaugeConvolution_sq_eq_card_mul_correlationEnergy]
  simp_rw [tensorIndicator_fourier_convolution]
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := H)
  field_simp

/-- A complete affine frequency packet is the character modulation of the
complete linear projection of the correspondingly modulated original input. -/
theorem tensorAffinePacket_eq_modulatedProjection {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (a x : TensorSpace p q r) :
    (∑ d : H, tensorFourierCoeff f (a + d.val) * tensorCharacter (a + d.val) x) =
      tensorCharacter a x *
        tensorSubmoduleProjection H (fun y => f y * tensorCharacter a y) x := by
  unfold tensorSubmoduleProjection
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hc : tensorFourierCoeff (fun y => f y * tensorCharacter a y) d.val =
      tensorFourierCoeff f (a + d.val) := by
    simp_rw [tensorFourierCoeff_eq_avg_mul_character, tensorCharacter_add_frequency]
    apply Probability.avg_eq_of_const
    intro y
    ring
  rw [hc, tensorCharacter_add_frequency]
  ring

/-- The full gauge quartic mass is controlled by the actual densities on
physical annihilator cosets. The density assumption is on the original set. -/
theorem tensorIndicator_gaugeConvolution_sq_le_density {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H : Submodule F2 (TensorSpace p q r))
    (Delta : ℝ) (hDelta : ∀ x, tensorFiberDensity H (Probability.boolIndicator S) x ≤ Delta) :
    (1 / (Fintype.card H : ℝ)) *
      (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        (∑ z : H, tensorFourierCoeff (Probability.boolIndicator S) (A + z.val) *
          tensorFourierCoeff (Probability.boolIndicator S) (B + z.val)) ^ 2) ≤
      Delta * Probability.avg (Probability.boolIndicator S) := by
  rw [tensorIndicator_gaugeConvolution_sq_eq_energy]
  have hcorr := tensorSubmoduleProjection_correlation H
    (Probability.boolIndicator S) (Probability.boolIndicator S)
  simp_rw [← pow_two] at hcorr
  rw [← hcorr]
  calc
    _ ≤ Probability.avg (fun x => Probability.boolIndicator S x * Delta) := by
      apply Probability.avg_le_avg
      intro x
      apply mul_le_mul_of_nonneg_left
      · rw [tensorSubmoduleProjection_eq_fiberDensity]
        exact hDelta x
      · by_cases hx : S x <;> simp [Probability.boolIndicator, hx]
    _ = Delta * Probability.avg (Probability.boolIndicator S) := by
      simp_rw [mul_comm (Probability.boolIndicator S _) Delta]
      rw [Probability.avg_mul_left]

/-- Two complete affine frequency packets interact only up to the original
indicator's energy on their common direction. All affine coefficients and
characters are retained inside each packet before its square is taken. -/
theorem tensorAffinePacket_product_second_moment_le {p q r : ℕ}
    (I : TensorSpace p q r → Bool)
    (U V : Submodule F2 (TensorSpace p q r)) (a b : TensorSpace p q r) :
    Probability.avg (fun x =>
      (∑ d : U, tensorFourierCoeff (Probability.boolIndicator I) (a + d.val) *
        tensorCharacter (a + d.val) x) ^ 2 *
      (∑ d : V, tensorFourierCoeff (Probability.boolIndicator I) (b + d.val) *
        tensorCharacter (b + d.val) x) ^ 2) ≤
      ∑ d : ↥(U ⊓ V), tensorFourierCoeff (Probability.boolIndicator I) d.val ^ 2 := by
  let f := Probability.boolIndicator I
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : I x <;> simp [f, Probability.boolIndicator, hx]
  have hfOne : ∀ x, f x ≤ 1 := by
    intro x
    by_cases hx : I x <;> simp [f, Probability.boolIndicator, hx]
  have hsq (u v : ℝ) (hv : 0 ≤ v) (hvOne : v ≤ 1) (hu : |u| ≤ v) :
      u ^ 2 ≤ v := by
    have h := (sq_le_sq₀ (abs_nonneg u) hv).mpr hu
    rw [sq_abs] at h
    nlinarith
  have hchar (c x : TensorSpace p q r) : tensorCharacter c x ^ 2 = 1 := by
    simp [tensorCharacter]
  simp_rw [tensorAffinePacket_eq_modulatedProjection, mul_pow, hchar, one_mul]
  calc
    _ ≤ Probability.avg (fun x => tensorSubmoduleProjection U f x *
        tensorSubmoduleProjection V f x) := by
      apply Probability.avg_le_avg
      intro x
      apply mul_le_mul
      · exact hsq _ _ (tensorSubmoduleProjection_nonneg U f hf x)
          (tensorSubmoduleProjection_le_const U f 1 hfOne x)
          (abs_tensorSubmoduleProjection_modulation_le U f hf a x)
      · exact hsq _ _ (tensorSubmoduleProjection_nonneg V f hf x)
          (tensorSubmoduleProjection_le_const V f 1 hfOne x)
          (abs_tensorSubmoduleProjection_modulation_le V f hf b x)
      · exact sq_nonneg _
      · exact tensorSubmoduleProjection_nonneg U f hf x
    _ = _ := tensorSubmoduleProjection_inner U V f

end Grassmann.BilinearForms
