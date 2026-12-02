import Gaussian.Hermite.Expansion.Completeness
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Measure.ExpectedValue
open Finset

/-!
# Parseval for multivariate Hermite coefficients

This file turns the Hilbert-space Parseval identity for the orthonormal Hermite basis
`hermiteL2` (proved in `Gaussian.Hermite.Expansion.Completeness`) into statements about the
scalar coefficients `hermiteCoeff f α = 𝔼[f H_α] / ∏ᵢ √(αᵢ!)`.

The main results are:

* `hermiteCoeff_eq_inner_hermiteL2_toLp`: `hermiteCoeff` is the `L²` inner product with `hermiteL2`.
* `hermiteCoeff_parseval`: `∑_α (hermiteCoeff f α)² = ∫ f² dγⁿ` for `f ∈ L²(γⁿ)`.
* `linearApprox`: `f` minus its mean and a fixed linear form `x ↦ ∑ i, x i * a i`; its
  coefficients are computed in `hermiteCoeff_linearApprox`
  (`Gaussian.Hermite.Expansion.LinearApproxCoeff`).
* `linearApprox_parseval`: Parseval for `linearApprox`.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators ENNReal InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory
open Polynomial

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-! ## Converting between `hermiteCoeff` and `L²` inner products -/

lemma hermiteCoeff_eq_inner_hermiteL2_toLp (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg)
    (α : Fin n → ℕ) :
    hermiteCoeff (n := n) f α = ⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ := by
  -- Expand the `L²` inner product as an integral and replace representatives by a.e. equal ones.
  have hH :
      (hermiteL2 (n := n) α : (Fin n → ℝ) → ℝ) =ᵐ[μg] hermiteNormalizedMulti (n := n) α :=
    MeasureTheory.MemLp.coeFn_toLp (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α)
  have hF : ((hf.toLp f : (Fin n → ℝ) →₂[μg] ℝ) : (Fin n → ℝ) → ℝ) =ᵐ[μg] f :=
    MeasureTheory.MemLp.coeFn_toLp hf
  have hmul :
      (fun x : Fin n → ℝ => (hermiteL2 (n := n) α x) * (hf.toLp f x)) =ᵐ[μg]
        fun x => hermiteNormalizedMulti (n := n) α x * f x :=
    (hH.mul hF)

  -- Unfold the `L²` inner product and rewrite it as the normalized coefficient integral.
  have h_inner :
      ⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ =
        ∫ x : Fin n → ℝ, hermiteNormalizedMulti (n := n) α x * f x ∂μg := by
    have hmul_inner :
        (fun x : Fin n → ℝ => ⟪hermiteL2 (n := n) α x, hf.toLp f x⟫_ℝ) =ᵐ[μg]
          fun x => hermiteNormalizedMulti (n := n) α x * f x := by
      filter_upwards [hmul] with x hx
      simpa [inner_real_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hx
    have := MeasureTheory.integral_congr_ae hmul_inner
    simpa [MeasureTheory.L2.inner_def] using this

  have hconv :
      (∫ x : Fin n → ℝ, hermiteNormalizedMulti (n := n) α x * f x ∂μg) =
        (∫ x : Fin n → ℝ, f x * hermiteMulti (n := n) α x ∂μg) /
          (∏ i, Real.sqrt ((α i).factorial : ℝ)) := by
    -- Rewrite the integrand and use `integral_div` for the constant denominator.
    have hpt :
        (fun x : Fin n → ℝ => hermiteNormalizedMulti (n := n) α x * f x) =ᵐ[μg]
          fun x => (f x * hermiteMulti (n := n) α x) / (∏ i, Real.sqrt ((α i).factorial : ℝ)) := by
      refine ae_of_all _ (fun x => ?_)
      simp [hermiteNormalizedMulti, mul_comm, mul_assoc, div_eq_mul_inv]
    rw [MeasureTheory.integral_congr_ae hpt]
    simpa using
      (MeasureTheory.integral_div (∏ i, Real.sqrt ((α i).factorial : ℝ))
        (fun x : Fin n → ℝ => f x * hermiteMulti (n := n) α x) (μ := μg))

  simp [hermiteCoeff, h_inner, hconv]

/-! ## Parseval in terms of `hermiteCoeff` -/

lemma hermiteCoeff_parseval (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2) =
      ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := by
  -- Parseval in `L²` for `hf.toLp f`.
  have hP : (∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ‖ ^ 2) = ‖hf.toLp f‖ ^ 2 :=
    hermiteL2_parseval_unconditional (n := n) (hf.toLp f)

  -- Rewrite the left-hand side using `hermiteCoeff = inner`.
  have hP' : (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2) = ‖hf.toLp f‖ ^ 2 := by
    have htsum :
        (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2) =
          ∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ‖ ^ 2 := by
      refine tsum_congr ?_
      intro α
      have hα := hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) f hf α
      simp [hα, Real.norm_eq_abs, sq_abs]
    simpa [htsum] using hP

  -- Convert `‖toLp f‖^2` to the Gaussian integral of `f^2`.
  have hF : ((hf.toLp f : (Fin n → ℝ) →₂[μg] ℝ) : (Fin n → ℝ) → ℝ) =ᵐ[μg] f :=
    MeasureTheory.MemLp.coeFn_toLp hf
  have hnorm :
      ‖hf.toLp f‖ ^ 2 = ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := by
    -- `‖F‖^2 = ⟪F,F⟫` and `⟪F,F⟫ = ∫ F(x)^2`.
    have : ‖hf.toLp f‖ ^ 2 = ⟪hf.toLp f, hf.toLp f⟫_ℝ := by
      simp
    -- Rewrite the inner product as an integral and replace by `f` a.e.
    rw [this, MeasureTheory.L2.inner_def]
    have hsq : (fun x : Fin n → ℝ => (hf.toLp f x) * (hf.toLp f x)) =ᵐ[μg] fun x => (f x) ^ 2 := by
      filter_upwards [hF] with x hx
      simp [hx, pow_two]
    simpa [pow_two] using (MeasureTheory.integral_congr_ae hsq)
  calc
    (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2) = ‖hf.toLp f‖ ^ 2 := hP'
    _ = ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := hnorm

/-! ## Mean and linear subtraction -/

/-- The function `f` minus the linear form `x ↦ ⟨x, a⟩` and minus its Gaussian mean:
`linearApprox f a x = f x - ∑ i, x i * a i - 𝔼f`. -/
def linearApprox (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => f x - (∑ i, x i * a i) - expectedValue (n := n) f


lemma linearApprox_parseval (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ)
    (hf : MemLp (linearApprox (n := n) f a) 2 μg) :
    (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (linearApprox (n := n) f a) α) ^ 2) =
      ∫ x : Fin n → ℝ, (linearApprox (n := n) f a x) ^ 2 ∂μg :=
  hermiteCoeff_parseval (n := n) (linearApprox (n := n) f a) hf

end
end Hermite
end Gaussian
