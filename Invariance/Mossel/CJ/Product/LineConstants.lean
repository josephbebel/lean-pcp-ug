import Invariance.Mossel.CJ.Product.TaylorRemainder

/-!
# Product-line constant growth bounds

This file proves the algebraic absorption needed for the `truncProd` case of Theorem 4.2 of
Mossel, *Gaussian bounds for noise correlation of functions*. Once the scalar smoother has
derivative bounds of the form

* `D₁ ≤ C`,
* `D₂ ≤ C * λ⁻¹`,
* `D₃ ≤ C * λ⁻²`,

the product Taylor line constant `D₃ + 3 * D₁ * D₂ + D₁^3` is bounded by a single `O(λ⁻²)`
constant.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

/--
Scale-free algebraic version of the `λ^{-2}` product-line absorption.

If `L ≥ 1` and the derivative bounds satisfy `0 ≤ D₁ ≤ C`, `0 ≤ D₂ ≤ C * L` and
`D₃ ≤ C * L^2`, then `productLineThirdConstant D₁ D₂ D₃ ≤ (C + 3 C^2 + C^3) * L^2`.
-/
theorem productLineThirdConstant_le_scaled_sq_of_derivGrowth
    {D₁ D₂ D₃ C L : ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hD₁ : D₁ ≤ C)
    (hD₂ : D₂ ≤ C * L)
    (hD₃ : D₃ ≤ C * L ^ (2 : ℕ)) :
    productLineThirdConstant D₁ D₂ D₃
      ≤ (C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)) * L ^ (2 : ℕ) := by
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hL_le_sq : L ≤ L ^ (2 : ℕ) := by
    nlinarith
  have hLsq_ge_one : 1 ≤ L ^ (2 : ℕ) := by
    nlinarith
  have hD₁D₂_base : D₁ * D₂ ≤ C * (C * L) :=
    mul_le_mul hD₁ hD₂ hD₂0 hC
  have hD₁D₂_scaled : D₁ * D₂ ≤ C ^ (2 : ℕ) * L ^ (2 : ℕ) := by
    have hscale :
        C * (C * L) ≤ C ^ (2 : ℕ) * L ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le_sq (sq_nonneg C)
      nlinarith
    exact hD₁D₂_base.trans hscale
  have hthree_D₁D₂ :
      3 * D₁ * D₂ ≤ 3 * C ^ (2 : ℕ) * L ^ (2 : ℕ) := by
    nlinarith
  have hD₁_cube : D₁ ^ (3 : ℕ) ≤ C ^ (3 : ℕ) :=
    pow_le_pow_left₀ hD₁0 hD₁ 3
  have hD₁_cube_scaled :
      D₁ ^ (3 : ℕ) ≤ C ^ (3 : ℕ) * L ^ (2 : ℕ) := by
    have hscale :
        C ^ (3 : ℕ) ≤ C ^ (3 : ℕ) * L ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left hLsq_ge_one (pow_nonneg hC 3)
      nlinarith
    exact hD₁_cube.trans hscale
  unfold productLineThirdConstant
  nlinarith

/--
The same product-line absorption at a smoothing scale `λ`, stated with the
paper's `λ^{-1}` and `λ^{-2}` growth rates.
-/
theorem productLineThirdConstant_le_inv_sq_of_derivGrowth
    {D₁ D₂ D₃ C lam : ℝ}
    (hC : 0 ≤ C) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hD₁ : D₁ ≤ C)
    (hD₂ : D₂ ≤ C * (1 / lam))
    (hD₃ : D₃ ≤ C * (1 / lam) ^ (2 : ℕ)) :
    productLineThirdConstant D₁ D₂ D₃
      ≤ (C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)) *
        (1 / lam) ^ (2 : ℕ) := by
  have hL : 1 ≤ 1 / lam := by
    rw [le_div_iff₀ hlam0]
    simpa using hlam1
  exact productLineThirdConstant_le_scaled_sq_of_derivGrowth
    hC hL hD₁0 hD₂0 hD₁ hD₂ hD₃

/--
Variant of `productLineThirdConstant_le_inv_sq_of_derivGrowth` with the conclusion written as
`1 / λ^2`, the form of the hypothesis `hline` of
`cjProductSmoothEndpointError_le_lineOneDivSq_of_hybridStepData`.
-/
theorem productLineThirdConstant_le_one_div_sq_of_derivGrowth
    {D₁ D₂ D₃ C lam : ℝ}
    (hC : 0 ≤ C) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hD₁ : D₁ ≤ C)
    (hD₂ : D₂ ≤ C * (1 / lam))
    (hD₃ : D₃ ≤ C * (1 / lam ^ (2 : ℕ))) :
    productLineThirdConstant D₁ D₂ D₃
      ≤ (C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)) *
        (1 / lam ^ (2 : ℕ)) := by
  have hinv_sq : (1 / lam) ^ (2 : ℕ) = 1 / lam ^ (2 : ℕ) := by
    field_simp [hlam0.ne']
  have hD₃' : D₃ ≤ C * (1 / lam) ^ (2 : ℕ) := by
    simpa [hinv_sq] using hD₃
  simpa [hinv_sq] using
    productLineThirdConstant_le_inv_sq_of_derivGrowth
      hC hlam0 hlam1 hD₁0 hD₂0 hD₁ hD₂ hD₃'

end

end Invariance.Mossel
