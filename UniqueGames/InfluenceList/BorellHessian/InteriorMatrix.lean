import UniqueGames.InfluenceList.BorellHessian.InteriorMixedDerivative
import UniqueGames.InfluenceList.BorellHessian.HessianAlgebra
import Gaussian.Borell.J.DensityAlgebra

/-!
# The Borell Hessian matrix inequality in the interior

For Borell's function `J(x, y; ρ)` with `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`, this file proves

`Jxx s² + 2 ρ Jxy s t + Jyy t² ≤ 0` for all `s, t`

(`borellJComparison_hessian_quadratic_nonpos`). The proof writes the diagonal entries in rank-one
form `Jxx = -ρ Jxy λ`, `Jyy = -ρ Jxy / λ` with `λ = φ(Φ⁻¹ y) / φ(Φ⁻¹ x)` and applies
`negativeRankOneHessianQuadratic_nonpos`. For `0 < ρ < 1` it also shows `Jxx < 0` and `Jyy < 0`.
This inequality is the matrix condition used in the one-coordinate replacement argument.
-/

namespace UniqueGames
section

open Gaussian

noncomputable section

/-- The explicit value of the mixed partial `∂²J/∂x∂y` of Borell's function at interior points
(`borellJInteriorMixedXY_eq_deriv`): `φ((b - ρ a) / √(1 - ρ²)) / (φ(b) √(1 - ρ²))` with
`a = Φ⁻¹(x)`, `b = Φ⁻¹(y)`. -/
def borellJInteriorMixedXY (x y ρ : ℝ) : ℝ :=
  gaussianPDF01
    ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
      Real.sqrt (1 - ρ ^ (2 : ℕ))) *
    ((gaussianPDF01 (stdNormalQuantile y))⁻¹ /
      Real.sqrt (1 - ρ ^ (2 : ℕ)))

/-- The density ratio `λ = φ(Φ⁻¹ y) / φ(Φ⁻¹ x)`, which is positive and gives the rank-one form
`Jxx = -ρ Jxy λ`, `Jyy = -ρ Jxy / λ` of the diagonal Hessian entries. -/
def borellJInteriorDensityRatio (x y : ℝ) : ℝ :=
  gaussianPDF01 (stdNormalQuantile y) / gaussianPDF01 (stdNormalQuantile x)

theorem borellJInteriorMixedXY_eq_deriv
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    borellJInteriorMixedXY x y ρ =
      deriv (fun v : ℝ => deriv (fun u : ℝ => borellJ u v ρ) x) y := by
  rw [borellJ_deriv_partial_x_y hρ hx hy]
  rfl

theorem borellJInteriorMixedXY_nonneg
    {x y ρ : ℝ} (hρ : |ρ| < 1) :
    0 ≤ borellJInteriorMixedXY x y ρ := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  unfold borellJInteriorMixedXY
  exact mul_nonneg
    (le_of_lt (gaussianPDF01_pos _))
    (div_nonneg
      (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))
      (le_of_lt hσ_pos))

theorem borellJInteriorMixedXY_pos
    {x y ρ : ℝ} (hρ : |ρ| < 1) :
    0 < borellJInteriorMixedXY x y ρ := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  unfold borellJInteriorMixedXY
  exact mul_pos
    (gaussianPDF01_pos _)
    (div_pos
      (inv_pos.mpr (gaussianPDF01_pos _))
      hσ_pos)

theorem borellJInteriorDensityRatio_pos (x y : ℝ) :
    0 < borellJInteriorDensityRatio x y := by
  unfold borellJInteriorDensityRatio
  exact div_pos
    (gaussianPDF01_pos (stdNormalQuantile y))
    (gaussianPDF01_pos (stdNormalQuantile x))

/-- For `|ρ| < 1` and `x, y ∈ (0, 1)`, `Jxx = -(ρ Jxy) λ` with
`λ = borellJInteriorDensityRatio x y`. -/
theorem borellJComparison_oneCoordJxx_rankOne
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJxx (borellJComparison ρ) x y =
      (-(ρ * borellJInteriorMixedXY x y ρ) *
        borellJInteriorDensityRatio x y) := by
  rw [borellJComparison_oneCoordJxx_formula hρ hx hy]
  unfold borellJInteriorMixedXY borellJInteriorDensityRatio
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ ^ (2 : ℕ)) ≠ 0 :=
    (Real.sqrt_pos_of_pos hσsq_pos).ne'
  have hxpdf : gaussianPDF01 (stdNormalQuantile x) ≠ 0 :=
    gaussianPDF01_ne_zero _
  have hypdf : gaussianPDF01 (stdNormalQuantile y) ≠ 0 :=
    gaussianPDF01_ne_zero _
  field_simp [hσ_ne, hxpdf, hypdf]

/-- For `0 < ρ < 1` and `x, y ∈ (0, 1)`, `∂²J/∂x² (x, y) < 0`. -/
theorem borellJComparison_oneCoordJxx_neg
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJxx (borellJComparison ρ) x y < 0 := by
  rw [borellJComparison_oneCoordJxx_formula hρ hx hy]
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  have hinv_pos : 0 < (gaussianPDF01 (stdNormalQuantile x))⁻¹ :=
    inv_pos.mpr (gaussianPDF01_pos _)
  exact mul_neg_of_pos_of_neg
    (gaussianPDF01_pos _)
    (div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos hρ_pos hinv_pos))
      hσ_pos)

/-- For `|ρ| < 1` and `x, y ∈ (0, 1)`, `Jyy = -(ρ Jxy) / λ` with
`λ = borellJInteriorDensityRatio x y`. -/
theorem borellJComparison_oneCoordJyy_rankOne
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJyy (borellJComparison ρ) x y =
      (-(ρ * borellJInteriorMixedXY x y ρ) /
        borellJInteriorDensityRatio x y) := by
  rw [borellJComparison_oneCoordJyy_formula hρ hx hy]
  unfold borellJInteriorMixedXY borellJInteriorDensityRatio
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ ^ (2 : ℕ)) ≠ 0 :=
    (Real.sqrt_pos_of_pos hσsq_pos).ne'
  have hxpdf : gaussianPDF01 (stdNormalQuantile x) ≠ 0 :=
    gaussianPDF01_ne_zero _
  have hypdf : gaussianPDF01 (stdNormalQuantile y) ≠ 0 :=
    gaussianPDF01_ne_zero _
  have hratio :=
    Gaussian.gaussianPDF01_borell_ratio_symm
      (a := stdNormalQuantile x) (b := stdNormalQuantile y) hρ
  field_simp [hxpdf, hypdf] at hratio
  field_simp [hσ_ne, hxpdf, hypdf]
  have hratio' :
      ρ *
          gaussianPDF01
            ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
              Real.sqrt (1 - ρ ^ (2 : ℕ))) *
          gaussianPDF01 (stdNormalQuantile y) =
        ρ *
          gaussianPDF01
            ((stdNormalQuantile y - stdNormalQuantile x * ρ) /
              Real.sqrt (1 - ρ ^ (2 : ℕ))) *
          gaussianPDF01 (stdNormalQuantile x) := by
    calc
      ρ *
          gaussianPDF01
            ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
              Real.sqrt (1 - ρ ^ (2 : ℕ))) *
          gaussianPDF01 (stdNormalQuantile y)
          =
        ρ *
          (gaussianPDF01
            ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
              Real.sqrt (1 - ρ ^ (2 : ℕ))) *
            gaussianPDF01 (stdNormalQuantile y)) := by
          ring
      _ =
        ρ *
          (gaussianPDF01 (stdNormalQuantile x) *
            gaussianPDF01
              ((stdNormalQuantile y - stdNormalQuantile x * ρ) /
                Real.sqrt (1 - ρ ^ (2 : ℕ)))) := by
          rw [hratio]
      _ =
        ρ *
          gaussianPDF01
            ((stdNormalQuantile y - stdNormalQuantile x * ρ) /
              Real.sqrt (1 - ρ ^ (2 : ℕ))) *
          gaussianPDF01 (stdNormalQuantile x) := by
          ring
  rw [hratio']

/-- For `0 < ρ < 1` and `x, y ∈ (0, 1)`, `∂²J/∂y² (x, y) < 0`. -/
theorem borellJComparison_oneCoordJyy_neg
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJyy (borellJComparison ρ) x y < 0 := by
  rw [borellJComparison_oneCoordJyy_formula hρ hx hy]
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  have hinv_pos : 0 < (gaussianPDF01 (stdNormalQuantile y))⁻¹ :=
    inv_pos.mpr (gaussianPDF01_pos _)
  exact mul_neg_of_pos_of_neg
    (gaussianPDF01_pos _)
    (div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos hρ_pos hinv_pos))
      hσ_pos)

/-- The Borell Hessian matrix inequality at interior points: for `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`,
`Jxx s² + 2 ρ Jxy s t + Jyy t² ≤ 0` for all real `s, t`. -/
theorem borellJComparison_hessian_quadratic_nonpos
    {x y ρ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    ∀ s t : ℝ,
      oneCoordJxx (borellJComparison ρ) x y * s ^ (2 : ℕ) +
        2 * ρ * borellJInteriorMixedXY x y ρ * (s * t) +
          oneCoordJyy (borellJComparison ρ) x y * t ^ (2 : ℕ) ≤ 0 := by
  intro s t
  have hc : 0 ≤ ρ * borellJInteriorMixedXY x y ρ :=
    mul_nonneg hρ_nonneg (borellJInteriorMixedXY_nonneg hρ_abs)
  have hratio_pos : 0 < borellJInteriorDensityRatio x y :=
    borellJInteriorDensityRatio_pos x y
  rw [borellJComparison_oneCoordJxx_rankOne hρ_abs hx hy,
    borellJComparison_oneCoordJyy_rankOne hρ_abs hx hy]
  simpa [mul_assoc] using
    negativeRankOneHessianQuadratic_nonpos
      (c := ρ * borellJInteriorMixedXY x y ρ)
      (lam := borellJInteriorDensityRatio x y) (s := s) (t := t)
      hc hratio_pos

end

end
end UniqueGames
