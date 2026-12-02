import UniqueGames.InfluenceList.BorellHessian.RegularizedAffine
import Gaussian.Borell.J.Derivatives

/-!
# Interior second derivatives of Borell's `J`

From the first-partial formulas for Borell's function `borellJ`, this file computes the second
partial derivatives `Jxx`, `Jyy` and the mixed partials `Jxy`, `Jyx` at points of `(0, 1)²`, and
derives the sign facts used by the one-coordinate replacement argument: for `0 ≤ ρ < 1` the
function is concave in each coordinate (`Jxx ≤ 0`, `Jyy ≤ 0`), and for `|ρ| < 1` the mixed
partials are nonnegative.
-/

namespace UniqueGames
section

open Gaussian

noncomputable section

/--
Interior formula for differentiating the first `borellJ` partial in the
second coordinate.
-/
theorem borellJ_deriv_partial_x_y
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    deriv (fun v : ℝ => deriv (fun u : ℝ => borellJ u v ρ) x) y =
      gaussianPDF01
        ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        ((gaussianPDF01 (stdNormalQuantile y))⁻¹ /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let a : ℝ := stdNormalQuantile x
  let inner : ℝ → ℝ :=
    fun v : ℝ => (stdNormalQuantile v - ρ * a) / σ
  have hquant :
      HasDerivAt stdNormalQuantile
        (gaussianPDF01 (stdNormalQuantile y))⁻¹ y :=
    stdNormalQuantile_hasDerivAt hy.1 hy.2
  have hinner :
      HasDerivAt inner
        ((gaussianPDF01 (stdNormalQuantile y))⁻¹ / σ) y := by
    simpa [inner, a, σ] using
      ((hquant.sub_const (ρ * a)).div_const σ)
  have hformula :
      HasDerivAt (fun v : ℝ => stdNormalCDF (inner v))
        (gaussianPDF01 (inner y) *
          ((gaussianPDF01 (stdNormalQuantile y))⁻¹ / σ)) y :=
    (stdNormalCDF_hasDerivAt (inner y)).comp y hinner
  have heq :
      ∀ᶠ v in nhds y,
        deriv (fun u : ℝ => borellJ u v ρ) x =
          stdNormalCDF (inner v) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    simpa [inner, a, σ] using
      (borellJ_partial_x x v ρ hρ hx hv)
  simpa [inner, a, σ] using
    (hformula.congr_of_eventuallyEq heq).deriv

/--
Interior formula for differentiating the second `borellJ` partial in the
first coordinate.
-/
theorem borellJ_deriv_partial_y_x
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    deriv (fun u : ℝ => deriv (fun v : ℝ => borellJ u v ρ) y) x =
      gaussianPDF01
        ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        ((gaussianPDF01 (stdNormalQuantile x))⁻¹ /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let b : ℝ := stdNormalQuantile y
  let inner : ℝ → ℝ :=
    fun u : ℝ => (stdNormalQuantile u - ρ * b) / σ
  have hquant :
      HasDerivAt stdNormalQuantile
        (gaussianPDF01 (stdNormalQuantile x))⁻¹ x :=
    stdNormalQuantile_hasDerivAt hx.1 hx.2
  have hinner :
      HasDerivAt inner
        ((gaussianPDF01 (stdNormalQuantile x))⁻¹ / σ) x := by
    simpa [inner, b, σ] using
      ((hquant.sub_const (ρ * b)).div_const σ)
  have hformula :
      HasDerivAt (fun u : ℝ => stdNormalCDF (inner u))
        (gaussianPDF01 (inner x) *
          ((gaussianPDF01 (stdNormalQuantile x))⁻¹ / σ)) x :=
    (stdNormalCDF_hasDerivAt (inner x)).comp x hinner
  have heq :
      ∀ᶠ u in nhds x,
        deriv (fun v : ℝ => borellJ u v ρ) y =
          stdNormalCDF (inner u) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    simpa [inner, b, σ] using
      (borellJ_partial_y u y ρ hρ hu hy)
  simpa [inner, b, σ] using
    (hformula.congr_of_eventuallyEq heq).deriv

/--
Interior formula for the second derivative in the first coordinate.
-/
theorem borellJ_second_x_formula
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    deriv (fun u : ℝ => deriv (fun z : ℝ => borellJ z y ρ) u) x =
      gaussianPDF01
        ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let b : ℝ := stdNormalQuantile y
  let inner : ℝ → ℝ :=
    fun u : ℝ => (b - ρ * stdNormalQuantile u) / σ
  have hquant :
      HasDerivAt stdNormalQuantile
        (gaussianPDF01 (stdNormalQuantile x))⁻¹ x :=
    stdNormalQuantile_hasDerivAt hx.1 hx.2
  have hnum :
      HasDerivAt (fun u : ℝ => b - ρ * stdNormalQuantile u)
        (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹)) x := by
    have hneg :
        HasDerivAt (fun u : ℝ => -(ρ * stdNormalQuantile u))
          (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹)) x := by
      have hfun :
          (fun u : ℝ => -(ρ * stdNormalQuantile u)) =
            (-fun u : ℝ => ρ * stdNormalQuantile u) := by
        rfl
      rw [hfun]
      exact (hquant.const_mul ρ).neg
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hneg.const_add b
  have hinner :
      HasDerivAt inner
        (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹) / σ) x := by
    simpa [inner] using hnum.div_const σ
  have hformula :
      HasDerivAt (fun u : ℝ => stdNormalCDF (inner u))
        (gaussianPDF01 (inner x) *
          (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹) / σ)) x :=
    (stdNormalCDF_hasDerivAt (inner x)).comp x hinner
  have heq :
      ∀ᶠ u in nhds x,
        deriv (fun z : ℝ => borellJ z y ρ) u =
          stdNormalCDF (inner u) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    simpa [inner, b, σ] using
      (borellJ_partial_x u y ρ hρ hu hy)
  simpa [inner, b, σ] using
    (hformula.congr_of_eventuallyEq heq).deriv

/--
Interior formula for the second derivative in the second coordinate.
-/
theorem borellJ_second_y_formula
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    deriv (fun v : ℝ => deriv (fun z : ℝ => borellJ x z ρ) v) y =
      gaussianPDF01
        ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let a : ℝ := stdNormalQuantile x
  let inner : ℝ → ℝ :=
    fun v : ℝ => (a - ρ * stdNormalQuantile v) / σ
  have hquant :
      HasDerivAt stdNormalQuantile
        (gaussianPDF01 (stdNormalQuantile y))⁻¹ y :=
    stdNormalQuantile_hasDerivAt hy.1 hy.2
  have hnum :
      HasDerivAt (fun v : ℝ => a - ρ * stdNormalQuantile v)
        (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹)) y := by
    have hneg :
        HasDerivAt (fun v : ℝ => -(ρ * stdNormalQuantile v))
          (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹)) y := by
      have hfun :
          (fun v : ℝ => -(ρ * stdNormalQuantile v)) =
            (-fun v : ℝ => ρ * stdNormalQuantile v) := by
        rfl
      rw [hfun]
      exact (hquant.const_mul ρ).neg
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hneg.const_add a
  have hinner :
      HasDerivAt inner
        (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹) / σ) y := by
    simpa [inner] using hnum.div_const σ
  have hformula :
      HasDerivAt (fun v : ℝ => stdNormalCDF (inner v))
        (gaussianPDF01 (inner y) *
          (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹) / σ)) y :=
    (stdNormalCDF_hasDerivAt (inner y)).comp y hinner
  have heq :
      ∀ᶠ v in nhds y,
        deriv (fun z : ℝ => borellJ x z ρ) v =
          stdNormalCDF (inner v) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    simpa [inner, a, σ] using
      (borellJ_partial_y x v ρ hρ hx hv)
  simpa [inner, a, σ] using
    (hformula.congr_of_eventuallyEq heq).deriv

/-- For `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`, `∂²J/∂x² (x, y) ≤ 0`. -/
theorem borellJ_second_x_nonpos
    {x y ρ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    deriv (fun u : ℝ => deriv (fun z : ℝ => borellJ z y ρ) u) x ≤ 0 := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  rw [borellJ_second_x_formula hρ_abs hx hy]
  refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (gaussianPDF01_pos _)) ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr
      (mul_nonneg hρ_nonneg
        (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))))
    (le_of_lt hσ_pos)

/-- For `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`, `∂²J/∂y² (x, y) ≤ 0`. -/
theorem borellJ_second_y_nonpos
    {x y ρ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    deriv (fun v : ℝ => deriv (fun z : ℝ => borellJ x z ρ) v) y ≤ 0 := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  rw [borellJ_second_y_formula hρ_abs hx hy]
  refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (gaussianPDF01_pos _)) ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr
      (mul_nonneg hρ_nonneg
        (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))))
    (le_of_lt hσ_pos)

/-- The explicit formula for `oneCoordJxx (borellJComparison ρ)` at points of `(0, 1)²`. -/
theorem borellJComparison_oneCoordJxx_formula
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJxx (borellJComparison ρ) x y =
      gaussianPDF01
        ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  have hiter :
      iteratedDeriv 2 (fun z : ℝ => borellJComparison ρ z y) x =
        deriv (fun u : ℝ => deriv (fun z : ℝ => borellJComparison ρ z y) u) x := by
    simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_zero]
  rw [oneCoordJxx, hiter]
  simpa [borellJComparison] using borellJ_second_x_formula hρ hx hy

/-- The explicit formula for `oneCoordJyy (borellJComparison ρ)` at points of `(0, 1)²`. -/
theorem borellJComparison_oneCoordJyy_formula
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJyy (borellJComparison ρ) x y =
      gaussianPDF01
        ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹) /
          Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  have hiter :
      iteratedDeriv 2 (fun z : ℝ => borellJComparison ρ x z) y =
        deriv (fun v : ℝ => deriv (fun z : ℝ => borellJComparison ρ x z) v) y := by
    simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_zero]
  rw [oneCoordJyy, hiter]
  simpa [borellJComparison] using borellJ_second_y_formula hρ hx hy

/-- For `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`, `oneCoordJxx (borellJComparison ρ) x y ≤ 0`. -/
theorem borellJComparison_oneCoordJxx_nonpos
    {x y ρ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJxx (borellJComparison ρ) x y ≤ 0 := by
  rw [borellJComparison_oneCoordJxx_formula hρ_abs hx hy]
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (gaussianPDF01_pos _)) ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr
      (mul_nonneg hρ_nonneg
        (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))))
    (le_of_lt hσ_pos)

/-- For `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`, `oneCoordJyy (borellJComparison ρ) x y ≤ 0`. -/
theorem borellJComparison_oneCoordJyy_nonpos
    {x y ρ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJyy (borellJComparison ρ) x y ≤ 0 := by
  rw [borellJComparison_oneCoordJyy_formula hρ_abs hx hy]
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (gaussianPDF01_pos _)) ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr
      (mul_nonneg hρ_nonneg
        (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))))
    (le_of_lt hσ_pos)

/--
For `0 ≤ ρ < 1` and `x, y ∈ (0, 1)`, the diagonal part `Jxx s² + Jyy t²` of the Hessian quadratic
form of Borell's function is nonpositive. The full form with the mixed term is
`borellJComparison_hessian_quadratic_nonpos`.
-/
theorem borellJComparison_diagonalHessian_quadratic_nonpos
    {x y ρ s t : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    oneCoordJxx (borellJComparison ρ) x y * s ^ (2 : ℕ) +
      oneCoordJyy (borellJComparison ρ) x y * t ^ (2 : ℕ) ≤ 0 := by
  exact add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg
      (borellJComparison_oneCoordJxx_nonpos hρ_abs hρ_nonneg hx hy)
      (sq_nonneg s))
    (mul_nonpos_of_nonpos_of_nonneg
      (borellJComparison_oneCoordJyy_nonpos hρ_abs hρ_nonneg hx hy)
      (sq_nonneg t))

/-- Interior nonnegativity of `J_xy`, in the `x`-then-`y` derivative order. -/
theorem borellJ_mixedDeriv_xy_nonneg
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    0 ≤ deriv (fun v : ℝ => deriv (fun u : ℝ => borellJ u v ρ) x) y := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  rw [borellJ_deriv_partial_x_y hρ hx hy]
  exact mul_nonneg
    (le_of_lt (gaussianPDF01_pos _))
    (div_nonneg
      (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))
      (le_of_lt hσ_pos))

/-- Interior nonnegativity of `J_yx`, in the `y`-then-`x` derivative order. -/
theorem borellJ_mixedDeriv_yx_nonneg
    {x y ρ : ℝ}
    (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) :
    0 ≤ deriv (fun u : ℝ => deriv (fun v : ℝ => borellJ u v ρ) y) x := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    Real.sqrt_pos_of_pos hσsq_pos
  rw [borellJ_deriv_partial_y_x hρ hx hy]
  exact mul_nonneg
    (le_of_lt (gaussianPDF01_pos _))
    (div_nonneg
      (inv_nonneg.mpr (le_of_lt (gaussianPDF01_pos _)))
      (le_of_lt hσ_pos))

end

end
end UniqueGames
