import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl

/-!
# Integrable envelope for the derivative along the `R_t` path

The polynomial envelope `K (1 + Σⱼ (‖xⱼ‖ + ‖yⱼ‖))^(m+1)` is integrable against the product of
`n` bivariate Gaussians (`bound_integrable_bivariateGaussian`). The file also proves the
elementary bounds used to show that it dominates `|∂J/∂x · ∂_s P_s f + ∂J/∂y · ∂_s P_s g|`: both
partial derivatives of `J` lie in `[0, 1]`, and `1 + ‖x‖^(mf+1)`, `1 + ‖y‖^(mg+1)` are at most
`(1 + Σⱼ (‖xⱼ‖ + ‖yⱼ‖))^(m+1)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The envelope `K (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)` is nonnegative for `K ≥ 0`. -/
lemma bound_nonneg (K m : ℝ) (hK_nn : 0 ≤ K) (xy : Fin n → ℝ × ℝ) :
    0 ≤ K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
  apply mul_nonneg hK_nn
  apply Real.rpow_nonneg (one_add_sum_norms_nonneg xy)

/-- For `0 < ρ < 1`, `K ≥ 0` and `m + 1 ≥ 0`, the envelope `K (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)` is
integrable against the product of `n` bivariate Gaussians with correlation `ρ`. -/
lemma bound_integrable_bivariateGaussian (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (K m : ℝ) (hm_nonneg : 0 ≤ m + 1) (hK_nn : 0 ≤ K) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    MeasureTheory.Integrable
      (fun xy => K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1)) μn := by
  intro μn
  -- Domination by `K 2^(m+1) (1 + S^(m+1))`, from `(1 + S)^k ≤ 2^k (1 + S^k)` for `S ≥ 0`
  let K' := K * (2 : ℝ)^(m + 1)
  have h_dom_int : MeasureTheory.Integrable
      (fun xy => K' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1))) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ K' (m + 1) hm_nonneg
  have h_dom : ∀ xy : Fin n → ℝ × ℝ,
      K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) ≤
      K' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1)) := by
    intro xy
    simp only [K']
    have h_sum_nn : 0 ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := sum_norms_nonneg xy
    let S := ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)
    have h_key : (1 + S)^(m + 1) ≤ (2 : ℝ)^(m + 1) * (1 + S^(m + 1)) :=
      one_add_rpow_le_two_pow_mul S h_sum_nn (m + 1) hm_nonneg
    calc K * (1 + S)^(m + 1)
        ≤ K * ((2 : ℝ)^(m + 1) * (1 + S^(m + 1))) := mul_le_mul_of_nonneg_left h_key hK_nn
      _ = K * (2 : ℝ)^(m + 1) * (1 + S^(m + 1)) := by ring
  have h_bound_nn : ∀ xy : Fin n → ℝ × ℝ,
      0 ≤ K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := fun xy =>
    bound_nonneg K m hK_nn xy
  have h_dom_norm : ∀ xy : Fin n → ℝ × ℝ,
      ‖K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1)‖ ≤
      K' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1)) := by
    intro xy
    rw [Real.norm_of_nonneg (h_bound_nn xy)]
    exact h_dom xy
  exact h_dom_int.mono' (by measurability) (ae_of_all _ h_dom_norm)

/-- For `0 ≤ mf ≤ m`: `1 + ‖x‖^(mf+1) ≤ (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`, where `x` is the vector of
first coordinates of `xy`. -/
lemma x_coords_poly_bound (xy : Fin n → ℝ × ℝ) (mf m : ℝ) (hmf_nonneg : 0 ≤ mf) (hmf_le : mf ≤ m)
    (hmf_one_le : 1 ≤ mf + 1) :
    1 + ‖fun i => (xy i).1‖^(mf + 1) ≤ (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
  have h_sum_nonneg := sum_norms_nonneg xy
  have h_base_ge_one := one_add_sum_norms_ge_one xy
  have hmf_le' : mf + 1 ≤ m + 1 := by linarith
  have hmf_nonneg' : 0 ≤ mf + 1 := by linarith
  have h_x_norm := x_coords_norm_le_sum xy
  have h1 : 1 + ‖fun i => (xy i).1‖^(mf + 1) ≤ (1 + ‖fun i => (xy i).1‖)^(mf + 1) := by
    have h1' := Real.add_rpow_le_rpow_add (by linarith : 0 ≤ (1 : ℝ))
      (norm_nonneg (fun i => (xy i).1)) hmf_one_le
    simpa [Real.one_rpow] using h1'
  have h2 : (1 + ‖fun i => (xy i).1‖)^(mf + 1) ≤ (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(mf + 1) := by
    apply Real.rpow_le_rpow (by linarith [norm_nonneg (fun i => (xy i).1)])
    · linarith
    · exact hmf_nonneg'
  have h3 : (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(mf + 1) ≤
            (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) :=
    Real.rpow_le_rpow_of_exponent_le h_base_ge_one hmf_le'
  linarith

/-- For `0 ≤ mg ≤ m`: `1 + ‖y‖^(mg+1) ≤ (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`, where `y` is the vector of
second coordinates of `xy`. -/
lemma y_coords_poly_bound (xy : Fin n → ℝ × ℝ) (mg m : ℝ) (hmg_nonneg : 0 ≤ mg) (hmg_le : mg ≤ m)
    (hmg_one_le : 1 ≤ mg + 1) :
    1 + ‖fun i => (xy i).2‖^(mg + 1) ≤ (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
  have h_sum_nonneg := sum_norms_nonneg xy
  have h_base_ge_one := one_add_sum_norms_ge_one xy
  have hmg_le' : mg + 1 ≤ m + 1 := by linarith
  have hmg_nonneg' : 0 ≤ mg + 1 := by linarith
  have h_y_norm := y_coords_norm_le_sum xy
  have h1 : 1 + ‖fun i => (xy i).2‖^(mg + 1) ≤ (1 + ‖fun i => (xy i).2‖)^(mg + 1) := by
    have h1' := Real.add_rpow_le_rpow_add (by linarith : 0 ≤ (1 : ℝ))
      (norm_nonneg (fun i => (xy i).2)) hmg_one_le
    simpa [Real.one_rpow] using h1'
  have h2 : (1 + ‖fun i => (xy i).2‖)^(mg + 1) ≤ (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(mg + 1) := by
    apply Real.rpow_le_rpow (by linarith [norm_nonneg (fun i => (xy i).2)])
    · linarith
    · exact hmg_nonneg'
  have h3 : (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(mg + 1) ≤
            (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) :=
    Real.rpow_le_rpow_of_exponent_le h_base_ge_one hmg_le'
  linarith

/-- `σ_s = √(1 - e^{-2s})` is positive for `s > 0`. -/
lemma sigma_s_pos (s : ℝ) (hs_pos : 0 < s) : 0 < Real.sqrt (1 - Real.exp (-2 * s)) := by
  have h : 0 < 1 - Real.exp (-2 * s) := one_sub_exp_neg_two_t_pos s hs_pos
  exact Real.sqrt_pos.mpr h

/-- `|∂J/∂x| ≤ 1` on `(0, 1)²`, since the partial derivative is a value of `Φ`. -/
lemma borellJ_partial_x_abs_le_one (x y ρ : ℝ) (hρ_abs : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    |deriv (fun u => borellJ u y ρ) x| ≤ 1 := by
  rw [borellJ_partial_x x y ρ hρ_abs hx hy]
  have h := stdNormalCDF_nonneg ((stdNormalQuantile y - ρ * stdNormalQuantile x) / Real.sqrt (1 - ρ^2))
  have h' := stdNormalCDF_le_one ((stdNormalQuantile y - ρ * stdNormalQuantile x) / Real.sqrt (1 - ρ^2))
  rw [abs_le]; constructor <;> linarith

/-- `|∂J/∂y| ≤ 1` on `(0, 1)²`, since the partial derivative is a value of `Φ`. -/
lemma borellJ_partial_y_abs_le_one (x y ρ : ℝ) (hρ_abs : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    |deriv (fun v => borellJ x v ρ) y| ≤ 1 := by
  rw [borellJ_partial_y x y ρ hρ_abs hx hy]
  have h := stdNormalCDF_nonneg ((stdNormalQuantile x - ρ * stdNormalQuantile y) / Real.sqrt (1 - ρ^2))
  have h' := stdNormalCDF_le_one ((stdNormalQuantile x - ρ * stdNormalQuantile y) / Real.sqrt (1 - ρ^2))
  rw [abs_le]; constructor <;> linarith

/-- If `|a|, |b| ≤ 1` then `|a p + b q| ≤ |p| + |q|`; applied with `a, b` the partial derivatives
of `J` and `p, q` the time derivatives of `P_s f`, `P_s g`. -/
lemma F'_triangle_ineq (dJx dJy dPf dPg : ℝ) (h_Jx : |dJx| ≤ 1) (h_Jy : |dJy| ≤ 1) :
    |dJx * dPf + dJy * dPg| ≤ |dPf| + |dPg| := by
  calc |dJx * dPf + dJy * dPg|
      ≤ |dJx * dPf| + |dJy * dPg| := abs_add_le _ _
    _ = |dJx| * |dPf| + |dJy| * |dPg| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |dPf| + 1 * |dPg| := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right h_Jx (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_right h_Jy (abs_nonneg _)
    _ = _ := by ring



end Gaussian
