import Gaussian.OU.KernelDensity.PolynomialBounds

/-!
# Polynomial bound on the third derivative of the Ornstein–Uhlenbeck kernel

For `t > 0`, `‖D³K(x, y)‖ ≤ C (1 + ‖x‖³) (1 + ‖y‖³) K(x, y)` for the Ornstein–Uhlenbeck kernel
density `K(x, y) = ouKernelDensity t x y`, in iterated and curried forms.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

set_option maxHeartbeats 800000 in
/-- For `t > 0`, `‖D³_x K_t(x,y)‖ ≤ 4 C₁³ (1 + ‖x‖ + ‖y‖)³ K_t(x,y)` with `C₁ = n(ρ + 1)/σ² + 1`. -/
lemma ouKernelDensity_iteratedFDeriv_three_intermediate_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1
    ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖ ≤
      4 * C₁ ^ 3 * (1 + ‖x‖ + ‖y‖) ^ 3 * ouKernelDensity t x y := by
  intro C₁
  have hK_nonneg := ouKernelDensity_nonneg t x y
  have hL_bound := ouKernelDensity_L_func_norm_bound ht x y
  have hL_bound2 := ouKernelDensity_L_func_norm_sq_bound ht x y
  have hC₁_nonneg : 0 ≤ C₁ := by
    linarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
  have h_3C1_bound : 3 * C₁ ≤ 3 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 := by
    have hC₁_ge_one := ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)
    have hsum_nonneg : 0 ≤ 1 + ‖x‖ + ‖y‖ := by positivity
    have hsum_ge_one : 1 ≤ 1 + ‖x‖ + ‖y‖ := by
      nlinarith [norm_nonneg x, norm_nonneg y]
    have h1 : 1 ≤ (1 + ‖x‖ + ‖y‖) ^ 2 := by
      nlinarith [hsum_ge_one, hsum_nonneg]
    nlinarith
  have h_intermediate :
      ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖ ≤
        ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
          (‖ouKernelDensity_L_func t x y‖ ^ 2 + 3 * C₁) := by
    rw [← norm_fderiv_iteratedFDeriv]
    exact ouKernelDensity_fderiv_iteratedFDeriv_two_norm_bound ht x y
  calc
    ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖
        ≤ ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
            (‖ouKernelDensity_L_func t x y‖ ^ 2 + 3 * C₁) := h_intermediate
    _ ≤ ouKernelDensity t x y * (C₁ * (1 + ‖x‖ + ‖y‖)) *
          (C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 + 3 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2) := by
      have hL_nonneg : 0 ≤ ‖ouKernelDensity_L_func t x y‖ := norm_nonneg _
      have h_first :
          ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ ≤
            ouKernelDensity t x y * (C₁ * (1 + ‖x‖ + ‖y‖)) := by
        exact mul_le_mul_of_nonneg_left hL_bound hK_nonneg
      have h_second :
          ‖ouKernelDensity_L_func t x y‖ ^ 2 + 3 * C₁ ≤
            C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 + 3 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 := by
        exact add_le_add hL_bound2 h_3C1_bound
      have h_second_nonneg : 0 ≤ ‖ouKernelDensity_L_func t x y‖ ^ 2 + 3 * C₁ := by
        nlinarith [sq_nonneg ‖ouKernelDensity_L_func t x y‖, hC₁_nonneg]
      have h_first_rhs_nonneg : 0 ≤ ouKernelDensity t x y * (C₁ * (1 + ‖x‖ + ‖y‖)) := by
        positivity
      have h_left_nonneg : 0 ≤ ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ := by
        exact mul_nonneg hK_nonneg hL_nonneg
      have h_right_nonneg :
          0 ≤
            C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 + 3 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 := by
        positivity
      exact mul_le_mul h_first h_second h_second_nonneg h_first_rhs_nonneg
    _ = ouKernelDensity t x y * (C₁ * (1 + ‖x‖ + ‖y‖)) * (4 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2) := by
      ring
    _ = 4 * C₁ ^ 3 * (1 + ‖x‖ + ‖y‖) ^ 3 * ouKernelDensity t x y := by
      ring

/-- For `t > 0`, the curried third derivative satisfies
`‖D(D(D_x K_t))(x,y)‖ ≤ 4 C₁³ (1 + ‖x‖ + ‖y‖)³ K_t(x,y)`. -/
lemma ouKernelDensity_fderiv_fderiv_fderiv_norm_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ ≤
      4 * C₁ ^ 3 * (1 + ‖x‖ + ‖y‖) ^ 3 * ouKernelDensity t x y := by
  intro C₁
  have hnorm :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ =
        ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖ := by
    simpa using
      (norm_fderiv_fderiv_fderiv_eq_norm_iteratedFDeriv_three
        (f := fun x' => ouKernelDensity t x' y) x)
  have hiter :
      ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖ ≤
        4 * C₁ ^ 3 * (1 + ‖x‖ + ‖y‖) ^ 3 * ouKernelDensity t x y := by
    simpa [C₁] using
      ouKernelDensity_iteratedFDeriv_three_intermediate_bound (n := n) (t := t) ht x y
  simpa [hnorm] using hiter

/-- For `t > 0`, `‖D³_x K_t(x,y)‖ ≤ 256 C₁³ (1 + ‖x‖³)(1 + ‖y‖³) K_t(x,y)`. -/
lemma ouKernelDensity_iteratedFDeriv_three_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1
    ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖ ≤
      (256 * C₁ ^ 3) * (1 + ‖x‖ ^ (3 : ℝ)) * (1 + ‖y‖ ^ (3 : ℝ)) * ouKernelDensity t x y := by
  intro C₁
  have hK_nonneg := ouKernelDensity_nonneg t x y
  have hx_nonneg := norm_nonneg x
  have hy_nonneg := norm_nonneg y
  have h_poly : (1 + ‖x‖ + ‖y‖) ^ 3 ≤ 4 ^ 3 * (1 + ‖x‖ ^ 3) * (1 + ‖y‖ ^ 3) :=
    poly_bound_for_iteratedFDeriv hx_nonneg hy_nonneg 3
  have hC₁_nonneg : 0 ≤ C₁ := by
    linarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
  have h_intermediate :
      ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖ ≤
        4 * C₁ ^ 3 * (1 + ‖x‖ + ‖y‖) ^ 3 * ouKernelDensity t x y :=
    ouKernelDensity_iteratedFDeriv_three_intermediate_bound ht x y
  calc
    ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x‖
        ≤ 4 * C₁ ^ 3 * (1 + ‖x‖ + ‖y‖) ^ 3 * ouKernelDensity t x y := h_intermediate
    _ ≤ 4 * C₁ ^ 3 * (4 ^ 3 * (1 + ‖x‖ ^ 3) * (1 + ‖y‖ ^ 3)) * ouKernelDensity t x y := by
      apply mul_le_mul_of_nonneg_right _ hK_nonneg
      apply mul_le_mul_of_nonneg_left h_poly
      positivity
    _ = (256 * C₁ ^ 3) * (1 + ‖x‖ ^ (3 : ℝ)) * (1 + ‖y‖ ^ (3 : ℝ)) * ouKernelDensity t x y := by
      norm_cast
      ring

end Regularization

end
end Gaussian
