import Gaussian.OU.KernelDensity.ThirdDeriv

/-!
# Polynomial bounds on the derivatives of the Ornstein–Uhlenbeck kernel

Elementary power inequalities such as `(1 + a + b)^m ≤ (1 + a)^m (1 + b)^m`, and bounds of the
form `‖D^k K(x, y)‖ ≤ C (1 + ‖x‖^k) (1 + ‖y‖^k) K(x, y)` for `k ≤ 2` and `t > 0`, where `K` is
the Ornstein–Uhlenbeck kernel density `K(x, y) = ouKernelDensity t x y`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- `(1 + a)^m ≤ 2^m (1 + a^m)` for `a ≥ 0`. -/
lemma one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (1 + a) ^ m ≤ 2 ^ m * (1 + a ^ m) := by
  by_cases ha1 : a ≤ 1
  · have h1 : (1 + a) ^ m ≤ 2 ^ m := by
      apply pow_le_pow_left₀ (by linarith : 0 ≤ 1 + a)
      linarith
    have h2 : (2 : ℝ) ^ m ≤ 2 ^ m * (1 + a ^ m) := by
      have hap : 0 ≤ a ^ m := pow_nonneg ha m
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    linarith
  · push Not at ha1
    have h1 : 1 + a ≤ 2 * a := by linarith
    have h2 : (1 + a) ^ m ≤ (2 * a) ^ m := by
      apply pow_le_pow_left₀ (by linarith : 0 ≤ 1 + a) h1
    have h3 : (2 * a) ^ m = 2 ^ m * a ^ m := by ring
    calc
      (1 + a) ^ m ≤ (2 * a) ^ m := h2
      _ = 2 ^ m * a ^ m := h3
      _ ≤ 2 ^ m * (1 + a ^ m) := by
        nlinarith [pow_nonneg ha m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]

/-- Product bound: `(1 + a + b)^m ≤ (1 + a)^m * (1 + b)^m` for `a, b ≥ 0`. -/
lemma one_add_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (1 + a + b) ^ m ≤ (1 + a) ^ m * (1 + b) ^ m := by
  have h1 : 1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith
  have h2 : (1 + a + b) ^ m ≤ ((1 + a) * (1 + b)) ^ m := by
    apply pow_le_pow_left₀ (by linarith : 0 ≤ 1 + a + b) h1
  rw [mul_pow] at h2
  exact h2

/-- `(1 + a + b)^m ≤ 4^m (1 + a^m)(1 + b^m)` for `a, b ≥ 0`. -/
lemma poly_bound_for_iteratedFDeriv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (1 + a + b) ^ m ≤ (4 : ℝ) ^ m * (1 + a ^ m) * (1 + b ^ m) := by
  have h1 := one_add_add_pow_le ha hb m
  have h2 := one_add_pow_le_two_pow_mul ha m
  have h3 := one_add_pow_le_two_pow_mul hb m
  have hp2 : 0 ≤ (1 + b) ^ m := pow_nonneg (by linarith) m
  have h_key :
      (1 + a) ^ m * (1 + b) ^ m ≤ (2 ^ m * (1 + a ^ m)) * (2 ^ m * (1 + b ^ m)) := by
    apply mul_le_mul h2 h3 hp2
    positivity
  calc
    (1 + a + b) ^ m ≤ (1 + a) ^ m * (1 + b) ^ m := h1
    _ ≤ (2 ^ m * (1 + a ^ m)) * (2 ^ m * (1 + b ^ m)) := h_key
    _ = (2 ^ m * 2 ^ m) * (1 + a ^ m) * (1 + b ^ m) := by ring
    _ = 4 ^ m * (1 + a ^ m) * (1 + b ^ m) := by
      rw [← pow_add, show m + m = 2 * m by ring, pow_mul]
      norm_num

/-- `‖D⁰_x K_t(x,y)‖ ≤ K_t(x,y)`, written in the form `1 · (1 + ‖x‖⁰)(1 + ‖y‖⁰) K_t(x,y)`. -/
lemma ouKernelDensity_iteratedFDeriv_zero_bound {n : ℕ} {t : ℝ} (x y : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ 0 (fun x' => ouKernelDensity t x' y) x‖ ≤
      1 * (1 + ‖x‖ ^ (0 : ℝ)) * (1 + ‖y‖ ^ (0 : ℝ)) * ouKernelDensity t x y := by
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (ouKernelDensity_nonneg t x y)]
  simp only [Real.rpow_zero, one_mul]
  linarith [ouKernelDensity_nonneg t x y]

/-- For `t > 0`, `‖D¹_x K_t(x,y)‖ ≤ C₁ (1 + ‖x‖)(1 + ‖y‖) K_t(x,y)` with `C₁ = n(ρ + 1)/σ² + 1`. -/
lemma ouKernelDensity_iteratedFDeriv_one_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ 1 (fun x' => ouKernelDensity t x' y) x‖ ≤
      ((n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1) *
        (1 + ‖x‖ ^ (1 : ℝ)) * (1 + ‖y‖ ^ (1 : ℝ)) * ouKernelDensity t x y := by
  have h_iter_le_fderiv :
      ‖iteratedFDeriv ℝ 1 (fun x' => ouKernelDensity t x' y) x‖ ≤
        ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound
    · exact norm_nonneg _
    · intro m
      rw [iteratedFDeriv_one_apply]
      have h_prod : ∏ i : Fin 1, ‖m i‖ = ‖m 0‖ := Finset.prod_singleton _ _
      rw [h_prod]
      exact ContinuousLinearMap.le_opNorm _ _
  have hbound := ouKernelDensity_fderiv_norm_bound ht x y
  calc
    ‖iteratedFDeriv ℝ 1 (fun x' => ouKernelDensity t x' y) x‖
        ≤ ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := h_iter_le_fderiv
    _ ≤ ((n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1) * ouKernelDensity t x y *
          (1 + ‖y‖ + ‖x‖) := hbound
    _ ≤ ((n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1) * ouKernelDensity t x y *
          ((1 + ‖x‖) * (1 + ‖y‖)) := by
      have hC_pos : 0 ≤ (n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1 := by
        apply add_nonneg
        · apply div_nonneg
          · apply mul_nonneg (Nat.cast_nonneg n)
            linarith [ouRho_pos t]
          · exact sq_nonneg _
        · norm_num
      have hK_pos := ouKernelDensity_nonneg t x y
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC_pos hK_pos)
      nlinarith [norm_nonneg x, norm_nonneg y]
    _ = ((n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1) * (1 + ‖x‖) * (1 + ‖y‖) *
          ouKernelDensity t x y := by
      ring
    _ = ((n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1) *
          (1 + ‖x‖ ^ (1 : ℝ)) * (1 + ‖y‖ ^ (1 : ℝ)) * ouKernelDensity t x y := by
      simp only [Real.rpow_one]

set_option maxHeartbeats 400000 in
/-- For `t > 0`, `‖D²_x K_t(x,y)‖ ≤ 32 C₁² (1 + ‖x‖²)(1 + ‖y‖²) K_t(x,y)` with
`C₁ = n(ρ + 1)/σ² + 1`. -/
lemma ouKernelDensity_iteratedFDeriv_two_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 + 1
    ‖iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x‖ ≤
      (32 * C₁ ^ 2) * (1 + ‖x‖ ^ (2 : ℝ)) * (1 + ‖y‖ ^ (2 : ℝ)) * ouKernelDensity t x y := by
  intro C₁
  have hK_nonneg := ouKernelDensity_nonneg t x y
  have hx_nonneg := norm_nonneg x
  have hy_nonneg := norm_nonneg y
  have hC₁_ge_one := ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)
  have h_poly : (1 + ‖x‖ + ‖y‖) ^ 2 ≤ 4 ^ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) :=
    poly_bound_for_iteratedFDeriv hx_nonneg hy_nonneg 2
  have h_intermediate :
      ‖iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x‖ ≤
        2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 * ouKernelDensity t x y := by
    have h_iter2_le :
        ‖iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x‖ ≤
          ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ := by
      let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Fin n → ℝ) ℝ :=
        iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x
      change ‖T‖ ≤ ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖
      let D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
        fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x
      have hM_nonneg : 0 ≤ ‖D‖ := norm_nonneg D
      refine ContinuousMultilinearMap.opNorm_le_bound
        (M := ‖D‖)
        hM_nonneg ?_
      · intro m
        change ‖T m‖ ≤ ‖D‖ * ∏ i, ‖m i‖
        rw [show T = iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x by rfl]
        rw [iteratedFDeriv_two_apply]
        have hbound := ContinuousLinearMap.le_opNorm₂
          D (m 0) (m 1)
        calc
          ‖D (m 0) (m 1)‖ ≤ ‖D‖ * ‖m 0‖ * ‖m 1‖ := hbound
          _ = ‖D‖ * (∏ i : Fin 2, ‖m i‖) := by
            simp only [Fin.prod_univ_two]
            ring
    have h_C1_absorb : C₁ ≤ C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 :=
      const_le_sq_mul_poly_sq hC₁_ge_one (norm_nonneg x) (norm_nonneg y)
    have h_second_fderiv_bound :
        ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ ≤
          2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 * ouKernelDensity t x y := by
      by_cases hn : n = 0
      · subst hn
        have h_const_eq : (fun x' : Fin 0 → ℝ => ouKernelDensity t x' y) = fun _ => 1 := by
          ext x'
          simp only [ouKernelDensity, Fin.prod_univ_zero]
        rw [h_const_eq]
        have h_fd1_fun : fderiv ℝ (fun _ : Fin 0 → ℝ => (1 : ℝ)) = fun _ => 0 := by
          ext x' v
          rw [fderiv_const_apply, zero_apply]
        rw [h_fd1_fun]
        have h_fd2 : fderiv ℝ (fun _ : Fin 0 → ℝ => (0 : (Fin 0 → ℝ) →L[ℝ] ℝ)) x = 0 :=
          fderiv_const_apply 0
        rw [h_fd2]
        have hC₁_nonneg : 0 ≤ C₁ := by
          simp [C₁]
        have h_rhs_nonneg : 0 ≤ 2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 * ouKernelDensity t x y := by
          nlinarith [hC₁_nonneg, hK_nonneg]
        simpa using h_rhs_nonneg
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hK_pos : 0 < ouKernelDensity t x y := ouKernelDensity_pos ht x y
        have hfderiv := ouKernelDensity_fderiv_norm_bound ht x y
        rw [ouKernelDensity_fderiv_eq ht x y, norm_smul] at hfderiv
        have hK_norm : ‖ouKernelDensity t x y‖ = ouKernelDensity t x y := kernel_norm_eq t x y
        rw [hK_norm] at hfderiv
        set L_func := (ouRho t / (ouSigma t) ^ 2) •
            (∑ i : Fin n, (y i - ouRho t * x i) •
              (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) with hL_def
        have hL_bound : ‖L_func‖ ≤ C₁ * (1 + ‖x‖ + ‖y‖) := by
          have h : ‖L_func‖ ≤ C₁ * (1 + ‖y‖ + ‖x‖) := by
            have hmul :
                ouKernelDensity t x y * ‖L_func‖ ≤
                  C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := hfderiv
            have hmul' :
                ouKernelDensity t x y * ‖L_func‖ ≤
                  ouKernelDensity t x y * (C₁ * (1 + ‖y‖ + ‖x‖)) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
            exact ForMathlib.Compat.le_of_mul_le_mul_left_of_pos_real
              (a := ouKernelDensity t x y) (b := ‖L_func‖) (c := C₁ * (1 + ‖y‖ + ‖x‖))
              hK_pos hmul'
          calc
            ‖L_func‖ ≤ C₁ * (1 + ‖y‖ + ‖x‖) := h
            _ = C₁ * (1 + ‖x‖ + ‖y‖) := by ring
        have hσ_pos := ouSigma_pos ht
        have hn_ρσ_bound : (n : ℝ) * (ouRho t) ^ 2 / (ouSigma t) ^ 2 ≤ C₁ := by
          have h_ρ_ineq : (ouRho t) ^ 2 < ouRho t + 1 := by
            have hρ_lt_one : ouRho t < 1 := ouRho_lt_one t ht
            have hρ_nonneg : 0 ≤ ouRho t := le_of_lt (ouRho_pos t)
            nlinarith
          have hσ_sq_pos : 0 < (ouSigma t) ^ 2 := sq_pos_of_pos hσ_pos
          have h1 : (n : ℝ) * (ouRho t) ^ 2 < (n : ℝ) * (ouRho t + 1) := by
            nlinarith [h_ρ_ineq, (Nat.cast_pos.mpr hn_pos : (0 : ℝ) < n)]
          have h2 :
              (n : ℝ) * (ouRho t) ^ 2 / (ouSigma t) ^ 2 <
                (n : ℝ) * (ouRho t + 1) / (ouSigma t) ^ 2 := by
            exact div_lt_div_of_pos_right h1 hσ_sq_pos
          linarith
        have hL2 : ‖L_func‖ ^ 2 ≤ C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 := by
          have hsq := sq_le_sq' (by linarith [norm_nonneg L_func]) hL_bound
          calc
            ‖L_func‖ ^ 2 ≤ (C₁ * (1 + ‖x‖ + ‖y‖)) ^ 2 := hsq
            _ = C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 := by ring
        calc
          ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖
              ≤ ouKernelDensity t x y * (‖L_func‖ ^ 2 + n * (ouRho t) ^ 2 / (ouSigma t) ^ 2) := by
            have hL_eq : L_func = ouKernelDensity_L_func t x y := rfl
            rw [hL_eq]
            exact ouKernelDensity_fderiv_fderiv_norm_bound ht x y
          _ ≤ ouKernelDensity t x y * (C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 + C₁) := by
            apply mul_le_mul_of_nonneg_left _ (ouKernelDensity_nonneg t x y)
            linarith
          _ ≤ ouKernelDensity t x y * (2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (ouKernelDensity_nonneg t x y)
            linarith [h_C1_absorb]
          _ = 2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 * ouKernelDensity t x y := by
            ring
    calc
      ‖iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ := h_iter2_le
      _ ≤ 2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 * ouKernelDensity t x y := h_second_fderiv_bound
  calc
    ‖iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x‖
        ≤ 2 * C₁ ^ 2 * (1 + ‖x‖ + ‖y‖) ^ 2 * ouKernelDensity t x y := h_intermediate
    _ ≤ 2 * C₁ ^ 2 * (4 ^ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) * ouKernelDensity t x y := by
      apply mul_le_mul_of_nonneg_right _ hK_nonneg
      apply mul_le_mul_of_nonneg_left h_poly
      positivity
    _ = (32 * C₁ ^ 2) * (1 + ‖x‖ ^ (2 : ℝ)) * (1 + ‖y‖ ^ (2 : ℝ)) * ouKernelDensity t x y := by
      simp only [Real.rpow_two]
      ring

end Regularization

end
end Gaussian
