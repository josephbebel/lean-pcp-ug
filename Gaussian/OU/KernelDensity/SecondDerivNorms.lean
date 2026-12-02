import Gaussian.OU.KernelDensity.SecondDerivContinuity

/-!
# Norm bounds for the second derivative of the Ornstein–Uhlenbeck kernel

For `t > 0`, with `K = ouKernelDensity t`, `L = ouKernelDensity_L_func t x y` (so `D_x K = K • L`),
`ρ = ouRho t`, `σ = ouSigma t` and `C₁ = n(ρ + 1)/σ² + 1`:

* `‖innerProductBilinear n‖ ≤ n` and `‖DL‖ ≤ nρ²/σ² ≤ C₁`;
* `‖L‖ ≤ C₁ (1 + ‖x‖ + ‖y‖)` and `‖D_x K‖ ≤ K ‖L‖`;
* `‖D²_x K(x,y)‖ ≤ K(x,y) (‖L‖² + nρ²/σ²) ≤ 2 C₁² (1 + ‖x‖ + ‖y‖)² K(x,y)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 20000

/-- With the sup norm on `Fin n → ℝ`, `‖innerProductBilinear n‖ ≤ n`, since
`|∑ᵢ uᵢ vᵢ| ≤ ∑ᵢ |uᵢ| |vᵢ| ≤ n ‖u‖ ‖v‖`. -/
lemma innerProductBilinear_norm_le (n : ℕ) : ‖innerProductBilinear n‖ ≤ n := by
  unfold innerProductBilinear
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have h1 : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith)
  intro v
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
             ContinuousLinearMap.proj_apply]
  -- |∑ᵢ uᵢ vᵢ| ≤ ∑ᵢ |uᵢ| |vᵢ| ≤ n ‖u‖ ‖v‖
  calc |∑ i : Fin n, u i * v i|
      ≤ ∑ i : Fin n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |u i| * |v i| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin n, ‖u‖ * ‖v‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
          (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖u‖ * ‖v‖) := by simp [Finset.sum_const]
    _ = n * ‖u‖ * ‖v‖ := by ring

set_option maxHeartbeats 300000 in
/-- For `t > 0`, the derivative of `x ↦ L(x) = (ρ/σ²) ∑ᵢ (yᵢ - ρxᵢ) projᵢ` is the constant
bilinear map `-(ρ²/σ²) • innerProductBilinear n`, of operator norm at most `nρ²/σ²`. -/
lemma ouKernelDensity_L_func_fderiv_norm {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ ≤ n * (ouRho t)^2 / (ouSigma t)^2 := by
  have hσ_pos := ouSigma_pos ht
  have hσ_sq_pos : 0 < (ouSigma t)^2 := sq_pos_of_pos hσ_pos
  rw [ouKernelDensity_L_func_fderiv_eq x y]
  have h_coeff : |-(ouRho t)^2 / (ouSigma t)^2| = (ouRho t)^2 / (ouSigma t)^2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos hσ_sq_pos]
  calc ‖(-(ouRho t)^2 / (ouSigma t)^2) • innerProductBilinear n‖
      ≤ ‖-(ouRho t)^2 / (ouSigma t)^2‖ * ‖innerProductBilinear n‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
    _ = |-(ouRho t)^2 / (ouSigma t)^2| * ‖innerProductBilinear n‖ := by rw [Real.norm_eq_abs]
    _ ≤ (ouRho t)^2 / (ouSigma t)^2 * n := by
        rw [h_coeff]
        apply mul_le_mul_of_nonneg_left (innerProductBilinear_norm_le n)
        apply div_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = n * (ouRho t)^2 / (ouSigma t)^2 := by ring

set_option maxHeartbeats 300000 in
/-- For `t > 0`, `‖D²_x K_t(x,y)‖ ≤ K_t(x,y) (‖L‖² + nρ²/σ²)`.

By the product rule `D²K = D(K • L) = K • DL + DK ⊗ L` with `DK = K • L`, so
`‖D²K‖ ≤ K ‖DL‖ + ‖DK‖ ‖L‖ ≤ K (nρ²/σ² + ‖L‖²)` (`ouKernelDensity_L_func_fderiv_norm`). -/
lemma ouKernelDensity_fderiv_fderiv_norm_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ ≤
      ouKernelDensity t x y *
        (‖ouKernelDensity_L_func t x y‖^2 + n * (ouRho t)^2 / (ouSigma t)^2) := by
  -- The first derivative is K • L_func
  have hDK : fderiv ℝ (fun x' => ouKernelDensity t x' y) x =
      ouKernelDensity t x y • ouKernelDensity_L_func t x y := by
    rw [ouKernelDensity_fderiv_eq ht x y]
    rfl
  have hK_diff : Differentiable ℝ (fun x' => ouKernelDensity t x' y) :=
    (ouKernelDensity_contDiff_fst y).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have hL_diff : Differentiable ℝ (fun x' => ouKernelDensity_L_func t x' y) :=
    ouKernelDensity_L_func_differentiable y
  -- Use product rule: fderiv (K • L) = K • fderiv L + (fderiv K).smulRight L
  have h_prod_rule := fderiv_smul (hK_diff x) (hL_diff x)
  have ⟨hK_nonneg, hK_pos⟩ := kernel_pos_bundle ht x y
  -- `D²K = D(K • L)`
  have h_eq : fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x =
      fderiv ℝ (fun x' => ouKernelDensity t x' y • ouKernelDensity_L_func t x' y) x := by
    congr 1
    ext x'
    rw [ouKernelDensity_fderiv_eq ht x' y]
    rfl
  rw [h_eq]
  have h_eq2 : fderiv ℝ (fun x' => ouKernelDensity t x' y • ouKernelDensity_L_func t x' y) x =
      fderiv ℝ ((fun x' => ouKernelDensity t x' y) • fun x' => ouKernelDensity_L_func t x' y) x := by
    rfl
  rw [h_eq2, h_prod_rule]
  -- `‖K • DL + DK ⊗ L‖ ≤ K ‖DL‖ + ‖DK‖ ‖L‖`
  have h_tri := norm_add_le
    (ouKernelDensity t x y • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x)
    ((fderiv ℝ (fun x' => ouKernelDensity t x' y) x).smulRight (ouKernelDensity_L_func t x y))
  -- First term: ‖K • (fderiv L)‖ ≤ |K| × ‖fderiv L‖ = K × ‖fderiv L‖
  have h_term1 : ‖ouKernelDensity t x y • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ ≤
      ouKernelDensity t x y * ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ := by
    calc ‖ouKernelDensity t x y • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖
        ≤ ‖ouKernelDensity t x y‖ * ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ = ouKernelDensity t x y * ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ := by
          rw [Real.norm_of_nonneg hK_nonneg]
  -- Second term: ‖(fderiv K).smulRight L‖ = ‖fderiv K‖ × ‖L‖
  have h_term2 : ‖(fderiv ℝ (fun x' => ouKernelDensity t x' y) x).smulRight
      (ouKernelDensity_L_func t x y)‖ =
      ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ * ‖ouKernelDensity_L_func t x y‖ :=
    ContinuousLinearMap.norm_smulRight_apply _ _
  -- fderiv K = K • L, so ‖fderiv K‖ ≤ K × ‖L‖
  have h_fderiv_K_norm : ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
      ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ := by
    rw [hDK]
    calc ‖ouKernelDensity t x y • ouKernelDensity_L_func t x y‖
        ≤ ‖ouKernelDensity t x y‖ * ‖ouKernelDensity_L_func t x y‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ = ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ := by
          rw [Real.norm_of_nonneg hK_nonneg]
  -- `‖DL‖ ≤ nρ²/σ²`
  have h_fderiv_L_norm := ouKernelDensity_L_func_fderiv_norm ht x y
  calc ‖ouKernelDensity t x y • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x +
        (fderiv ℝ (fun x' => ouKernelDensity t x' y) x).smulRight (ouKernelDensity_L_func t x y)‖
      ≤ ‖ouKernelDensity t x y • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ +
        ‖(fderiv ℝ (fun x' => ouKernelDensity t x' y) x).smulRight (ouKernelDensity_L_func t x y)‖ :=
        h_tri
    _ ≤ ouKernelDensity t x y * ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ +
        ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ * ‖ouKernelDensity_L_func t x y‖ := by
        apply add_le_add h_term1
        rw [h_term2]
    _ ≤ ouKernelDensity t x y * (n * (ouRho t)^2 / (ouSigma t)^2) +
        (ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖) *
          ‖ouKernelDensity_L_func t x y‖ := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left h_fderiv_L_norm hK_nonneg
        · apply mul_le_mul_of_nonneg_right h_fderiv_K_norm (norm_nonneg _)
    _ = ouKernelDensity t x y * (‖ouKernelDensity_L_func t x y‖^2 + n * (ouRho t)^2 / (ouSigma t)^2) := by
        ring

/-! ### Bounds in terms of `C₁ = n(ρ + 1)/σ² + 1` -/

/-- `C₁ = n(ρ + 1)/σ² + 1 ≥ 1`. -/
lemma ouKernelDensity_fderiv_const_ge_one {n : ℕ} {t : ℝ} :
    1 ≤ (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1 := by
  linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith [ouRho_pos t] : 0 ≤ ouRho t + 1))
    (sq_nonneg (ouSigma t))]

/-- `C₁ = n(ρ + 1)/σ² + 1 > 0`. -/
lemma ouKernelDensity_fderiv_const_pos {n : ℕ} {t : ℝ} :
    0 < (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1 :=
  ouKernelDensity_fderiv_const_ge_one.trans_lt' (by norm_num)

/-- For `t > 0`, `‖L‖ ≤ C₁ (1 + ‖x‖ + ‖y‖)`; all the derivative estimates for the kernel are built
on this bound. -/
lemma ouKernelDensity_L_func_norm_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ‖ouKernelDensity_L_func t x y‖ ≤ C₁ * (1 + ‖x‖ + ‖y‖) := by
  intro C₁
  have ⟨hK_nonneg, hK_pos⟩ := kernel_pos_bundle ht x y
  have h := ouKernelDensity_fderiv_norm_bound ht x y
  rw [ouKernelDensity_fderiv_eq ht x y, norm_smul, Real.norm_of_nonneg hK_nonneg] at h
  have hmul : ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ ≤
      ouKernelDensity t x y * (C₁ * (1 + ‖y‖ + ‖x‖)) := by
    calc ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖
        ≤ C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := h
      _ = ouKernelDensity t x y * (C₁ * (1 + ‖y‖ + ‖x‖)) := by ring
  -- Cancel the positive factor `ouKernelDensity t x y`.
  have hcancel : ‖ouKernelDensity_L_func t x y‖ ≤ C₁ * (1 + ‖y‖ + ‖x‖) :=
    ForMathlib.Compat.le_of_mul_le_mul_left_of_pos_real (a := ouKernelDensity t x y)
      (b := ‖ouKernelDensity_L_func t x y‖) (c := C₁ * (1 + ‖y‖ + ‖x‖)) hK_pos hmul
  calc ‖ouKernelDensity_L_func t x y‖ ≤ C₁ * (1 + ‖y‖ + ‖x‖) := hcancel
    _ = C₁ * (1 + ‖x‖ + ‖y‖) := by ring

/-- For `t > 0`, `‖DL‖ ≤ C₁`. -/
lemma ouKernelDensity_L_func_fderiv_norm_le_C1 {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖ ≤ C₁ := by
  intro C₁
  have h := ouKernelDensity_L_func_fderiv_norm ht x y
  calc ‖fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x‖
      ≤ n * (ouRho t)^2 / (ouSigma t)^2 := h
    _ ≤ n * (ouRho t + 1) / (ouSigma t)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        have := ouRho_lt_one t ht
        have := ouRho_pos t
        nlinarith
    _ ≤ C₁ := by linarith

/-- For `t > 0`, `‖D²_x K_t(x,y)‖ ≤ 2 C₁² (1 + ‖x‖ + ‖y‖)² K_t(x,y)` (curried second derivative). -/
lemma ouKernelDensity_fderiv_fderiv_norm_bound_poly {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ ≤
      2 * C₁^2 * (1 + ‖x‖ + ‖y‖)^2 * ouKernelDensity t x y := by
  intro C₁
  have hK_nonneg : 0 ≤ ouKernelDensity t x y := ouKernelDensity_nonneg t x y
  have hL_func : ‖ouKernelDensity_L_func t x y‖ ≤ C₁ * (1 + ‖x‖ + ‖y‖) :=
    ouKernelDensity_L_func_norm_bound (n := n) (t := t) ht x y
  have hC₁_ge_one := ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)
  have hC₁_ge_one' : (1 : ℝ) ≤ C₁ := by
    simpa [C₁] using hC₁_ge_one
  have h_C1_absorb : C₁ ≤ C₁^2 * (1 + ‖x‖ + ‖y‖)^2 :=
    const_le_sq_mul_poly_sq hC₁_ge_one' (norm_nonneg x) (norm_nonneg y)
  have hL2 : ‖ouKernelDensity_L_func t x y‖^2 ≤ C₁^2 * (1 + ‖x‖ + ‖y‖)^2 := by
    have hsq := sq_le_sq' (by linarith [norm_nonneg (ouKernelDensity_L_func t x y)]) hL_func
    calc ‖ouKernelDensity_L_func t x y‖^2 ≤ (C₁ * (1 + ‖x‖ + ‖y‖))^2 := hsq
      _ = C₁^2 * (1 + ‖x‖ + ‖y‖)^2 := by ring
  have hn_bound : n * (ouRho t)^2 / (ouSigma t)^2 ≤ C₁ := by
    have hσ := ouSigma_pos ht
    have hσsq_pos : 0 < (ouSigma t)^2 := sq_pos_of_pos hσ
    have hρ : 0 ≤ ouRho t := le_of_lt (ouRho_pos t)
    have hρ_le_1 : ouRho t ≤ 1 := le_of_lt (ouRho_lt_one t ht)
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hρ2 : (ouRho t)^2 ≤ ouRho t + 1 := ouRho_sq_le_add_one ht
    have : (n : ℝ) * (ouRho t)^2 / (ouSigma t)^2 ≤ n * (ouRho t + 1) / (ouSigma t)^2 := by
      apply div_le_div_of_nonneg_right ?_ (le_of_lt hσsq_pos)
      exact mul_le_mul_of_nonneg_left hρ2 hn_nonneg
    dsimp [C₁]
    linarith
  calc ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖
      ≤ ouKernelDensity t x y *
          (‖ouKernelDensity_L_func t x y‖^2 + n * (ouRho t)^2 / (ouSigma t)^2) := by
          exact ouKernelDensity_fderiv_fderiv_norm_bound (n := n) (t := t) ht x y
    _ ≤ ouKernelDensity t x y * (C₁^2 * (1 + ‖x‖ + ‖y‖)^2 + C₁) := by
          apply mul_le_mul_of_nonneg_left ?_ hK_nonneg
          linarith [hL2, hn_bound]
    _ ≤ ouKernelDensity t x y * (2 * C₁^2 * (1 + ‖x‖ + ‖y‖)^2) := by
          apply mul_le_mul_of_nonneg_left ?_ hK_nonneg
          have : 0 ≤ C₁^2 * (1 + ‖x‖ + ‖y‖)^2 := by positivity
          linarith [h_C1_absorb, this]
    _ = 2 * C₁^2 * (1 + ‖x‖ + ‖y‖)^2 * ouKernelDensity t x y := by ring

/-- For `t > 0`, `‖D_x K_t(x,y)‖ ≤ K_t(x,y) ‖L‖`, since `D_x K = K • L`. -/
lemma ouKernelDensity_fderiv_norm_le_K_mul_L {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
      ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ := by
  have hK_nonneg := ouKernelDensity_nonneg t x y
  rw [ouKernelDensity_fderiv_eq ht x y]
  calc ‖ouKernelDensity t x y • ouKernelDensity_L_func t x y‖
      ≤ ‖ouKernelDensity t x y‖ * ‖ouKernelDensity_L_func t x y‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
    _ = ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ := by
        rw [Real.norm_of_nonneg hK_nonneg]

end Regularization

end
end Gaussian
