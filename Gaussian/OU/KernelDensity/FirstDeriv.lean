import Gaussian.OU.KernelDensity.Basic

/-!
# First derivative of the Ornstein–Uhlenbeck kernel

For `t > 0`, with `ρ = ouRho t` and `σ = ouSigma t`, the Ornstein–Uhlenbeck (OU) kernel
`K_t(x,y) = ouKernelDensity t x y` has Fréchet derivative in `x`

  `D_x K_t(x,y)[v] = K_t(x,y) · (ρ/σ²) · ⟨y - ρx, v⟩`,

with the bound `‖D_x K_t(x,y)‖ ≤ (n(ρ + 1)/σ² + 1) K_t(x,y) (1 + ‖y‖ + ‖x‖)` and joint
continuity in `(y, x)`. The linear functional `ouKernelDensity_L_func t x y = (ρ/σ²)⟨y - ρx, ·⟩`
is affine in `x`, with derivative `-(ρ²/σ²)` times the inner-product bilinear form
`innerProductBilinear n`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
/-- Each one-dimensional factor `x ↦ φ_{ρxᵢ, σ²}(yᵢ)` of the OU kernel has derivative
`φ_{ρxᵢ, σ²}(yᵢ) · ρ (yᵢ - ρxᵢ)/σ² · projᵢ`. -/
lemma ouKernelDensity_factor_hasFDerivAt {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (x y : Fin n → ℝ) :
    let coeff := gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) *
        ouRho t * (y i - ouRho t * x i) / (ouSigma t)^2
    HasFDerivAt (fun x' : Fin n → ℝ => gaussianDensity1D (ouRho t * x' i) ((ouSigma t)^2) (y i))
      (coeff • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  intro coeff
  have hσsq : 0 < (ouSigma t)^2 := sq_pos_of_pos (ouSigma_pos ht)
  -- `gᵢ(x) = φ(ρ · xᵢ)` with `φ(μ) = gaussianDensity1D μ σ² yᵢ`, so by the chain rule
  -- `D gᵢ(x)[v] = φ'(ρ·xᵢ) · ρ · vᵢ`
  have h1 : HasDerivAt (fun m => gaussianDensity1D m ((ouSigma t)^2) (y i))
      (gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) *
        (y i - ouRho t * x i) / (ouSigma t)^2)
      (ouRho t * x i) := gaussianDensity1D_hasFDerivAt_fst _ _ _ hσsq
  -- Convert to Fréchet derivative (toSpanSingleton equals smul id for ℝ)
  have h2 : HasFDerivAt (fun m : ℝ => gaussianDensity1D m ((ouSigma t)^2) (y i))
      (ContinuousLinearMap.toSpanSingleton ℝ
        (gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) *
          (y i - ouRho t * x i) / (ouSigma t)^2))
      (ouRho t * x i) := by
    exact h1.hasFDerivAt
  have h3 : HasFDerivAt (ouRho t • ⇑(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      (ouRho t • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    have hp : HasFDerivAt (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
        (ContinuousLinearMap.proj i) x := ContinuousLinearMap.hasFDerivAt _
    exact hp.const_smul (ouRho t)
  have h4 := h2.comp x h3
  have htarget : (fun x' : Fin n → ℝ =>
      gaussianDensity1D (ouRho t * x' i) ((ouSigma t)^2) (y i)) =
        ((fun m : ℝ => gaussianDensity1D m ((ouSigma t)^2) (y i)) ∘
          (ouRho t • ⇑(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
    ext x'
    simp [smul_eq_mul, mul_comm]
  rw [htarget]
  exact h4.congr_fderiv (by
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, coeff, smul_eq_mul]
    ring)

/-- Differentiability of each factor of the OU kernel. -/
lemma ouKernelDensity_factor_differentiableAt {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (x y : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x' : Fin n → ℝ => gaussianDensity1D (ouRho t * x' i)
      ((ouSigma t)^2) (y i)) x :=
  (ouKernelDensity_factor_hasFDerivAt ht i x y).differentiableAt

/-- For `t > 0`, the OU kernel has a Fréchet derivative in `x`, given by the product rule as
`∑ᵢ (∏_{j ≠ i} φⱼ) • Dφᵢ`; in closed form (`ouKernelDensity_fderiv_eq`)
`D K_t(x,y)[v] = K_t(x,y) · (ρ/σ²) · ⟨y - ρx, v⟩`. -/
lemma ouKernelDensity_hasFDerivAt {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let f' := ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
          gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j)) •
        ((gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) *
          ouRho t * (y i - ouRho t * x i) / (ouSigma t)^2) •
            (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
    HasFDerivAt (fun x' => ouKernelDensity t x' y) f' x := by
  intro f'
  unfold ouKernelDensity
  exact HasFDerivAt.finsetProd (fun i _ => ouKernelDensity_factor_hasFDerivAt ht i x y)

/-- For `t > 0`, `D_x K_t(x,y) = K_t(x,y) • ((ρ/σ²) • ∑ᵢ (yᵢ - ρxᵢ) • projᵢ)`. -/
lemma ouKernelDensity_fderiv_eq {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    fderiv ℝ (fun x' => ouKernelDensity t x' y) x =
      ouKernelDensity t x y • ((ouRho t / (ouSigma t)^2) •
        (∑ i : Fin n, (y i - ouRho t * x i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
  rw [(ouKernelDensity_hasFDerivAt ht x y).fderiv]
  -- `(∏_{j≠i} φⱼ) · φᵢ · coeffᵢ = K_t(x,y) · coeffᵢ`
  ext v
  simp only [smul_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hK : ouKernelDensity t x y = ∏ i : Fin n,
      gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) := rfl
  have hterm : ∀ i : Fin n, (∏ j ∈ Finset.univ.erase i,
      gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j)) *
      (gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) *
        ouRho t * (y i - ouRho t * x i) / (ouSigma t)^2 * v i) =
      (∏ j : Fin n, gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j)) *
        (ouRho t / (ouSigma t)^2 * ((y i - ouRho t * x i) * v i)) := fun i => by
    have hprod : (∏ j ∈ Finset.univ.erase i,
        gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j)) *
        gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) =
        ∏ j : Fin n, gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j) :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [← hprod]
    ring
  rw [show (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
          gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j)) *
        (gaussianDensity1D (ouRho t * x i) ((ouSigma t)^2) (y i) *
          ouRho t * (y i - ouRho t * x i) / (ouSigma t)^2 * v i)) =
      ∑ i : Fin n, (∏ j : Fin n, gaussianDensity1D (ouRho t * x j) ((ouSigma t)^2) (y j)) *
        (ouRho t / (ouSigma t)^2 * ((y i - ouRho t * x i) * v i))
      from Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.mul_sum]

/-- The linear functional `v ↦ (ρ/σ²) · ∑ᵢ (yᵢ - ρxᵢ) vᵢ` has operator norm at most
`(|ρ|/σ²) · n · ‖y - ρx‖` (sup norms). -/
lemma ouKernelDensity_fderiv_linear_norm {n : ℕ} {t : ℝ} (x y : Fin n → ℝ) :
    ‖(ouRho t / (ouSigma t)^2) •
      (∑ i : Fin n, (y i - ouRho t * x i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))‖ ≤
      |ouRho t| / (ouSigma t)^2 * (n : ℝ) * ‖y - ouRho t • x‖ := by
  rw [norm_smul]
  have hnorm_coeff : ‖ouRho t / (ouSigma t)^2‖ = |ouRho t| / (ouSigma t)^2 := by
    rw [Real.norm_eq_abs, abs_div]
    congr 1
    exact abs_of_nonneg (sq_nonneg _)
  rw [hnorm_coeff]
  -- The linear map v ↦ ∑ᵢ aᵢ vᵢ has operator norm bounded by ∑ᵢ |aᵢ| ≤ n * ‖a‖
  let a := y - ouRho t • x
  have hsum_norm : ‖∑ i : Fin n, (y i - ouRho t * x i) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)‖ ≤ (n : ℝ) * ‖a‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simp only [_root_.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have ha_eq : ∀ i, y i - ouRho t * x i = a i := fun i => by
      simp only [a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [ha_eq]
    -- Use triangle inequality and bounds: |∑ᵢ aᵢ vᵢ| ≤ ∑ᵢ |aᵢ| |vᵢ| ≤ (∑ᵢ |aᵢ|) * ‖v‖
    calc |∑ i, a i * v i|
        ≤ ∑ i, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |a i| * |v i| := by simp_rw [abs_mul]
      _ ≤ ∑ i, |a i| * ‖v‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
      _ = (∑ i, |a i|) * ‖v‖ := by rw [Finset.sum_mul]
      _ ≤ (n : ℝ) * ‖a‖ * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          calc ∑ i, |a i|
              ≤ ∑ i, ‖a‖ := Finset.sum_le_sum (fun i _ => norm_le_pi_norm a i)
            _ = (n : ℝ) * ‖a‖ := by simp [Finset.sum_const]
  calc |ouRho t| / (ouSigma t)^2 *
        ‖∑ i : Fin n, (y i - ouRho t * x i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)‖
      ≤ |ouRho t| / (ouSigma t)^2 * ((n : ℝ) * ‖a‖) := by
        apply mul_le_mul_of_nonneg_left hsum_norm (div_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = |ouRho t| / (ouSigma t)^2 * (n : ℝ) * ‖y - ouRho t • x‖ := by ring

/-- For `t > 0`, `‖D_x K_t(x,y)‖ ≤ (n(ρ + 1)/σ² + 1) · K_t(x,y) · (1 + ‖y‖ + ‖x‖)`. -/
lemma ouKernelDensity_fderiv_norm_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
        ((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := by
  have hσ := ouSigma_pos ht
  have hρ := ouRho_pos t
  rw [ouKernelDensity_fderiv_eq ht x y]
  rw [norm_smul]
  have hK_norm : ‖ouKernelDensity t x y‖ = ouKernelDensity t x y := kernel_norm_eq t x y
  rw [hK_norm]
  have hlin := ouKernelDensity_fderiv_linear_norm (t := t) x y
  -- `‖linear part‖ ≤ |ρ|/σ² · n · ‖y - ρx‖`
  calc ouKernelDensity t x y *
        ‖(ouRho t / (ouSigma t)^2) • (∑ i : Fin n, (y i - ouRho t * x i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))‖
      ≤ ouKernelDensity t x y * (|ouRho t| / (ouSigma t)^2 * (n : ℝ) * ‖y - ouRho t • x‖) := by
        apply mul_le_mul_of_nonneg_left hlin (ouKernelDensity_nonneg t x y)
    _ ≤ ouKernelDensity t x y * (|ouRho t| / (ouSigma t)^2 * (n : ℝ) * (‖y‖ + ouRho t * ‖x‖)) := by
        apply mul_le_mul_of_nonneg_left _ (ouKernelDensity_nonneg t x y)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ‖y - ouRho t • x‖
            ≤ ‖y‖ + ‖ouRho t • x‖ := norm_sub_le _ _
          _ = ‖y‖ + |ouRho t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖y‖ + ouRho t * ‖x‖ := by rw [abs_of_pos hρ]
    _ ≤ ouKernelDensity t x y * ((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 * (1 + ‖y‖ + ‖x‖)) := by
        apply mul_le_mul_of_nonneg_left _ (ouKernelDensity_nonneg t x y)
        rw [abs_of_pos hρ]
        have h1 : ouRho t / (ouSigma t)^2 * (n : ℝ) * (‖y‖ + ouRho t * ‖x‖) =
            (n : ℝ) * ouRho t / (ouSigma t)^2 * ‖y‖ +
            (n : ℝ) * ouRho t * ouRho t / (ouSigma t)^2 * ‖x‖ := by ring
        have h2 : (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 * (1 + ‖y‖ + ‖x‖) =
            (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 +
            (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 * ‖y‖ +
            (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 * ‖x‖ := by ring
        rw [h1, h2]
        have hterm1 : (n : ℝ) * ouRho t / (ouSigma t)^2 * ‖y‖ ≤
            (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 * ‖y‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith
        have hterm2 : (n : ℝ) * ouRho t * ouRho t / (ouSigma t)^2 * ‖x‖ ≤
            (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 * ‖x‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have hρ2 : ouRho t * ouRho t ≤ ouRho t + 1 := by
            have hρ_le_1 : ouRho t ≤ 1 := le_of_lt (ouRho_lt_one t ht)
            calc ouRho t * ouRho t ≤ ouRho t * 1 :=
                  mul_le_mul_of_nonneg_left hρ_le_1 (le_of_lt hρ)
              _ = ouRho t := mul_one _
              _ ≤ ouRho t + 1 := le_add_of_nonneg_right (by norm_num : (1 : ℝ) ≥ 0)
          calc (n : ℝ) * ouRho t * ouRho t = (n : ℝ) * (ouRho t * ouRho t) := by ring
            _ ≤ (n : ℝ) * (ouRho t + 1) := mul_le_mul_of_nonneg_left hρ2 (Nat.cast_nonneg n)
        have h_add := add_le_add hterm1 hterm2
        have h_first_pos : 0 ≤ (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 := by positivity
        linarith
    _ ≤ ((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := by
        have hK := ouKernelDensity_nonneg t x y
        have h1p : 1 + ‖y‖ + ‖x‖ ≥ 0 := by positivity
        have hC : (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 ≥ 0 := by positivity
        nlinarith

/-! ### Derivative of the linear functional `ouKernelDensity_L_func` -/

/-- The linear functional `v ↦ (ρ/σ²) ∑ᵢ (yᵢ - ρxᵢ) vᵢ` with `D_x K_t(x,y) = K_t(x,y) • L(x,y)`.
It is affine in `x`, with constant derivative `(u,v) ↦ -(ρ²/σ²) ⟨u,v⟩`
(`ouKernelDensity_L_func_fderiv_eq`). -/
def ouKernelDensity_L_func {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  (ouRho t / (ouSigma t)^2) •
    (∑ i : Fin n, (y i - ouRho t * x i) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))

/-- The bilinear form `∑ᵢ projᵢ ⊗ projᵢ`, i.e. the standard inner product `(u, v) ↦ ⟨u, v⟩`. -/
def innerProductBilinear (n : ℕ) : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)

/-- `x ↦ ouKernelDensity_L_func t x y` is differentiable (it is affine in `x`). -/
lemma ouKernelDensity_L_func_differentiable {n : ℕ} {t : ℝ} (y : Fin n → ℝ) :
    Differentiable ℝ (fun x' => ouKernelDensity_L_func t x' y) := by
  unfold ouKernelDensity_L_func
  have h : ContDiff ℝ ⊤ (fun x' : Fin n → ℝ => (ouRho t / (ouSigma t)^2) •
      (∑ i : Fin n, (y i - ouRho t * x' i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
    apply ContDiff.const_smul
    have h_each : ∀ i ∈ Finset.univ, ContDiff ℝ ⊤ (fun x' : Fin n → ℝ =>
        (y i - ouRho t * x' i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
      intro i _
      have h_scalar : ContDiff ℝ ⊤ (fun x' : Fin n → ℝ => y i - ouRho t * x' i) := by
        apply ContDiff.sub contDiff_const
        have h_proj : ContDiff ℝ ⊤ (fun x' : Fin n → ℝ => x' i) := by
          change ContDiff ℝ ⊤ (⇑(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
          exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff
        exact contDiff_const.mul h_proj
      exact h_scalar.smul contDiff_const
    have h_sum := ContDiff.sum h_each
    convert h_sum using 1
  exact h.differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)

/-- `ouKernelDensity_L_func t x y` is jointly continuous in `(y, x)`. -/
lemma ouKernelDensity_L_func_continuous_uncurry {n : ℕ} {t : ℝ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouKernelDensity_L_func t p.2 p.1) := by
  unfold ouKernelDensity_L_func
  have hsum : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i : Fin n, (p.1 i - ouRho t * p.2 i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
    apply continuous_finsetSum
    intro i _
    have h_scalar : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        p.1 i - ouRho t * p.2 i) :=
      ((continuous_apply i).comp continuous_fst).sub
        (continuous_const.mul ((continuous_apply i).comp continuous_snd))
    change Continuous
      ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i - ouRho t * p.2 i) •
        fun _ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
    exact h_scalar.smul continuous_const
  change Continuous
    ((fun _ : (Fin n → ℝ) × (Fin n → ℝ) => ouRho t / (ouSigma t)^2) •
      fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i : Fin n, (p.1 i - ouRho t * p.2 i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
  exact continuous_const.smul hsum

/-- For `t > 0`, `(y, x) ↦ D_x K_t(x, y)` is jointly continuous; this is used when
differentiating the kernel integral with `hasFDerivAt_integral_of_dominated_of_fderiv_le`. -/
lemma ouKernelDensity_fderiv_continuous_uncurry {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2) := by
  have h_eq : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2 =
        ouKernelDensity t p.2 p.1 • ouKernelDensity_L_func t p.2 p.1 := fun p => by
    rw [ouKernelDensity_fderiv_eq ht p.2 p.1]
    rfl
  simp_rw [h_eq]
  have hK : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouKernelDensity t p.2 p.1) :=
    ouKernelDensity_continuous_uncurry
  have hL : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouKernelDensity_L_func t p.2 p.1) :=
    ouKernelDensity_L_func_continuous_uncurry
  exact hK.smul hL

/-! ### The derivative of `x ↦ ∑ᵢ xᵢ • projᵢ` -/

/-- `x ↦ ∑ᵢ xᵢ • projᵢ` is smooth. -/
lemma linearPart_contDiff (n : ℕ) : ContDiff ℝ ⊤ (fun x' : Fin n → ℝ =>
    ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
  have h_each : ∀ i ∈ Finset.univ, ContDiff ℝ ⊤ (fun x' : Fin n → ℝ =>
      x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
    intro i _
    have h1 : ContDiff ℝ ⊤ (fun x' : Fin n → ℝ => x' i) := by
      change ContDiff ℝ ⊤ (⇑(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff
    exact ContDiff.smul h1 contDiff_const
  have h_sum := ContDiff.sum h_each
  convert h_sum using 1

/-- `x ↦ ∑ᵢ xᵢ • projᵢ` is differentiable. -/
lemma linearPart_differentiable (n : ℕ) : Differentiable ℝ (fun x' : Fin n → ℝ =>
    ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) :=
  (linearPart_contDiff n).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)

/-- The derivative of `x ↦ xᵢ • projᵢ` is `projᵢ.smulRight projᵢ`. -/
lemma linearPart_fderiv_component (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun x' : Fin n → ℝ => x' i •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x =
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
  have hf : HasFDerivAt (fun x' : Fin n → ℝ => x' i)
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) x := by
    change HasFDerivAt (⇑(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      (ContinuousLinearMap.proj i) x
    exact ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) (x := x)
  have hfc : HasFDerivAt (fun x' : Fin n → ℝ => x' i •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    hf.smul_const (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  exact hfc.fderiv

/-- The derivative of `x ↦ ∑ᵢ xᵢ • projᵢ` is `innerProductBilinear n`. -/
lemma linearPart_fderiv (n : ℕ) (x : Fin n → ℝ) :
    fderiv ℝ (fun x' : Fin n → ℝ =>
      ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x =
    innerProductBilinear n := by
  have h_each_diff : ∀ i : Fin n, DifferentiableAt ℝ
      (fun x' : Fin n → ℝ => x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    intro i
    exact (linearPart_differentiable n).differentiableAt
      |>.comp x (differentiable_id.differentiableAt)
      |> fun h => by simp only [Function.comp_def] at h ⊢; exact
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).differentiableAt).smul_const _
  have h_sum := fderiv_sum (u := Finset.univ) (fun i _ => h_each_diff i)
  have h_funs_eq : (∑ i : Fin n, (fun x' : Fin n → ℝ => x' i •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) =
      (fun x' => ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
    ext x' : 1
    simp only [Finset.sum_apply]
  rw [← h_funs_eq, h_sum]
  unfold innerProductBilinear
  apply Finset.sum_congr rfl
  intro i _
  exact linearPart_fderiv_component n i x

/-- `(ρ/σ²) • (0 - ρ • B) = (-ρ²/σ²) • B` for `B = innerProductBilinear n`. -/
lemma ouKernelDensity_L_func_fderiv_coeff_eq (n : ℕ) (t : ℝ) :
    (ouRho t / (ouSigma t)^2) • (0 - ouRho t • innerProductBilinear n) =
    (-(ouRho t)^2 / (ouSigma t)^2) • innerProductBilinear n := by
  ext u v
  simp only [smul_apply, sub_apply,
             zero_apply, neg_apply,
             zero_sub, smul_eq_mul]
  ring

/-- `L(x) = (ρ/σ²) • (∑ᵢ yᵢ • projᵢ - ρ • ∑ᵢ xᵢ • projᵢ)`. -/
lemma ouKernelDensity_L_func_sum_rewrite {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    (fun x' : Fin n → ℝ => (ouRho t / (ouSigma t)^2) •
      (∑ i : Fin n, (y i - ouRho t * x' i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) =
    (fun x' => (ouRho t / (ouSigma t)^2) •
      ((∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
       ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)))) := by
  funext x'
  congr 1
  have h1 : ∑ i : Fin n, (y i - ouRho t * x' i) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) =
      ∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) -
      ∑ i : Fin n, (ouRho t * x' i) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact sub_smul (M := (Fin n → ℝ) →L[ℝ] ℝ) (y i) (ouRho t * x' i) _
  have h2 : ∑ i : Fin n, (ouRho t * x' i) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) =
      ouRho t • ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, mul_comm (ouRho t) (x' i)]
  rw [h1, h2]

/-- `x ↦ ∑ᵢ yᵢ • projᵢ - ρ • ∑ᵢ xᵢ • projᵢ` is differentiable. -/
lemma ouKernelDensity_L_func_inner_differentiable {n : ℕ} (t : ℝ) (y : Fin n → ℝ) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x' =>
      (∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
      ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
  have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ =>
      ∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    differentiableAt_const _
  have h_lin_diff : DifferentiableAt ℝ (fun x' : Fin n → ℝ =>
      ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
    have h_eq : (fun x' : Fin n → ℝ =>
        ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) =
        ouRho t • (fun x' => ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
      funext x'; rfl
    rw [h_eq]
    exact (linearPart_differentiable n).differentiableAt.const_smul _
  exact h_const_diff.sub h_lin_diff

/-- The derivative of `x ↦ ∑ᵢ yᵢ • projᵢ - ρ • ∑ᵢ xᵢ • projᵢ` is
`0 - ρ • innerProductBilinear n`. -/
lemma ouKernelDensity_L_func_inner_fderiv {n : ℕ} (t : ℝ) (y : Fin n → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (fun x' =>
      (∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
      ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x =
    0 - ouRho t • innerProductBilinear n := by
  have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ =>
      ∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    differentiableAt_const _
  have h_lin_diff : DifferentiableAt ℝ (fun x' : Fin n → ℝ =>
      ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
    have h_eq : (fun x' : Fin n → ℝ =>
        ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) =
        ouRho t • (fun x' => ∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
      funext x'; rfl
    rw [h_eq]
    exact (linearPart_differentiable n).differentiableAt.const_smul _
  have hc : fderiv ℝ (fun _ : Fin n → ℝ =>
      ∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x = 0 := by
    have : (fun _ : Fin n → ℝ =>
        ∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) =
        Function.const _ (∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := rfl
    simp only [this, fderiv_const, Pi.zero_apply]
  have hl : fderiv ℝ (fun x' : Fin n → ℝ =>
      ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x =
      ouRho t • innerProductBilinear n := by
    have h_eq : (fun x' : Fin n → ℝ =>
        ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) =
        ouRho t • (fun x' => ∑ i : Fin n, x' i •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
      funext x'; rfl
    rw [h_eq, fderiv_const_smul (linearPart_differentiable n).differentiableAt, linearPart_fderiv]
  have h_eq_funs : (fun x' : Fin n → ℝ =>
      (∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
      ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) =
      (fun _ : Fin n → ℝ =>
        ∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
      (fun x' : Fin n → ℝ =>
        ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := rfl
  rw [h_eq_funs, fderiv_sub h_const_diff h_lin_diff, hc, hl]

/-- The derivative of `x ↦ ouKernelDensity_L_func t x y` is `(-ρ²/σ²) • innerProductBilinear n`. -/
lemma ouKernelDensity_L_func_fderiv_eq {n : ℕ} {t : ℝ} (x y : Fin n → ℝ) :
    fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x =
    (-(ouRho t)^2 / (ouSigma t)^2) • innerProductBilinear n := by
  unfold ouKernelDensity_L_func
  rw [ouKernelDensity_L_func_sum_rewrite t y]
  have h_outer_eq : (fun x' : Fin n → ℝ =>
      (ouRho t / (ouSigma t)^2) •
        ((∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
         ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)))) =
      (ouRho t / (ouSigma t)^2) • (fun x' =>
        (∑ i : Fin n, y i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) -
        ouRho t • (∑ i : Fin n, x' i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
    funext x'; rfl
  rw [h_outer_eq,
      fderiv_const_smul (ouKernelDensity_L_func_inner_differentiable t y x),
      ouKernelDensity_L_func_inner_fderiv t y x]
  exact ouKernelDensity_L_func_fderiv_coeff_eq n t

end Regularization

end
end Gaussian
