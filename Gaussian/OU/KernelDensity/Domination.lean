import Gaussian.OU.KernelDensity.SecondDeriv
import Gaussian.OU.KernelDensity.ThirdCurriedNorm
import Gaussian.OU.KernelDensity.ThirdDeriv
import Gaussian.OU.KernelDensity.PolynomialBounds
import Gaussian.OU.KernelDensity.ThirdDerivBounds

/-!
# Domination bounds for derivatives of the Ornstein–Uhlenbeck kernel

Bounds that justify differentiating `x ↦ ∫ g(y) K_t(x,y) dy` under the integral sign, for bounded
measurable `g` and `t > 0`, where `K_t = ouKernelDensity t` is the Ornstein–Uhlenbeck (OU)
kernel density:

* polynomial bounds `‖D^k_x K_t(x,y)‖ ≤ C (1 + ‖x‖^m)(1 + ‖y‖^m) K_t(x,y)` for `k ≤ 3`;
* the local comparison `K_t(x,y) ≤ A · ∏ᵢ exp(a|yᵢ|) · K_t(x₀,y)` for `x` in the unit ball
  around `x₀` (`ouKernelDensity_ball_domination`), with `A = ouKernelDomConst t x₀` and
  `a = ouKernelDomRate t`;
* the resulting integrable dominating functions for the first three derivatives of the
  integrand, measurability and differentiability of the integrands in `x`;
* integrability of `(1 + ‖y‖^m) K_t(x,y)` and the moment bound
  `integral_one_add_norm_rpow_mul_ouKernelDensity_le`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- For `t > 0` and `k ≤ 3`, `‖D^k_x K_t(x,y)‖ ≤ C (1 + ‖x‖^m)(1 + ‖y‖^m) K_t(x,y)` for some
`C > 0` and `m ≥ 0`. -/
lemma ouKernelDensity_iteratedFDeriv_poly_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    (k : ℕ) (hk : k ≤ 3) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x y : Fin n → ℝ, ‖iteratedFDeriv ℝ k (fun x' => ouKernelDensity t x' y) x‖ ≤
        C * (1 + ‖x‖^m) * (1 + ‖y‖^m) * ouKernelDensity t x y := by
  let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  have hC₁_pos : 0 < C₁ := ouKernelDensity_fderiv_const_ge_one.trans_lt' (by norm_num)
  interval_cases k
  · -- k = 0
    use 1, 0
    exact ⟨one_pos, le_refl 0, ouKernelDensity_iteratedFDeriv_zero_bound⟩
  · -- k = 1
    use C₁, 1
    exact ⟨hC₁_pos, by norm_num, ouKernelDensity_iteratedFDeriv_one_bound ht⟩
  · -- k = 2
    use 32 * C₁^2, 2
    exact ⟨by positivity, by norm_num, ouKernelDensity_iteratedFDeriv_two_bound ht⟩
  · -- k = 3
    use 256 * C₁^3, 3
    exact ⟨by positivity, by norm_num, ouKernelDensity_iteratedFDeriv_three_bound ht⟩

/-! ### Integrability and continuity for bounded functions -/

/-- The OU kernel density is integrable as a function of y. -/
lemma ouKernelDensity_integrable {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    Integrable (fun y => ouKernelDensity t x y) volume :=
  integrable_of_integral_eq_one (ouKernelDensity_integral_eq_one ht x)


/-- A bounded function times the OU kernel density is integrable. -/
lemma integrable_bdd_mul_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hM_pos : 0 ≤ M)
    (x : Fin n → ℝ) :
    Integrable (fun y => g y * ouKernelDensity t x y) volume := by
  -- |g(y) * K(x,y)| ≤ M * K(x,y), and M * K is integrable since K integrates to 1
  apply Integrable.mono ((ouKernelDensity_integrable ht x).const_mul M)
  · exact (hg_meas.mul (ouKernelDensity_measurable_snd t x)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |g y| * |ouKernelDensity t x y|
        ≤ M * |ouKernelDensity t x y| := by apply mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
      _ = |M| * |ouKernelDensity t x y| := by rw [abs_of_nonneg hM_pos]


/-- The constant `A = ∏ᵢ exp(ρ²(2|x₀ᵢ| + 1)/(2σ²))` in the comparison
`K_t(x,y) ≤ A · ∏ᵢ exp(a|yᵢ|) · K_t(x₀,y)` for `‖x - x₀‖ < 1` (`ouKernelDensity_ball_domination'`),
with `ρ = ouRho t`, `σ = ouSigma t`. -/
noncomputable def ouKernelDomConst {n : ℕ} (t : ℝ) (x₀ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1))

/-- The exponential rate `a = |ρ|/σ²` in the comparison `ouKernelDensity_ball_domination'`. -/
noncomputable def ouKernelDomRate (t : ℝ) : ℝ := |ouRho t| / (ouSigma t)^2

/-- The constant `C₁ = n(ρ + 1)/σ² + 1`, which for `t > 0` bounds the first derivative
of the kernel: `‖D_x K_t(x,y)‖ ≤ C₁ (1 + ‖x‖ + ‖y‖) K_t(x,y)`. -/
noncomputable def ouKernelDerivConst {n : ℕ} (t : ℝ) : ℝ :=
  (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1

lemma ouKernelDomConst_nonneg {n : ℕ} (t : ℝ) (x₀ : Fin n → ℝ) :
    0 ≤ ouKernelDomConst t x₀ :=
  Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)

lemma ouKernelDerivConst_nonneg {n : ℕ} (t : ℝ) : 0 ≤ ouKernelDerivConst (n := n) t := by
  unfold ouKernelDerivConst
  have := ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)
  linarith

/-- Local comparison of OU kernels: for `t > 0` and `‖x - x₀‖ < 1`,
`K_t(x,y) ≤ ∏ᵢ exp(ρ²(2|x₀ᵢ| + 1)/(2σ²)) · ∏ᵢ exp(|ρ||yᵢ|/σ²) · K_t(x₀,y)`. -/
lemma ouKernelDensity_ball_domination {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x₀ x y : Fin n → ℝ) (hx : x ∈ Metric.ball x₀ 1) :
    ouKernelDensity t x y ≤
      (∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1))) *
        (∏ i : Fin n, Real.exp ((|ouRho t| / (ouSigma t)^2) * |y i|)) *
          ouKernelDensity t x₀ y := by
  -- Coordinatewise domination for the 1D densities, then take products.
  classical
  have hσsq_pos : 0 < (ouSigma t)^2 := sq_pos_of_pos (ouSigma_pos ht)
  set ρ : ℝ := ouRho t
  set σsq : ℝ := (ouSigma t)^2
  have hσsq_ne : σsq ≠ 0 := ne_of_gt hσsq_pos
  have hx_le : ‖x - x₀‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have hx_coord : ∀ i : Fin n, |x i - x₀ i| ≤ 1 := by
    intro i
    -- `|x i - x₀ i| = ‖(x - x₀) i‖ ≤ ‖x - x₀‖ ≤ 1`.
    have h1 : |(x - x₀) i| ≤ ‖x - x₀‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (x - x₀) i)
    have h2 : ‖x - x₀‖ ≤ 1 := hx_le
    simpa [Pi.sub_apply] using (h1.trans h2)
  have hx_abs : ∀ i : Fin n, |x i| ≤ |x₀ i| + 1 := by
    intro i
    have : |x i| ≤ |x₀ i| + |x i - x₀ i| := by
      have := norm_add_le (x₀ i) (x i - x₀ i)
      simpa [Real.norm_eq_abs, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    exact this.trans (by gcongr; exact hx_coord i)
  have h1d :
      ∀ i : Fin n,
        gaussianDensity1D (ρ * x i) σsq (y i) ≤
          Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) *
            gaussianDensity1D (ρ * x₀ i) σsq (y i) := by
    intro i
    -- Rewrite as `φ(μ₁) = φ(μ₀) * exp(Δ)` and bound `exp(Δ)` by `exp(|Δ|)`.
    set μ₀ : ℝ := ρ * x₀ i
    set μ₁ : ℝ := ρ * x i
    have h_eq :
        gaussianDensity1D μ₁ σsq (y i) =
          gaussianDensity1D μ₀ σsq (y i) *
            Real.exp (((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)) := by
      unfold gaussianDensity1D
      have h_exp_eq :
          Real.exp (-(y i - μ₁)^2 / (2 * σsq)) =
            Real.exp (-(y i - μ₀)^2 / (2 * σsq)) *
            Real.exp (((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hσsq_ne]
        ring
      rw [h_exp_eq]
      ring
    have h_le :
        gaussianDensity1D μ₁ σsq (y i) ≤
          gaussianDensity1D μ₀ σsq (y i) *
            Real.exp |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)| := by
      rw [h_eq]
      have h_nonneg : 0 ≤ gaussianDensity1D μ₀ σsq (y i) := by
        unfold gaussianDensity1D
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      have : Real.exp (((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq))
          ≤ Real.exp |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)| := by
        exact Real.exp_le_exp.mpr (le_abs_self _)
      exact mul_le_mul_of_nonneg_left this h_nonneg
    have h_abs_exp :
        |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)|
          ≤ (|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1) := by
      have h_diff :
          ((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq) =
            ((μ₁ - μ₀) * (y i)) / σsq + (μ₀^2 - μ₁^2) / (2 * σsq) := by
        field_simp [hσsq_ne]
        ring
      have h_tri :
          |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)|
            ≤ |((μ₁ - μ₀) * (y i)) / σsq| + |(μ₀^2 - μ₁^2) / (2 * σsq)| := by
        set a : ℝ := ((μ₁ - μ₀) * (y i)) / σsq
        set b : ℝ := (μ₀^2 - μ₁^2) / (2 * σsq)
        have habs : |a + b| ≤ |a| + |b| := by
          simpa [Real.norm_eq_abs] using (norm_add_le a b)
        simpa [h_diff, a, b] using habs
      have hμ : |μ₁ - μ₀| ≤ |ρ| := by
        have : μ₁ - μ₀ = ρ * (x i - x₀ i) := by simp [μ₀, μ₁, sub_eq_add_neg, mul_add]
        have : |μ₁ - μ₀| = |ρ| * |x i - x₀ i| := by simp [this, abs_mul]
        calc |μ₁ - μ₀| = |ρ| * |x i - x₀ i| := this
          _ ≤ |ρ| * 1 := by gcongr; exact hx_coord i
          _ = |ρ| := by ring
      have hμ_sum : |μ₀| + |μ₁| ≤ |ρ| * (2 * |x₀ i| + 1) := by
        have h0 : |μ₀| = |ρ| * |x₀ i| := by simp [μ₀, abs_mul]
        have h1 : |μ₁| = |ρ| * |x i| := by simp [μ₁, abs_mul]
        calc |μ₀| + |μ₁|
            = |ρ| * |x₀ i| + |ρ| * |x i| := by simp [h0, h1]
        _ ≤ |ρ| * |x₀ i| + |ρ| * (|x₀ i| + 1) := by gcongr; exact hx_abs i
        _ = |ρ| * (2 * |x₀ i| + 1) := by ring
      have h_term1 :
          |((μ₁ - μ₀) * (y i)) / σsq| ≤ (|ρ| / σsq) * |y i| := by
        have : |(μ₁ - μ₀) * (y i)| ≤ |ρ| * |y i| := by
          simpa [abs_mul] using mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
        have hσsq_nonneg : 0 ≤ σsq := le_of_lt hσsq_pos
        calc |((μ₁ - μ₀) * (y i)) / σsq|
            = |(μ₁ - μ₀) * (y i)| / |σsq| := by simp [abs_div]
        _ = |(μ₁ - μ₀) * (y i)| / σsq := by simp [abs_of_nonneg hσsq_nonneg]
        _ ≤ (|ρ| * |y i|) / σsq := by gcongr
        _ = (|ρ| / σsq) * |y i| := by ring
      have h_term2 :
          |(μ₀^2 - μ₁^2) / (2 * σsq)| ≤ (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1) := by
        have hσsq_nonneg : 0 ≤ σsq := le_of_lt hσsq_pos
        have hsq :
            |μ₀^2 - μ₁^2| ≤ |μ₀ - μ₁| * (|μ₀| + |μ₁|) := by
          have hfact : μ₀^2 - μ₁^2 = (μ₀ - μ₁) * (μ₀ + μ₁) := by ring
          calc |μ₀^2 - μ₁^2|
              = |(μ₀ - μ₁) * (μ₀ + μ₁)| := by simp [hfact]
            _ = |μ₀ - μ₁| * |μ₀ + μ₁| := by simp [abs_mul]
            _ ≤ |μ₀ - μ₁| * (|μ₀| + |μ₁|) := by
                gcongr
                simpa [Real.norm_eq_abs] using (norm_add_le μ₀ μ₁)
        have hμ' : |μ₀ - μ₁| ≤ |ρ| := by
          simpa [abs_sub_comm] using hμ
        have : |μ₀^2 - μ₁^2| ≤ |ρ| * (|ρ| * (2 * |x₀ i| + 1)) := by
          calc |μ₀^2 - μ₁^2|
              ≤ |μ₀ - μ₁| * (|μ₀| + |μ₁|) := hsq
            _ ≤ |ρ| * (|μ₀| + |μ₁|) := by gcongr
            _ ≤ |ρ| * (|ρ| * (2 * |x₀ i| + 1)) := by gcongr
        have hden_pos : 0 < 2 * σsq := by nlinarith
        calc |(μ₀^2 - μ₁^2) / (2 * σsq)|
            = |μ₀^2 - μ₁^2| / |2 * σsq| := by simp [abs_div]
        _ = |μ₀^2 - μ₁^2| / (2 * σsq) := by simp [abs_of_pos hden_pos]
        _ ≤ (|ρ| * (|ρ| * (2 * |x₀ i| + 1))) / (2 * σsq) := by gcongr
        _ = (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1) := by ring
      have hsum :
          |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)|
            ≤ (|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1) := by
        have := h_tri
        exact le_trans this (add_le_add h_term1 h_term2)
      simpa [ρ, σsq] using hsum
    have hexp :
        Real.exp |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)|
          ≤ Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) := by
      exact Real.exp_le_exp.mpr h_abs_exp
    calc gaussianDensity1D μ₁ σsq (y i)
        ≤ gaussianDensity1D μ₀ σsq (y i) *
            Real.exp |((y i - μ₀)^2 - (y i - μ₁)^2) / (2 * σsq)| := h_le
      _ ≤ gaussianDensity1D μ₀ σsq (y i) *
            Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) := by
            refine mul_le_mul_of_nonneg_left hexp ?_
            unfold gaussianDensity1D
            exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) *
            gaussianDensity1D μ₀ σsq (y i) := by ring
  -- Multiply the coordinatewise bounds.
  have hprod :
      ouKernelDensity t x y ≤
        (∏ i : Fin n,
            Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) *
              gaussianDensity1D (ρ * x₀ i) σsq (y i)) := by
    unfold ouKernelDensity
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · -- nonnegativity
      unfold gaussianDensity1D
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    · -- the coordinatewise bound
      simpa [ρ, σsq, mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm, add_assoc] using
        (h1d i)
  -- Rearrange products: pull out the `y`-dependent exp factors and the `x₀`-dependent constant.
  have hsplit :
      (∏ i : Fin n,
          Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) *
            gaussianDensity1D (ρ * x₀ i) σsq (y i)) =
        (∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1))) *
          ouKernelDensity t x₀ y := by
    unfold ouKernelDensity
    simp [ρ, σsq, Finset.prod_mul_distrib, mul_comm]
  have hexp_split :
      (∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1))) =
        (∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i|)) *
          (∏ i : Fin n, Real.exp ((|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1))) := by
    simp [Real.exp_add, Finset.prod_mul_distrib, mul_comm]
  calc ouKernelDensity t x y
      ≤ (∏ i : Fin n,
          Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)) *
            gaussianDensity1D (ρ * x₀ i) σsq (y i)) := hprod
    _ = (∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i| + (|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1))) *
          ouKernelDensity t x₀ y := hsplit
    _ = ((∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i|)) *
          (∏ i : Fin n, Real.exp ((|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1)))) * ouKernelDensity t x₀ y := by
          let Y : ℝ := ∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i|)
          let B : ℝ := ∏ i : Fin n, Real.exp ((|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1))
          have hmul := congrArg (fun z => z * ouKernelDensity t x₀ y) hexp_split
          simpa [Y, B, mul_assoc] using hmul
    _ = (∏ i : Fin n, Real.exp ((|ρ|^2 / (2 * σsq)) * (2 * |x₀ i| + 1))) *
          (∏ i : Fin n, Real.exp ((|ρ| / σsq) * |y i|)) * ouKernelDensity t x₀ y := by
          ac_rfl
    _ = (∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1))) *
          (∏ i : Fin n, Real.exp ((|ouRho t| / (ouSigma t)^2) * |y i|)) * ouKernelDensity t x₀ y := by
          simp [ρ, σsq]

/-- `ouKernelDensity_ball_domination` written with `ouKernelDomConst` and `ouKernelDomRate`. -/
lemma ouKernelDensity_ball_domination' {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x₀ x y : Fin n → ℝ) (hx : x ∈ Metric.ball x₀ 1) :
    ouKernelDensity t x y ≤
      ouKernelDomConst t x₀ * (∏ i : Fin n, Real.exp (ouKernelDomRate t * |y i|)) *
        ouKernelDensity t x₀ y := by
  simpa [ouKernelDomConst, ouKernelDomRate, mul_assoc] using
    ouKernelDensity_ball_domination ht x₀ x y hx

/-- For `‖x - x₀‖ < 1`, `(1 + ‖x‖ + ‖y‖)² ≤ (2 + ‖x₀‖)² ∏ᵢ exp(2|yᵢ|)`. -/
lemma norm_poly_sq_le_prod_exp_bound {n : ℕ} {x₀ x y : Fin n → ℝ}
    (hx : x ∈ Metric.ball x₀ 1) :
    (1 + ‖x‖ + ‖y‖)^2 ≤ (1 + ‖x₀‖ + 1)^2 * (∏ i : Fin n, Real.exp (2 * |y i|)) :=
  norm_poly_pow_le_prod_exp_bound hx 2

/-- For `‖x - x₀‖ < 1`, `(1 + ‖x‖ + ‖y‖)³ ≤ (2 + ‖x₀‖)³ ∏ᵢ exp(3|yᵢ|)`. -/
lemma norm_poly_cube_le_prod_exp_bound {n : ℕ} {x₀ x y : Fin n → ℝ}
    (hx : x ∈ Metric.ball x₀ 1) :
    (1 + ‖x‖ + ‖y‖)^3 ≤ (1 + ‖x₀‖ + 1)^3 * (∏ i : Fin n, Real.exp (3 * |y i|)) :=
  norm_poly_pow_le_prod_exp_bound hx 3

/-! ### Integrability against the kernel -/

lemma ouKernelDensity_eq_prod_gaussianPDFReal {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    ouKernelDensity t x y =
      ∏ i : Fin n, gaussianPDFReal (ouRho t * x i) ⟨(ouSigma t)^2, sq_nonneg _⟩ (y i) := by
  unfold ouKernelDensity
  apply Finset.prod_congr rfl
  intro i _
  -- Match the 1D density with mathlib's `gaussianPDFReal`.
  simpa using
    gaussianDensity1D_eq_gaussianPDFReal (ouRho t * x i) (sq_pos_of_pos (ouSigma_pos ht)) (y i)

/-- For `t > 0` and any `c`, `y ↦ ∏ᵢ exp(c|yᵢ|) · K_t(x,y)` is Lebesgue integrable. -/
lemma integrable_prod_exp_mul_abs_mul_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    (c : ℝ) (x : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ =>
        (∏ i : Fin n, Real.exp (c * |y i|)) * ouKernelDensity t x y) volume := by
  -- Reduce to integrability under the product Gaussian measure, then convert back to Lebesgue.
  let ρ := ouRho t
  let σ := ouSigma t
  have hσ_pos : 0 < σ := ouSigma_pos ht
  let v : NNReal := ⟨σ^2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro hv0
    have hσsq : (σ : ℝ)^2 = 0 := by
      exact congrArg NNReal.toReal hv0
    have hσ0 : (σ : ℝ) = 0 := by nlinarith
    exact (ne_of_gt hσ_pos) hσ0
  let μ : Fin n → ℝ := fun i => ρ * x i
  let : ∀ i : Fin n, SigmaFinite (gaussianReal (μ i) v) := fun _ => inferInstance
  have hg_meas : Measurable (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (c * |y i|)) := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_exp.comp ((measurable_const.mul (measurable_abs.comp (measurable_pi_apply i)))))
  have hg_int :
      Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, (fun z : ℝ => Real.exp (c * |z|)) (y i))
        (Measure.pi (fun i => gaussianReal (μ i) v)) := by
    refine (MeasureTheory.Integrable.fintype_prod (ι := Fin n) (E := ℝ)
      (μ := fun i : Fin n => gaussianReal (μ i) v)
      (f := fun (_ : Fin n) (z : ℝ) => Real.exp (c * |z|)) ?_)
    intro i
    simpa using integrable_exp_mul_abs_gaussianReal (μ := μ i) (v := v) c
  have h_mul_density :=
      integrable_mul_density_of_integrable_pi_gaussianReal (μ := μ) (v := v) hv
        (g := fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (c * |y i|)) hg_meas hg_int
  have h_dens :
      (fun y : Fin n → ℝ =>
          (∏ i : Fin n, Real.exp (c * |y i|)) * ∏ i : Fin n, gaussianPDFReal (μ i) v (y i)) =
        fun y : Fin n → ℝ => (∏ i : Fin n, Real.exp (c * |y i|)) * ouKernelDensity t x y := by
    funext y
    have hK :
        (∏ i : Fin n, gaussianPDFReal (μ i) v (y i)) = ouKernelDensity t x y := by
      simpa [μ, v, ρ, σ] using (ouKernelDensity_eq_prod_gaussianPDFReal (n := n) ht x y).symm
    simp [hK]
  simpa [h_dens, mul_assoc] using h_mul_density

/-- For `t > 0` and bounded measurable `g`, `y ↦ g(y) • D_x K_t(x,y)` is integrable: the
derivative is `K_t(x,y)` times a linear functional of norm at most `C₁(1 + ‖x‖ + ‖y‖)`. -/
lemma integrable_bdd_smul_fderiv_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hM_pos : 0 ≤ M)
    (x : Fin n → ℝ) :
    Integrable (fun y => g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x) volume := by
  -- `‖g y • D_x K‖ ≤ M C₁ (1 + ‖y‖ + ‖x‖) K(x,y)`
  -- and `1 + ‖y‖ + ‖x‖ ≤ (2 + ‖x‖) ∏ᵢ exp(|yᵢ|)`, which is integrable against `K`
  let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  have h_meas : AEStronglyMeasurable
      (fun y => g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x) volume := by
    have h_eq : ∀ y, fderiv ℝ (fun x' => ouKernelDensity t x' y) x =
        ouKernelDensity t x y • ((ouRho t / (ouSigma t)^2) •
          (∑ i : Fin n, (y i - ouRho t * x i) •
            (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := fun y =>
      ouKernelDensity_fderiv_eq ht x y
    simp_rw [h_eq]
    have hK_meas : Measurable (fun y => ouKernelDensity t x y) :=
      ouKernelDensity_measurable_snd t x
    have hL_cont : Continuous (fun (y : Fin n → ℝ) => (ouRho t / (ouSigma t)^2) •
        (∑ i : Fin n, (y i - ouRho t * x i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
      change Continuous ((fun _ : Fin n → ℝ => ouRho t / (ouSigma t)^2) •
        fun y : Fin n → ℝ => ∑ i, (y i - ouRho t * x i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      apply continuous_const.smul
      apply continuous_finsetSum
      intro i _
      change Continuous ((fun y : Fin n → ℝ => y i - ouRho t * x i) •
        fun _ : Fin n → ℝ => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      apply Continuous.smul
      exact (continuous_apply i).sub continuous_const
      exact continuous_const
    exact hg_meas.aestronglyMeasurable.smul
      (hK_meas.aestronglyMeasurable.smul hL_cont.aestronglyMeasurable)
  -- Bound: use (1 + ‖y‖ + ‖x‖) ≤ (2 + ‖x‖) * (1 + ‖y‖) ≤ (2 + ‖x‖) * ∏ exp(|yᵢ|)
  have h_bound : ∀ y, ‖g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
      M * C₁ * (2 + ‖x‖) * (∏ i : Fin n, Real.exp (1 * |y i|)) * ouKernelDensity t x y := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    have h_poly_bound : 1 + ‖y‖ + ‖x‖ ≤ (2 + ‖x‖) * (∏ i, Real.exp (1 * |y i|)) := by
      have h1 : 1 + ‖y‖ + ‖x‖ ≤ (2 + ‖x‖) * (1 + ‖y‖) := by nlinarith [norm_nonneg x, norm_nonneg y]
      have h2 : 1 + ‖y‖ ≤ ∏ i, Real.exp (1 * |y i|) := one_add_norm_le_prod_exp_abs y
      calc 1 + ‖y‖ + ‖x‖ ≤ (2 + ‖x‖) * (1 + ‖y‖) := h1
        _ ≤ (2 + ‖x‖) * (∏ i, Real.exp (1 * |y i|)) := by
            apply mul_le_mul_of_nonneg_left h2; linarith [norm_nonneg x]
    calc |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖
        ≤ M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := by
          apply mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
      _ ≤ M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) := by
          apply mul_le_mul_of_nonneg_left _ hM_pos
          exact ouKernelDensity_fderiv_norm_bound ht x y
      _ ≤ M * (C₁ * ouKernelDensity t x y * ((2 + ‖x‖) * (∏ i, Real.exp (1 * |y i|)))) := by
          apply mul_le_mul_of_nonneg_left _ hM_pos
          apply mul_le_mul_of_nonneg_left h_poly_bound
          exact mul_nonneg (ouKernelDerivConst_nonneg t) (ouKernelDensity_nonneg t x y)
      _ = M * C₁ * (2 + ‖x‖) * (∏ i, Real.exp (1 * |y i|)) * ouKernelDensity t x y := by ring
  have h_int : Integrable (fun y => (∏ i : Fin n, Real.exp (1 * |y i|)) * ouKernelDensity t x y)
      volume := integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht 1 x
  have h_bound' : ∀ y, ‖g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
      ‖M * C₁ * (2 + ‖x‖) * ((∏ i : Fin n, Real.exp (1 * |y i|)) * ouKernelDensity t x y)‖ := by
    intro y
    have hbd := h_bound y
    have h_nonneg : 0 ≤ M * C₁ * (2 + ‖x‖) * ((∏ i, Real.exp (1 * |y i|)) * ouKernelDensity t x y) := by
      apply mul_nonneg _ (mul_nonneg (prod_exp_abs_nonneg 1 y) (ouKernelDensity_nonneg t x y))
      apply mul_nonneg _ (by linarith [norm_nonneg x])
      exact mul_nonneg hM_pos (ouKernelDerivConst_nonneg t)
    rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
    calc ‖g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖
        ≤ M * C₁ * (2 + ‖x‖) * (∏ i, Real.exp (1 * |y i|)) * ouKernelDensity t x y := hbd
      _ = M * C₁ * (2 + ‖x‖) * ((∏ i, Real.exp (1 * |y i|)) * ouKernelDensity t x y) := by
          ring
  exact (h_int.const_mul (M * C₁ * (2 + ‖x‖))).mono h_meas (ae_of_all _ h_bound')

/-- For `t > 0`, `y ↦ D²_x K_t(x,y)` is measurable, by `measurable_fderiv_with_param` applied to
the jointly continuous first derivative. -/
lemma measurable_fderiv_fderiv_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ =>
      fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) := by
  let fd : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun y x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x'
  have hfd_cont : Continuous fd.uncurry := by
    change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2)
    exact ouKernelDensity_fderiv_continuous_uncurry (n := n) ht
  have hmeas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ (fd p.1) p.2) :=
    measurable_fderiv_with_param (𝕜 := ℝ) (f := fd) hfd_cont
  simpa [fd, Function.comp_def] using (hmeas.comp (measurable_id.prodMk measurable_const))

/-- For `t > 0`, `y ↦ D³_x K_t(x,y)` is measurable, by `measurable_fderiv_with_param` applied to
the jointly continuous second derivative. -/
lemma measurable_fderiv_fderiv_fderiv_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ =>
      fderiv ℝ (fun x' =>
        fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x) := by
  let fd2 :
      (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    fun y x' =>
      fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x'
  have hfd2_cont : Continuous fd2.uncurry := by
    change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fderiv ℝ fun x' => ouKernelDensity t x' p.1) p.2)
    exact ouKernelDensity_fderiv_fderiv_continuous_uncurry (n := n) (t := t) ht
  have hmeas :
      Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ (fd2 p.1) p.2) :=
    measurable_fderiv_with_param (𝕜 := ℝ) (f := fd2) hfd2_cont
  simpa [fd2, Function.comp_def] using (hmeas.comp (measurable_id.prodMk measurable_const))

/-- Domination of the second-derivative integrand: for `t > 0`, `|g| ≤ M` and `‖x - x₀‖ < 1`,
`|g y| · ‖D²_x K_t(x,y)‖ ≤ 2M C₁² (2 + ‖x₀‖)² A ∏ᵢ exp((a + 2)|yᵢ|) K_t(x₀,y)`,
with `A = ouKernelDomConst t x₀` and `a = ouKernelDomRate t`.

The bound combines
- ‖D²K(x,y)‖ ≤ 2 C₁² (1+‖x‖+‖y‖)² K(x,y),
- K(x,y) ≤ A ∏ᵢ exp(a|yᵢ|) K(x₀,y) (`ouKernelDensity_ball_domination'`),
- (1+‖x‖+‖y‖)² ≤ (2+‖x₀‖)² ∏ᵢ exp(2|yᵢ|) (`norm_poly_sq_le_prod_exp_bound`). -/
lemma fderiv_fderiv_domination_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    {x₀ x y : Fin n → ℝ} (hx : x ∈ Metric.ball x₀ 1) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    let a := ouKernelDomRate t  -- |ρ|/σ²
    let A := ouKernelDomConst t x₀
    |g y| * ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ ≤
      M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A *
        (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y := by
  intro C₁ a A
  -- Step 1: |g y| ≤ M
  have hgy : |g y| ≤ M := hM y
  -- Step 2: ‖D²K(x,y)‖ ≤ 2 * C₁² * (1+‖x‖+‖y‖)² * K(x,y)
  have hK_nonneg : 0 ≤ ouKernelDensity t x y := ouKernelDensity_nonneg t x y
  have hL_func := ouKernelDensity_L_func_norm_bound ht x y
  have hC₁_ge_one := ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by norm_num) hC₁_ge_one
  have h_C1_absorb : C₁ ≤ C₁^2 * (1 + ‖x‖ + ‖y‖)^2 :=
    const_le_sq_mul_poly_sq hC₁_ge_one (norm_nonneg x) (norm_nonneg y)
  have hD2_bound : ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ ≤
      2 * C₁^2 * (1 + ‖x‖ + ‖y‖)^2 * ouKernelDensity t x y := by
    have hL_bound : ‖ouKernelDensity_L_func t x y‖ ≤ C₁ * (1 + ‖x‖ + ‖y‖) := hL_func
    have hL2 : ‖ouKernelDensity_L_func t x y‖^2 ≤ C₁^2 * (1+‖x‖+‖y‖)^2 := by
      have hsq := sq_le_sq' (by linarith [norm_nonneg (ouKernelDensity_L_func t x y)]) hL_bound
      calc ‖ouKernelDensity_L_func t x y‖^2 ≤ (C₁ * (1 + ‖x‖ + ‖y‖))^2 := hsq
        _ = C₁^2 * (1+‖x‖+‖y‖)^2 := by ring
    have hn_bound : n * (ouRho t)^2 / (ouSigma t)^2 ≤ C₁ := by
      have hσ := ouSigma_pos ht
      have : (n : ℝ) * (ouRho t)^2 / (ouSigma t)^2 ≤ n * (ouRho t + 1) / (ouSigma t)^2 := by
        apply div_le_div_of_nonneg_right _ (le_of_lt (sq_pos_of_pos hσ))
        have hρ := le_of_lt (ouRho_pos t)
        have hρ_lt_one := ouRho_lt_one t ht
        have hρ_le_1 : ouRho t ≤ 1 := le_of_lt hρ_lt_one
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        -- ρ < 1 and ρ > 0 implies ρ² ≤ ρ ≤ ρ + 1
        have hρ2 : (ouRho t)^2 ≤ ouRho t + 1 := ouRho_sq_le_add_one ht
        exact mul_le_mul_of_nonneg_left hρ2 hn_nonneg
      linarith
    calc ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖
        ≤ ouKernelDensity t x y * (‖ouKernelDensity_L_func t x y‖^2 + n * (ouRho t)^2 / (ouSigma t)^2) := by
          exact ouKernelDensity_fderiv_fderiv_norm_bound ht x y
      _ ≤ ouKernelDensity t x y * (C₁^2 * (1+‖x‖+‖y‖)^2 + C₁) := by
          apply mul_le_mul_of_nonneg_left _ hK_nonneg
          linarith [hL2, hn_bound]
      _ ≤ ouKernelDensity t x y * (2 * C₁^2 * (1+‖x‖+‖y‖)^2) := by
          apply mul_le_mul_of_nonneg_left _ hK_nonneg
          linarith [h_C1_absorb]
      _ = 2 * C₁^2 * (1+‖x‖+‖y‖)^2 * ouKernelDensity t x y := by ring
  -- Step 3: K(x,y) ≤ A * exp(a*|y|) * K(x₀,y) for x in ball
  have hK_dom := ouKernelDensity_ball_domination' ht x₀ x y hx
  -- Step 4: (1+‖x‖+‖y‖)² ≤ (1+‖x₀‖+1)² * exp(2*|y|)
  have hpoly := norm_poly_sq_le_prod_exp_bound (y := y) hx
  have hA_nonneg : 0 ≤ A := ouKernelDomConst_nonneg t x₀
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, Real.exp ((a + 2) * |y i|) :=
    Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hK0_nonneg : 0 ≤ ouKernelDensity t x₀ y := ouKernelDensity_nonneg t x₀ y
  calc |g y| * ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖
      ≤ M * ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x‖ := by
        gcongr
    _ ≤ M * (2 * C₁^2 * (1+‖x‖+‖y‖)^2 * ouKernelDensity t x y) := by
        gcongr
    _ ≤ M * (2 * C₁^2 * ((1+‖x₀‖+1)^2 * (∏ i, Real.exp (2 * |y i|))) * ouKernelDensity t x y) := by
        gcongr
    _ ≤ M * (2 * C₁^2 * ((1+‖x₀‖+1)^2 * (∏ i, Real.exp (2 * |y i|))) *
          (A * (∏ i, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y)) := by
        gcongr
    _ = M * 2 * C₁^2 * (1+‖x₀‖+1)^2 * A *
          ((∏ i, Real.exp (2 * |y i|)) * (∏ i, Real.exp (a * |y i|))) * ouKernelDensity t x₀ y := by
        ring
    _ = M * 2 * C₁^2 * (1+‖x₀‖+1)^2 * A *
          (∏ i, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y := by
        congr 2; rw [prod_exp_abs_mul 2 a y, add_comm]

/-- The bound of `fderiv_fderiv_domination_bound`, in the form needed for continuity of the
second-derivative integral: for `x` near `x₀` and all `y`,
`‖g y • D²_x K_t(x,y)‖ ≤ 2M C₁² (2 + ‖x₀‖)² A ∏ᵢ exp((a + 2)|yᵢ|) K_t(x₀,y)`. -/
lemma continuity_domination_bound_C2 {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    (x₀ : Fin n → ℝ) :
    let a := ouKernelDomRate t
    let A := ouKernelDomConst t x₀
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ∀ᶠ x in 𝓝 x₀, ∀ y,
      ‖g y • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x‖ ≤
        M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A *
            (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y := by
  intro a A C₁
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  intro y
  let D2K := fderiv ℝ (fderiv ℝ (fun x'' : Fin n → ℝ => ouKernelDensity t x'' y)) x
  have h_smul_le : ‖g y • D2K‖ ≤ |g y| * ‖D2K‖ := by
    calc ‖g y • D2K‖ ≤ ‖g y‖ * ‖D2K‖ := ContinuousLinearMap.opNorm_smul_le (g y) D2K
      _ = |g y| * ‖D2K‖ := by rw [Real.norm_eq_abs]
  calc ‖g y • D2K‖
      ≤ |g y| * ‖D2K‖ := h_smul_le
    _ ≤ (M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A *
          (∏ i, Real.exp ((a + 2) * |y i|))) * ouKernelDensity t x₀ y :=
        fderiv_fderiv_domination_bound ht M hM hM_nonneg hx

set_option maxSynthPendingDepth 2 in
/-- For `t > 0` and bounded measurable `g`, `y ↦ g(y) • D²_x K_t(x,y)` is integrable. -/
lemma integrable_bdd_smul_fderiv_fderiv_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    (x : Fin n → ℝ) :
    Integrable (fun y =>
      g y • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) volume := by
  classical
  have hx : x ∈ Metric.ball x 1 := by simp
  have h_meas :
      AEStronglyMeasurable
          (fun y =>
            g y • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) volume := by
    exact (hg_meas.aestronglyMeasurable.smul
      (measurable_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht x).aestronglyMeasurable)
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let a : ℝ := ouKernelDomRate t
  let A : ℝ := ouKernelDomConst t x
  have h_bound :
      ∀ y,
        ‖g y • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x‖ ≤
          M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A *
              (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y := by
    intro y
    have h0 :
        |g y| * ‖fderiv ℝ (fderiv ℝ (fun x'' : Fin n → ℝ => ouKernelDensity t x'' y)) x‖ ≤
          M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A *
              (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y := by
      simpa [C₁, a, A] using
        (fderiv_fderiv_domination_bound (n := n) (t := t) ht M hM hM_nonneg (x₀ := x) (x := x) (y := y) hx)
    have h_norm_eq : ‖g y • fderiv ℝ (fderiv ℝ (fun x'' : Fin n → ℝ => ouKernelDensity t x'' y)) x‖ =
        |g y| * ‖fderiv ℝ (fderiv ℝ (fun x'' : Fin n → ℝ => ouKernelDensity t x'' y)) x‖ := by
      rw [norm_smul_clm2]
    rw [h_norm_eq]
    exact h0
  have h_int_base :
      Integrable (fun y : Fin n → ℝ =>
        (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y) volume :=
    integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 2) x
  have h_int :
      Integrable (fun y : Fin n → ℝ =>
        (M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A) *
          ((∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y)) volume :=
    h_int_base.const_mul (M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A)
  -- Pass to the metric topology (`clm2_topologicalSpace_eq` is `rfl`)
  have h_meas' : @AEStronglyMeasurable _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _
      (fun y => g y • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) volume :=
    aestronglyMeasurable_clm2_convert h_meas
  refine h_int.mono h_meas' (ae_of_all _ (fun y => ?_))
  have hbound := h_bound y
  have hA_nonneg : 0 ≤ A := ouKernelDomConst_nonneg t x
  have hK_nonneg : 0 ≤ ouKernelDensity t x y := ouKernelDensity_nonneg t x y
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, Real.exp ((a + 2) * |y i|) :=
    Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hC₁_sq_nonneg : 0 ≤ C₁^2 := sq_nonneg _
  have h_one_norm_nonneg : 0 ≤ (1 + ‖x‖ + 1)^2 := sq_nonneg _
  have hfull_nonneg : 0 ≤ M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A *
      ((∏ i, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y) := by
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg
    exact hM_nonneg
    linarith
    exact hC₁_sq_nonneg
    exact h_one_norm_nonneg
    exact hA_nonneg
    exact mul_nonneg hprod_nonneg hK_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hfull_nonneg]
  calc ‖g y • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x‖
      ≤ (M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A * ∏ i, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y := hbound
    _ = M * 2 * C₁^2 * (1 + ‖x‖ + 1)^2 * A * ((∏ i, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x y) := by ring

set_option maxHeartbeats 400000 in
/-- For `t > 0` and `‖x - x₀‖ < 1`,
`‖D³_x K_t(x,y)‖ ≤ 4 C₁³ (2 + ‖x₀‖)³ A ∏ᵢ exp((a + 3)|yᵢ|) K_t(x₀,y)`. -/
lemma third_fderiv_kernel_domination_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x₀ x y : Fin n → ℝ} (hx : x ∈ Metric.ball x₀ 1) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    let a := ouKernelDomRate t
    let A := ouKernelDomConst t x₀
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ ≤
      4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
        (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
  intro C₁ a A
  have hKdom := ouKernelDensity_ball_domination' (n := n) (t := t) ht x₀ x y hx
  have hpoly :
      (1 + ‖x‖ + ‖y‖)^3 ≤ (1 + ‖x₀‖ + 1)^3 * (∏ i : Fin n, Real.exp (3 * |y i|)) :=
    norm_poly_cube_le_prod_exp_bound (x₀ := x₀) (x := x) (y := y) hx
  have hD3 :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ ≤
        4 * C₁^3 * (1 + ‖x‖ + ‖y‖)^3 * ouKernelDensity t x y := by
    simpa [C₁] using
      ouKernelDensity_fderiv_fderiv_fderiv_norm_bound (n := n) (t := t) ht x y
  calc
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖
        ≤ 4 * C₁^3 * (1 + ‖x‖ + ‖y‖)^3 * ouKernelDensity t x y := hD3
    _ ≤ 4 * C₁^3 * ((1 + ‖x₀‖ + 1)^3 * (∏ i : Fin n, Real.exp (3 * |y i|))) *
          ouKernelDensity t x y := by
      have hK_nonneg : 0 ≤ ouKernelDensity t x y := ouKernelDensity_nonneg t x y
      have hC₁_nonneg : 0 ≤ C₁ := by
        dsimp [C₁]
        nlinarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
      gcongr
    _ ≤ 4 * C₁^3 * ((1 + ‖x₀‖ + 1)^3 * (∏ i : Fin n, Real.exp (3 * |y i|))) *
          (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) := by
      have hC₁_nonneg : 0 ≤ C₁ := by
        dsimp [C₁]
        nlinarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
      have hprod_nonneg : 0 ≤ ∏ i : Fin n, Real.exp (3 * |y i|) :=
        Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
      gcongr
    _ = 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          ((∏ i : Fin n, Real.exp (3 * |y i|)) * (∏ i : Fin n, Real.exp (a * |y i|))) *
            ouKernelDensity t x₀ y := by
      ring
    _ = 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
      congr 2
      rw [prod_exp_abs_mul 3 a y, add_comm]

/-- Domination of the third-derivative integrand: for `t > 0`, `|g| ≤ M` and `‖x - x₀‖ < 1`,
`|g y| · ‖D³_x K_t(x,y)‖ ≤ 4M C₁³ (2 + ‖x₀‖)³ A ∏ᵢ exp((a + 3)|yᵢ|) K_t(x₀,y)`. -/
lemma fderiv_fderiv_fderiv_domination_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    {x₀ x y : Fin n → ℝ} (hx : x ∈ Metric.ball x₀ 1) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    let a := ouKernelDomRate t
    let A := ouKernelDomConst t x₀
    |g y| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ ≤
      M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
        (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
  intro C₁ a A
  have hgy : |g y| ≤ M := hM y
  have hD3 :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ ≤
        4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
    simpa [C₁, a, A] using
      third_fderiv_kernel_domination_bound (n := n) (t := t) ht (x₀ := x₀) (x := x) (y := y) hx
  calc |g y| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖
      ≤ M * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ := by
          gcongr
    _ ≤ M * (4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y) := by
      gcongr
    _ = M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
      ring

set_option maxSynthPendingDepth 2 in
set_option maxHeartbeats 400000 in
/-- The bound of `fderiv_fderiv_fderiv_domination_bound` for `x` near `x₀` and all `y`, in the form
`‖g y • D³_x K_t(x,y)‖ ≤ …` needed for continuity of the third-derivative integral. -/
lemma continuity_domination_bound_C3 {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    (x₀ : Fin n → ℝ) :
    let a := ouKernelDomRate t
    let A := ouKernelDomConst t x₀
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ∀ᶠ x in 𝓝 x₀, ∀ y,
      ‖g y • fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x‖ ≤
        M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
  intro a A C₁
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  intro y
  let D3K :=
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x
  have h_smul_le : ‖g y • D3K‖ ≤ |g y| * ‖D3K‖ := by
    calc ‖g y • D3K‖ ≤ ‖g y‖ * ‖D3K‖ := ContinuousLinearMap.opNorm_smul_le (g y) D3K
      _ = |g y| * ‖D3K‖ := by rw [Real.norm_eq_abs]
  calc ‖g y • D3K‖
      ≤ |g y| * ‖D3K‖ := h_smul_le
    _ ≤ (M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
          (∏ i, Real.exp ((a + 3) * |y i|))) * ouKernelDensity t x₀ y := by
        simpa [D3K, C₁, a, A, mul_assoc] using
          fderiv_fderiv_fderiv_domination_bound (n := n) (t := t) ht M hM hM_nonneg (x₀ := x₀) (x := x) (y := y) hx

/-- For a.e. `y`, `x ↦ g y • D_x K_t(x,y)` is differentiable at every `x` in the unit ball around
`x₀`, since `K_t(·, y)` is `C^∞`. -/
lemma fderiv_ouKernelDensity_differentiable_smul {n : ℕ} {t : ℝ}
    (g : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun x' => g y • fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x')
        (g y • fderiv ℝ (fderiv ℝ (fun x'' => ouKernelDensity t x'' y)) x) x := by
  refine ae_of_all _ (fun y => ?_)
  intro x _hx
  have hK_smooth : ContDiff ℝ ⊤ (fun x' => ouKernelDensity t x' y) :=
    ouKernelDensity_contDiff_fst y
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ (fun x' => ouKernelDensity t x' y)) :=
    hK_smooth.fderiv_right (m := 1) (by
      simp)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x :=
    hfderiv_c1.differentiable (by norm_num) x
  exact hfderiv_diff.hasFDerivAt.const_smul (g y)

set_option maxSynthPendingDepth 2 in
/-- For a.e. `y`, `x ↦ g y • D²_x K_t(x,y)` is differentiable at every `x` in the unit ball around
`x₀`. -/
lemma fderiv_fderiv_ouKernelDensity_differentiable_smul {n : ℕ} {t : ℝ}
    (g : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun x' =>
          g y • fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x')
        (g y • fderiv ℝ (fun x' =>
          fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x) x := by
  refine ae_of_all _ (fun y => ?_)
  intro x _hx
  have hK_smooth : ContDiff ℝ ⊤ (fun x' => ouKernelDensity t x' y) :=
    ouKernelDensity_contDiff_fst (n := n) (t := t) y
  have hD2_c1 :
      ContDiff ℝ 1 (fun x : Fin n → ℝ =>
        fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) := by
    -- D²K is the fderiv of a C² map, so it is C¹.
    have h1 : ContDiff ℝ 3 (fun x : Fin n → ℝ => ouKernelDensity t x y) :=
      hK_smooth.of_le (withTop_enat_nat_le_top 3)
    have h2 : ContDiff ℝ 2 (fderiv ℝ (fun x : Fin n → ℝ => ouKernelDensity t x y)) :=
      h1.fderiv_right (m := 2) (by norm_num)
    exact h2.fderiv_right (m := 1) (by norm_num)
  have hD2_diff : DifferentiableAt ℝ (fun x : Fin n → ℝ =>
        fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) x :=
    hD2_c1.differentiable (by norm_num) x
  exact (hD2_diff.hasFDerivAt).const_smul (g y)

/-- `‖ρx + σz‖ ≤ ‖x‖ + ‖z‖` for `t > 0`; `ouAffineMap (ouRho t) (ouSigma t) x` is `ouPath t x`,
so this is `ouPath_norm_le_of_nonneg`. -/
lemma ouAffineMap_norm_le {n : ℕ} {t : ℝ} (ht : 0 < t) (x z : Fin n → ℝ) :
    ‖ouAffineMap (ouRho t) (ouSigma t) x z‖ ≤ ‖x‖ + ‖z‖ := by
  have h_eq : ouAffineMap (ouRho t) (ouSigma t) x z = ouPath (n := n) t x z := by
    ext i
    simp only [ouAffineMap, ouPath]
  rw [h_eq]
  exact ouPath_norm_le_of_nonneg (le_of_lt ht) x z

/-- For `t > 0` and `m ≥ 0`, `y ↦ (1 + ‖y‖^m) K_t(x,y)` is Lebesgue integrable.

The constant part integrates to `1`. For `‖y‖^m`,
`integrable_comp_ouPath_of_polynomial_growth` gives integrability of `‖ouPath t x z‖^m` under
`γⁿ`; the affine pushforward `pi_gaussianReal_map_ouAffine` transfers it to `∏ᵢ N(ρxᵢ, σ²)`, and
`integrable_withDensity_iff_integrable_smul'` converts it to integrability of `‖y‖^m K_t(x,y)`
against Lebesgue measure. -/
lemma integrable_poly_mul_ouKernelDensity {n : ℕ} {t : ℝ} (ht : 0 < t)
    {m : ℝ} (hm : 0 ≤ m) (x : Fin n → ℝ) :
    Integrable (fun y => (1 + ‖y‖^m) * ouKernelDensity t x y) volume := by
  -- Split: (1 + ‖y‖^m) * K = 1 * K + ‖y‖^m * K
  have h_eq : (fun y => (1 + ‖y‖^m) * ouKernelDensity t x y) =
      (fun y => 1 * ouKernelDensity t x y + ‖y‖^m * ouKernelDensity t x y) := by
    ext y; ring
  rw [h_eq]
  apply Integrable.add
  · -- `K(x, ·)` is integrable since it integrates to 1
    simp only [one_mul]
    exact ouKernelDensity_integrable ht x
  · -- `‖y‖^m K(x,y)` is integrable by Gaussian moment bounds
    have h_meas : AEStronglyMeasurable (fun y : Fin n → ℝ => ‖y‖ ^ m * ouKernelDensity t x y)
        volume := by
      apply AEStronglyMeasurable.mul
      · exact (continuous_norm.rpow_const (fun _ => Or.inr hm)).measurable.aestronglyMeasurable
      · exact (ouKernelDensity_measurable_snd t x).aestronglyMeasurable

    -- `K_t(x, ·)` is the Lebesgue density of `N(ρx, σ²I)`, so
    -- `∫ f(y) K_t(x,y) dy = ∫ f dN(ρx, σ²I) = ∫ f(ρx + σz) dγ(z)`

    let ρ := ouRho t
    let σ := ouSigma t
    have hσ_pos : 0 < σ := ouSigma_pos ht
    let variance : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
    let γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

    have hv : variance ≠ 0 := by
      simp only [ne_eq]
      intro h
      have hcoe := congrArg (fun v : NNReal => (v : ℝ)) h
      change σ ^ 2 = 0 at hcoe
      exact pow_ne_zero 2 (ne_of_gt hσ_pos) hcoe

    let μ := fun i => ρ * x i

    have h_density_eq : ∀ y, ouKernelDensity t x y =
        ∏ i : Fin n, gaussianPDFReal (μ i) variance (y i) := by
      intro y
      unfold ouKernelDensity
      apply Finset.prod_congr rfl
      intro i _
      rw [← gaussianDensity1D_eq_gaussianPDFReal (μ i) (sq_pos_of_pos hσ_pos) (y i)]

    have h_cont : Continuous (fun y : Fin n → ℝ => ‖y‖^m) :=
      continuous_norm.rpow_const (fun _ => Or.inr hm)
    have h_bound : ∀ y : Fin n → ℝ, ‖‖y‖^m‖ ≤ 1 * (1 + ‖y‖^m) := fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      linarith [Real.rpow_nonneg (norm_nonneg y) m]

    have h_int_path : Integrable (fun z : Fin n → ℝ => ‖ouPath (n := n) t x z‖^m) γn :=
      integrable_comp_ouPath_of_polynomial_growth (n := n) t (le_of_lt ht) x h_cont one_pos hm h_bound

    have h_nonneg_density : ∀ y, 0 ≤ ouKernelDensity t x y := ouKernelDensity_nonneg t x

    have h_meas_pos : Measurable (fun y : Fin n → ℝ => ‖y‖ ^ m * ouKernelDensity t x y) := by
      apply Measurable.mul
      · exact (continuous_norm.rpow_const (fun _ => Or.inr hm)).measurable
      · exact ouKernelDensity_measurable_snd t x

    -- `‖·‖^m` is integrable against `N(ρx, σ²I)`, by the change of variables along `ouPath`
    have h_int_gaussian : Integrable (fun y => ‖y‖^m)
        (Measure.pi (fun i => gaussianReal (ρ * x i) variance)) := by
      -- this Gaussian is the image of `γ` under `ouAffineMap`
      rw [← pi_gaussianReal_map_ouAffine (n := n) x]
      have h_eq : (fun z => ‖ouAffineMap (ouRho t) (ouSigma t) x z‖ ^ m) =
          (fun z => ‖ouPath (n := n) t x z‖ ^ m) := by
        ext z
        congr 2
      have h_meas_norm : Measurable (fun y : Fin n → ℝ => ‖y‖^m) :=
        (continuous_norm.rpow_const (fun _ => Or.inr hm)).measurable
      rw [integrable_map_measure h_meas_norm.aestronglyMeasurable
          (ouAffineMap_measurable _ _ x).aemeasurable]
      simp only [Function.comp_def, h_eq]
      exact h_int_path

    rw [pi_gaussianReal_eq_withDensity (μ := μ) (v := variance) hv] at h_int_gaussian

    let dens : (Fin n → ℝ) → ℝ≥0∞ :=
      fun y => ∏ i : Fin n, gaussianPDF (μ i) variance (y i)


    have hdens_meas : Measurable dens := by
      apply Finset.measurable_prod
      intro i _
      exact (measurable_gaussianPDF (μ i) variance).comp (measurable_pi_apply i)

    have hdens_lt_top : ∀ᵐ y ∂volume, dens y < ⊤ := by
      filter_upwards with y
      exact ENNReal.prod_lt_top (fun i _ => gaussianPDF_lt_top)
    have h_int_gaussian' :
        Integrable (fun y => (dens y).toReal • ‖y‖^m) volume :=
      (MeasureTheory.integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt_top).1
        h_int_gaussian

    have h_int_gaussian'' :
        Integrable (fun y => (dens y).toReal * ‖y‖^m) volume := by
      simpa [smul_eq_mul] using h_int_gaussian'

    have h_dens_toReal : ∀ y, (dens y).toReal = ouKernelDensity t x y := fun y => by
      simp only [dens, ENNReal.toReal_prod, toReal_gaussianPDF]
      rw [← h_density_eq]

    have h_eq_integrand : (fun y => (dens y).toReal * ‖y‖^m) =
        (fun y => ‖y‖^m * ouKernelDensity t x y) := by
      ext y
      calc (dens y).toReal * ‖y‖^m
          = ouKernelDensity t x y * ‖y‖^m := by simp [h_dens_toReal y]
        _ = ‖y‖^m * ouKernelDensity t x y := by ring

    have : Integrable (fun y => ‖y‖^m * ouKernelDensity t x y) volume := by
      simpa [h_eq_integrand] using h_int_gaussian''
    exact this

/-! ### Moment bounds for the OU kernel -/

/-- Polynomial moments of the OU kernel: for `t > 0` and `m ≥ 0`,
`∫ (1 + ‖y‖^m) K_t(x,y) dy ≤ (1 + 2^m(|ρ|^m + |σ|^m)) (1 + ‖x‖^m) ∫ (1 + ‖z‖^m) dγⁿ(z)`.

Used to turn pointwise kernel-derivative bounds into polynomial-growth bounds after integrating
in `y`. -/
lemma integral_one_add_norm_rpow_mul_ouKernelDensity_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    {m : ℝ} (hm : 0 ≤ m) (x : Fin n → ℝ) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ y, (1 + ‖y‖^m) * ouKernelDensity t x y ∂volume ≤
      (1 + 2^m * (|ouRho t|^m + |ouSigma t|^m)) * (1 + ‖x‖^m) *
        (∫ z, (1 + ‖z‖^m) ∂γn) := by
  intro γn
  let g : (Fin n → ℝ) → ℝ := fun y => 1 + ‖y‖^m
  have hg_meas : Measurable g := by
    have hg_cont : Continuous g := by
      change Continuous ((fun _ : Fin n → ℝ => (1 : ℝ)) + fun y : Fin n → ℝ => ‖y‖ ^ m)
      exact continuous_const.add (continuous_norm.rpow_const (fun _ => Or.inr hm))
    exact hg_cont.measurable
  have hg_int : Integrable (fun y => g y * ouKernelDensity t x y) volume := by
    simpa [g] using (integrable_poly_mul_ouKernelDensity (n := n) (t := t) ht (m := m) hm x)
  have h_kernel :
      ornsteinUhlenbeck' n t g x = ∫ y, g y * ouKernelDensity t x y := by
    exact ornsteinUhlenbeck'_eq_integral_ouKernelDensity (n := n) (t := t) ht hg_meas x hg_int
  have h_ou :
      ornsteinUhlenbeck' n t g x =
        ∫ z : Fin n → ℝ, (1 + ‖fun i => ouRho t * x i + ouSigma t * z i‖^m) ∂γn := by
    have h_exp_sq : Real.exp (-t) * Real.exp (-t) = Real.exp (-(t * 2)) := by
      rw [← Real.exp_add]; ring_nf
    simp [ornsteinUhlenbeck', gaussianNoiseOp, g, γn, ouRho, ouSigma, sq, mul_comm, h_exp_sq]
  have h_moment :=
    gaussian_expectation_ou_affine_polynomial_bound (n := n) (ρ := ouRho t) (σ := ouSigma t) x m hm
  have h_eq_int : (∫ y, g y * ouKernelDensity t x y) = ornsteinUhlenbeck' n t g x := by
    simpa using h_kernel.symm
  simpa [h_eq_int, h_ou, g] using h_moment


end Regularization

end
end Gaussian
