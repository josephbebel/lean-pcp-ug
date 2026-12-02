import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Dispatch

/-!
# The robust Borell inequality for sets via regularization and time reversal

This file proves the robust Borell inequality for sets in the form produced by the argument of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, Sections 5 and 6:

1. Regularize `1_A` to a smooth function `f_reg` with values in `[ε, 1 - ε]`.
2. Choose a time `t₀` in `(t, (1 + α) t)`, where `t = -log ρ`, at which `P_{t₀} f_reg` is close
   in `L²` to `Φ(⟪E[∇v], x⟫ + E[v])` with `v = Φ⁻¹ ∘ P_{t₀} f_reg`
   (`section6_time_choice_l2_model_of_regularized_set`).
3. Add the regularization error to get the same for `P_{t₀} 1_A`, and conclude with the
   time-reversal argument (Propositions 5.1 and 5.3), which bounds `γ(A △ H)` for a halfspace `H`
   (`explicitTimeReversalWitness_of_model`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-! ## Robust set conclusion (with explicit regularization error `η`) -/

set_option maxHeartbeats 450000 in
/-- For a measurable set `A` with `γ(A) = μ ∈ (0,1)` and noise stability at least
`J(μ, μ; ρ) - δ`, and for `α, δ, η > 0`, some `t₀` satisfies
`ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ`. Since `εcloseTR` is unconstrained in that
proposition, this statement carries little quantitative information. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed_of_mean
    (μ α : ℝ) (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ t₀, ExplicitTimeReversalWitnessOfMean (n := n) A μ ρ α t₀ η δ := by
  classical
  set ηreg : ℝ := min η (μ * (1 - μ)) with hηreg_def
  set ηL1 : ℝ := ηreg / 2 with hηL1_def
  set ε0 : ℝ := ηreg / 16 with hε0_def
  have hηreg_pos : 0 < ηreg := by
    have hmass_pos : 0 < μ * (1 - μ) := by
      nlinarith [hμIoo.1, hμIoo.2]
    simpa [ηreg, hηreg_def] using lt_min hη hmass_pos
  have hηreg_le : ηreg ≤ η := by
    simp [ηreg]
  have hηreg_le_mass : ηreg ≤ μ * (1 - μ) := by
    simp [ηreg]
  have hηL1_pos : 0 < ηL1 := by
    dsimp [ηL1]
    linarith
  have hηL1_le : ηL1 ≤ η := by
    dsimp [ηL1]
    linarith
  have hηL1_lt_mass : ηL1 < μ * (1 - μ) := by
    dsimp [ηL1]
    nlinarith
  have hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ) := by
    constructor
    · dsimp [ε0]
      linarith
    · have hmass_le_quarter : μ * (1 - μ) ≤ (1 / 4 : ℝ) := by
        nlinarith [sq_nonneg (μ - 1 / 2)]
      dsimp [ε0]
      nlinarith [hηreg_le_mass, hmass_le_quarter]
  have hεη : ε0 < ηL1 / 2 := by
    dsimp [ε0, ηL1]
    linarith
  have hshift_budget : ηL1 + 2 * ε0 ≤ η := by
    dsimp [ηL1, ε0]
    nlinarith [hηreg_le]
  let f : (Fin n → ℝ) → ℝ := gaussianIndicator (n := n) A
  have hf_meas : Measurable f := measurable_gaussianIndicator (n := n) A hA
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [f, gaussianIndicator, setIndicator', hx]
  have hMean : gaussianMean n f = μ := by
    simpa [f] using (gaussianMean_gaussianIndicator (n := n) (A := A) hA).trans hμ
  obtain ⟨t, ht, hf_reg_interior, hf_reg_mean_raw, hf_reg_smooth,
      hf_reg_grad, hf_reg_hess, hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := f)
      (hf_meas := hf_meas) (hf_range := hf_range) (μ := μ) (hμ := hMean)
      (ρ := ρ) (hρ := hρ) (ε := ε0) (hε := hε0)
      (η := ηL1) (_hη := hηL1_pos) (hεη := hεη)
  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 t f
  let μ_reg : ℝ := ε0 + (1 - 2 * ε0) * μ
  have hf_reg_mean : gaussianMean n f_reg = μ_reg := by
    simpa [f_reg, μ_reg] using hf_reg_mean_raw
  obtain ⟨hf_reg_meas, hf_reg_range, _, _⟩ :=
    regularized_route2_data_of_mean n ε0 μ hε0.1 f_reg
      hf_reg_smooth.continuous hf_reg_interior
      (by simpa [f_reg] using hf_reg_mean_raw)
  have hμ_reg_pos : 0 < μ_reg := by
    dsimp [μ_reg, ε0]
    nlinarith [hηreg_pos, hηreg_le_mass, hμIoo.1, hμIoo.2]
  have hμ_reg_lt : μ_reg < 1 := by
    dsimp [μ_reg, ε0]
    nlinarith [hηreg_pos, hηreg_le_mass, hμIoo.1, hμIoo.2]
  have hμ_reg_dist : |μ_reg - μ| ≤ ε0 := by
    have hμ_abs : |1 - 2 * μ| ≤ (1 : ℝ) := by
      refine abs_le.2 ?_
      constructor <;> nlinarith [hμIoo.1, hμIoo.2]
    calc
      |μ_reg - μ| = |ε0 * (1 - 2 * μ)| := by
        dsimp [μ_reg]
        ring_nf
      _ = ε0 * |1 - 2 * μ| := by
        rw [abs_mul, abs_of_nonneg hε0.1.le]
      _ ≤ ε0 * 1 := by
        exact mul_le_mul_of_nonneg_left hμ_abs hε0.1.le
      _ = ε0 := by ring
  have hmix_ge :
      μ * (1 - μ) ≤ μ * (1 - μ_reg) + (1 - μ) * μ_reg := by
    dsimp [μ_reg]
    nlinarith [sq_nonneg (1 - 2 * μ)]
  have hηL1_lt_mix :
      ηL1 < μ * (1 - μ_reg) + (1 - μ) * μ_reg := by
    exact lt_of_lt_of_le hηL1_lt_mass hmix_ge
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ_reg μ_reg ρ - (δ + η) := by
    have h_near_opt_ind :
        gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ := by
      simpa [f] using
        gaussianNoiseStabilityJ'_near_opt_of_set_indicator
          (n := n) A ρ δ h_near_opt
    have hraw :
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + ηL1) := by
      exact h_deficit_transfer δ h_near_opt_ind
    have hJ :
        |borellJ μ μ ρ - borellJ μ_reg μ_reg ρ| ≤ 2 * |μ - μ_reg| := by
      simpa [abs_sub_comm] using
        Gaussian.Regularization.borellJ_diagonal_lipschitz hρ
          ⟨hμIoo.1, hμIoo.2⟩ ⟨le_of_lt hμ_reg_pos, le_of_lt hμ_reg_lt⟩
    have hμ_reg_dist' : |μ - μ_reg| ≤ ε0 := by
      simpa [abs_sub_comm] using hμ_reg_dist
    have hJ_le : borellJ μ_reg μ_reg ρ ≤ borellJ μ μ ρ + 2 * ε0 := by
      have habs : |borellJ μ μ ρ - borellJ μ_reg μ_reg ρ| ≤ 2 * ε0 := by
        have htwo : 2 * |μ - μ_reg| ≤ 2 * ε0 := by
          gcongr
        exact le_trans hJ htwo
      exact neg_le_sub_iff_le_add.mp (abs_le.mp habs).1
    have htarget :
        borellJ μ_reg μ_reg ρ - (δ + η) ≤ borellJ μ μ ρ - (δ + ηL1) := by
      linarith
    exact le_trans htarget hraw
  let r : ℝ := section6_paperR ρ
  obtain ⟨t₀, δ', ht₀_left, ht₀_right, hPt_interior, hL2_reg_cdf⟩ :=
    section6_time_choice_l2_model_of_regularized_set_shifted_mean
      (n := n) μ μ_reg ⟨hμIoo.1, hμIoo.2⟩ ⟨hμ_reg_pos, hμ_reg_lt⟩
      α hα A hA hμ ρ hρ
      δ η ηL1 ε0 hδ hη hηL1_lt_mix hε0.1 hε0.2.le
      (f_reg := f_reg)
      (hf_reg_meas := hf_reg_meas)
      (hf_reg_range := hf_reg_range)
      (hf_reg_interior := hf_reg_interior)
      (hf_reg_mean := hf_reg_mean)
      (hf_reg_smooth := hf_reg_smooth)
      (hf_reg_grad := hf_reg_grad)
      (hf_reg_hess := hf_reg_hess)
      (hf_reg_third := hf_reg_third)
      (hL1_reg := by
        have hEq :
            gaussianL1Distance' n f_reg (gaussianIndicator (n := n) A) =
              ∫ x, ‖f_reg x - f x‖ ∂(MeasureTheory.Measure.pi
                (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
          simp [gaussianL1Distance', f, f_reg, Real.norm_eq_abs]
        rw [hEq]
        exact hL1_close)
      (h_near_opt_reg := h_near_opt_reg)
  have ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ := ⟨ht₀_left, ht₀_right⟩
  have htBase_pos : 0 < section6_paperBaseTime ρ := by
    simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
  have ht0pos : 0 < t₀ := lt_trans htBase_pos ht₀_left
  let gAff : (Fin n → ℝ) → ℝ :=
    fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)
  have hL1_ffreg : gaussianL1Distance' n f f_reg ≤ ηL1 := by
    have hEq :
        gaussianL1Distance' n f f_reg =
          ∫ x, ‖f_reg x - f x‖ ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      simp [gaussianL1Distance', f, f_reg, abs_sub_comm, Real.norm_eq_abs]
    simpa [hEq] using hL1_close
  have hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1 := by
    intro x
    dsimp [gAff]
    exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩
  have hgAff_meas : Measurable gAff := by
    have hCDF : Measurable stdNormalCDF := stdNormalCDF_continuous.measurable
    have h_aff :
        Measurable fun x : Fin n → ℝ =>
          affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x := by
      classical
      have hsum :
          Measurable fun x : Fin n → ℝ =>
            ∑ i : Fin n, x i * expectedGradient (n := n) (v_t t₀ f_reg) i :=
        Finset.measurable_sum _ (fun i _ =>
          (measurable_pi_apply i).mul measurable_const)
      change Measurable (fun x : Fin n → ℝ =>
        (∑ i : Fin n, x i * expectedGradient (n := n) (v_t t₀ f_reg) i) +
          expectedValue (n := n) (v_t t₀ f_reg))
      exact hsum.add measurable_const
    change Measurable
      (stdNormalCDF ∘
        fun x : Fin n → ℝ => affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)
    exact hCDF.comp h_aff
  have hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        Real.sqrt ηL1 +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - ρ))) *
              Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    simpa [f] using gaussianL2Distance'_indicator_model_of_regularization
      (n := n) A hA t₀ ηL1
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')))
      ht0pos.le f_reg gAff hf_reg_meas hf_reg_range hgAff_meas hgAff01 hL1_ffreg hL2_reg_cdf
  refine ⟨t₀, ?_⟩
  exact explicitTimeReversalWitness_of_model_of_mean
    (n := n) (μ := μ) (α := α) hμIoo hα A hA hμ ρ hρ δ hδ
    η ηL1 ε0 hε0
    f f_reg (by funext x; simp [f]) hf_meas hf_range
    hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
    t₀ r δ'
    ht₀ ht0pos hPt_interior gAff hgAff01 hgAff_meas
    (by funext x; simp [gAff]) hL2_aff
    h_near_opt

set_option maxHeartbeats 450000 in
/-- Robust Borell inequality for a measurable set `A` with `γ(A) = 1/2`, noise stability at least
`J(1/2, 1/2; ρ) - δ`, and `α, δ, η > 0`. There are a halfspace `B = {x | ⟪a, x⟫ ≥ b}` with
`γ(B) = 1/2`, a time `t₀` strictly between `t = -log ρ` and `(1 + α) t`, a shift `s ≥ 0`, and the
explicit error `εcloseTR` of the statement, such that one of the following holds:
* `s = 0`, `‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ εcloseTR` and
  `γ(A △ B) ≤ 8 max(εcloseTR, (e^{2t} - 1)^{1/4} √εcloseTR)`;
* `s > 0`, the same `L²` bound, and the same bound on `γ(A △ B)` with `εcloseTR` replaced by
  `smallSSetWitnessMeanHalf t εcloseTR δ`;
* the noise stability of `A` is at most `1/4 + εcloseTR / 2` (and `γ(A △ B) ≤ 1`). -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (a : Fin n → ℝ) (b t₀ s εcloseTR : ℝ),
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      0 ≤ s ∧
      gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = (1 / 2 : ℝ) ∧
      εcloseTR =
          (1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α)) *
            section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ ∧
      ((s = 0 ∧
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
            εcloseTR ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
            8 * max εcloseTR
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt εcloseTR)) ∨
        ((0 < s ∧
            l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
                (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                  (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
              εcloseTR ∧
            gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
              8 * max
                (smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ)
                ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                    Real.sqrt (smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ)))) ∨
            (gaussianNoiseStabilitySet (n := n) A ρ ≤ (1 / 4 : ℝ) + εcloseTR / 2 ∧
              gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1)) := by
    classical
  -- The regularization error `ηreg = min η (1/4)` is at most `η` and below `1/2`.
  set ηreg : ℝ := min η (1 / 4 : ℝ) with hηreg_def
  have hηreg_pos : 0 < ηreg := by
    have hq : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
    simpa [ηreg, hηreg_def] using lt_min hη hq
  have hηreg_le : ηreg ≤ η := by
    simp [ηreg]
  have hηreg_lt_half : ηreg < (1 / 2 : ℝ) := by
    have hle : ηreg ≤ (1 / 4 : ℝ) := by
      simp [ηreg]
    have hq : (1 / 4 : ℝ) < (1 / 2 : ℝ) := by norm_num
    exact lt_of_le_of_lt hle hq
  -- Apply regularization to `f := 1_A`.
  let f : (Fin n → ℝ) → ℝ := gaussianIndicator (n := n) A
  have hf_meas : Measurable f := measurable_gaussianIndicator (n := n) A hA
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [f, gaussianIndicator, setIndicator', hx]
  have hMean : gaussianMean n f = 1/2 := by
    -- Mean of an indicator is the measure.
    have h := gaussianMean_gaussianIndicator (n := n) (A := A) hA
    simpa [f] using h.trans hμ

  obtain ⟨ε, t, hε, ht, hf_reg_interior, hf_reg_mean', hf_reg_smooth,
      hf_reg_grad, hf_reg_hess, hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain (n := n) (f := f)
      (hf_meas := hf_meas) (hf_range := hf_range) (μ := 1/2) (hμ := hMean)
      (ρ := ρ) (hρ := hρ) (η := ηreg) hηreg_pos

  let f_reg := Gaussian.Regularization.regularize (n := n) ε t f
  have hf_reg_mean : gaussianMean n f_reg = 1/2 :=
    gaussianMean_eq_half_of_regularized_mean n ε f_reg (by simpa [f_reg] using hf_reg_mean')
  obtain ⟨hf_reg_meas, hf_reg_range, hf_reg_strict, _⟩ :=
    regularized_route2_data
      (n := n) (ε0 := ε) hε.1 (f := f_reg) hf_reg_smooth.continuous hf_reg_interior
      (by simpa [f_reg] using hf_reg_mean')

  -- Transfer near-optimality to `f_reg` with deficit `δ + η`.
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ (1/2) (1/2) ρ - (δ + η) := by
    exact regularized_indicator_near_opt_of_set_near_opt
      (n := n) A ρ δ η ηreg f_reg h_near_opt
      (h_deficit_transfer δ) hηreg_le

  /-
  Section 6 of the paper: with the base time `t` given by `e^{-t} = ρ`, choose a time in
  `[t, (1 + α) t]` at which `P f_reg` is `L²`-close to its affine approximant; the partial pull-back
  inequality then transfers this approximation back to time `t`.
  -/

  -- Base OU time so that the OU correlation is `ρ`.
  let tBase : ℝ := -Real.log ρ
  have htBase : 0 < tBase := by
    simpa [tBase] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
  have hexp_tBase : Real.exp (-tBase) = ρ := by
    have hρpos : 0 < ρ := hρ.1
    simpa [tBase] using (Real.exp_log hρpos)

  -- Time-choice interval `[tBase, (1+α)*tBase]` (paper: `[t, t(1+α)]`).
  let tTop : ℝ := (1 + α) * tBase
  have htBase_lt : tBase < tTop := by
    simpa [tTop] using lt_mul_one_add_of_pos htBase hα

  have hL1_reg :
      gaussianL1Distance' n f_reg f ≤ ηreg := by
    have hEq :
        gaussianL1Distance' n f_reg f =
          ∫ x, ‖f_reg x - f x‖ ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      simp [gaussianL1Distance', f, f_reg, Real.norm_eq_abs]
    simpa [hEq] using hL1_close
  have hVar_reg_lower :
      (1 - 4 * ηreg) / 16 ≤ gaussianVariance' n f_reg := by
    exact gaussianVariance'_lower_bound_of_l1_close_indicator_meanHalf (n := n)
      (A := A) hA (g := f_reg) hf_reg_meas hf_reg_range hf_reg_mean
      (η := ηreg) (by simp [ηreg]) hL1_reg
  have hVar_reg : 0 < gaussianVariance' n f_reg := by
    have hsquare :
        ((1 / 2 : ℝ) - ηreg) ^ 2 ≤ gaussianVariance' n f_reg := by
      exact gaussianVariance'_lower_bound_sq_of_l1_close_indicator_meanHalf (n := n)
        (A := A) hA (g := f_reg) hf_reg_meas hf_reg_range hf_reg_mean
        (η := ηreg) hηreg_lt_half.le hL1_reg
    have hleft_pos : 0 < (1 / 2 : ℝ) - ηreg := by
      exact half_sub_pos_of_lt_half hηreg_lt_half
    have hsquare_pos : 0 < ((1 / 2 : ℝ) - ηreg) ^ 2 := by
      exact sq_pos_of_pos hleft_pos
    exact lt_of_lt_of_le hsquare_pos hsquare

  have hf_reg_strict_eps : ∀ x, ε < f_reg x ∧ f_reg x < 1 - ε := by
    intro x
    have hμf_Ioo : 0 < gaussianMean n f ∧ gaussianMean n f < 1 := by
      constructor <;> linarith [hMean]
    have hPt : ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
      exact KernelInterior.ornsteinUhlenbeck'_mem_Ioo_of_gaussianMean_mem_Ioo
        (n := n) (f := f) hf_meas hf_range hμf_Ioo ht x
    have hcoef_pos : 0 < 1 - 2 * ε := by
      linarith [hε.2]
    have hreg :
        f_reg x = ε + (1 - 2 * ε) * ornsteinUhlenbeck' n t f x := by
      simp [f_reg, Gaussian.Regularization.regularize,
        KernelInterior.ornsteinUhlenbeck'_epsPerturb hf_meas hf_range t ε x]
    rw [hreg]
    constructor
    · nlinarith [hPt.1, hcoef_pos]
    · nlinarith [hPt.2, hcoef_pos]

  let r : ℝ := section6_paperR ρ
  let Δ : ℝ := section6_paperDelta α ρ δ η
  obtain ⟨t₀, δ', ht₀_left, ht₀_right, hPt_interior, hδ'_explicit, hL2_reg_cdf⟩ :=
    section6_time_choice_l2_model_of_regularized_set
      (n := n) α hα A hA ρ hρ δ η ηreg ε hδ hη hηreg_lt_half
      hε.1 (le_of_lt hε.2)
      (f_reg := f_reg)
      (hf_reg_meas := hf_reg_meas)
      (hf_reg_range := hf_reg_range)
      (hf_reg_interior := hf_reg_interior)
      (hf_reg_mean := hf_reg_mean)
      (hf_reg_smooth := hf_reg_smooth)
      (hf_reg_grad := hf_reg_grad)
      (hf_reg_hess := hf_reg_hess)
      (hf_reg_third := hf_reg_third)
      (hL1_reg := hL1_reg)
      (h_near_opt_reg := h_near_opt_reg)
  have ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ := ⟨ht₀_left, ht₀_right⟩
  have htBase_pos : 0 < section6_paperBaseTime ρ := by
    simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
  have ht0pos : 0 < t₀ := lt_trans htBase_pos ht₀_left

  let gAff : (Fin n → ℝ) → ℝ :=
    fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)

  -- Control the regularization error after smoothing at time `t₀` using L¹ contraction + `L¹ → L²`.
  have hL1_ffreg : gaussianL1Distance' n f f_reg ≤ ηreg := by
    have hEq :
        gaussianL1Distance' n f f_reg =
          ∫ x, ‖f_reg x - f x‖ ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      simp [gaussianL1Distance', f, f_reg, abs_sub_comm, Real.norm_eq_abs]
    simpa [hEq] using hL1_close

  -- Triangle inequality: `P_{t₀} 1_A` is close to `Φ(affineOfExpectedGradient (v_t t₀ f_reg))`.
  have hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1 := by
    intro x
    dsimp [gAff]
    exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩

  have hgAff_meas : Measurable gAff := by
    have hCDF : Measurable stdNormalCDF := stdNormalCDF_continuous.measurable
    have h_aff :
        Measurable fun x : Fin n → ℝ =>
          affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x := by
      classical
      have hsum :
          Measurable fun x : Fin n → ℝ =>
            ∑ i : Fin n, x i * expectedGradient (n := n) (v_t t₀ f_reg) i :=
        Finset.measurable_sum _ (fun i _ =>
          (measurable_pi_apply i).mul measurable_const)
      change Measurable (fun x : Fin n → ℝ =>
        (∑ i : Fin n, x i * expectedGradient (n := n) (v_t t₀ f_reg) i) +
          expectedValue (n := n) (v_t t₀ f_reg))
      exact hsum.add measurable_const
    change Measurable
      (stdNormalCDF ∘
        fun x : Fin n → ℝ => affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)
    exact hCDF.comp h_aff

  have hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        Real.sqrt ηreg +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - ρ))) *
              Real.sqrt
                ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    simpa [f] using gaussianL2Distance'_indicator_model_of_regularization
      (n := n) A hA t₀ ηreg
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')))
      ht0pos.le f_reg gAff hf_reg_meas hf_reg_range hgAff_meas hgAff01 hL1_ffreg hL2_reg_cdf

  -- Conclude with `explicitTimeReversalWitness_of_model`.

  -- Slope and offset of the approximant `gAff = Φ(⟪g, x⟫ + m)`.
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t₀ f_reg)
  let m : ℝ := expectedValue (n := n) (v_t t₀ f_reg)
  rcases explicitTimeReversalWitness_of_model
    (n := n) α hα A hA hμ ρ hρ δ hδ η ηreg ε hηreg_def hε
    f f_reg (by
      funext x
      simp [f]) hf_meas hf_range hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
    t₀ r δ' Δ
    (by simp [r, section6_paperR])
    (by simp [Δ, section6_paperDelta])
    ht₀ ht0pos hPt_interior gAff hgAff01 hgAff_meas
    (by
      funext x
      simp [gAff]) hL2_aff
    (by simpa [r, Δ, section6_paperMomentDeltaPrimeKmin, section6_paperR, section6_paperDelta] using hδ'_explicit)
    h_near_opt
    with ⟨a, b, s, εcloseTR, hbase, htop, hs, hμB, hεeq, hpayload⟩
  exact ⟨a, b, t₀, s, εcloseTR, hbase, htop, hs, hμB, hεeq, hpayload⟩

end

end Gaussian.RobustBorell
