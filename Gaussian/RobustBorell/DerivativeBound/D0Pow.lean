import Gaussian.RobustBorell.DerivativeBound.Constants
import Gaussian.RobustBorell.DerivativeBound.D0PowHelpers
import Gaussian.RobustBorell.DerivativeBound.VarianceBounds

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Converting the median bound into a `D0` power bound

This file proves the algebraic implication from

* a lower bound `D0 ^ (-(1-r)/r) ≥ exp(-M^2/2)`, where `M` is a median of `v`, and
* the median comparison `exp(-M^2/2) ≥ (μ(1-μ)/2)^((1+L)^2)` of
  `Gaussian.RobustBorell.DerivativeBound.D0PowHelpers`, with `μ = E_γ[Φ(v)]`,

to the inequality

`D0 ^ (-(1-r)/r) ≥ (c * gaussianVariance' n f)^((1+L)^2)`,

where `c = reverseHolderConst = 1/(32π)`. The bound `D0 ^ (-(1-r)/r) ≥ exp(-M^2/2)` is a
hypothesis of the lemmas here; it comes from the weight-moment estimate.
-/

section

variable {n : ℕ}

/-- The standard Gaussian measure `γₙ` on `Fin n → ℝ`, as a product of `N(0,1)` factors. -/
private def γn (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- The reverse-Hölder constant satisfies `c = 1/(32π) ≤ 1/2`. -/
lemma c_le_one_half : (c : ℝ) ≤ 1 / 2 := by
  -- `c = 1/(32π)` and `2 ≤ 32π` (using `π > 3`).
  unfold c reverseHolderConst
  have h : (2 : ℝ) ≤ 32 * Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this

/-- If `v` is `L`-Lipschitz with median `M`, `μv = E_γ[Φ(v)]`, `0 ≤ V ≤ μv(1-μv)` and
`D0 ^ (-(1-r)/r) ≥ exp(-M²/2)`, then `D0 ^ (-(1-r)/r) ≥ (c V)^((1+L)²)`. -/
lemma D0_pow_lower_bound_of_median_of_le_meanTerm
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (D0 r : ℝ)
    (μv : ℝ)
    (hμv : μv = ∫ x, stdNormalCDF (v x) ∂(γn n))
    (V : ℝ)
    (hV_nonneg : 0 ≤ V)
    (hV_le : V ≤ μv * (1 - μv))
    (hD0_exp :
      D0 ^ (-(1 - r) / r) ≥ Real.exp (-(M ^ 2) / 2)) :
    D0 ^ (-(1 - r) / r) ≥ (c * V) ^ ((1 + L) ^ 2) := by
  classical
  have hμ_nonneg : 0 ≤ μv := by
    have hnn : 0 ≤ᵐ[γn n] fun x => stdNormalCDF (v x) :=
      Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg _)
    have : 0 ≤ ∫ x, stdNormalCDF (v x) ∂(γn n) :=
      MeasureTheory.integral_nonneg_of_ae hnn
    simpa [hμv] using this
  have hμ_one_sub_nonneg : 0 ≤ μv * (1 - μv) := by
    -- `μv * (1 - μv) ≥ 0` since `μv ∈ [0,1]`
    have hμ_le_one : μv ≤ 1 := by
      have : IsProbabilityMeasure (γn n) := by
        simpa [γn] using
          (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => gaussianReal 0 1))
      have hmono :
          (∫ x, stdNormalCDF (v x) ∂(γn n)) ≤ ∫ _x, (1 : ℝ) ∂(γn n) := by
        refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const 1) ?_
        · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg _)
        · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_le_one _)
      have : (∫ _x, (1 : ℝ) ∂(γn n)) = 1 := by
        simp [MeasureTheory.integral_const, MeasureTheory.Measure.real,
          IsProbabilityMeasure.measure_univ]
      have : (∫ x, stdNormalCDF (v x) ∂(γn n)) ≤ 1 := by linarith [hmono, this]
      simpa [hμv] using this
    have h1 : 0 ≤ 1 - μv := by linarith
    exact mul_nonneg hμ_nonneg h1

  -- Use the median comparison: `exp(-M^2/2) ≥ (μ(1-μ)/2)^((1+L)^2)`.
  have h_exp_ge :
      Real.exp (-(M ^ 2) / 2) ≥ (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) := by
    have := exp_neg_median_sq_half_lower_bound (n := n) v L hL hv_meas hv_lip_euc M
      (by
        change (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M}
        simpa [γn] using h_median_le)
      (by
        change (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | M ≤ v x}
        simpa [γn] using h_median_ge)
    change Real.exp (-(M ^ 2) / 2) ≥
      (((∫ x, stdNormalCDF (v x) ∂(γn n)) *
        (1 - ∫ x, stdNormalCDF (v x) ∂(γn n)) / 2) ^ ((1 + L) ^ 2)) at this
    simpa [hμv] using this

  -- Compare `(μ(1-μ)/2)` with `c * V`.
  have hbase_le : c * V ≤ μv * (1 - μv) / 2 := by
    have hc : (c : ℝ) ≤ 1 / 2 := c_le_one_half
    have := mul_le_mul_of_nonneg_left hV_le (show 0 ≤ (c : ℝ) from (le_of_lt reverseHolderConst_pos))
    have hcc : c * (μv * (1 - μv)) ≤ (1 / 2) * (μv * (1 - μv)) := by
      exact mul_le_mul_of_nonneg_right hc hμ_one_sub_nonneg
    have : c * V ≤ (1 / 2) * (μv * (1 - μv)) :=
      le_trans this hcc
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

  have hpow_le :
      (c * V) ^ ((1 + L) ^ 2) ≤ (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) := by
    refine Real.rpow_le_rpow ?_ hbase_le (by nlinarith : (0 : ℝ) ≤ (1 + L) ^ 2)
    exact mul_nonneg (le_of_lt reverseHolderConst_pos) hV_nonneg

  have : D0 ^ (-(1 - r) / r) ≥ (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) :=
    ge_trans hD0_exp h_exp_ge
  exact ge_trans this (by simpa [ge_iff_le] using hpow_le)

/-- Power lower bound for the **explicit** scaled `D0` used in the one-function reverse-Hölder step.

If we take

`D0 = (16π)^(β(1+L)^2) * exp(β M^2/2)` with `β = r/(1-r)`,

then

`D0^(-(1-r)/r) = (1/(16π))^((1+L)^2) * exp(-M^2/2)`.

Combining this with the median estimate `exp(-M^2/2) ≥ (μ(1-μ)/2)^((1+L)^2)` yields

`D0^(-(1-r)/r) ≥ (c * V)^((1+L)^2)` provided `V ≤ μ(1-μ)`.
-/
lemma D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μv : ℝ) (hμv : μv = ∫ x, stdNormalCDF (v x) ∂(γn n))
    (V : ℝ) (hV_nonneg : 0 ≤ V) (hV_le : V ≤ μv * (1 - μv)) :
    let β : ℝ := r / (1 - r)
    let D0 : ℝ := (16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2)
    D0 ^ (-(1 - r) / r) ≥ (c * V) ^ ((1 + L) ^ 2) := by
  classical
  intro β D0
  set s : ℝ := (1 + L) ^ 2
  have hβpos : 0 < β := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_pos hr0 this
  have hβne : β ≠ 0 := hβpos.ne'
  have hbase_pos : 0 < (16 * Real.pi : ℝ) := by nlinarith [Real.pi_pos]
  have hbase_nn : 0 ≤ (16 * Real.pi : ℝ) := hbase_pos.le
  have hD0pow :
      D0 ^ (-(1 - r) / r) = (1 / (16 * Real.pi)) ^ s * Real.exp (-(M ^ 2) / 2) := by
    -- `-(1-r)/r = -1/β`
    have hab : (-(1 - r) / r : ℝ) = (-1 / β) := by
      simp [β]
      field_simp [hr0.ne']
      ring
    have hnn1 : 0 ≤ (16 * Real.pi) ^ (β * (1 + L) ^ 2) := Real.rpow_nonneg hbase_nn _
    have hnn2 : 0 ≤ Real.exp (β * M ^ 2 / 2) := Real.exp_nonneg _
    calc
      D0 ^ (-(1 - r) / r)
          = D0 ^ (-1 / β) := by
              simpa using congrArg (fun x : ℝ => D0 ^ x) hab
      _ = ((16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2)) ^ (-1 / β) := by
            simp [D0]
      _ = ((16 * Real.pi) ^ (β * (1 + L) ^ 2)) ^ (-1 / β) *
            (Real.exp (β * M ^ 2 / 2)) ^ (-1 / β) := by
            simp [Real.mul_rpow hnn1 hnn2]
      _ = (16 * Real.pi) ^ (-(1 + L) ^ 2) * Real.exp (-(M ^ 2) / 2) := by
            -- `(a^(β*(1+L)^2))^(-1/β) = a^(-(1+L)^2)`
            have h1 :
                ((16 * Real.pi) ^ (β * (1 + L) ^ 2)) ^ (-1 / β) =
                  (16 * Real.pi) ^ (-(1 + L) ^ 2) := by
              have hmul :
                  β * (1 + L) ^ 2 * (-1 / β) = (-(1 + L) ^ 2 : ℝ) := by
                field_simp [hβne]
              have := (Real.rpow_mul hbase_nn (β * (1 + L) ^ 2) (-1 / β)).symm
              simpa [mul_assoc, hmul] using this
            -- `(exp(β*M^2/2))^(-1/β) = exp(-M^2/2)`
            have h2 :
                (Real.exp (β * M ^ 2 / 2)) ^ (-1 / β) = Real.exp (-(M ^ 2) / 2) := by
              have hmul : (β * M ^ 2 / 2) * (-1 / β) = (-(M ^ 2) / 2 : ℝ) := by
                field_simp [hβne]
              have := (Real.exp_mul (β * M ^ 2 / 2) (-1 / β)).symm
              simpa [mul_assoc, hmul] using this
            simp [h1, h2]
      _ = (1 / (16 * Real.pi)) ^ ((1 + L) ^ 2) * Real.exp (-(M ^ 2) / 2) := by
            have :
                (16 * Real.pi) ^ (-(1 + L) ^ 2) =
                  (1 / (16 * Real.pi)) ^ ((1 + L) ^ 2) := by
              simpa [one_div] using
                (Real.rpow_neg_eq_inv_rpow (16 * Real.pi) ((1 + L) ^ 2))
            rw [this]

  -- Median bound: `exp(-M^2/2) ≥ (μ(1-μ)/2)^((1+L)^2)`.
  have h_exp_ge :
      Real.exp (-(M ^ 2) / 2) ≥ (μv * (1 - μv) / 2) ^ s := by
    have := exp_neg_median_sq_half_lower_bound (n := n) v L hL hv_meas hv_lip_euc M
      (by
        change (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M}
        simpa [γn] using h_median_le)
      (by
        change (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | M ≤ v x}
        simpa [γn] using h_median_ge)
    change Real.exp (-(M ^ 2) / 2) ≥
      (((∫ x, stdNormalCDF (v x) ∂(γn n)) *
        (1 - ∫ x, stdNormalCDF (v x) ∂(γn n)) / 2) ^ ((1 + L) ^ 2)) at this
    simpa [hμv, s] using this

  have hnn_const : 0 ≤ (1 / (16 * Real.pi) : ℝ) := (one_div_pos.2 hbase_pos).le
  have hnn_mu : 0 ≤ (μv * (1 - μv) / 2 : ℝ) := by
    have : 0 ≤ μv * (1 - μv) := le_trans hV_nonneg hV_le
    nlinarith

  have h_const_exp_ge :
      (1 / (16 * Real.pi)) ^ s * Real.exp (-(M ^ 2) / 2) ≥
        ((1 / (16 * Real.pi)) * (μv * (1 - μv) / 2)) ^ s := by
    have hpow_nonneg : 0 ≤ (1 / (16 * Real.pi)) ^ s := Real.rpow_nonneg hnn_const _
    have this_le :
        (1 / (16 * Real.pi)) ^ s * (μv * (1 - μv) / 2) ^ s ≤
          (1 / (16 * Real.pi)) ^ s * Real.exp (-(M ^ 2) / 2) := by
      exact mul_le_mul_of_nonneg_left (by simpa [ge_iff_le] using h_exp_ge) hpow_nonneg
    have hmul :
        ((1 / (16 * Real.pi)) * (μv * (1 - μv) / 2)) ^ s =
          (1 / (16 * Real.pi)) ^ s * (μv * (1 - μv) / 2) ^ s := by
      simpa [mul_assoc] using (Real.mul_rpow hnn_const hnn_mu (z := s))
    have :
        ((1 / (16 * Real.pi)) * (μv * (1 - μv) / 2)) ^ s ≤
          (1 / (16 * Real.pi)) ^ s * Real.exp (-(M ^ 2) / 2) := by
      rw [hmul]
      exact this_le
    simpa [ge_iff_le] using this

  have hbase_le :
      c * V ≤ (1 / (16 * Real.pi)) * (μv * (1 - μv) / 2) := by
    have hc : (c : ℝ) = (1 / (16 * Real.pi)) * (1 / 2) := by
      unfold c reverseHolderConst
      field_simp
      ring
    have hmul_le :
        c * V ≤ c * (μv * (1 - μv)) := by
      exact mul_le_mul_of_nonneg_left hV_le (le_of_lt reverseHolderConst_pos)
    have : c * (μv * (1 - μv)) = (1 / (16 * Real.pi)) * (μv * (1 - μv) / 2) := by
      -- `c = (1/(16π))*(1/2)`
      simp [hc, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    simpa [this] using hmul_le

  have hpow_le :
      (c * V) ^ s ≤ ((1 / (16 * Real.pi)) * (μv * (1 - μv) / 2)) ^ s := by
    refine Real.rpow_le_rpow ?_ hbase_le (by nlinarith : (0 : ℝ) ≤ s)
    exact mul_nonneg (le_of_lt reverseHolderConst_pos) hV_nonneg

  rw [hD0pow]
  exact ge_trans h_const_exp_ge (by simpa [ge_iff_le] using hpow_le)

/-- `D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm` with the Gaussian product measure written
explicitly as `Measure.pi (fun _ => gaussianReal 0 1)`, so that the statement does not mention
the private abbreviation `γn`. -/
lemma D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm_gaussianPi
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤ (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤ (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μv : ℝ)
    (hμv : μv = ∫ x, stdNormalCDF (v x) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (V : ℝ) (hV_nonneg : 0 ≤ V) (hV_le : V ≤ μv * (1 - μv)) :
    let β : ℝ := r / (1 - r)
    let D0 : ℝ := (16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2)
    D0 ^ (-(1 - r) / r) ≥ (c * V) ^ ((1 + L) ^ 2) := by
  simpa [γn] using
    D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm (n := n)
      v L hL hv_meas hv_lip_euc M (by simpa [γn] using h_median_le)
        (by simpa [γn] using h_median_ge)
      r hr0 hr1 μv (by simpa [γn] using hμv) V hV_nonneg hV_le

/-- A convenient specialization of `D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm` with
`V = Var_γⁿ[Φ ∘ v]`. -/
lemma D0_pow_lower_bound_of_scaled_D0
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    let β : ℝ := r / (1 - r)
    let D0 : ℝ := (16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2)
    D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) := by
  classical
  intro β D0
  -- Mean and variance for `Φ ∘ v`.
  set μv : ℝ := ∫ x, stdNormalCDF (v x) ∂(γn n) with hμv_def
  set V : ℝ := gaussianVariance' n (fun x => stdNormalCDF (v x)) with hV_def
  have hV_nonneg : 0 ≤ V := by
    subst V
    simpa using (Gaussian.RobustBorell.gaussianVariance'_nonneg (n := n) (f := fun x => stdNormalCDF (v x)))
  have hV_le : V ≤ μv * (1 - μv) := by
    subst V
    -- Bhatia–Davis for `[0,1]`-valued functions.
    have hφ_meas : Measurable fun x : Fin n → ℝ => stdNormalCDF (v x) := by
      exact (stdNormalCDF_continuous.measurable.comp hv_meas)
    have hφ0 : ∀ x : Fin n → ℝ, 0 ≤ stdNormalCDF (v x) := by
      intro x; simpa using (stdNormalCDF_nonneg (v x))
    have hφ1 : ∀ x : Fin n → ℝ, stdNormalCDF (v x) ≤ 1 := by
      intro x; simpa using (stdNormalCDF_le_one (v x))
    have hle :=
      Gaussian.RobustBorell.gaussianVariance'_le_mean_mul_one_sub (n := n) (f := fun x => stdNormalCDF (v x))
        hφ_meas hφ0 hφ1
    have hmean_eq :
        gaussianMean n (fun x => stdNormalCDF (v x)) =
          ∫ x, stdNormalCDF (v x) ∂(γn n) := by
      change (∫ x, stdNormalCDF (v x) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
        ∫ x, stdNormalCDF (v x) ∂(γn n)
      rfl
    change gaussianVariance' n (fun x => stdNormalCDF (v x)) ≤
      (∫ x, stdNormalCDF (v x) ∂(γn n)) *
        (1 - ∫ x, stdNormalCDF (v x) ∂(γn n))
    simpa [hmean_eq] using hle
  have h :=
    D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm (n := n)
      v L hL hv_meas hv_lip_euc M
      h_median_le h_median_ge r hr0 hr1 μv (by simp [hμv_def]) V hV_nonneg hV_le
  simpa [hV_def] using h

/-- `D0_pow_lower_bound_of_median_of_le_meanTerm` with `V = Var_γ[Φ ∘ v]`, assuming
`Var_γ[Φ ∘ v] ≤ μv(1-μv)`: if `v` is `L`-Lipschitz with median `M` and
`D0 ^ (-(1-r)/r) ≥ exp(-M²/2)`, then `D0 ^ (-(1-r)/r) ≥ (c Var_γ[Φ ∘ v])^((1+L)²)`. -/
lemma D0_pow_lower_bound_of_median
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (D0 r : ℝ)
    (μv : ℝ)
    (hμv : μv = ∫ x, stdNormalCDF (v x) ∂(γn n))
    (hvar_le : gaussianVariance' n (fun x => stdNormalCDF (v x)) ≤ μv * (1 - μv))
    (hD0_exp :
      D0 ^ (-(1 - r) / r) ≥ Real.exp (-(M ^ 2) / 2)) :
    D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) := by
  have hvar_nonneg : 0 ≤ gaussianVariance' n (fun x => stdNormalCDF (v x)) := by
    unfold gaussianVariance'
    have hsq_nonneg :
        0 ≤ᵐ[Measure.pi (fun _ : Fin n => gaussianReal 0 1)]
          fun x => (stdNormalCDF (v x) - gaussianMean n (fun x => stdNormalCDF (v x))) ^ 2 := by
      refine ae_of_all _ (fun _ => sq_nonneg _)
    change 0 ≤
      ∫ x : Fin n → ℝ,
        (stdNormalCDF (v x) - gaussianMean n (fun x => stdNormalCDF (v x))) ^ 2
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    exact MeasureTheory.integral_nonneg_of_ae hsq_nonneg
  exact
    D0_pow_lower_bound_of_median_of_le_meanTerm (n := n) v L hL hv_meas hv_lip_euc M h_median_le
      h_median_ge D0 r
      μv hμv (gaussianVariance' n (fun x => stdNormalCDF (v x))) hvar_nonneg hvar_le hD0_exp

/-- `D0_pow_lower_bound_of_median` with the variance-vs-mean hypothesis for `stdNormalCDF ∘ v`
discharged. -/
lemma D0_pow_lower_bound_of_median'
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (D0 r : ℝ)
    (μv : ℝ)
    (hμv : μv = ∫ x, stdNormalCDF (v x) ∂(γn n))
    (hD0_exp :
      D0 ^ (-(1 - r) / r) ≥ Real.exp (-(M ^ 2) / 2)) :
    D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) := by
  -- Use the elementary variance bound `Var ≤ μ(1-μ)` for `[0,1]`-valued functions.
  have hvar_le :
      gaussianVariance' n (fun x => stdNormalCDF (v x)) ≤ μv * (1 - μv) := by
    have hvCDF_meas : Measurable (fun x => stdNormalCDF (v x)) :=
      stdNormalCDF_continuous.measurable.comp hv_meas
    have h :=
      gaussianVariance'_le_mean_mul_one_sub (n := n) (f := fun x => stdNormalCDF (v x)) hvCDF_meas
        (fun x => stdNormalCDF_nonneg _) (fun x => stdNormalCDF_le_one _)
    have hmean_eq :
        gaussianMean n (fun x => stdNormalCDF (v x)) =
          ∫ x, stdNormalCDF (v x) ∂(γn n) := by
      change (∫ x, stdNormalCDF (v x) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
        ∫ x, stdNormalCDF (v x) ∂(γn n)
      rfl
    have hraw :
        gaussianVariance' n (fun x => stdNormalCDF (v x)) ≤
          (∫ x, stdNormalCDF (v x) ∂(γn n)) *
            (1 - ∫ x, stdNormalCDF (v x) ∂(γn n)) := by
      simpa [hmean_eq] using h
    simpa [hμv] using hraw
  exact
    D0_pow_lower_bound_of_median (n := n) v L hL hv_meas hv_lip_euc M h_median_le h_median_ge D0 r μv
      hμv hvar_le
      hD0_exp

end

end

end Gaussian.RobustBorell
