import Gaussian.RobustBorell.DerivativeBound.ConcentrationRouteA
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Median comparison for the `D0^(...)` lower bound

For an `L`-Lipschitz `v` (Euclidean metric) with median `M` and `μ = E_γ[Φ(v)]`, this file proves

* `μ(1-μ) ≤ 2 exp(-M² / (2(1+L)²))` (`mean_median_moment_bound_of_lipschitz`), from the
  mean–median comparison `mean_median_bound_of_lipschitz_euc` applied to `v` or `-v`, and
* `exp(-M²/2) ≥ (μ(1-μ)/2)^((1+L)²)` (`exp_neg_median_sq_half_lower_bound`).

`Gaussian.RobustBorell.DerivativeBound.D0Pow` combines the second bound with a bound on the
exponential weight moment `D0` to get `D0 ^ (-(1-r)/r) ≥ (const * variance)^((1+L)^2)`.
-/

section

variable {n : ℕ}

/-- The standard Gaussian measure `γₙ = gaussianPi n` on `Fin n → ℝ`. -/
private abbrev γn (n : ℕ) : Measure (Fin n → ℝ) :=
  gaussianPi n

/-- If `v` is `L`-Lipschitz in the Euclidean metric and `M` is a median of `v` under `γₙ`, then
`μ(1-μ) ≤ 2 exp(-M² / (2(1+L)²))` for `μ = E_γ[Φ(v)]`. -/
lemma mean_median_moment_bound_of_lipschitz
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M}) :
    let μv : ℝ := ∫ x, stdNormalCDF (v x) ∂(γn n)
    μv * (1 - μv) ≤ 2 * Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := by
  classical
  intro μv
  have : IsProbabilityMeasure (γn n) := by
    simpa [γn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => gaussianReal 0 1))
  by_cases hM : M ≤ 0
  · -- case `M ≤ 0`: the `N ≤ 0` bound applies to `v` directly
    have hμ_le :
        (∫ x, stdNormalCDF (v x) ∂(γn n)) ≤ 2 * Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := by
      have hmed_le' :
          (1 / 2 : ENNReal) ≤
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M} := by
        simpa [γn] using h_median_le
      simpa [γn] using
        mean_median_bound_of_lipschitz_euc (n := n) v L hL hv_meas hv_lip_euc M hmed_le' hM
    -- `μ(1-μ) ≤ μ`.
    have hμv_le : μv * (1 - μv) ≤ μv := by
      have : 0 ≤ μv := by
        have hnn : 0 ≤ᵐ[γn n] fun x => stdNormalCDF (v x) :=
          Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg _)
        simpa [μv] using MeasureTheory.integral_nonneg_of_ae hnn
      have h1 : 1 - μv ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_left h1 this
      simpa [mul_assoc, mul_left_comm, mul_comm, μv] using this
    exact le_trans hμv_le (by simpa [μv] using hμ_le)
  · -- case `M > 0`: apply the `N ≤ 0` bound to `-v` at `-M`, which bounds `1 - μ`
    have hM' : -M ≤ 0 := by linarith
    let v' : (Fin n → ℝ) → ℝ := fun x => -v x
    have hv'_meas : Measurable v' := hv_meas.neg
    have hv'_lip_euc :
        LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v' x.ofLp) := by
      -- `dist (-a) (-b) = dist a b`
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      simpa [v', dist_neg_neg] using hv_lip_euc.dist_le_mul x y
    have hmed_le' :
        (1 / 2 : ENNReal) ≤ (γn n) {x | v' x ≤ -M} := by
      -- `{ -v ≤ -M } = { v ≥ M }`
      simpa [v', neg_le_neg_iff, γn] using h_median_ge
    have hμ'_le :
        (∫ x, stdNormalCDF (v' x) ∂(γn n)) ≤ 2 * Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := by
      have hmed_le'' :
          (1 / 2 : ENNReal) ≤
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v' x ≤ -M} := by
        simpa [γn] using hmed_le'
      have := mean_median_bound_of_lipschitz_euc (n := n) v' L hL hv'_meas hv'_lip_euc (-M)
        hmed_le'' hM'
      simpa [γn, v', pow_two] using this
    have hμv_le : μv * (1 - μv) ≤ 1 - μv := by
      -- `μ(1-μ) ≤ 1-μ` since `μ ≤ 1`.
      have hμv_le_one : μv ≤ 1 := by
        have hmono :
            (∫ x, stdNormalCDF (v x) ∂(γn n)) ≤ ∫ _x, (1 : ℝ) ∂(γn n) := by
          refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const 1) ?_
          · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg _)
          · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_le_one _)
        have : (∫ _x, (1 : ℝ) ∂(γn n)) = 1 := by
          simp [MeasureTheory.integral_const, MeasureTheory.Measure.real,
            IsProbabilityMeasure.measure_univ]
        linarith [hmono, this]
      have hnonneg : 0 ≤ 1 - μv := by linarith
      have := mul_le_mul_of_nonneg_right hμv_le_one hnonneg
      simpa [mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg, μv, pow_two] using this
    -- `∫ Φ(-v) = 1 - ∫ Φ(v)`
    have hμ_neg : (∫ x, stdNormalCDF (v' x) ∂(γn n)) = 1 - μv := by
      have hvCDF_meas : Measurable fun x => stdNormalCDF (v x) :=
        (stdNormalCDF_continuous.measurable.comp hv_meas)
      have hvCDF_int : Integrable (fun x => stdNormalCDF (v x)) (γn n) := by
        refine Integrable.of_bound (C := (1 : ℝ)) hvCDF_meas.aestronglyMeasurable ?_
        refine Filter.Eventually.of_forall (fun x => ?_)
        have h0 : 0 ≤ stdNormalCDF (v x) := stdNormalCDF_nonneg _
        have h1 : stdNormalCDF (v x) ≤ 1 := stdNormalCDF_le_one _
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
      have hpoint : ∀ x, stdNormalCDF (v' x) = 1 - stdNormalCDF (v x) := by
        intro x
        simp [v', stdNormalCDF_neg]
      have h_int_one : (∫ _x, (1 : ℝ) ∂(γn n)) = 1 := by
        simp [MeasureTheory.integral_const, MeasureTheory.Measure.real, IsProbabilityMeasure.measure_univ]
      -- Integrate pointwise identity `Φ(-v)=1-Φ(v)`.
      calc
        (∫ x, stdNormalCDF (v' x) ∂(γn n))
            = ∫ x, (1 - stdNormalCDF (v x)) ∂(γn n) := by
                refine MeasureTheory.integral_congr_ae ?_
                exact Filter.Eventually.of_forall (fun x => hpoint x)
        _ = (∫ _x, (1 : ℝ) ∂(γn n)) - ∫ x, stdNormalCDF (v x) ∂(γn n) := by
              simp [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hvCDF_int]
        _ = 1 - μv := by
              simp [μv, h_int_one]
    have h_one_sub_le : 1 - μv ≤ 2 * Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := by
      simpa [hμ_neg, μv] using hμ'_le
    exact le_trans hμv_le (by simpa [μv] using h_one_sub_le)

/-- If `v` is `L`-Lipschitz in the Euclidean metric and `M` is a median of `v` under `γₙ`, then
`exp(-M²/2) ≥ (μ(1-μ)/2)^((1+L)²)` for `μ = E_γ[Φ(v)]`. -/
lemma exp_neg_median_sq_half_lower_bound
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M}) :
    let μv : ℝ := ∫ x, stdNormalCDF (v x) ∂(γn n)
    Real.exp (-(M ^ 2) / 2) ≥ (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) := by
  classical
  intro μv
  have : IsProbabilityMeasure (γn n) := by
    simpa [γn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => gaussianReal 0 1))
  have hm :
      μv * (1 - μv) ≤ 2 * Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := by
    simpa [μv] using
      mean_median_moment_bound_of_lipschitz (n := n) v L hL hv_meas hv_lip_euc M h_median_le h_median_ge
  have hbase :
      μv * (1 - μv) / 2 ≤ Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := by
    have hpos : 0 < Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2)) := Real.exp_pos _
    nlinarith [hm]
  -- Raise to the power `(1+L)^2`.
  have hpow :
      (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) ≤
        (Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2))) ^ ((1 + L) ^ 2) := by
    have h_nonneg : 0 ≤ μv * (1 - μv) / 2 := by
      -- `μv*(1-μv) ≥ 0` since `0 ≤ μv ≤ 1`.
      have hμv_nonneg : 0 ≤ μv := by
        have hnn : 0 ≤ᵐ[γn n] fun x => stdNormalCDF (v x) :=
          Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg _)
        simpa [μv] using MeasureTheory.integral_nonneg_of_ae hnn
      have hμv_le_one : μv ≤ 1 := by
        have hmono :
            (∫ x, stdNormalCDF (v x) ∂(γn n)) ≤ ∫ _x, (1 : ℝ) ∂(γn n) := by
          refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const 1) ?_
          · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg _)
          · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_le_one _)
        have : (∫ _x, (1 : ℝ) ∂(γn n)) = 1 := by
          simp [MeasureTheory.integral_const, MeasureTheory.Measure.real,
            IsProbabilityMeasure.measure_univ]
        linarith [hmono, this]
      have h_one_sub : 0 ≤ 1 - μv := by linarith
      have hmul : 0 ≤ μv * (1 - μv) := mul_nonneg hμv_nonneg h_one_sub
      nlinarith
    exact Real.rpow_le_rpow h_nonneg hbase (by nlinarith : (0 : ℝ) ≤ (1 + L) ^ 2)
  -- Simplify the RHS power using `exp` algebra: `(exp a) ^ b = exp (a*b)`.
  have hexp :
      (Real.exp (-(M ^ 2) / (2 * (1 + L) ^ 2))) ^ ((1 + L) ^ 2) =
        Real.exp (-(M ^ 2) / 2) := by
    have h := (Real.exp_mul (-(M ^ 2) / (2 * (1 + L) ^ 2)) ((1 + L) ^ 2))
    -- `(-(M^2)/(2*(1+L)^2)) * (1+L)^2 = -(M^2)/2`.
    have : (-(M ^ 2) / (2 * (1 + L) ^ 2)) * ((1 + L) ^ 2) = (-(M ^ 2) / 2) := by
      field_simp
    simpa [this] using h.symm
  have : (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) ≤ Real.exp (-(M ^ 2) / 2) := by
    simpa [hexp] using hpow
  simpa [ge_iff_le] using this

end
end

end Gaussian.RobustBorell
