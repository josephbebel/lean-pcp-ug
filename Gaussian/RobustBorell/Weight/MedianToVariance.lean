import Gaussian.RobustBorell.DerivativeBound.D0PowHelpers
import Gaussian.RobustBorell.Weight.Analytic
import Gaussian.RobustBorell.Vt.Median

/-!
# Median of `v_t` and the variance of `f`

A step used repeatedly in Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*. For `v_t = Φ⁻¹ ∘ P_t f` (with `P_t` the Ornstein–Uhlenbeck semigroup), `L`-Lipschitz in
the Euclidean metric, and a median `M` of `v_t` under the standard Gaussian measure, it proves
`exp(-M²/2) ≥ (c · Var(f))^((1+L)²)`, where `c = reverseHolderConst = 1/(32π)`.

The proof combines `exp_neg_median_sq_half_lower_bound` (the mean–median comparison, giving
`exp(-M²/2) ≥ (μ(1-μ)/2)^((1+L)²)` with `μ = E[Φ(v_t)] = E[f]`) with `Var(f) ≤ E[f](1-E[f])` for
`[0,1]`-valued `f` and `c ≤ 1/2`.

The Lipschitz constant is taken in the Euclidean metric, where Section 6 controls it by `k_t t`;
the sup metric on `Fin n → ℝ` would give a worse constant.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- If `f` is measurable and `[0,1]`-valued, `P_t f` takes values in `(0,1)`, `v_t t f` is
`L`-Lipschitz in the Euclidean metric and `M` is a median of `v_t t f` under the standard Gaussian
measure, then `exp(-M²/2) ≥ (c · Var(f))^((1+L)²)`. -/

lemma vt_exp_neg_median_sq_half_ge_cVar_euc
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M})
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-(M ^ 2) / 2) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
  classical
  have hμ :
      (∫ x, stdNormalCDF (v_t t f x) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) =
        gaussianMean n f := by
    simpa using
      integral_stdNormalCDF_v_t_eq_gaussianMean (n := n) (f := f) (t := t) (hf_meas := hf_meas)
        (hf0 := hf0) (hf1 := hf1) (ht := ht.le) (hf_interior := hf_interior)

  have hV_le : gaussianVariance' n f ≤ gaussianMean n f * (1 - gaussianMean n f) := by
    simpa using gaussianVariance'_le_mean_mul_one_sub (n := n) f hf_meas hf0 hf1

  have hv_meas : Measurable (v_t t f) := DerivativeLowerBound.measurable_v_t (n := n) t f hf_meas
  have hmed :=
    exp_neg_median_sq_half_lower_bound (n := n) (v := v_t t f) (L := L) hL
      (hv_meas := by simpa using hv_meas) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := by simpa using h_median_le) (h_median_ge := by simpa using h_median_ge)
  set μv : ℝ := ∫ x, stdNormalCDF (v_t t f x) ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))
  have hμv : μv = gaussianMean n f := by simpa [μv] using hμ

  have hV_nonneg : 0 ≤ gaussianVariance' n f := gaussianVariance'_nonneg (n := n) f
  have hbase_le : c * gaussianVariance' n f ≤ μv * (1 - μv) / 2 := by
    have hc : (c : ℝ) ≤ 1 / 2 := Gaussian.RobustBorell.c_le_one_half
    have hμ1 : 0 ≤ μv * (1 - μv) := by
      have : 0 ≤ gaussianMean n f * (1 - gaussianMean n f) := le_trans hV_nonneg hV_le
      simpa [hμv] using this
    have hV_le' : gaussianVariance' n f ≤ μv * (1 - μv) := by simpa [hμv] using hV_le
    have := mul_le_mul_of_nonneg_left hV_le' (le_of_lt reverseHolderConst_pos)
    have hcc : c * (μv * (1 - μv)) ≤ (1 / 2) * (μv * (1 - μv)) := by
      exact mul_le_mul_of_nonneg_right hc hμ1
    have : c * gaussianVariance' n f ≤ (1 / 2) * (μv * (1 - μv)) := le_trans this hcc
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

  have hs_nonneg : 0 ≤ (1 + L) ^ 2 := by nlinarith
  have hpow_le :
      (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) ≤ (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) := by
    refine Real.rpow_le_rpow ?_ hbase_le hs_nonneg
    exact mul_nonneg (le_of_lt reverseHolderConst_pos) hV_nonneg

  have hmed' :
      Real.exp (-(M ^ 2) / 2) ≥ (μv * (1 - μv) / 2) ^ ((1 + L) ^ 2) := by
    simpa [μv] using hmed

  exact ge_trans hmed' (by simpa [ge_iff_le] using hpow_le)

/-- The same bound as `vt_exp_neg_median_sq_half_ge_cVar_euc`, with identical hypotheses. -/
lemma vt_exp_neg_median_sq_half_ge_cVar
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M})
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-(M ^ 2) / 2) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
  simpa using
    vt_exp_neg_median_sq_half_ge_cVar_euc (n := n) (f := f) (t := t) (ht := ht)
      (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (L := L) (hL := hL) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := h_median_le) (h_median_ge := h_median_ge) (hf_interior := hf_interior)

end

end Gaussian.RobustBorell
