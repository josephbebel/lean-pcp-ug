import Gaussian.RobustBorell.DerivativeBound.D0Pow
import Gaussian.RobustBorell.Vt.Median
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.Measure.Range01.Integrable

/-!
# Robust Borell (one function): analytic facts for the weight bound

In the one-function derivative lower bound `Gaussian.RobustBorell.derivative_lower_bound_1_func`
(Section 6 of Mossel–Neeman), the weight hypothesis `h_weight` asks for a lower bound
`E[exp(β Q)]^{-(1-r)/r} ≥ (c · Var f)^{(1+k_t)²}`. This file proves the parts of that bound that
follow from general facts:

* converting the median information for `v_t` into the `D0^(...)` lower bound,
  with the mean term `μ(1-μ)` instantiated using `μ = E[f]`;
* identifying `stdNormalCDF ∘ v_t = P_t f` pointwise, hence also in expectation.

The exp-moment upper bound of the paper's one-function exp-squared lemma, which produces an
explicit `D0` with the correct `β`-scaling, is not part of this file.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The standard Gaussian product measure `gaussianPi n` on `ℝⁿ`. -/
private abbrev γn (n : ℕ) : Measure (Fin n → ℝ) :=
  gaussianPi n

lemma stdNormalCDF_v_t_eq_ornsteinUhlenbeck'
    (f : (Fin n → ℝ) → ℝ) (t : ℝ) (_hf_meas : Measurable f)
    (_hf0 : ∀ x, 0 ≤ f x) (_hf1 : ∀ x, f x ≤ 1)
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    (fun x => stdNormalCDF (v_t t f x)) = ornsteinUhlenbeck' n t f := by
  funext x
  have hx : (0 : ℝ) < ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x < 1 := hf_interior x
  -- `v_t t f x = stdNormalQuantile (P_t f x)` by definition.
  simp [v_t, v_t', stdNormalQuantile_spec _ hx.1 hx.2]

lemma integral_stdNormalCDF_v_t_eq_gaussianMean
    (f : (Fin n → ℝ) → ℝ) (t : ℝ) (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 ≤ t)
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, stdNormalCDF (v_t t f x) ∂(γn n)) = gaussianMean n f := by
  have hPt :
      (fun x => stdNormalCDF (v_t t f x)) = ornsteinUhlenbeck' n t f :=
    stdNormalCDF_v_t_eq_ornsteinUhlenbeck' (n := n) f t hf_meas hf0 hf1 hf_interior
  -- Mean preservation: `E[P_t f] = E[f]`.
  have hf_int : Integrable f (γn n) := by
    simpa [γn] using integrable_of_nonneg_le_one (n := n) (f := f) hf_meas hf0 hf1
  have hmean_pres :
      gaussianMean n (ornsteinUhlenbeck' n t f) = gaussianMean n f :=
    ornsteinUhlenbeck'_preserves_mean (n := n) (f := f)
      (by simpa [γn] using hf_int) t ht
  -- Rewrite the integral using `hPt` and unfold `gaussianMean`.
  have : (∫ x, stdNormalCDF (v_t t f x) ∂(γn n)) = gaussianMean n (ornsteinUhlenbeck' n t f) := by
    simp [γn, hPt]
  exact this.trans hmean_pres

/--
`D0`-power bound specialized to `v = v_t t f`: for `f` with values in `[0,1]`, `0 < r < 1`, `v_t t f`
`L`-Lipschitz (Euclidean norm) with median `M`, and `P_t f ∈ (0,1)`, setting `β = r/(1-r)` and
`D0 = (16π)^{β(1+L)²} exp(β M²/2)`,
`D0^(-(1-r)/r) ≥ (c * Var(f))^((1+L)^2)`, where `c = reverseHolderConst` and `Var(f)` is
`gaussianVariance' n f`.

The mean term of `D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm_gaussianPi` is instantiated by
`E[f]`, using `Var(f) ≤ E[f](1 - E[f])`. This lemma does not produce an exp-moment upper bound.
-/
lemma vt_D0_pow_lower_bound_of_scaled_D0
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (L : ℝ) (hL : 0 < L)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤ (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤ (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M})
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    let β : ℝ := r / (1 - r)
    let D0 : ℝ := (16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2)
    D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
  classical
  intro β D0
  -- Set `μv = E[Φ(v_t)] = E[P_t f] = E[f]`.
  set μv : ℝ := gaussianMean n f with hμv
  have hμv_eq :
      μv = ∫ x, stdNormalCDF (v_t t f x) ∂(γn n) := by
    subst μv
    symm
    simpa using integral_stdNormalCDF_v_t_eq_gaussianMean (n := n)
      (f := f) (t := t) (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1) (ht := ht.le)
      (hf_interior := hf_interior)
  -- Variance bound: `Var(f) ≤ μ(1-μ)` for `[0,1]`-valued `f`.
  have hV_nonneg : 0 ≤ gaussianVariance' n f := gaussianVariance'_nonneg (n := n) f
  have hV_le :
      gaussianVariance' n f ≤ μv * (1 - μv) := by
    subst μv
    simpa using gaussianVariance'_le_mean_mul_one_sub (n := n) f hf_meas hf0 hf1
  -- Apply the general `scaled D0` lemma with `V = gaussianVariance' n f`.
  have h :=
    D0_pow_lower_bound_of_scaled_D0_of_le_meanTerm_gaussianPi (n := n)
      (v := v_t t f) (L := L) hL
      (hv_meas := by
        simpa using (DerivativeLowerBound.measurable_v_t (n := n) t f hf_meas))
      (hv_lip_euc := hv_lip_euc)
      (M := M)
      (h_median_le := h_median_le) (h_median_ge := h_median_ge)
      (r := r) hr0 hr1
      (μv := μv)
      (hμv := by
        -- rewrite the integral into the explicit `Measure.pi` form.
        simp [hμv_eq, γn])
      (V := gaussianVariance' n f) (hV_nonneg := hV_nonneg) (hV_le := hV_le)
  simpa [β, D0] using h

end

end Gaussian.RobustBorell
