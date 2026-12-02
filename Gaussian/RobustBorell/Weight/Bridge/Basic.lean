import Gaussian.RobustBorell.Weight.Algebra
import Gaussian.RobustBorell.Weight.Analytic

/-!
# Robust Borell (one function): the weight input from a scaled `D0` bound

This file combines

* an upper bound on the reverse-Hölder weight moment
  `E_ρ[exp(β * Q(v_t(X), v_t(Y), ρ))] ≤ D0`, with `β = r/(1 - r)` and
  `D0 = (16π)^(β(1+L)²) exp(β M²/2)`, plus integrability, and
* the lower bound on `D0^(-(1-r)/r)` from the median and mean-median lemmas,

into the `h_weight` inequality used in the reverse-Hölder derivative bound of Section 6 of
Mossel–Neeman. The moment upper bound and integrability are hypotheses.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
The weight input of Section 6 from the scaled `D0` bound. Let `0 < ρ < 1`, `0 < r < 1`,
`β = r/(1 - r)`, `t > 0`, and `f` measurable with values in `[0,1]`. Assume

* `M` is a median of `v_t t f`,
* `v_t t f` is Euclidean `L`-Lipschitz with `L > 0`,
* `P_t f ∈ (0,1)` everywhere (to identify `stdNormalCDF ∘ v_t = P_t f` in the `D0`-power step),
* the weight integrand `exp(β Q(v_t(X), v_t(Y); ρ))` is integrable, and
* `E_ρ[exp(β Q)] ≤ (16π)^(β(1+L)²) exp(β M²/2)`.

Then `E_ρ[exp(β Q)]^(-(1-r)/r) ≥ (c * Var(f))^((1+L)^2)`.
-/
lemma vt_h_weight_of_scaled_D0
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r : ℝ)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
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
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        (16 * Real.pi) ^ ((r / (1 - r)) * (1 + L) ^ 2) *
          Real.exp ((r / (1 - r)) * M ^ 2 / 2)) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥
      (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
  classical
  -- Define the scaled parameters `β` and `D0`.
  set β : ℝ := r / (1 - r)
  set D0 : ℝ := (16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2)

  have hD0_pow :
      D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
    -- The mean/median-to-`D0` power bound.
    have h :=
      vt_D0_pow_lower_bound_of_scaled_D0 (n := n) (f := f)
        (t := t) ht (r := r) hr0 hr1
        (L := L) hL (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
        (hv_lip_euc := hv_lip_euc) (M := M) (h_median_le := h_median_le) (h_median_ge := h_median_ge)
        (hf_interior := hf_interior)
    simpa [β, D0] using h

  -- Convert `E ≤ D0` into `E^(-(1-r)/r) ≥ D0^(-(1-r)/r)` and chain with `hD0_pow`.
  have :=
    Gaussian.RobustBorell.h_weight_of_weight_moment_upper_bound (n := n)
      (ρ := ρ) (r := r) (_hρ := hρ) (hr0 := hr0) (hr1 := hr1)
      (v := v_t t f) (D0 := D0)
      (h_int := by simpa [β] using h_int)
      (h_moment := by simpa [β, D0] using h_moment)
      (A := (c * gaussianVariance' n f) ^ ((1 + L) ^ 2))
      (hD0_pow := by simpa [D0] using hD0_pow)
  simpa [β] using this

end

end Gaussian.RobustBorell
