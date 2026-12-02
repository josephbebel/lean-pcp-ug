import Gaussian.RobustBorell.DerivativeBound.OneFunc.NoMemLp
import Gaussian.RobustBorell.ExpSquared.ScaledD0
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.Section6.Input
import Gaussian.RobustBorell.Weight.Bridge.Basic
import Gaussian.RobustBorell.DerivativeChain.NumericHelpers

/-!
# One-function derivative lower bound from the β-scaled moment bound

This file proves the Section 6 lower bound on `dR_t/dt` of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*, with the reverse-Hölder weight bound `E_ρ exp(β Q) ≤ D0` taken in the
β-scaled form `D0 = (16π)^(β(1+k_t)²) * exp(β M²/2)`, `M` a median of `v_t`:

1. `oneFuncExpSquared_bound_paper_scaledD0_of_numeric` gives this moment bound,
2. `vt_h_weight_of_scaled_D0` turns it into the reverse-Hölder weight bound, and
3. `derivative_lower_bound_1_func_discharge_memLp_of_integrable_exp_mul_quadraticFormQ` gives the
   derivative bound.

The theorem assumes `β M²/((1+ρ)(1-A)) ≤ β M²/2` for every `M`, with `A = 4β k_t(t)²/(1+ρ)`.
Since `0 ≤ A < 1` and `ρ < 1` give `(1+ρ)(1-A) < 2`, this fails at `M = 1` whenever `β > 0`, so the
hypotheses of `derivative_lower_bound_1_func_section6_scaledD0_of_numeric` are never satisfied for
`0 < r < 1`. The usable form of the argument is
`derivative_lower_bound_1_func_section6_paperMoment_simplified_of_numeric`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

lemma ornsteinUhlenbeck'_interior_of_uniform_interior
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_uniform_interior : ∀ x, (0 : ℝ) < f x ∧ f x < 1) :
    ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
  intro x
  refine ⟨?_, ?_⟩
  · refine ornsteinUhlenbeck'_pos (n := n) (t := t) (f := f) (x := x)
      (hf_pos := fun y => (hf_uniform_interior y).1)
      (hf_bdd := fun y => (hf_range y).2) hf_meas
  · refine ornsteinUhlenbeck'_lt_one (n := n) (t := t) (f := f) (x := x)
      (hf_lt := fun y => (hf_uniform_interior y).2)
      (hf_nonneg := fun y => (hf_range y).1) hf_meas

/--
Lower bound on `dR_t/dt` for one function, from the β-scaled moment bound: for `0 < ρ < 1`,
`t > 0`, `0 < r < 1`, under the numeric hypotheses `hA`, `h_pref` and `h_M2`,
`dR_t/dt ≥ ρ/(2π sqrt(1-ρ²)) * (c * Var(f))^((1+k_t(t))²) * E_ρ[|∇v_t(X) - ∇v_t(Y)|^(2r)]^(1/r)`.

The hypothesis `h_M2` (for all `M`) contradicts `hA` when `r > 0`: at `M = 1` it requires
`(1+ρ)(1-A) ≥ 2`, while `ρ < 1` and `0 ≤ A < 1`. So this statement holds vacuously.
-/
theorem derivative_lower_bound_1_func_section6_scaledD0_of_numeric
    (F : BoundedSmoothGrowth3Input n)
    (I : Section6UniformInterior F)
    (t : ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- Numeric hypotheses for the β-scaled moment bound.
    (hA : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (h_pref :
      Real.sqrt (2 / (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) ≤
        (16 * Real.pi) ^ ((r / (1 - r)) * (1 + k_t t) ^ 2))
    (h_M2 :
      ∀ M : ℝ,
        (r / (1 - r)) * M ^ 2 /
              ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) ≤
            (r / (1 - r)) * M ^ 2 / 2)
    : deriv (fun s => R_t s F.f F.f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
        (c * gaussianVariance' n F.f)^((1 + k_t t)^2) *
      (gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i, (gradient' (v_t t F.f) x i - gradient' (v_t t F.f) y i) ^ 2) ^ r)) ^
          (1/r) := by
  classical
  let f := F.f
  have hf0 : ∀ x, 0 ≤ f x := fun x => (F.range01 x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (F.range01 x).2
  have hf_interior : ∀ x, (0 : ℝ) < f x ∧ f x < 1 :=
    I.strict
  have hPt_interior :
      ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f) (t := t)
      (hf_meas := F.measurable) (hf_range := F.range01) (hf_uniform_interior := hf_interior)

  -- Choose a median `M` for `v_t t f`.
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f)
      F.measurable

  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := beta_nonneg_of_r (r := r) hr0 hr1

  -- `v_t` is `k_t(t)`-Lipschitz for the Euclidean metric on `GaussianSpaceEuc n`.
  have hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp) :=
    HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc (n := n) (t := t) ht (f := f)
      (hf_smooth := F.smooth_two)
      (hf_bound := fun x => by
        have hx := F.range01 x
        exact ⟨hx.1, hx.2⟩)
      (hf_grad_growth := F.gradGrowth)
      (hf_interior := hPt_interior)

  have h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    -- Integrability of `exp(β Q)` under `A < 1`.
    simpa [β] using
      (Gaussian.RobustBorell.integrable_exp_mul_quadraticFormQ_paper_euc (n := n) (ρ := ρ) (β := β) hρ hβ0
        (v := v_t t f) (L := k_t t) (k_t_pos t ht) hv_lip_euc (M := M)
        (h_median_le := by simpa using hMle) (h_median_ge := by simpa using hMge)
        (hA := by
          simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA))

  have h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        (16 * Real.pi) ^ (β * (1 + k_t t) ^ 2) *
          Real.exp (β * M ^ 2 / 2) := by
    simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_scaledD0_of_numeric (n := n)
        (ρ := ρ) (β := β) (L := k_t t) (M := M) (v := v_t t f)
        (hρ := hρ) (hβ := hβ0) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
        (h_median_le := hMle) (h_median_ge := hMge)
        (hA := by
          simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA)
        (h_pref := by simpa [β] using h_pref)
        (h_M2 := by simpa [β] using h_M2 M))

  have h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
          (-(1 - r) / r) ≥
        (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) := by
    -- `vt_h_weight_of_scaled_D0` from the integrability and the β-scaled moment bound.
    have h :=
      Gaussian.RobustBorell.vt_h_weight_of_scaled_D0 (n := n)
        (f := f) (t := t) (ρ := ρ) (r := r)
        (hf_meas := F.measurable) (hf0 := hf0) (hf1 := hf1)
        (ht := ht) (hρ := hρ) (hr0 := hr0) (hr1 := hr1)
        (L := k_t t) (k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
        (M := M) (h_median_le := hMle) (h_median_ge := hMge)
        (hf_interior := hPt_interior)
        (h_int := by simpa [β] using h_int)
        (h_moment := by
          simpa [β] using h_moment)
    simpa using h

  -- Apply the core derivative lower bound, discharging the `MemLp` hypotheses.
  exact
    derivative_lower_bound_1_func_discharge_memLp_of_integrable_exp_mul_quadraticFormQ (n := n)
      (f := f) (t := t) (ρ := ρ)
      (h_range := F.range01) (ε := I.ε) (hε := I.pos) (hε_half := I.le_half)
      (hf_uniform_interior := I.uniform)
      (hf_meas := F.measurable) (hf_smooth := F.smooth)
      (hf_grad_growth := F.gradGrowth) (hf_hess_growth := F.hessGrowth)
      (hf_third_growth := F.thirdGrowth)
      (hρ := hρ) (ht := ht) (r := r) (hr0 := hr0) (hr1 := hr1)
      (h_weight := by simpa using h_weight)
      (h_int := by simpa [β] using h_int)

end

end Gaussian.RobustBorell
