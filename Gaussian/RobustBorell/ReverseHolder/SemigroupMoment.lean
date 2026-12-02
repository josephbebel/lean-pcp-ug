import Gaussian.RobustBorell.ReverseHolder.WeightMoment
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.Measure.Variance
open Finset

namespace Gaussian

open RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- **Proven** version using `L := n * k_t t` with smooth f.

This is the fully proven variant of `reverse_holder_derivative_bound_of_vt_weight_moment_bound_kt`,
using the Lipschitz bound from `lipschitzWith_v_t_smooth` which gives constant `n * k_t t`.

**Note**: The Lipschitz constant is `n * k_t t` (not `k_t t`) due to using sup norm on `Fin n → ℝ`.
This affects the λ condition. The exponent `(1 + k_t t)^2` is inherited from the base theorem. -/
theorem reverse_holder_derivative_bound_of_vt_weight_moment_bound_n_kt
    {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ) (t ρ r M : ℝ)
    (ht : 0 < t) (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    -- Smoothness hypotheses for the proven Lipschitz bound
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    -- Median hypotheses
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) {x | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) {x | v_t t f x ≥ M})
    -- λ condition with n * k_t t
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * ((n : ℝ) * k_t t) ^ 2 < 1)
    (hD0_pow :
      ((2 / Real.sqrt (1 - (2 * (r / (1 - r)) / (1 - ρ)) * ((n : ℝ) * k_t t) ^ 2)) *
          Real.exp ((2 * (r / (1 - r)) / (1 - ρ)) * M ^ 2 /
            (2 * (1 - (2 * (r / (1 - r)) / (1 - ρ)) * ((n : ℝ) * k_t t) ^ 2)))) ^ (-(1 - r) / r) ≥
        (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2))
    (h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    gaussianExpectation ρ (fun x y =>
          Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
      (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) ≥
    (c * gaussianVariance' n f)^((1 + k_t t)^2) *
    (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by
  have hL : 0 < (n : ℝ) * k_t t := mul_pos (Nat.cast_pos.mpr hn) (k_t_pos t ht)
  have hv_lip_euc_sharp :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp) :=
    HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc (n := n) (t := t) ht (f := f)
      (hf_smooth := hf_smooth)
      (hf_bound := fun x => by
        have hx := hf_bound x
        exact ⟨hx.1, hx.2⟩)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := hf_interior)
  have hv_lip_euc :
      LipschitzWith ⟨(n : ℝ) * k_t t, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp) := by
    refine hv_lip_euc_sharp.weaken ?_
    have hk : 0 ≤ k_t t := (k_t_pos t ht).le
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.2 hn)
    have := mul_le_mul_of_nonneg_right hn' hk
    change k_t t ≤ (n : ℝ) * k_t t
    simpa only [one_mul] using this
  simpa using
    reverse_holder_derivative_bound_of_vt_weight_moment_bound
      (n := n) (f := f) (t := t) (ρ := ρ) (r := r) (L := (n : ℝ) * k_t t) (M := M)
      hρ hr0 hr1 hL hv_lip_euc h_median_le h_median_ge hlam hD0_pow h_memlp_f h_memlp_g

end Gaussian
