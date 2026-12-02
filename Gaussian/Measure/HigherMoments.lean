import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Third and fourth moments of the standard Gaussian

The raw moments `E[Z³] = 0` and `E[Z⁴] = 3` of `Z ~ N(0,1)`, computed as iterated derivatives
of the moment generating function at `0`.
-/

namespace ProbabilityTheory

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- The third moment of the standard Gaussian vanishes: `E[Z³] = 0` for `Z ~ N(0,1)`. -/
lemma integral_pow_three_gaussianReal_zero_one :
    (∫ x, x ^ (3 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) = 0 := by
  -- Convert to an iterated derivative of the MGF at 0.
  have h_mgf :
      (∫ x, x ^ (3 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) =
        iteratedDeriv 3 (mgf (fun x : ℝ => x) (gaussianReal (0 : ℝ) (1 : NNReal))) 0 := by
    symm
    -- The moment generating function of a Gaussian is finite everywhere.
    have h0 :
        (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x)
          (gaussianReal (0 : ℝ) (1 : NNReal))) := by
      simp [integrableExpSet_fun_id_gaussianReal]
    simpa using
      (iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
        (μ := gaussianReal (0 : ℝ) (1 : NNReal)) h0 3)
  -- The moment generating function of `N(0,1)` is `t ↦ exp(t²/2)`; differentiate it three times.
  rw [h_mgf]
  have hmgf :
      mgf (fun x : ℝ => x) (gaussianReal (0 : ℝ) (1 : NNReal)) =
        fun t : ℝ => rexp ((t ^ 2) / 2) := by
    ext t
    simp [mgf_fun_id_gaussianReal]
  rw [hmgf]
  -- f(t) = exp(t²/2)
  -- f'  = t exp(t²/2)
  -- f'' = (1 + t²) exp(t²/2)
  -- f''' = (3t + t³) exp(t²/2), which vanishes at 0
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 :
      deriv (fun t : ℝ => rexp (t ^ 2 / 2)) = fun t : ℝ => t * rexp (t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop)]
    have hpow2 : deriv (fun u : ℝ => u ^ 2) t = (2 : ℝ) * t := by
      simp
    have hinner : deriv (fun u : ℝ => u ^ 2 / 2) t = t := by
      simp [deriv_div_const, hpow2]
    simp [hinner, mul_comm]
  rw [h1]
  have h2 :
      deriv (fun t : ℝ => t * rexp (t ^ 2 / 2)) =
        fun t : ℝ => (1 + t ^ 2) * rexp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    simp [h1]
    ring
  rw [h2]
  have h3 :
      deriv (fun t : ℝ => (1 + t ^ 2) * rexp (t ^ 2 / 2)) =
        fun t : ℝ => (3 * t + t ^ 3) * rexp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    have hder1 : deriv (fun t : ℝ => 1 + t ^ 2) = fun t : ℝ => 2 * t := by
      ext t
      have hpow2 : deriv (fun u : ℝ => u ^ 2) t = (2 : ℝ) * t := by
        simp
      simp [hpow2]
    simp [h1]
    ring
  rw [h3]
  simp

/-- The fourth moment of the standard Gaussian: `E[Z⁴] = 3` for `Z ~ N(0,1)`. -/
lemma integral_pow_four_gaussianReal_zero_one :
    (∫ x, x ^ (4 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) = 3 := by
  -- Convert to an iterated derivative of the MGF at 0.
  have h_mgf :
      (∫ x, x ^ (4 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) =
        iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal (0 : ℝ) (1 : NNReal))) 0 := by
    symm
    have h0 :
        (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x)
          (gaussianReal (0 : ℝ) (1 : NNReal))) := by
      simp [integrableExpSet_fun_id_gaussianReal]
    simpa using
      (iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
        (μ := gaussianReal (0 : ℝ) (1 : NNReal)) h0 4)
  rw [h_mgf]
  have hmgf :
      mgf (fun x : ℝ => x) (gaussianReal (0 : ℝ) (1 : NNReal)) =
        fun t : ℝ => rexp ((t ^ 2) / 2) := by
    ext t
    simp [mgf_fun_id_gaussianReal]
  rw [hmgf]
  -- Differentiate `exp(t²/2)` four times; the fourth derivative is
  -- `(3 + 6t² + t⁴) exp(t²/2)`, which equals `3` at `0`.
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 :
      deriv (fun t : ℝ => rexp (t ^ 2 / 2)) = fun t : ℝ => t * rexp (t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop)]
    have hpow2 : deriv (fun u : ℝ => u ^ 2) t = (2 : ℝ) * t := by
      simp
    have hinner : deriv (fun u : ℝ => u ^ 2 / 2) t = t := by
      simp [deriv_div_const, hpow2]
    simp [hinner, mul_comm]
  have h2 :
      deriv (fun t : ℝ => t * rexp (t ^ 2 / 2)) =
        fun t : ℝ => (1 + t ^ 2) * rexp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    simp [h1]
    ring
  have h3 :
      deriv (fun t : ℝ => (1 + t ^ 2) * rexp (t ^ 2 / 2)) =
        fun t : ℝ => (3 * t + t ^ 3) * rexp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    have hder1 : deriv (fun t : ℝ => 1 + t ^ 2) = fun t : ℝ => 2 * t := by
      ext t
      have hpow2 : deriv (fun u : ℝ => u ^ 2) t = (2 : ℝ) * t := by
        simp
      simp [hpow2]
    simp [h1]
    ring
  have h4 :
      deriv (fun t : ℝ => (3 * t + t ^ 3) * rexp (t ^ 2 / 2)) =
        fun t : ℝ => (3 + 6 * t ^ 2 + t ^ 4) * rexp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
    have hlin : deriv (fun t : ℝ => 3 * t + t ^ 3) = fun t : ℝ => 3 + 3 * t ^ 2 := by
      ext t
      have hpow3 : deriv (fun u : ℝ => u ^ 3) t = (3 : ℝ) * t ^ 2 := by
        simp
      have hf : DifferentiableAt ℝ (fun u : ℝ => 3 * u) t := by
        fun_prop
      have hg : DifferentiableAt ℝ (fun u : ℝ => u ^ 3) t := by
        fun_prop
      have hadd :=
        (deriv_fun_add (x := t) (f := fun u : ℝ => 3 * u) (g := fun u : ℝ => u ^ 3) hf hg)
      have hderlin : deriv (fun u : ℝ => 3 * u) t = 3 := by
        have hd : DifferentiableAt ℝ (fun u : ℝ => u) t := by
          fun_prop
        calc
          deriv (fun u : ℝ => 3 * u) t = (3 : ℝ) * deriv (fun u : ℝ => u) t := by
            simp [deriv_const_mul (c := (3 : ℝ)) (d := fun u : ℝ => u) (x := t) hd]
          _ = 3 := by simp
      simpa [hderlin, hpow3] using hadd
    simp [hlin, h1]
    ring
  rw [h1, h2, h3, h4]
  simp

end

end ProbabilityTheory
