import Gaussian.Hermite.BaseCase
import Gaussian.Hermite.GrowthForIBP
import Gaussian.Hermite.Integrable

/-!
# Hermite polynomials of positive degree have Gaussian mean zero

`∫ h_n dγ = 0` for `n ≥ 1`, by strong induction using the recursion
`h_{n+2} = x·h_{n+1} - (n+1)·h_n` and Gaussian integration by parts.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory Gaussian Gaussian.Hermite

/-- Every Hermite polynomial `h_n` with `n ≥ 1` has mean zero under the standard Gaussian.

The proof is by strong induction: `h_{n+2} = x·h_{n+1} - (n+1)·h_n`, and by Gaussian
integration by parts (Stein's identity) `∫ x·h_{n+1} dγ = ∫ h_{n+1}' dγ = (n+1)·∫ h_n dγ`, so the
two terms cancel. -/
lemma integral_hermite_pos_zero (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, aeval x (hermite n) ∂(gaussianReal 0 1) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega  -- contradiction with hn
    | 1 => exact integral_hermite_one
    | n + 2 =>
      -- `∫ h_{n+2} dγ = ∫ x·h_{n+1} dγ - (n+1)·∫ h_n dγ = (n+1)·∫ h_n dγ - (n+1)·∫ h_n dγ = 0`
      have heq : (fun x : ℝ => aeval x (hermite (n + 2))) =
          (fun x : ℝ => x * aeval x (hermite (n + 1)) - (n + 1 : ℝ) * aeval x (hermite n)) := by
        funext x
        rw [aeval_hermite_succ]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      simp_rw [heq]
      -- Integration by parts `∫ x·g dγ = ∫ g' dγ` for `g = h_{n+1}`
      let g := fun x : ℝ => aeval x (hermite (n + 1))
      have hg_diff : Differentiable ℝ g := differentiable_aeval_hermite (n + 1)
      have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
        hermite_growth_for_gaussianIBP (n + 1)
      have h_ibp : ∫ z, z * g z ∂(gaussianReal 0 1) = ∫ z, deriv g z ∂(gaussianReal 0 1) :=
        gaussianIBP_1d_poly g hg_diff hg_growth
      -- deriv g = (n+1) * h_n by deriv_aeval_hermite
      have h_deriv_g : deriv g = fun x => (↑(n + 1) : ℝ) * aeval x (hermite n) := by
        funext x
        simp only [g, deriv_aeval_hermite]
        simp only [Nat.add_sub_cancel]
      rw [h_deriv_g] at h_ibp
      have hcast : (↑(n + 1) : ℝ) = ↑n + 1 := by push_cast; ring
      simp only [g] at h_ibp
      calc ∫ x, (x * aeval x (hermite (n + 1)) - (↑n + 1) * aeval x (hermite n)) ∂(gaussianReal 0 1)
          = ∫ x, x * aeval x (hermite (n + 1)) ∂(gaussianReal 0 1) -
            ∫ x, (↑n + 1) * aeval x (hermite n) ∂(gaussianReal 0 1) := by
            rw [integral_sub]
            · -- Integrability of x * h_{n+1}
              exact x_mul_hermite_integrable_gaussianReal (n + 1)
            · -- Integrability of (n+1) * h_n
              exact const_mul_hermite_integrable_gaussianReal (↑n + 1) n
        _ = ∫ x, x * aeval x (hermite (n + 1)) ∂(gaussianReal 0 1) -
            (↑n + 1) * ∫ x, aeval x (hermite n) ∂(gaussianReal 0 1) := by
            rw [integral_const_mul (μ := gaussianReal 0 1) (r := (↑n + 1 : ℝ))
              (f := fun x : ℝ => aeval x (hermite n))]
        _ = ∫ z, (↑(n + 1) : ℝ) * aeval z (hermite n) ∂(gaussianReal 0 1) -
            (↑n + 1) * ∫ x, aeval x (hermite n) ∂(gaussianReal 0 1) := by
            rw [h_ibp]
        _ = (↑n + 1) * ∫ z, aeval z (hermite n) ∂(gaussianReal 0 1) -
            (↑n + 1) * ∫ x, aeval x (hermite n) ∂(gaussianReal 0 1) := by
            rw [hcast]
            rw [integral_const_mul (μ := gaussianReal 0 1) (r := (↑n + 1 : ℝ))
              (f := fun x : ℝ => aeval x (hermite n))]
        _ = 0 := by ring
end Gaussian
