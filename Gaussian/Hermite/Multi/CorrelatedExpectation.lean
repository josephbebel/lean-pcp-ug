import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Gaussian.NoiseStability.Expectation
import Gaussian.Hermite.Multi.Index
import Gaussian.Hermite.CorrelatedExpectation

/-!
# Correlated expectation of normalized multivariate Hermite polynomials

For `ρ`-correlated standard Gaussian vectors `X, Y` in `ℝⁿ` (`gaussianExpectation`), the
normalized Hermite polynomials satisfy `𝔼[Ĥ_α(X) Ĥ_β(Y)] = ρ^{|α|} δ_{α,β}`. This is derived from
the unnormalized formula `correlatedExpectation_hermiteMulti` by dividing out the constants
`√(∏ᵢ αᵢ!)`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory Gaussian

/-- Correlated expectation for the normalized multivariate Hermite basis: for `0 ≤ ρ ≤ 1`,
`𝔼_ρ[Ĥ_α(X) Ĥ_β(Y)] = ρ^{|α|} δ_{α,β}`. -/
theorem correlatedExpectation_hermiteNormalizedMulti (α β : Fin n → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    gaussianExpectation ρ (fun x y =>
      hermiteNormalizedMulti (n := n) α x * hermiteNormalizedMulti (n := n) β y) =
        if α = β then ρ ^ (multiDegree α) else 0 := by
  classical
  -- Reduce to the unnormalized formula.
  have h := correlatedExpectation_hermiteMulti (n := n) α β ρ hρ
  -- Pull out the normalization constants.
  set dα : ℝ := ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)
  set dβ : ℝ := ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ)
  have hdα_ne : dα ≠ 0 := by
    have : 0 < dα := by
      have : 0 < ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ) :=
        Finset.prod_pos (fun i _ =>
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (α i))))
      simpa only [gt_iff_lt] using this
    exact ne_of_gt this
  have hdβ_ne : dβ ≠ 0 := by
    have : 0 < dβ := by
      have : 0 < ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ) :=
        Finset.prod_pos (fun i _ =>
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (β i))))
      simpa only [gt_iff_lt] using this
    exact ne_of_gt this
  -- `gaussianExpectation` is an integral, so constants factor out.
  have h_factor :
      gaussianExpectation (n := n) ρ (fun x y =>
        hermiteNormalizedMulti (n := n) α x * hermiteNormalizedMulti (n := n) β y) =
        (1 / (dα * dβ)) *
          gaussianExpectation (n := n) ρ (fun x y => hermiteMulti (n := n) α x * hermiteMulti (n := n) β y) := by
    unfold gaussianExpectation hermiteNormalizedMulti
    -- Expand the integrand and pull out the constants `dα⁻¹` and `dβ⁻¹`.
    simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, integral_const_mul, mul_inv_rev,
      one_mul, dα, dβ]
  -- Substitute the unnormalized formula.
  rw [h_factor, h]
  by_cases hαβ : α = β
  · subst hαβ
    -- Cancel `∏ (α i)!` against `dα^2`.
    have h_dsq : dα * dα = ∏ i : Fin n, ((α i).factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      simp only [Nat.cast_nonneg', Real.mul_self_sqrt]
    have hdβ_eq : dβ = dα := by
      simp only [dβ, dα]
    have hdα_mul_ne : dα * dα ≠ 0 := mul_ne_zero hdα_ne hdα_ne
    have hprod_ne : (∏ i : Fin n, ((α i).factorial : ℝ)) ≠ 0 := by
      have : 0 < ∏ i : Fin n, ((α i).factorial : ℝ) :=
        Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (α i)))
      exact ne_of_gt this
    simp only [hdβ_eq, h_dsq, div_eq_mul_inv, one_mul, ↓reduceIte, mul_comm, ne_eq, hprod_ne,
      not_false_eq_true, mul_inv_cancel_right₀]
  · simp only [one_div, mul_inv_rev, hαβ, ↓reduceIte, mul_zero]
end Gaussian
