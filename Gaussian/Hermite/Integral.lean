
import Gaussian.Hermite.BaseCase
import Gaussian.Hermite.Derivative
import Gaussian.Hermite.Integrable
import Gaussian.Hermite.IntegralZero
import Gaussian.Hermite.ProductGrowth

/-!
# Hermite integrals against the standard Gaussian

The recursion `∫ h_m h_n dγ = m · ∫ h_{m-1} h_{n-1} dγ` (by Gaussian integration by parts) and
the norm identity `∫ h_n² dγ = n!`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory Gaussian Gaussian.Hermite

/-- `∫ h_0 h_n dγ = 1` if `n = 0` and `0` otherwise. -/
lemma integral_hermite_zero_mul (n : ℕ) :
    ∫ x, aeval x (hermite 0) * aeval x (hermite n) ∂(gaussianReal 0 1) =
      if n = 0 then 1 else 0 := by
  simp only [hermite_zero, map_one, one_mul]
  cases n with
  | zero => exact integral_hermite_zero
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact integral_hermite_pos_zero (n + 1) (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero n))

/-- **Recursion for Hermite integrals**: for `1 ≤ n`,
`∫ h_m h_n dγ = m · ∫ h_{m-1} h_{n-1} dγ`.

Proof, using the one-dimensional Gaussian integration by parts `gaussianIBP_1d_poly`:

1. Hermite recursion: `h_n = x·h_{n-1} - (n-1)·h_{n-2}`.
2. Substitute: `∫ h_m h_n dγ = ∫ x·h_m h_{n-1} dγ - (n-1) ∫ h_m h_{n-2} dγ`.
3. Integration by parts for `g = h_m h_{n-1}`:
   `∫ x·g dγ = ∫ g' dγ = m ∫ h_{m-1} h_{n-1} dγ + (n-1) ∫ h_m h_{n-2} dγ`.
4. The `(n-1)` terms cancel.

Iterating gives `∫ h_n² dγ = n!` (`integral_hermite_sq_gaussianReal`) and, with
`integral_hermite_zero_mul`, `∫ h_m h_n dγ = 0` for `m ≠ n`. -/
lemma integral_hermite_recursion (m n : ℕ) (hn : 1 ≤ n) :
    ∫ x, aeval x (hermite m) * aeval x (hermite n) ∂(gaussianReal 0 1) =
      m * ∫ x, aeval x (hermite (m - 1)) * aeval x (hermite (n - 1)) ∂(gaussianReal 0 1) := by
  -- Integration by parts `∫ x·g dγ = ∫ g' dγ` for `g = h_m h_{n-1}`
  let hm_fun : ℝ → ℝ := fun x => aeval x (hermite m)
  let hn1_fun : ℝ → ℝ := fun x => aeval x (hermite (n - 1))
  let g : ℝ → ℝ := fun x => hm_fun x * hn1_fun x
  have hg_diff : Differentiable ℝ g := by
    apply Differentiable.mul
    · exact differentiable_aeval_hermite m
    · exact differentiable_aeval_hermite (n - 1)
  have hg_growth : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
      ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z| ^ M) * Real.exp (z ^ 2 / 4) := by
    exact hermite_product_growth_for_ibp m (n - 1)
  have h_ibp : ∫ z, z * g z ∂(gaussianReal 0 1) = ∫ z, deriv g z ∂(gaussianReal 0 1) :=
    gaussianIBP_1d_poly g hg_diff hg_growth
  -- `g' = h_m' h_{n-1} + h_m h_{n-1}' = m h_{m-1} h_{n-1} + (n-1) h_m h_{n-2}`
  have h_deriv_g : ∀ x, deriv g x =
      (m : ℝ) * aeval x (hermite (m - 1)) * aeval x (hermite (n - 1)) +
        aeval x (hermite m) * ((n - 1 : ℕ) : ℝ) * aeval x (hermite (n - 1 - 1)) := by
    intro x
    have h1 : deriv g x = deriv hm_fun x * hn1_fun x + hm_fun x * deriv hn1_fun x :=
      deriv_mul (differentiable_aeval_hermite m).differentiableAt
          (differentiable_aeval_hermite (n - 1)).differentiableAt
    simp only [hm_fun, hn1_fun] at h1
    rw [h1, deriv_aeval_hermite m, deriv_aeval_hermite (n - 1)]
    ring
  -- The recursion `h_n = x·h_{n-1} - (n-1)·h_{n-2}`
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simp only [Nat.cast_sub hn, Nat.cast_one]
  have h_recur : ∀ x, aeval x (hermite n) =
      x * aeval x (hermite (n - 1)) - ((n - 1 : ℕ) : ℝ) * aeval x (hermite (n - 1 - 1)) := by
    intro x
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => rw [← h1]
    rw [aeval_hermite_succ]
  conv_lhs =>
    arg 2; ext x
    rw [h_recur x]
  rw [show (fun x => aeval x (hermite m) * (x * aeval x (hermite (n - 1)) -
        ((n - 1 : ℕ) : ℝ) * aeval x (hermite (n - 1 - 1)))) =
      (fun x => x * g x - ((n - 1 : ℕ) : ℝ) * (aeval x (hermite m) * aeval x (hermite (n - 1 - 1)))) by
    funext x; simp only [g, hm_fun, hn1_fun]; ring]
  rw [integral_sub]
  rotate_left
  · -- Integrability of x * g = x * (h_m * h_{n-1})
    exact x_mul_hermite_mul_hermite_integrable_gaussianReal m (n - 1)
  · -- Integrability of (n-1) * (h_m * h_{n-2})
    exact const_mul_hermite_mul_hermite_integrable_gaussianReal ((n - 1 : ℕ) : ℝ) m (n - 1 - 1)
  rw [integral_const_mul (μ := gaussianReal 0 1) (r := ((n - 1 : ℕ) : ℝ))
    (f := fun a : ℝ => (aeval a (hermite m) * aeval a (hermite (n - 1 - 1))))]
  rw [h_ibp]
  conv_lhs =>
    arg 1; arg 2; ext x
    rw [h_deriv_g x]
  rw [integral_add]
  rotate_left
  · -- Integrability of m * h_{m-1} * h_{n-1}
    have heq : (fun x => (m : ℝ) * aeval x (hermite (m - 1)) * aeval x (hermite (n - 1))) =
        (fun x => (m : ℝ) * (aeval x (hermite (m - 1)) * aeval x (hermite (n - 1)))) := by
      funext x; ring
    rw [heq]
    exact const_mul_hermite_mul_hermite_integrable_gaussianReal (m : ℝ) (m - 1) (n - 1)
  · -- Integrability of h_m * (n-1) * h_{n-2}
    have heq : (fun x => aeval x (hermite m) * ((n - 1 : ℕ) : ℝ) * aeval x (hermite (n - 1 - 1))) =
        (fun x => ((n - 1 : ℕ) : ℝ) * (aeval x (hermite m) * aeval x (hermite (n - 1 - 1)))) := by
      funext x; ring
    rw [heq]
    exact const_mul_hermite_mul_hermite_integrable_gaussianReal ((n - 1 : ℕ) : ℝ) m (n - 1 - 1)
  rw [show (fun x => (m : ℝ) * aeval x (hermite (m - 1)) * aeval x (hermite (n - 1))) =
      (fun x => (m : ℝ) * (aeval x (hermite (m - 1)) * aeval x (hermite (n - 1)))) by
    funext x; ring]
  rw [integral_const_mul (μ := gaussianReal 0 1) (r := (m : ℝ))
    (f := fun x : ℝ => aeval x (hermite (m - 1)) * aeval x (hermite (n - 1)))]
  rw [show (fun x => aeval x (hermite m) * ((n - 1 : ℕ) : ℝ) * aeval x (hermite (n - 1 - 1))) =
      (fun x => ((n - 1 : ℕ) : ℝ) * (aeval x (hermite m) * aeval x (hermite (n - 1 - 1)))) by
    funext x; ring]
  rw [integral_const_mul (μ := gaussianReal 0 1) (r := ((n - 1 : ℕ) : ℝ))
    (f := fun x : ℝ => aeval x (hermite m) * aeval x (hermite (n - 1 - 1)))]
  -- The `(n-1)` terms cancel
  ring


/-- The `L²` norm identity for Hermite polynomials: `∫ h_n(x)² dγ(x) = n!`. -/
theorem integral_hermite_sq_gaussianReal (n : ℕ) :
    ∫ x, (aeval x (hermite n))^2 ∂(gaussianReal 0 1) = n.factorial := by
  -- Induction using `integral_hermite_recursion`
  induction n with
  | zero =>
    simp only [hermite_zero, map_one, one_pow, Nat.factorial_zero, Nat.cast_one]
    have : (gaussianReal 0 1 : Measure ℝ).real Set.univ = 1 := probReal_univ
    rw [integral_const, smul_eq_mul, mul_one]
    exact this
  | succ n ih =>
    rw [show (fun x => (aeval x (hermite (n + 1)))^2) =
        (fun x => aeval x (hermite (n + 1)) * aeval x (hermite (n + 1))) by
      funext x; ring]
    rw [integral_hermite_recursion (n + 1) (n + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [show (fun x => aeval x (hermite n) * aeval x (hermite n)) =
        (fun x => (aeval x (hermite n))^2) by funext x; ring]
    rw [ih]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
end Gaussian
