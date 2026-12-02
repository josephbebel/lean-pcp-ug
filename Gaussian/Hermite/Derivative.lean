import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.Hermite.Multi
open Finset

namespace Gaussian

namespace Hermite

open BigOperators Real MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal InnerProductSpace

noncomputable section

variable {n : ℕ}

/-! # Derivatives of univariate Hermite polynomials

The derivative formula `h'_n = n · h_{n-1}` for the probabilists' Hermite polynomials, in
polynomial, evaluated and `deriv` forms, and differentiability of `x ↦ h_n(x)`. -/

/-- The derivative formula `h'_n = n · h_{n-1}` for the probabilists' Hermite polynomials.

The proof is by strong induction using the recursion `h_{n+1} = X · h_n - h'_n`. -/
theorem derivative_hermite (n : ℕ) : Polynomial.derivative (hermite n) = n • hermite (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [hermite_zero, derivative_C, zero_smul]
    | 1 =>
      -- `hermite 1 = X` and `hermite 0 = 1`.
      simp only [hermite_succ, hermite_zero, eq_intCast, Int.cast_one, mul_one, derivative_one,
        sub_zero, derivative_X, tsub_self, nsmul_one, Nat.cast_one]
    | n + 2 =>
      -- `h_{n+2} = X · h_{n+1} - h'_{n+1}`
      rw [hermite_succ, derivative_sub, derivative_mul, derivative_X]
      simp only [one_mul]
      -- Induction hypothesis at `n + 1`: `h'_{n+1} = (n+1) · h_n`
      have ih1 : derivative (hermite (n + 1)) = (n + 1) • hermite n := by
        have h := ih (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h
        exact h
      rw [ih1]
      -- Induction hypothesis at `n`: `h'_n = n · h_{n-1}`
      have ih0 : derivative (hermite n) = n • hermite (n - 1) := ih n (by omega)
      rw [Polynomial.derivative_smul, ih0]
      -- Three-term recurrence `h_{n+1} = X · h_n - n · h_{n-1}`
      have hrec : hermite (n + 1) = X * hermite n - n • hermite (n - 1) := by
        rw [hermite_succ, ih0]
      show _ = (n + 2) • hermite (n + 1)
      rw [hrec]
      rw [nsmul_sub, smul_smul]
      rw [smul_smul]
      -- Both sides equal `(n+2) X h_n - (n+2) n h_{n-1}`
      ring

/-- The derivative formula evaluated at a point: `h_n'(x) = n · h_{n-1}(x)`. -/
theorem aeval_derivative_hermite (n : ℕ) (x : ℝ) :
    aeval x (Polynomial.derivative (hermite n)) = n * aeval x (hermite (n - 1)) := by
  rw [derivative_hermite, map_nsmul, nsmul_eq_mul]

/-- The derivative formula in `deriv` form: `(x ↦ h_n(x))' = x ↦ n · h_{n-1}(x)`. -/
lemma deriv_aeval_hermite (n : ℕ) :
    deriv (fun x => aeval x (hermite n)) = fun x => (n : ℝ) * aeval x (hermite (n - 1)) := by
  funext x
  -- Map `hermite n` from `ℤ[X]` to `ℝ[X]`
  let p : ℝ[X] := Polynomial.map (algebraMap ℤ ℝ) (hermite n)
  have hp : ∀ y : ℝ, aeval y (hermite n) = p.eval y := fun y => by
    simp only [p, ← eval_map_algebraMap]
  simp_rw [hp]
  rw [Polynomial.deriv]
  -- derivative commutes with map
  have hderiv : Polynomial.derivative p = Polynomial.map (algebraMap ℤ ℝ) (Polynomial.derivative (hermite n)) := by
    simp only [p, Polynomial.derivative_map]
  rw [hderiv, derivative_hermite]
  rw [eval_map_algebraMap, map_nsmul, nsmul_eq_mul]

/-- `x ↦ h_n(x)` is differentiable on `ℝ`. -/
lemma differentiable_aeval_hermite (n : ℕ) : Differentiable ℝ (fun x : ℝ => aeval x (hermite n)) := by
  -- Map `hermite n` from `ℤ[X]` to `ℝ[X]`
  let p : ℝ[X] := Polynomial.map (algebraMap ℤ ℝ) (hermite n)
  have hp : ∀ y : ℝ, aeval y (hermite n) = p.eval y := fun y => by
    simp only [p, ← eval_map_algebraMap]
  simp_rw [hp]
  exact Polynomial.differentiable p
end
end Hermite

end Gaussian
