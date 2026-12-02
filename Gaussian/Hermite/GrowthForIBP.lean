import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Gaussian.Hermite.PolynomialBound
import Gaussian.Hermite.Derivative

/-!
# Hermite growth bounds for Gaussian integration by parts

The bound `|h_n(z)| + |h'_n(z)| ≤ C (1 + |z|^m) exp(z²/4)`, which is the growth hypothesis of
the one-dimensional Gaussian integration-by-parts lemma `gaussianIBP_1d_poly`.
-/

open Finset

namespace Gaussian

namespace Hermite

open BigOperators Real Polynomial

noncomputable section

variable {n : ℕ}

/-- There are `C > 0` and `m ≥ 0` with `|h_n(z)| + |h_n'(z)| ≤ C (1 + |z|^m) exp(z²/4)` for all
`z`, the growth hypothesis of `gaussianIBP_1d_poly`. One can take `m = n`. -/
lemma hermite_growth_for_ibp (n : ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, |aeval z (hermite n)| + |deriv (fun x => aeval x (hermite n)) z| ≤
        C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) := by
  -- Bounds for `h_n` and `h_{n-1}` (the derivative is `n h_{n-1}`)
  obtain ⟨C_n, hC_n_pos, hC_n⟩ := hermite_polynomial_bound n
  obtain ⟨C_n1, hC_n1_pos, hC_n1⟩ := hermite_polynomial_bound (n - 1)
  use C_n + 2 * n * C_n1 + 1, n
  refine ⟨by positivity, Nat.cast_nonneg n, fun z => ?_⟩
  have hexp : 1 ≤ Real.exp (z ^ 2 / 4) := Real.one_le_exp (by positivity : 0 ≤ z ^ 2 / 4)
  rw [deriv_aeval_hermite]
  -- `1 + |z|^(n-1) ≤ 2 (1 + |z|^n)`
  have h_pow_bound : 1 + |z| ^ (n - 1) ≤ 2 * (1 + |z| ^ n) := by
    rcases le_or_gt |z| 1 with hle | hgt
    · -- |z| ≤ 1: |z|^{n-1} ≤ 1, so LHS ≤ 2
      have h1 : |z| ^ (n - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
      have h2 : 0 ≤ |z| ^ n := pow_nonneg (abs_nonneg _) _
      linarith
    · -- |z| > 1: |z|^{n-1} ≤ |z|^n
      have h1 : |z| ^ (n - 1) ≤ |z| ^ n := pow_le_pow_right₀ hgt.le (Nat.sub_le n 1)
      have h2 : 1 ≤ |z| ^ n := one_le_pow₀ hgt.le
      linarith
  have habs : |↑n * aeval z (hermite (n - 1))| ≤ n * |aeval z (hermite (n - 1))| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hpow_nonneg : 0 ≤ 1 + |z| ^ n := by positivity
  have hpow_eq : |z| ^ n = |z| ^ (n : ℝ) := (Real.rpow_natCast |z| n).symm
  calc |aeval z (hermite n)| + |↑n * aeval z (hermite (n - 1))|
      ≤ |aeval z (hermite n)| + n * |aeval z (hermite (n - 1))| := by linarith
    _ ≤ C_n * (1 + |z| ^ n) + n * (C_n1 * (1 + |z| ^ (n - 1))) := by
        gcongr
        · exact hC_n z
        · exact hC_n1 z
    _ = C_n * (1 + |z| ^ n) + n * C_n1 * (1 + |z| ^ (n - 1)) := by ring
    _ ≤ C_n * (1 + |z| ^ n) + n * C_n1 * (2 * (1 + |z| ^ n)) := by gcongr
    _ = (C_n + 2 * n * C_n1) * (1 + |z| ^ n) := by ring
    _ ≤ (C_n + 2 * n * C_n1 + 1) * (1 + |z| ^ n) := by
        have h : 0 ≤ 1 * (1 + |z| ^ n) := by positivity
        linarith
    _ ≤ (C_n + 2 * n * C_n1 + 1) * (1 + |z| ^ n) * Real.exp (z ^ 2 / 4) := by
        have hC : 0 ≤ C_n + 2 * n * C_n1 + 1 := by positivity
        have hprod : 0 ≤ (C_n + 2 * n * C_n1 + 1) * (1 + |z| ^ n) := mul_nonneg hC hpow_nonneg
        calc (C_n + 2 * n * C_n1 + 1) * (1 + |z| ^ n)
            = (C_n + 2 * n * C_n1 + 1) * (1 + |z| ^ n) * 1 := by ring
          _ ≤ (C_n + 2 * n * C_n1 + 1) * (1 + |z| ^ n) * Real.exp (z ^ 2 / 4) := by
              apply mul_le_mul_of_nonneg_left hexp hprod
    _ = (C_n + 2 * ↑n * C_n1 + 1) * (1 + |z| ^ (↑n : ℝ)) * Real.exp (z ^ 2 / 4) := by
        simp only [hpow_eq]

/-- The growth bound `|h_n(z)| + |h_n'(z)| ≤ C (1 + |z|^m) exp(z²/4)` required by
`gaussianIBP_1d_poly`; the same statement as `hermite_growth_for_ibp`. -/
lemma hermite_growth_for_gaussianIBP (n : ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, |aeval z (hermite n)| + |deriv (fun x => aeval x (hermite n)) z| ≤
      C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
  hermite_growth_for_ibp n
