import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
open Finset

namespace Gaussian

namespace Hermite

open BigOperators Real Polynomial

noncomputable section

variable {n : ℕ}

/-! # Polynomial growth bound for Hermite polynomials

Each Hermite polynomial satisfies `|h_n(x)| ≤ C_n (1 + |x|^n)`. Bounds of this form supply the
growth hypothesis of Gaussian integration by parts, `gaussianIBP_1d_poly`
(in `Gaussian.IBP.PolyGrowth.OneDim`). -/

/-- Hermite polynomials have polynomial growth: there is `C > 0` with
`|h_n(x)| ≤ C · (1 + |x|^n)` for all `x`.

`h_n` has degree `n`, so `|h_n(x)| ≤ ∑ᵢ |aᵢ| |x|^i`, and `|x|^i ≤ 1 + |x|^n` for `i ≤ n`. The
constant is `1 + ∑ᵢ |aᵢ|`, where `aᵢ` are the coefficients of `h_n`. -/
lemma hermite_polynomial_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |aeval x (hermite n)| ≤ C * (1 + |x| ^ n) := by
  -- Map hermite n from ℤ[X] to ℝ[X]
  let p : ℝ[X] := Polynomial.map (algebraMap ℤ ℝ) (hermite n)
  have hp : ∀ y : ℝ, aeval y (hermite n) = p.eval y := fun y => by
    simp only [p, ← Polynomial.eval_map_algebraMap]
  -- Sum of absolute values of coefficients
  let C₀ : ℝ := ∑ i ∈ Finset.range (n + 1), |p.coeff i|
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  use C₀ + 1
  constructor
  · linarith
  intro x
  rw [hp]
  have hdeg : p.natDegree = n := by
    simp only [p]
    rw [(Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]
  rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < n + 1)]
  -- Triangle inequality: |∑ a_i x^i| ≤ ∑ |a_i x^i|
  calc |∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (n + 1), |p.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (n + 1), |p.coeff i| * |x| ^ i := by
        congr 1; ext i
        rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (n + 1), |p.coeff i| * (1 + |x| ^ n) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        -- For i ∈ [0, n], |x|^i ≤ max(1, |x|^n) ≤ 1 + |x|^n
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases le_or_gt |x| 1 with hx | hx
        · -- |x| ≤ 1: |x|^i ≤ 1 ≤ 1 + |x|^n
          calc |x| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
            _ ≤ 1 + |x| ^ n := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
        · -- |x| > 1: |x|^i ≤ |x|^n ≤ 1 + |x|^n
          calc |x| ^ i ≤ |x| ^ n := pow_le_pow_right₀ hx.le hi'
            _ ≤ 1 + |x| ^ n := le_add_of_nonneg_left (by linarith)
    _ = C₀ * (1 + |x| ^ n) := by rw [← Finset.sum_mul]
    _ ≤ (C₀ + 1) * (1 + |x| ^ n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

end

end Hermite

end Gaussian
