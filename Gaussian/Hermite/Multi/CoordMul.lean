import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Gaussian.Hermite.BaseCase
import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.Index

/-!
# Coordinate recursion for multivariate Hermite polynomials

For the product Hermite polynomial `H_α(x) = ∏ᵢ h_{αᵢ}(xᵢ)` (`hermiteMulti`), multiplication by
a coordinate satisfies `x_i * H_α = H_{α+e_i} + α_i * H_{α-e_i}`. It follows from the univariate
recurrence `x h_m = h_{m+1} + m h_{m-1}` applied in coordinate `i`.
-/

namespace Gaussian
open Polynomial
/-- Coordinate recursion for multivariate Hermite polynomials:
`x_i * H_α = H_{α+e_i} + α_i * H_{α-e_i}`. -/
lemma coord_mul_hermiteMulti (α : Fin n → ℕ) (i : Fin n) (x : Fin n → ℝ) :
    x i * hermiteMulti (n := n) α x =
      hermiteMulti (n := n) (addUnit (n := n) α i) x +
        (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x := by
  classical
  -- Factor out the product over coordinates `j ≠ i`.
  set C := ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (α j)) with hC_def
  have h_prod :
      hermiteMulti (n := n) α x = aeval (x i) (hermite (α i)) * C := by
    simp only [hermiteMulti]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval (x j) (hermite (α j)))
      (Finset.mem_univ i)]
  have h_prod_add :
      hermiteMulti (n := n) (addUnit (n := n) α i) x =
        aeval (x i) (hermite (α i + 1)) * C := by
    simp only [hermiteMulti, addUnit]
    rw [← Finset.mul_prod_erase Finset.univ (fun j =>
        aeval (x j) (hermite (if i = j then α j + 1 else α j)))
      (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl ?_
      intro j hj
      have hij : i ≠ j := by
        have hji : j ≠ i := by simpa [Finset.mem_erase] using hj
        exact Ne.symm hji
      simp [hij]
  have h_prod_sub :
      hermiteMulti (n := n) (subUnit (n := n) α i) x =
        aeval (x i) (hermite (α i - 1)) * C := by
    simp only [hermiteMulti, subUnit]
    rw [← Finset.mul_prod_erase Finset.univ (fun j =>
        aeval (x j) (hermite (if i = j then α j - 1 else α j)))
      (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl ?_
      intro j hj
      have hij : i ≠ j := by
        have hji : j ≠ i := by simpa [Finset.mem_erase] using hj
        exact Ne.symm hji
      simp [hij]
  -- Univariate recursion: `x * h_m(x) = h_{m+1}(x) + m * h_{m-1}(x)`.
  have h_univ :
      x i * aeval (x i) (hermite (α i)) =
        aeval (x i) (hermite (α i + 1)) + (α i : ℝ) * aeval (x i) (hermite (α i - 1)) := by
    have h := aeval_hermite_succ (n := α i) (x := x i)
    nlinarith
  rw [h_prod, h_prod_add, h_prod_sub]
  calc
    x i * (aeval (x i) (hermite (α i)) * C)
        = (x i * aeval (x i) (hermite (α i))) * C := by ring
    _ = (aeval (x i) (hermite (α i + 1)) + (α i : ℝ) * aeval (x i) (hermite (α i - 1))) * C := by
        simpa using congrArg (fun t => t * C) h_univ
    _ = aeval (x i) (hermite (α i + 1)) * C + (α i : ℝ) * (aeval (x i) (hermite (α i - 1)) * C) := by ring
end Gaussian
