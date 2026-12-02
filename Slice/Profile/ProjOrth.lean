import Probability.Average.Basic
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Lp.L2Inner
import Slice.Lp.L2InnerCentered
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection
import Slice.Profile.Degree1Span

/-!
# Orthogonality of the degree-1 remainder

`f - f^{=1}` is orthogonal to every centered coordinate indicator `ψ_i`.
-/

open Finset

namespace Slice
open Probability

open BigOperators Real Slice

variable {n m : ℕ}

/--
For `1 < m < n`, the remainder `f - f^{=1}` is orthogonal to every `ψ_i`:
`⟨f - f^{=1}, ψ_i⟩₂ = 0`.

The `ψ_j` are not orthogonal, so this is a computation: write `f^{=1} = ∑_j c_j ψ_j` with
`∑_j c_j = 0` (because `∑_j ψ_j = 0`), evaluate `⟨f^{=1}, ψ_i⟩` with the Gram formula
`span_centeredCoord_inner_formula`, and check that the normalization constant of `f^{=1}` cancels
the factor `σ² - τ`.
-/
lemma proj_orth (hm : 1 < m) (hmn : m < n) (f : Slice n m → ℝ) (i : Fin n) :
    l2Inner (fun S => f S - (f^{=1}) S) (centeredCoordIndicator i) = 0 := by
  have h_split : l2Inner (fun S => f S - (f^{=1}) S) (centeredCoordIndicator i) =
      l2Inner f (centeredCoordIndicator i) - l2Inner (f^{=1}) (centeredCoordIndicator i) := by
    unfold l2Inner avg
    rw [div_sub_div_same]
    congr 1
    rw [← Finset.sum_sub_distrib]
    congr 1
    ext S
    ring
  rw [h_split]
  set σ_sq : ℝ := (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2
  set τ : ℝ := -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))
  set coeff := (n : ℝ) * (n - 1 : ℝ) / ((m : ℝ) * (n - m : ℝ))
  have h_coeff_cancel : coeff * (σ_sq - τ) = 1 := by
    have hn : (n : ℝ) ≠ 0 := by simp; omega
    have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
    have h_nmr : (n - m : ℝ) ≠ 0 := by
      have h : m < n := hmn
      have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt h)).symm
      rw [this]
      simp
      omega
    have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
      have h1 : 1 < n := by omega
      have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
      linarith
    unfold σ_sq τ coeff
    field_simp [hn, hm_pos, h_nmr, h_nm1]
    ring
  have h_sum_inner_zero : ∑ j : Fin n, l2Inner f (centeredCoordIndicator j) = 0 := by
    unfold l2Inner avg
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have h_factor : ∑ S : Slice n m, ∑ j : Fin n, f S * centeredCoordIndicator j S =
        ∑ S : Slice n m, f S * (∑ j : Fin n, centeredCoordIndicator j S) := by
      congr 1; ext S
      rw [← Finset.mul_sum]
    rw [h_factor]
    simp only [sum_centeredCoordIndicator_eq_zero, mul_zero, Finset.sum_const_zero, zero_div]
  set c_j := fun j => coeff * l2Inner f (centeredCoordIndicator j)
  have h_f1_rep : ∀ S, (f^{=1}) S = ∑ j : Fin n, c_j j * centeredCoordIndicator j S := by
    intro S
    unfold degree1Projection
    simp only [c_j, coeff]
    rw [Finset.mul_sum]
    congr 1
    ext j
    ring
  have h_c_sum : ∑ j : Fin n, c_j j = 0 := by
    unfold c_j
    rw [← Finset.mul_sum]
    rw [h_sum_inner_zero]
    ring
  have h_formula := span_centeredCoord_inner_formula hm hmn c_j (f^{=1}) h_c_sum h_f1_rep i
  rw [h_formula]
  unfold c_j
  have h_C_eq : (m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) = σ_sq - τ := by
    simp only [σ_sq, τ]
    have hn : (n : ℝ) ≠ 0 := by simp; omega
    have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
      have h1 : 1 < n := by omega
      have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
      linarith
    field_simp [hn, h_nm1]
    ring
  rw [h_C_eq]
  conv_lhs =>
    arg 2
    rw [mul_comm coeff, mul_assoc]
  rw [h_coeff_cancel]
  ring


end Slice
