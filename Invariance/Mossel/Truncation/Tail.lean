import Invariance.Mossel.Truncation.ProductPerturbation

/-!
# Tail perturbation bounds for Mossel's truncation functional

This file formalizes the deterministic truncation estimate used in the proof
of Mossel's Theorem 4.2:

`|ζ(a+b)-ζ(a)| ≤ ∑ᵢ (|aᵢ bᵢ| + bᵢ²)`

in the case relevant to the paper, where the original bounded polynomial value
`a+b` lies in `[0,1]^k`.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/--
Scalar tail bound for `ζ`: if `a+b ∈ [0,1]`, then the truncation of `a` is at
most `b²`.
-/
theorem truncScalar_le_sq_tail_of_add_mem_Icc
    {a b : ℝ} (h0 : 0 ≤ a + b) (h1 : a + b ≤ 1) :
    truncScalar a ≤ b ^ (2 : ℕ) := by
  have h :=
    truncScalar_add_le_sq_of_base_mem_Icc
      (a := a + b) (b := -b) h0 h1
  simpa [add_assoc, add_comm, add_left_comm] using h

/-- Scalar tail bound for `ζ` in the form of the paper: if `a+b ∈ [0,1]`, then
`truncScalar a ≤ |a b| + b²`. -/
theorem truncScalar_le_abs_mul_add_sq_tail_of_add_mem_Icc
    {a b : ℝ} (h0 : 0 ≤ a + b) (h1 : a + b ≤ 1) :
    truncScalar a ≤ |a * b| + b ^ (2 : ℕ) := by
  calc
    truncScalar a ≤ b ^ (2 : ℕ) :=
      truncScalar_le_sq_tail_of_add_mem_Icc h0 h1
    _ ≤ |a * b| + b ^ (2 : ℕ) :=
      le_add_of_nonneg_left (abs_nonneg (a * b))

/--
Vector tail bound for `ζ`: if the full value `a+b` lies in `[0,1]^k`, then
the truncation of the low-degree part `a` is bounded by the squared tail mass.
-/
theorem trunc_le_sum_sq_tail_of_add_mem_Icc
    {k : ℕ} {a b : Fin k → ℝ}
    (hmem : ∀ i : Fin k, 0 ≤ a i + b i ∧ a i + b i ≤ 1) :
    trunc a ≤ ∑ i : Fin k, b i ^ (2 : ℕ) := by
  unfold trunc
  exact Finset.sum_le_sum fun i _hi =>
    truncScalar_le_sq_tail_of_add_mem_Icc (hmem i).1 (hmem i).2

/--
Vector tail bound in the form of the paper:
`ζ(a) ≤ ∑ᵢ (|aᵢ bᵢ| + bᵢ²)` when `a+b ∈ [0,1]^k`.
-/
theorem trunc_le_sum_abs_mul_add_sq_tail_of_add_mem_Icc
    {k : ℕ} {a b : Fin k → ℝ}
    (hmem : ∀ i : Fin k, 0 ≤ a i + b i ∧ a i + b i ≤ 1) :
    trunc a ≤ ∑ i : Fin k, (|a i * b i| + b i ^ (2 : ℕ)) := by
  calc
    trunc a ≤ ∑ i : Fin k, b i ^ (2 : ℕ) :=
      trunc_le_sum_sq_tail_of_add_mem_Icc hmem
    _ ≤ ∑ i : Fin k, (|a i * b i| + b i ^ (2 : ℕ)) := by
      exact Finset.sum_le_sum fun i _hi =>
        le_add_of_nonneg_left (abs_nonneg (a i * b i))

/--
The deterministic truncation perturbation estimate from the proof of Theorem 4.2: if `a+b` lies
in `[0,1]^k`, then `|ζ(a+b) - ζ(a)| ≤ ∑ᵢ (|aᵢ bᵢ| + bᵢ²)`.
-/
theorem abs_trunc_add_sub_trunc_le_sum_abs_mul_add_sq_tail
    {k : ℕ} {a b : Fin k → ℝ}
    (hmem : ∀ i : Fin k, 0 ≤ a i + b i ∧ a i + b i ≤ 1) :
    |trunc (fun i : Fin k => a i + b i) - trunc a|
      ≤ ∑ i : Fin k, (|a i * b i| + b i ^ (2 : ℕ)) := by
  have hzero : trunc (fun i : Fin k => a i + b i) = 0 := by
    unfold trunc
    exact Finset.sum_eq_zero fun i _hi =>
      truncScalar_eq_zero_of_mem_Icc (hmem i).1 (hmem i).2
  rw [hzero]
  rw [sub_eq_add_neg, zero_add, abs_neg]
  rw [abs_of_nonneg (trunc_nonneg a)]
  exact trunc_le_sum_abs_mul_add_sq_tail_of_add_mem_Icc hmem

end

end Invariance.Mossel
