import Mathlib.LinearAlgebra.Lagrange
import Slice.Johnson.Eigenvalue

/-!
# Lagrange polynomials at the Johnson eigenvalues

The Lagrange basis polynomial `lagrangeProj m k d`, which takes the value `1` at the eigenvalue
`λ_d` of the Johnson walk and `0` at the other eigenvalues (`lagrangeProj_eval`). Evaluated at
the Markov operator, it gives the spectral projection `degreeProj d`.
-/

namespace Slice
/--
The Lagrange interpolation polynomial
`q_d(x) = ∏_{e ≠ d} (x - λ_e) / (λ_d - λ_e)` on the nodes `λ_0, ..., λ_t` (`t = maxDeg m k`),
where `λ_e = lambdaDeg m k e` are the eigenvalues of the Johnson walk; it is mathlib's
`Lagrange.basis`. Evaluated at the Markov operator `P`, `q_d(P)` is the projection onto the `d`-th
eigenspace.
-/
noncomputable def lagrangeProj (m k d : ℕ) : Polynomial ℝ :=
  Lagrange.basis (Finset.range (maxDeg m k + 1)) (lambdaDeg m k) d

/--
For `0 < r < n` and `s, e ≤ maxDeg n r`, the Lagrange polynomial evaluates to the Kronecker delta at
the eigenvalues: `q_s(λ_e) = δ_{se}`. -/
lemma lagrangeProj_eval (n r s e : ℕ) (hr : 0 < r) (hrn : r < n)
    (hs : s ≤ maxDeg n r) (he : e ≤ maxDeg n r) :
    Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = if s = e then 1 else 0 := by
  unfold lagrangeProj
  by_cases h : s = e
  · -- Case s = e: L_s(λ_s) = 1
    rw [ite_eq_left h]
    subst h
    have hs_mem : s ∈ Finset.range (maxDeg n r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
    have h_inj : Set.InjOn (lambdaDeg n r) (Finset.range (maxDeg n r + 1) : Set ℕ) := by
      intros x hx y hy hxy
      by_contra hne
      have hx_le : x ≤ maxDeg n r := by
        have := Finset.mem_range.mp (Finset.mem_coe.mp hx); omega
      have hy_le : y ≤ maxDeg n r := by
        have := Finset.mem_range.mp (Finset.mem_coe.mp hy); omega
      exact lambdaDeg_distinct hr hrn x y hne hx_le hy_le hxy
    exact Lagrange.eval_basis_self h_inj hs_mem
  · -- Case s ≠ e: L_s(λ_e) = 0
    rw [ite_eq_right h]
    have he_mem : e ∈ Finset.range (maxDeg n r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le he)
    exact Lagrange.eval_basis_of_ne h he_mem
end Slice
