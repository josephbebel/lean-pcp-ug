import Slice.Fourier.Eigenvalues

/-!
# The Lagrange polynomials sum to one

`∑_s L_s = 1` as polynomials, for the Lagrange basis on the Johnson eigenvalues
(`lagrangeProj_sum_eq_one`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- For `0 < r < n`, the Lagrange polynomials `L_s`, `s ≤ maxDeg n r`, sum to the constant
polynomial `1`.

This is `Lagrange.sum_basis`: the nodes are the eigenvalues `λ_s`, which are distinct by
`lambdaDeg_distinct`. -/
lemma lagrangeProj_sum_eq_one {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    ∑ s ∈ Finset.range (maxDeg n r + 1), lagrangeProj n r s = (1 : Polynomial ℝ) := by
    have h_nonempty : (Finset.range (maxDeg n r + 1)).Nonempty := by
      rw [Finset.nonempty_range_iff]
      unfold maxDeg
      omega
    have h_inj : Set.InjOn (eigenval n r) (Finset.range (maxDeg n r + 1) : Set ℕ) := by
      intros s hs t ht h_eq
      by_contra hne
      have hs_le : s ≤ maxDeg n r := by
        have := Finset.mem_range.mp (Finset.mem_coe.mp hs); omega
      have ht_le : t ≤ maxDeg n r := by
        have := Finset.mem_range.mp (Finset.mem_coe.mp ht); omega
      exact lambdaDeg_distinct hr hrn s t hne hs_le ht_le h_eq
    show ∑ s ∈ Finset.range (maxDeg n r + 1), Lagrange.basis (Finset.range (maxDeg n r + 1)) (eigenval n r) s = 1
    exact Lagrange.sum_basis h_inj h_nonempty

end Slice.Fourier
