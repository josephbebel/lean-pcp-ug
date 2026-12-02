import Slice.Fourier.Monomial.MarkovOp
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenspaces and degree subspaces

The eigenspace `Edeg n m d` of the Johnson walk for the eigenvalue `λ_d`, the subspace
`degreeSubspace m k d` spanned by the degree-`d` monomials, and the inclusion
`degreeSubspace ≤ Edeg` for `d ≤ 1` (`degreeSubspace_le_Edeg`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- The eigenspace `Edeg n m d` of the Johnson-walk operator `markovOpLinear` on `Slice n m` for
the eigenvalue `λ_d = lambdaDeg n m d`.

Here `n` is the ground-set size and `m` the subset size, following Brouwer–Haemers; most
lemmas use it as `Edeg m k d`. -/
noncomputable def Edeg (n m d : ℕ) [inst : DecidableEq (Fin n)] : Submodule ℝ (Slice n m → ℝ) :=
  Module.End.eigenspace (@markovOpLinear n m inst) (lambdaDeg n m d)

/-- The span `degreeSubspace m k d` of the degree-`d` monomials `∏_{i ∈ I} ψ_i`, `|I| = d`. -/
noncomputable def degreeSubspace (m k d : ℕ) : Submodule ℝ (Slice m k → ℝ) :=
  Submodule.span ℝ { f | ∃ I : Finset (Fin m), I.card = d ∧ f = monomial I }

/-- For `0 < k < m` and `d ≤ 1`, every degree-`d` monomial is a `λ_d`-eigenvector, so
`degreeSubspace m k d ≤ Edeg m k d`. -/
lemma degreeSubspace_le_Edeg (m k d : ℕ) (hk : 0 < k) (hkm : k < m) (hd : d ≤ 1) :
    degreeSubspace m k d ≤ Edeg m k d := by
  unfold degreeSubspace Edeg
  -- It suffices to show each generator is in the eigenspace
  rw [Submodule.span_le]
  intro f hf
  obtain ⟨I, hI_card, hf_eq⟩ := hf
  rw [hf_eq]
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
  ext S
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := monomial_markovOp m k d hk hkm I hI_card hd S
  simp only [markovOp] at h
  rw [h]
  -- `lambdaDeg m k d = 1 - m d / (k (m - k))` for `d ≤ 1`
  unfold lambdaDeg
  -- For d ≤ 1, we have d*(d-1) = 0
  have h_dd : (d : ℝ) * (d - 1) = 0 := by
    interval_cases d <;> ring
  simp only [h_dd, sub_zero]

end Slice.Fourier
