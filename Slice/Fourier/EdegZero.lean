import Slice.Fourier.InvariantIsConst

/-!
# The constant eigenspace

`Edeg m k 0 = degreeSubspace m k 0` (`Edeg_zero_eq_degreeSubspace`): the eigenvalue-one
eigenspace of the Johnson walk consists of the constant functions.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- For `0 < k < m`, `Edeg m k 0 = degreeSubspace m k 0`: the eigenspace for `λ_0 = 1` is the
space of constant functions. A function with `P f = f` is constant by
`markovOp_invariant_implies_constant`. -/
lemma Edeg_zero_eq_degreeSubspace (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    Edeg m k 0 = degreeSubspace m k 0 := by
  apply le_antisymm
  · -- Edeg 0 ≤ degreeSubspace 0: eigenvectors with eigenvalue 1 are constant
    rw [degreeSubspace_zero_eq]
    intro f hf
    rw [Edeg, Module.End.mem_eigenspace_iff] at hf
    rw [lambdaDeg_zero] at hf
    simp only [one_smul] at hf
    have hf' : markovOp f = f := by ext S; exact congr_fun hf S
    -- By markovOp_invariant_implies_constant, f is constant
    obtain ⟨c, hc⟩ := markovOp_invariant_implies_constant m k hk hkm f hf'
    -- f = c • 1 is in span {1}
    rw [Submodule.mem_span_singleton]
    use c
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact (hc S).symm
  · -- degreeSubspace 0 ≤ Edeg 0: constant functions are eigenvectors for λ_0 = 1
    exact degreeSubspace_le_Edeg m k 0 hk hkm (by omega : 0 ≤ 1)

end Slice.Fourier
