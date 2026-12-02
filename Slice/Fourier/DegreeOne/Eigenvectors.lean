import Slice.Fourier.DegreeOne.MarkovOpAffine

/-!
# Degree-one eigenvectors

A function in `polyFilt m k 1` is a `λ₁`-eigenvector of the Johnson walk exactly when it lies in
`degreeSubspace m k 1` (`polyFilt_one_lambda1_eigenvectors`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- For `0 < k < m` with `1 ≤ min k (m - k)` and `f ∈ polyFilt m k 1`: `P f = λ₁ • f` if and only
if `f ∈ degreeSubspace m k 1`. This characterizes the degree-one eigenvectors without
mentioning `Edeg`. -/
lemma polyFilt_one_lambda1_eigenvectors (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : 1 ≤ min k (m - k)) (f : Slice m k → ℝ) (hf : f ∈ polyFilt m k 1) :
    markovOpLinear f = lambdaDeg m k 1 • f ↔ f ∈ degreeSubspace m k 1 := by
  constructor
  · -- (→) If P f = λ₁ • f, then f ∈ degreeSubspace 1
    intro hev
    have h_eq := Edeg_one_inf_polyFilt_one_eq_degreeSubspace m k hk hkm hd
    rw [← h_eq]
    rw [Submodule.mem_inf]
    constructor
    · -- f ∈ Edeg 1 (i.e., f is a λ₁-eigenvector)
      rw [Edeg, Module.End.mem_eigenspace_iff]
      exact hev
    · exact hf
  · -- (←) If f ∈ degreeSubspace 1, then P f = λ₁ • f
    intro hf_deg
    have hf_Edeg : f ∈ Edeg m k 1 := degreeSubspace_le_Edeg m k 1 hk hkm (by omega) hf_deg
    rw [Edeg, Module.End.mem_eigenspace_iff] at hf_Edeg
    exact hf_Edeg


end EigenspaceDimension

end Slice.Fourier
