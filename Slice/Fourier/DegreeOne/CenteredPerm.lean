import Slice.Fourier.MarkovOpSymmetric

/-!
# Permuting a centered indicator

The symmetric group acts on the centered coordinate indicators by permuting indices:
`σ · ψ_i = ψ_{σ(i)}` (`centeredCoordIndicator_perm`). This is the computation behind the
`S_m`-invariance of `degreeSubspace m k 1 = span {ψ_i}`.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- `σ · ψ_i = ψ_{σ(i)}`: precomposing a centered coordinate indicator with the action of
`σ⁻¹` on slices gives the centered indicator of `σ i`.

Indeed `ψ_i(σ⁻¹ S) = 1_{i ∈ σ⁻¹ S} - k/m = 1_{σ(i) ∈ S} - k/m = ψ_{σ(i)}(S)`. -/
lemma centeredCoordIndicator_perm (m k : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (fun S : Slice m k => centeredCoordIndicator i (permOnSlice σ.symm S)) =
    centeredCoordIndicator (σ i) := by
  ext S
  simp only [centeredCoordIndicator, coordIndicator, permOnSlice_mem]
  congr 2

end EigenspaceDimension

end Slice.Fourier
