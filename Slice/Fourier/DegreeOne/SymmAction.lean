import Slice.Fourier.DegreeOne.Eigenvectors

/-!
# The symmetric group action on the slice

The symmetric group `S_m` acts on the Johnson slice `Ω(m,k)` by permuting coordinates
(`slice_has_symmetric_group_action`, with the action `permOnSlice`).

This action underlies the classical representation-theoretic description of the
`λ₁`-eigenspace:
1. View `V = ℝ^Ω(m,k)` as the permutation representation of `S_m`.
2. Identify `W = span{ψ_i}` as the standard representation `S^{(m-1,1)}` (dimension `m-1`).
3. Use the decomposition of `V` as a multiplicity-free sum (a Gelfand pair).
4. By Schur's lemma, the Markov operator `P` acts as a scalar on each irreducible.
5. Conclude `E₁ = W`, hence `dim E₁ = m - 1`.

This file constructs only the action. The library proves `E₁ = W` by dimension counting
instead (`Edeg_one_eq_degreeSubspace_spectral` in `Slice.Fourier.EdegDimension`).

## References

* Diaconis–Shahshahani (1981), on generating random permutations
* Brouwer–Cohen–Neumaier, *Distance-Regular Graphs* (1989)
* Filmus et al. (2016), invariance principles on the slice
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)


/-- The symmetric group `S_m` acts on the Johnson slice `Ω(m,k)` by permuting coordinates,
`σ · S = {σ(i) : i ∈ S}`, compatibly with composition. The witness is `permOnSlice` (with
`permOnSlice_comp`); the existential statement itself is also satisfied by the trivial action. -/
lemma slice_has_symmetric_group_action (m k : ℕ) :
  ∃ (action : (Fin m ≃ Fin m) → Slice m k → Slice m k),
    ∀ (σ τ : Fin m ≃ Fin m) (S : Slice m k),
      action (σ * τ) S = action σ (action τ S) :=
  ⟨permOnSlice, permOnSlice_comp⟩

end EigenspaceDimension

end Slice.Fourier
