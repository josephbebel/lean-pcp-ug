import Slice.Fourier.DegreeOne.SymmAction

/-!
# Equivariance of the Markov operator

The Markov operator of the Johnson walk commutes with the action of `S_m` on functions on the
slice by relabelling the ground set (`markovOp_equivariant'`, a restatement of
`Slice.markovOp_equivariant`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- The Johnson walk operator `P = markovOp` commutes with the symmetric group action:
`P(σ · f) = σ · (P f)` for all `σ ∈ S_m` and `f : Slice m k → ℝ`.

The statement is existential in the action; the witness is `permOnSlice`, the action of a
permutation of `Fin m` on `k`-subsets, and the identity is `Slice.markovOp_equivariant`. -/
lemma markovOp_equivariant' (m k : ℕ) (_hk : 0 < k) (_hkm : k < m) :
  ∃ (action : (Fin m ≃ Fin m) → Slice m k → Slice m k),
    ∀ (σ : Fin m ≃ Fin m) (f : Slice m k → ℝ) (S : Slice m k),
      markovOp (fun T => f (action σ.symm T)) S = markovOp f (action σ.symm S) := by
  use permOnSlice
  intro σ f S
  have h := markovOp_equivariant σ f
  have := congrFun h S
  simp only [permAct] at this ⊢
  exact this

end EigenspaceDimension

end Slice.Fourier
