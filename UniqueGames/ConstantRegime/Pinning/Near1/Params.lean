import Boolean.FiniteGroup.Cayley
import UniqueGames.Walk.Mixed
import UniqueGames.Walk.DictatorSubspaces

/-!
# ConstantRegime: near-1 spectrum pinning parameters

This file contains the **definitions** used to state near-`1` spectrum pinning for the lazy mixed
walk (`mu`) in the constant-regime blueprint:

* `mixedEigenvalue r` is the Cayley eigenvalue `λ_μ(r)` (with explicit instances to reduce
  typeclass brittleness in large propositions),
* `Near1PinningParams d τ K` is the statement that for every instance with `d` tensor factors, the
  `≥ 1 - τ` spectrum is covered by `K` dictator subspaces `Lambda y`.

Conditional `d = 4` existence results are in `UniqueGames.ConstantRegime.Pinning.Near1.ConditionalD4`;
the obstruction is in `UniqueGames.ConstantRegime.Pinning.Near1.D4Obstruction`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

/-- The eigenvalue `λ_μ(r)` for the (lazy) mixed walk `mu` on the concrete tensor model,
computed using the standard dot-product pairing `tensorPairing`. This is just a definitional
abbreviation to avoid brittle typeclass inference in large propositions. -/
noncomputable abbrev mixedEigenvalue {n1 : ℕ} {tailDims : List ℕ} (r : G n1 tailDims) : ℝ :=
  @cayleyEigenvalue (G := Tensor (n1 :: tailDims))
    (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
    (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
    (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
    (tensorPairing n1 tailDims) (mu (n1 := n1) (tailDims := tailDims)) r

/-- `Near1PinningParams d τ K` is the statement that for every instance with `d` tensor factors,
the `≥ 1 - τ` spectrum of the lazy mixed walk is covered by `K` dictator subspaces. -/
def Near1PinningParams (d : ℕ) (τ : ℝ) (K : ℕ) : Prop :=
  0 < τ ∧ τ < 1 ∧
    ∀ {n1 : ℕ} {tailDims : List ℕ}, tailDims.length + 1 = d →
      ∃ ys : Fin K → W tailDims,
        ∀ r : G n1 tailDims,
          mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
            r ∈ ⋃ t : Fin K, (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set (G n1 tailDims))

end

end UniqueGames.ConstantRegime
