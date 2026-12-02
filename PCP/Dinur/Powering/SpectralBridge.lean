import PCP.Dinur.Preprocess.ExpanderEdges
import PCP.Dinur.Spectral.RandomWalkDecay
import PCP.Dinur.Spectral.GraphSum

/-!
# Two notions of regularity, and spectral decay from a gap witness

This module connects the combinatorial constraint-graph definitions
(`PCP.Dinur.Preprocess.Basic`) with the spectral results of `PCP.Dinur.Spectral`, so that a
`SignedSpectralGapWitness` can be used together with `IsRegular` and the random-walk decay bound
can be applied directly to a witness.

## The two regularity notions agree

`ConstraintGraph.IsRegular d` (`PCP.Dinur.Preprocess.Basic`, via the incidence degree
`degreeOn`) and `IsRegularWithLoops d` (`PCP.Dinur.Spectral.ExpanderInterface`, via the row sum
`∑ j, adjCount i j` of the adjacency matrix) are the same predicate. The direction
`isRegular_of_isRegularWithLoops` is in `PCP.Dinur.Preprocess.ExpanderEdges`, from the pointwise
identity `degreeOn_eq_sum_adjCount`; this file proves the converse and states the `Iff`.

## Decay of vectors orthogonal to the constants

`perp_decay_of_witness` states the decay bound `normalizedAdj_pow_perp_norm_le`
(`PCP.Dinur.Spectral.RandomWalkDecay`) for a `SignedSpectralGapWitness G d lam`: for a vector
`x` with `⟪𝟙, x⟫ = 0` (the form of orthogonality used in `PCP.Dinur.Spectral.GraphSum`),
`‖Mᵏ x‖ ≤ (lam/d)ᵏ · ‖x‖`, with every hypothesis of the spectral bound obtained from the witness
fields (`lam_nonneg`, `gap_lt`, `gap`, `top_eigenvector_signed`). The lemma
`eigenCoord_eq_zero_of_perp_allOnes` converts `⟪𝟙, x⟫ = 0` into the condition
`eigenCoord x i₀ = 0` required by the spectral lemma, using that the `i₀`-th eigenvector is a
multiple of the all-ones vector.

The stationarity fact `normalizedAdj_allOnes` (`PCP.Dinur.Spectral.RandomWalkDecay`) is stated
there with an `IsRegularWithLoops` hypothesis and is used in that form.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace

variable {V S : Type*} [DecidableEq V] [Fintype V]

/-! ## `IsRegular` ↔ `IsRegularWithLoops` -/

/-- A graph that is `IsRegular` of degree `d` is `IsRegularWithLoops` of degree `d`: the converse
of `isRegular_of_isRegularWithLoops` (`PCP.Dinur.Preprocess.ExpanderEdges`), from the pointwise
identity `degreeOn_eq_sum_adjCount`. -/
theorem isRegularWithLoops_of_isRegular {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegular d) : G.IsRegularWithLoops d := by
  intro i
  rw [← degreeOn_eq_sum_adjCount]
  exact hreg i

/-- **The two regularity notions agree.** The incidence-degree notion `IsRegular`
(`degreeOn v = d`) and the adjacency-row-sum notion `IsRegularWithLoops`
(`∑ j, adjCount i j = d`) coincide. Both express Dinur's "`d`-regular with self-loops";
`degreeOn_eq_sum_adjCount` identifies the two degrees at each vertex. -/
theorem isRegularWithLoops_iff_isRegular {G : ConstraintGraph V S} {d : ℕ} :
    G.IsRegularWithLoops d ↔ G.IsRegular d :=
  ⟨isRegular_of_isRegularWithLoops, isRegularWithLoops_of_isRegular⟩

/-! ## Random-walk decay from a gap witness -/

/-- If `⟪𝟙, x⟫ = 0`, then the eigen-coordinate of `x` at the distinguished top index `W.i₀` of a
signed witness vanishes. The `i₀`-th eigenvector is a multiple of `𝟙`
(`W.top_eigenvector_signed`), so `eigenCoord x i₀ = ⟪topScale • 𝟙, x⟫ = topScale · ⟪𝟙, x⟫ = 0`.
This is the hypothesis `eigenCoord = 0` of `normalizedAdj_pow_perp_norm_le`. -/
theorem eigenCoord_eq_zero_of_perp_allOnes {G : ConstraintGraph V S} {d : ℕ} {lam : ℝ}
    (W : SignedSpectralGapWitness G d lam) (x : EuclideanSpace ℝ V)
    (hx : ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0) :
    G.eigenCoord x W.i₀ = 0 := by
  unfold eigenCoord
  rw [W.top_eigenvector_signed, inner_smul_left, RCLike.conj_to_real, hx, mul_zero]

/-- **Decay from a gap witness.** Given a `SignedSpectralGapWitness G d lam` and a vector `x`
orthogonal to the all-ones vector (`⟪𝟙, x⟫ = 0`), the `k`-th power of the normalized adjacency
operator `M = (1/d)·A` satisfies

  `‖Mᵏ x‖ ≤ (lam/d)ᵏ · ‖x‖`.

The hypotheses of `normalizedAdj_pow_perp_norm_le` come from the witness: `0 ≤ lam`
(`W.lam_nonneg`), `lam ≤ d` (`le_of_lt W.gap_lt`), the bound `|eigenvalue i| ≤ lam` away from the
top index (`W.gap`), and the vanishing top eigen-coordinate
(`eigenCoord_eq_zero_of_perp_allOnes`). -/
theorem perp_decay_of_witness {G : ConstraintGraph V S} {d : ℕ} {lam : ℝ}
    (W : SignedSpectralGapWitness G d lam) (x : EuclideanSpace ℝ V)
    (hx : ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0) (k : ℕ) :
    ‖((normalizedAdj G d) ^ k) x‖ ≤ (lam / d) ^ k * ‖x‖ :=
  normalizedAdj_pow_perp_norm_le G d lam W.lam_nonneg (le_of_lt W.gap_lt) W.i₀ W.gap x
    (eigenCoord_eq_zero_of_perp_allOnes W x hx) k

end ConstraintGraph
end
end PCP.Dinur
