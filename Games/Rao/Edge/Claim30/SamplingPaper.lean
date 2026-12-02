import Games.Rao.Edge.Claim30.Sampling
import Games.Rao.Edge.ConditionalFiber
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Claim 30 inserted into the correlated-sampling bound

This file combines the correlated-sampling step of `Games.Rao.Edge.Claim30.Sampling` with the
formal Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*. Under
the hypotheses of Lemma 17 (`|[n] \ S| ≥ log₂(1/(5β²))/(2β²)` and `Pr[W_S] ≥ 2^{-β²|[n] \ S|}`),
each endpoint-to-full-edge total variation term averages to at most `18β`, so the probability that
Alice's and Bob's samples of `(A, R_{-i})` disagree averages to at most `72β + 2η` over the
coordinates outside `S`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Claim 30 for Alice: under the hypotheses of Lemma 17, the average over `j ∉ S` of
`edgeRaoARMinusLeftTrueReferenceTvError` is at most `18β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusLeftTrueReferenceTvError_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S (fun j =>
      G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ 18 * β := by
  simpa [edgeRaoARMinusLeftTrueReferenceTvError, edgeRaoARMinusTripleReferenceDA,
    edgeRaoARMinusTripleReferenceDTrue] using
    G.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le n σ S hβ hS hsize hdense

/-- Claim 30 for Bob: under the hypotheses of Lemma 17, the average over `j ∉ S` of
`edgeRaoARMinusRightTrueReferenceTvError` is at most `18β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusRightTrueReferenceTvError_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    avgOutside S (fun j =>
      G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ 18 * β := by
  simpa [edgeRaoARMinusRightTrueReferenceTvError, edgeRaoARMinusTripleReferenceDB,
    edgeRaoARMinusTripleReferenceDTrue] using
    G.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le n σ S hβ hS hsize hdense

/-- Under the hypotheses of Lemma 17, the probability that Alice's and Bob's correlated samples of
`(A, R_{-i})` disagree is at most `72β + 2η` on average over `j ∉ S`. This is the formal
counterpart of the step `2(6γ) + 2(6γ) = 24γ` after Claim 30, with the constant `18β` of the formal
Claim 30 in place of `6γ` and the additive error `η` of the finite protocol. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTripleMismatch_le_of_paperClaim30
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S (fun j => G.edgeRaoARMinusTripleMismatch n σ S hS j (P j))
      ≤ 72 * β + 2 * η := by
  have hleft :=
    G.avgOutside_edgeRaoARMinusLeftTrueReferenceTvError_le n σ S hβ hS hsize hdense
  have hright :=
    G.avgOutside_edgeRaoARMinusRightTrueReferenceTvError_le n σ S hβ hS hsize hdense
  have hsample :=
    G.avgOutside_edgeRaoARMinusTripleMismatch_le_of_trueReference_bounds
      n σ S hS hη P hleft hright
  nlinarith

end

end

end Games.Rao
