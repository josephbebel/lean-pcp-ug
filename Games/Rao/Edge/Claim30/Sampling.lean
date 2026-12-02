import Probability.FDist.CorrelatedSampling.Three
import Games.Rao.Averages
import Games.Rao.Edge.Sampling

/-!
# Correlated sampling of `(A, R_{-i})` after Rao's Claim 30

In the proof of Lemma 28 (Section 6.2 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*), after Claim 30 the players use the three-player correlated-sampling protocol
of Lemma 19 (Holenstein): Alice samples the law of `(A, R_{-i})` given `X_i`, Bob the law given
`Y_i`, and a third sampler the law given the full edge. This file proves the resulting bound on the
probability that Alice's and Bob's samples disagree, at one coordinate and on average over the
coordinates outside `S`. The two endpoint-to-full-edge total variation (TV) bounds of Claim 30 enter
as hypotheses `γ₁`, `γ₂` in `avgOutside_edgeRaoARMinusTripleMismatch_le_of_trueReference_bounds`;
`Games.Rao.Edge.Claim30.SamplingPaper` supplies them.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The finite family of `(A, R_{-i})` laws at coordinate `j` used by the three-player sampling
step: Alice's laws given `X_j = x`, Bob's laws given `Y_j = y`, and the laws given the full hidden
edge `e`, all conditioned on winning `S`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleReferenceDistributions
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) : Finset (FDist ((Fin n → Option A) × EdgeRaoR G n)) := by
  classical
  exact
    G.edgeRaoARMinusReferenceDistributions n σ S hS j ∪
      (Finset.univ.image fun e : E => G.edgeRaoARMinusTrueReferenceLaw n σ S hS j e)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice's `(A, R_{-i})` law given `X_j = x`, as a member of
`edgeRaoARMinusTripleReferenceDistributions`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleReferenceDA
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} := by
  classical
  refine ⟨G.edgeRaoARMinusGivenLeftCoord n σ S hS j x, ?_⟩
  simp [edgeRaoARMinusTripleReferenceDistributions, edgeRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob's `(A, R_{-i})` law given `Y_j = y`, as a member of
`edgeRaoARMinusTripleReferenceDistributions`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleReferenceDB
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} := by
  classical
  refine ⟨G.edgeRaoARMinusGivenRightCoord n σ S hS j y, ?_⟩
  simp [edgeRaoARMinusTripleReferenceDistributions, edgeRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The `(A, R_{-i})` law given the full hidden edge `e` at coordinate `j` (the third sampler's
law), as a member of `edgeRaoARMinusTripleReferenceDistributions`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleReferenceDTrue
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (e : E) :
    {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} := by
  classical
  refine ⟨G.edgeRaoARMinusTrueReferenceLaw n σ S hS j e, ?_⟩
  simp [edgeRaoARMinusTripleReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The expected TV distance, over the hidden edge `e` of coordinate `j` conditioned on winning
`S`, between Alice's `(A, R_{-i})` law given `X_j = left e` and the law given the full edge `e`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusLeftTrueReferenceTvError
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
    FDist.tv
      (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)).val
      (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e).val

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The expected TV distance, over the hidden edge `e` of coordinate `j` conditioned on winning
`S`, between the `(A, R_{-i})` law given the full edge `e` and Bob's law given `Y_j = right e`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusRightTrueReferenceTvError
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
    FDist.tv
      (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e).val
      (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)).val

/-- The probability that Alice's and Bob's correlated-sampling outputs for `(A, R_{-i})`
disagree, when the hidden edge `e` of coordinate `j` is drawn from its law conditioned on winning
`S` and Alice and Bob sample from their laws given `left e` and `right e` with a shared seed. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleMismatch
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) : ℝ :=
  ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
    P.ρ.prob
      (fun r =>
        P.sample (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)) r ≠
          P.sample (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)) r)

/-- The inconsistency estimate of Lemma 19 at one coordinate: the disagreement probability is at
most twice the Alice-to-full-edge TV term plus twice the full-edge-to-Bob TV term, plus `2η`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleMismatch_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.edgeRaoARMinusTripleMismatch n σ S hS j P
      ≤ 2 * G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j +
        2 * G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j + 2 * η := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let DA : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)
  let DB : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)
  let DT : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e
  let mismatch : E → ℝ := fun e =>
    P.ρ.prob (fun r => P.sample (DA e) r ≠ P.sample (DB e) r)
  let leftTv : E → ℝ := fun e => FDist.tv (DA e).val (DT e).val
  let rightTv : E → ℝ := fun e => FDist.tv (DT e).val (DB e).val
  have hpoint : ∀ e : E, mismatch e ≤ 2 * leftTv e + 2 * rightTv e + 2 * η := by
    intro e
    have h := P.three_sample_disagree_prob_le (DA e) (DB e) (DT e)
    dsimp [mismatch, leftTv, rightTv, DA, DB, DT] at h
    rw [FDist.tv_comm (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)).val
      (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e).val] at h
    exact h
  have hsum :
      (∑ e, (Pe.p e : ℝ) * mismatch e) ≤
        ∑ e, (Pe.p e : ℝ) * (2 * leftTv e + 2 * rightTv e + 2 * η) := by
    exact Finset.sum_le_sum (by
      intro e _he
      exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg _))
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := by
    exact_mod_cast Pe.mass_one
  calc
    G.edgeRaoARMinusTripleMismatch n σ S hS j P =
        ∑ e, (Pe.p e : ℝ) * mismatch e := by
          rfl
    _ ≤ ∑ e, (Pe.p e : ℝ) * (2 * leftTv e + 2 * rightTv e + 2 * η) := hsum
    _ = 2 * (∑ e, (Pe.p e : ℝ) * leftTv e) +
          2 * (∑ e, (Pe.p e : ℝ) * rightTv e) + 2 * η := by
          calc
            (∑ e, (Pe.p e : ℝ) * (2 * leftTv e + 2 * rightTv e + 2 * η))
                =
              ∑ e,
                (2 * ((Pe.p e : ℝ) * leftTv e) +
                  2 * ((Pe.p e : ℝ) * rightTv e) +
                  (2 * η) * (Pe.p e : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro e _he
                ring
            _ =
              (∑ e, 2 * ((Pe.p e : ℝ) * leftTv e)) +
                (∑ e, 2 * ((Pe.p e : ℝ) * rightTv e)) +
                ∑ e, (2 * η) * (Pe.p e : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ =
              2 * (∑ e, (Pe.p e : ℝ) * leftTv e) +
                2 * (∑ e, (Pe.p e : ℝ) * rightTv e) +
                (2 * η) * (∑ e, (Pe.p e : ℝ)) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            _ = 2 * (∑ e, (Pe.p e : ℝ) * leftTv e) +
                  2 * (∑ e, (Pe.p e : ℝ) * rightTv e) + 2 * η := by
                rw [hmass]
                ring
    _ = 2 * G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j +
          2 * G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j + 2 * η := by
          rfl

/-- The disagreement probability, averaged over `j ∉ S`, is at most `2` times the averages of the
two endpoint-to-full-edge TV terms, plus `2η`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTripleMismatch_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S (fun j => G.edgeRaoARMinusTripleMismatch n σ S hS j (P j))
      ≤ 2 * avgOutside S (fun j =>
          G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j) +
        2 * avgOutside S (fun j =>
          G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j) + 2 * η := by
  let mismatch : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusTripleMismatch n σ S hS j (P j)
  let leftErr : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j
  let rightErr : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j
  have hpoint :
      ∀ j : Fin n, j ∉ S → mismatch j ≤ 2 * η + (2 * leftErr j + 2 * rightErr j) := by
    intro j _hj
    have h := G.edgeRaoARMinusTripleMismatch_le n σ S hS j (P j)
    linarith
  have hη2 : 0 ≤ 2 * η := by nlinarith
  have havg :
      avgOutside S mismatch ≤
        2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) :=
    avgOutside_le_const_add_avgOutside_of_forall_le S mismatch
      (fun j => 2 * leftErr j + 2 * rightErr j) hη2 hpoint
  calc
    avgOutside S (fun j => G.edgeRaoARMinusTripleMismatch n σ S hS j (P j)) =
        avgOutside S mismatch := by
          rfl
    _ ≤ 2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) := havg
    _ =
        2 * avgOutside S leftErr + 2 * avgOutside S rightErr + 2 * η := by
          rw [avgOutside_add, avgOutside_const_mul, avgOutside_const_mul]
          ring

/-- If the two endpoint-to-full-edge TV terms average to at most `γ₁` and `γ₂` over `j ∉ S`, the
average disagreement probability is at most `2γ₁ + 2γ₂ + 2η`. With the paper's estimates
`γ₁ = γ₂ = 6γ` this is the displayed bound `2(6γ) + 2(6γ) = 24γ`, up to the additive error `η` of
the finite protocol. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTripleMismatch_le_of_trueReference_bounds
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η γ₁ γ₂ : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleft :
      avgOutside S (fun j =>
        G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂) :
    avgOutside S (fun j => G.edgeRaoARMinusTripleMismatch n σ S hS j (P j))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  have h :=
    G.avgOutside_edgeRaoARMinusTripleMismatch_le n σ S hS hη P
  nlinarith

end

end

end Games.Rao
