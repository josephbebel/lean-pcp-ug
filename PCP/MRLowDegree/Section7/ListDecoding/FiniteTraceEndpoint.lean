import PCP.LDT.GraphDeletion.FiniteTraceStageAccounting
import PCP.MRLowDegree.Section7.ListDecoding.GraphPartition

/-!
# Hyperplane-pair list decoding from the finite deletion process

`PCP.LDT.GraphDeletion.FiniteTraceStageAccounting` proves that the finite graph-deletion
process of Raz–Safra, as used by Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, yields a final component partition whenever the initial consistency graph is
almost transitive. `PCP.MRLowDegree.Section7.ListDecoding.GraphPartition` turns such a final
component partition into a finite hyperplane-pair list certificate, once each large component
has a candidate explaining all its vertices.

This file combines the two (`exists_hyperplanePairListCertificate_of_almostTransitive`). Beyond
almost transitivity and the parameter relations, the only hypothesis is that large final
components have explaining candidates, which Lemma 7.3 supplies.
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {V Candidate : Type*}

section AlmostTransitiveListEndpoint

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [DecidableEq Candidate]

/--
MR Lemma 7.4 from the finite deletion process.

Let `E₀` be symmetric, loopless and `ε`-almost transitive, with `0 ≤ α`, `ε ≤ α²`, `0 < δ` and
`8α ≤ δ`. Suppose that for every final graph `Efinal` reachable by the deletion process whose
components form a partition (`ComponentGraphPartitionResult`), every large component (mass
`≥ δ/4`) has a candidate explaining all its vertices. Then there is such a final graph, and the
candidates of its large components form a hyperplane-pair list certificate: at most `4/δ`
candidates, and a random ordered pair is an edge of `E₀` not explained by a common candidate with
probability `≤ δ`.
-/
theorem exists_hyperplanePairListCertificate_of_almostTransitive
    (E₀ : V → V → Prop) (explains : Candidate → V → Prop)
    {ε α δ : ℝ}
    (hAT : AlmostTransitive E₀ ε)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ))
    (hδ_pos : 0 < δ) (hδ : 8 * α ≤ δ)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal →
        ComponentGraphPartitionResult E₀ Efinal α →
          ∃ candidateOfPart : Finset V → Candidate,
            ∀ (i : Finset V) (v : V),
              i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4) →
              graphComponentPart Efinal v = i →
                explains (candidateOfPart i) v) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        ComponentGraphPartitionResult E₀ Efinal α ∧
          Nonempty (HyperplanePairListCertificate E₀ explains δ) := by
  classical
  rcases FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := V) E₀ hAT hsymm0 hloop0 hα_nonneg hε_le with
    ⟨Efinal, hdesc, hpart⟩
  rcases hlarge Efinal hdesc hpart with ⟨candidateOfPart, hexplains⟩
  let cert : HyperplanePairListCertificate E₀ explains δ :=
    hyperplanePairListCertificateOfComponentGraphPartitionResult
      (V := V) (Candidate := Candidate)
      (E₀ := E₀) (Efinal := Efinal) (α := α)
      hpart explains candidateOfPart hα_nonneg hδ_pos hδ hexplains
  exact ⟨Efinal, hdesc, hpart, ⟨cert⟩⟩

end AlmostTransitiveListEndpoint

end

end
end PCP.MRLowDegree
