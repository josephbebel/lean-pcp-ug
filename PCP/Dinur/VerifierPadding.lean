import PCP.Dinur.Verifier
import PCP.Verifier.QueryPadding

/-!
# Padded constraint-graph verifier

`ConstraintGraph.verifier` turns a single finite constraint graph into a
two-query verifier with one proof location per graph vertex.  Statements about a family of
graphs need a proof length chosen uniformly from the input size, not from the particular
output graph.  This module combines the graph verifier with
`QueryPCPVerifier.padProofSize` and proves that, over any larger proof table, it keeps the
same valid proofs, perfect completeness and soundness.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

noncomputable section

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable [Nonempty S]

/-- The edge-checking verifier for `G`, run against a larger proof table. -/
def paddedVerifier (G : ConstraintGraph V S) (proofSize' : ℕ)
    (hV : Fintype.card V ≤ proofSize') :
    PCP.QueryPCPVerifier PUnit proofSize' (verifierAnswerBits S) 2
      (Fin G.edgeList.length) :=
  G.verifier.padProofSize hV

omit [DecidableEq V] [DecidableEq S] in
/-- Padding does not change which fixed graph instances have a valid proof. -/
theorem paddedVerifier_hasValidProof_iff (G : ConstraintGraph V S) (proofSize' : ℕ)
    (hV : Fintype.card V ≤ proofSize') :
    (G.paddedVerifier proofSize' hV).HasValidProof PUnit.unit ↔ G.Satisfiable := by
  rw [paddedVerifier, PCP.QueryPCPVerifier.padProofSize_hasValidProof_iff]
  exact verifier_hasValidProof_iff G

omit [DecidableEq V] [DecidableEq S] in
/-- Perfect completeness survives proof-size padding. -/
theorem paddedVerifier_completenessOne (G : ConstraintGraph V S) (proofSize' : ℕ)
    (hV : Fintype.card V ≤ proofSize') :
    (G.paddedVerifier proofSize' hV).CompletenessOne := by
  exact PCP.QueryPCPVerifier.padProofSize_completenessOne G.verifier hV
    (verifier_completenessOne G)

/-- Soundness survives proof-size padding: if `G` has at least one edge and
`1 - UNSAT G ≤ ε`, the padded verifier has soundness error `ε`. -/
theorem paddedVerifier_soundness (G : ConstraintGraph V S) (proofSize' : ℕ)
    (hV : Fintype.card V ≤ proofSize') {ε : ℝ}
    (hE : 0 < G.numEdges) (hgap : 1 - G.UNSAT ≤ ε) :
    (G.paddedVerifier proofSize' hV).Soundness ε := by
  exact PCP.QueryPCPVerifier.padProofSize_soundness G.verifier hV
    (verifier_soundness G hE hgap)

/-- The common constant-error form: a graph with `UNSAT ≥ 1/2` gives a padded
two-query verifier with soundness at most `1/2`. -/
theorem paddedVerifier_soundness_half_of_gap (G : ConstraintGraph V S) (proofSize' : ℕ)
    (hV : Fintype.card V ≤ proofSize') (hE : 0 < G.numEdges)
    (hgap : (1 : ℝ) / 2 ≤ G.UNSAT) :
    (G.paddedVerifier proofSize' hV).Soundness ((1 : ℝ) / 2) := by
  exact PCP.QueryPCPVerifier.padProofSize_soundness G.verifier hV
    (verifier_soundness_half_of_gap G hE hgap)

end

end ConstraintGraph
end
end PCP.Dinur
