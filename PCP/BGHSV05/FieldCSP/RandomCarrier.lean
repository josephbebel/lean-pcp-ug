import PCP.BGHSV04.Basic

/-!
# Finite random-carrier transport

The Section 5 construction produces a verifier over a structured finite random carrier, while
the size-indexed Theorem 2.5 family uses the canonical carrier `Fin (2 ^ r)`.  This file defines
the reindexing of a verifier's random seeds along an equivalence of carriers.  The equivalence
is applied to every random seed; no padding or many-to-one map is introduced, so acceptance
probabilities are unchanged.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- The query verifier `V` with its random seeds reindexed along `e : Rand' ≃ Rand`: on seed
`R` it makes the queries and the decision `V` makes on seed `e R`. -/
def _root_.PCP.QueryPCPVerifier.reindexRandom
    {Stmt Rand Rand' : Type*} {proofSize answerBits queryCount : ℕ}
    [Fintype Rand] [Fintype Rand']
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (e : Rand' ≃ Rand) :
    QueryPCPVerifier Stmt proofSize answerBits queryCount Rand' :=
  { query := fun φ R i => V.query φ (e R) i
    acceptLocal := fun φ R answers => V.acceptLocal φ (e R) answers
    validProof := V.validProof }

end
end
end PCP.BGHSV05

namespace PCP.BGHSV05
section
open PCP.BGHSV04

noncomputable section

/-- A PCPP verifier with its random seeds reindexed along `e : Rand' ≃ Rand`.  Completeness
transfers seed by seed and soundness because `e` preserves the uniform measure, so the proximity
and soundness parameters `δ`, `s` are unchanged. -/
def _root_.PCP.BGHSV04.PCPPVerifier.reindexRandom
    {X : Type*} {K proofLen answerBits queryCount : ℕ}
    {Rand Rand' : Type*} [Fintype Rand] [Fintype Rand']
    {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (e : Rand' ≃ Rand) :
    PCPPVerifier X K proofLen answerBits queryCount Rand' L δ s :=
  { toQueryVerifier := PCP.QueryPCPVerifier.reindexRandom V.toQueryVerifier e
    completeness := by
      intro x y hxy
      obtain ⟨π, hπ⟩ := V.completeness x y hxy
      refine ⟨π, ?_⟩
      intro R
      have hview :
          (PCP.QueryPCPVerifier.reindexRandom V.toQueryVerifier e).localView x
              (combineProof y π) R =
            V.toQueryVerifier.localView x (combineProof y π) (e R) := by
        funext i
        rfl
      change (PCP.QueryPCPVerifier.reindexRandom V.toQueryVerifier e).acceptLocal x R
        ((PCP.QueryPCPVerifier.reindexRandom V.toQueryVerifier e).localView x
          (combineProof y π) R)
      rw [hview]
      exact hπ (e R)
    soundness := by
      intro x y hfar π
      have heq :
          (PCP.QueryPCPVerifier.reindexRandom V.toQueryVerifier e).acceptanceProb x
              (combineProof y π) =
            V.toQueryVerifier.acceptanceProb x (combineProof y π) := by
        unfold PCP.QueryPCPVerifier.acceptanceProb
        apply Probability.eventProb_equiv e
        intro R
        rfl
      rw [heq]
      exact V.soundness x y hfar π }

end
end
end PCP.BGHSV05
