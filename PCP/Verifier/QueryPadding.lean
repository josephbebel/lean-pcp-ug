import PCP.Verifier.Query

/-!
# Padding the proofs of query-bounded PCP verifiers

The constraint-graph verifier `PCP.Dinur.ConstraintGraph.verifier` uses one proof location per
vertex of the graph being checked, while a PCP family usually fixes the proof length as a function
of the input size `n`, uniformly over all instances of that size. This file shows that a
`QueryPCPVerifier` with proof length `proofSize` runs unchanged on a longer proof table of length
`proofSize'` (`QueryPCPVerifier.padProofSize`): it reads only the first `proofSize` locations, and
valid proofs, perfect completeness and soundness are preserved.
-/

namespace PCP
section

noncomputable section

namespace QueryProof

variable {proofSize proofSize' answerBits : ℕ}

/-- The symbol `0`, written in the padding locations of an extended proof table. -/
def defaultSymbol (answerBits : ℕ) : Fin (2 ^ answerBits) :=
  ⟨0, Nat.pow_pos (by norm_num : 0 < 2)⟩

/-- Restrict a proof table to its first `proofSize` locations. -/
def truncateProofSize (h : proofSize ≤ proofSize')
    (π : QueryProof proofSize' answerBits) :
    QueryProof proofSize answerBits :=
  fun i => π (Fin.castLE h i)

/-- Extend a proof table to length `proofSize'`, filling the new locations with
`defaultSymbol`. -/
def extendProofSize (proofSize' : ℕ)
    (π : QueryProof proofSize answerBits) :
    QueryProof proofSize' answerBits :=
  fun i =>
    if hi : (i : ℕ) < proofSize then
      π ⟨i, hi⟩
    else
      defaultSymbol answerBits

@[simp]
theorem truncate_extendProofSize (h : proofSize ≤ proofSize')
    (π : QueryProof proofSize answerBits) :
    truncateProofSize h (extendProofSize proofSize' π) = π := by
  funext i
  simp [truncateProofSize, extendProofSize, Fin.castLE]

end QueryProof

namespace QueryPCPVerifier
open Probability

variable {Stmt Rand : Type*} {proofSize proofSize' answerBits queryCount : ℕ}
variable [Fintype Rand]

/-- The verifier `V` run on proof tables of length `proofSize' ≥ proofSize`: it makes the same
queries inside the first `proofSize` locations, and a table is valid when its restriction to those
locations is valid for `V`. -/
def padProofSize
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : proofSize ≤ proofSize') :
    QueryPCPVerifier Stmt proofSize' answerBits queryCount Rand where
  query := fun φ R i => Fin.castLE h (V.query φ R i)
  acceptLocal := V.acceptLocal
  validProof := fun φ π => V.validProof φ (QueryProof.truncateProofSize h π)

@[simp]
theorem padProofSize_accepts
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : proofSize ≤ proofSize') (φ : Stmt)
    (π : QueryProof proofSize' answerBits) (R : Rand) :
    (V.padProofSize h).accepts φ π R ↔
      V.accepts φ (QueryProof.truncateProofSize h π) R := by
  rfl

@[simp]
theorem padProofSize_hasValidProof_iff
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : proofSize ≤ proofSize') (φ : Stmt) :
    (V.padProofSize h).HasValidProof φ ↔ V.HasValidProof φ := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨QueryProof.truncateProofSize h π, hπ⟩
  · rintro ⟨π, hπ⟩
    refine ⟨QueryProof.extendProofSize proofSize' π, ?_⟩
    simpa [padProofSize]

/-- Perfect completeness is preserved under proof-size padding. -/
theorem padProofSize_completenessOne
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : proofSize ≤ proofSize') (hV : V.CompletenessOne) :
    (V.padProofSize h).CompletenessOne := by
  intro φ hvalid
  have hvalidBase : V.HasValidProof φ := (padProofSize_hasValidProof_iff V h φ).mp hvalid
  obtain ⟨π, hπ⟩ := hV φ hvalidBase
  refine ⟨QueryProof.extendProofSize proofSize' π, fun R => ?_⟩
  rw [padProofSize_accepts]
  simpa using hπ R

/-- Soundness is preserved under proof-size padding. -/
theorem padProofSize_soundness
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (h : proofSize ≤ proofSize') {ε : ℝ} (hV : V.Soundness ε) :
    (V.padProofSize h).Soundness ε := by
  intro φ hno π
  have hnoBase : ¬ V.HasValidProof φ := by
    intro hvalidBase
    exact hno ((padProofSize_hasValidProof_iff V h φ).mpr hvalidBase)
  have hsound := hV φ hnoBase (QueryProof.truncateProofSize h π)
  have hprob :
      (V.padProofSize h).acceptanceProb φ π =
        V.acceptanceProb φ (QueryProof.truncateProofSize h π) := by
    unfold acceptanceProb
    apply congrArg eventProb
    funext R
    exact propext (padProofSize_accepts V h φ π R)
  rw [hprob]
  exact hsound

end QueryPCPVerifier

end

end
end PCP
