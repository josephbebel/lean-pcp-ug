import PCP.Verifier.Query
import PCP.Composition.Soundness

/-!
# Randomness padding for query-bounded verifiers (Theorem-5 low regime)

`Section15QueryAlignment` (`PCP.MRTwoQuery.Theorem10.Theorem15LabelCover`) identifies the tuple
index type `Fin N` of a locally decode/reject code (LDRC) with a base verifier's randomness type
via an `Equiv`, so composing a `QueryPCPVerifier` with an LDRC forces `N = Fintype.card Rand`
exactly. The low-regime manifold LDRC, on the other hand, needs `N` to be *at least* the ambient
point count `|F| ^ m` (this is the `hN` hypothesis of
`PCP.MRAlmostLinear.lemma73_balancedCurveReader_soundness`, which makes the balanced curves cover
`F ^ m` densely enough).

`padRand` reconciles the two: it adjoins an independent dummy coordinate `Fin r` to the verifier's
randomness, leaving the query pattern and the local predicate untouched. Every probabilistic
quantity is unchanged, because the dummy coordinate is averaged over a constant.

There is no `Theorem7LowErrorPCPFamily → Theorem7LowErrorPCPFamily` padding map. That
structure's `randomBits_bound` field asserts
`log |Rand n| ≤ logInputSize n + C·loglog n + C·errorLogScale (η n)`, and padding by `r` adds
`log r` to the left-hand side, so the bound does not survive in general. The padding factor
belongs in the *Label-Cover* size `|A| + |B|`, into which `N` enters directly.
-/

namespace PCP.MRTwoQuery
section
open Probability

noncomputable section

section

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]

/--
Adjoin an independent dummy randomness coordinate `Fin r`.  The query pattern, the local
acceptance predicate, and the notion of a valid proof all ignore the new coordinate.
-/
def _root_.PCP.QueryPCPVerifier.padRand (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (r : ℕ) :
    QueryPCPVerifier Stmt proofSize answerBits queryCount (Rand × Fin r) where
  query := fun φ R => V.query φ R.1
  acceptLocal := fun φ R view => V.acceptLocal φ R.1 view
  validProof := V.validProof

variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (r : ℕ)

@[simp]
theorem _root_.PCP.QueryPCPVerifier.padRand_query (φ : Stmt) (R : Rand × Fin r) :
    (V.padRand r).query φ R = V.query φ R.1 := rfl

@[simp]
theorem _root_.PCP.QueryPCPVerifier.padRand_validProof (φ : Stmt) (π : QueryProof proofSize answerBits) :
    (V.padRand r).validProof φ π = V.validProof φ π := rfl

@[simp]
theorem _root_.PCP.QueryPCPVerifier.padRand_localView (φ : Stmt) (π : QueryProof proofSize answerBits) (R : Rand × Fin r) :
    (V.padRand r).localView φ π R = V.localView φ π R.1 := rfl

@[simp]
theorem _root_.PCP.QueryPCPVerifier.padRand_accepts (φ : Stmt) (π : QueryProof proofSize answerBits) (R : Rand × Fin r) :
    (V.padRand r).accepts φ π R = V.accepts φ π R.1 := rfl

@[simp]
theorem _root_.PCP.QueryPCPVerifier.padRand_hasValidProof (φ : Stmt) :
    (V.padRand r).HasValidProof φ ↔ V.HasValidProof φ := Iff.rfl

/-- The padded randomness type has exactly `r` times as many strings. -/
theorem _root_.PCP.QueryPCPVerifier.padRand_card :
    Fintype.card (Rand × Fin r) = Fintype.card Rand * r := by
  simp

end

/--
Adjoining an independent nonempty dummy coordinate and then forgetting it leaves an event
probability unchanged. (The same fact is proved in `Grassmann.Affine.BLR.ApproxHomomorphism`;
it is repeated here to keep this file independent of the `Grassmann` library.)
-/
theorem eventProb_prod_fst_eq {Ω B : Type*} [Fintype Ω] [Fintype B] [Nonempty B]
    (E : Ω → Prop) :
    eventProb (fun sample : Ω × B => E sample.1) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro ω
  by_cases hω : E ω
  · unfold Probability.avg
    have hcard : (Fintype.card B : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [hω, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hω, Probability.avg]

section

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]
variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) {r : ℕ}

/-- Padding does not change any proof's acceptance probability. -/
theorem _root_.PCP.QueryPCPVerifier.padRand_acceptanceProb (hr : 0 < r)
    (φ : Stmt) (π : QueryProof proofSize answerBits) :
    (V.padRand r).acceptanceProb φ π = V.acceptanceProb φ π := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  exact eventProb_prod_fst_eq (fun R : Rand => V.accepts φ π R)

/-- Perfect completeness transfers to the padded verifier. -/
theorem _root_.PCP.QueryPCPVerifier.padRand_completenessOne (hcomp : V.CompletenessOne) :
    (V.padRand r).CompletenessOne := by
  intro φ hvalid
  obtain ⟨π, hπ⟩ := hcomp φ hvalid
  exact ⟨π, fun R => hπ R.1⟩

/-- Soundness transfers to the padded verifier, at the same error. -/
theorem _root_.PCP.QueryPCPVerifier.padRand_soundness (hr : 0 < r) {ε : ℝ} (hsound : V.Soundness ε) :
    (V.padRand r).Soundness ε := by
  intro φ hunsat π
  rw [V.padRand_acceptanceProb hr φ π]
  exact hsound φ hunsat π

end

end

end
end PCP.MRTwoQuery
