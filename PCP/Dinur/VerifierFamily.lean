import PCP.Dinur.VerifierPadding
import PCP.Verifier.QueryFamily

/-!
# Finite families of constraint-graph verifiers

`PCP.Dinur.ConstraintGraph.verifier` builds a two-query verifier from one fixed
constraint graph.  The construction for Dinur's Theorem 6 produces a different
finite graph for each formula of a fixed input size, but a single verifier for the
whole finite statement type must use one proof length and one random-string type.

This file takes the maximum vertex count over the
finite statement family, pads each fixed-graph verifier to that proof length,
and uses dependent-product randomness (`familyVerifier`), or one shared random space when
all graphs have the same number of edges (`familyVerifierCommonEdgeCount`).  The marginal
preservation theorem in `PCP.Verifier.QueryFamily` keeps completeness and soundness exact.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

noncomputable section

variable {Stmt S : Type} [Fintype Stmt] [DecidableEq Stmt]
variable [Fintype S] [DecidableEq S] [Nonempty S]
variable (Vtx : Stmt → Type) [∀ φ, Fintype (Vtx φ)] [∀ φ, DecidableEq (Vtx φ)]

/-- The statement-indexed proof length of a family of fixed-graph verifiers. -/
def familyProofLen : Stmt → ℕ :=
  fun φ => Fintype.card (Vtx φ)

omit [DecidableEq Stmt] [∀ φ, DecidableEq (Vtx φ)] in
/-- Every graph in a finite family has proof length bounded by the family
maximum.  This is `proofSize_le_uniformProofSize` specialized to
`familyProofLen`, with the left-hand side unfolded to the fixed-graph verifier's
proof length `Fintype.card (Vtx φ)`. -/
theorem familyProofLen_le_uniformProofSize (φ : Stmt) :
    Fintype.card (Vtx φ) ≤ PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx) := by
  simpa [familyProofLen] using
    PCP.QueryPCPVerifier.proofSize_le_uniformProofSize (familyProofLen Vtx) φ

/-- The statement-indexed random space for edge sampling in the fixed graph. -/
def familyRand (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) : Stmt → Type :=
  fun φ => Fin (G φ).edgeList.length

instance familyRandFintype (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) (φ : Stmt) :
    Fintype (familyRand Vtx G φ) := by
  unfold familyRand
  infer_instance

/-- One uniform query verifier for a finite statement-indexed graph family:
each graph verifier is padded to the finite maximum vertex count, and the
randomness is the dependent product of edge-sampling spaces. -/
def familyVerifier (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) :
    PCP.QueryPCPVerifier Stmt
      (PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx))
      (verifierAnswerBits S) 2 ((φ : Stmt) → familyRand Vtx G φ) :=
  PCP.QueryPCPVerifier.fiberwisePadded.{0, 0, 0}
    (familyProofLen Vtx) (familyRand Vtx G) (fun φ => verifier.{0, 0, 0} (G φ))

/-- One uniform query verifier for a finite statement-indexed graph family whose
edge lists all have the same length.  Unlike `familyVerifier`, this uses one
shared `Fin edgeCount` random space rather than dependent-product randomness;
the cast from `Fin edgeCount` to each graph's edge index is an equivalence, so
acceptance probabilities transfer exactly. -/
def familyVerifierCommonEdgeCount (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (edgeCount : ℕ) (hEdgeCount : ∀ φ : Stmt, (G φ).edgeList.length = edgeCount) :
    PCP.QueryPCPVerifier Stmt
      (PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx))
      (verifierAnswerBits S) 2 (Fin edgeCount) where
  query := fun φ r i =>
    ((verifier.{0, 0, 0} (G φ)).padProofSize (familyProofLen_le_uniformProofSize Vtx φ)).query
      PUnit.unit ((finCongr (hEdgeCount φ).symm) r) i
  acceptLocal := fun φ r answers =>
    ((verifier.{0, 0, 0} (G φ)).padProofSize (familyProofLen_le_uniformProofSize Vtx φ)).acceptLocal
      PUnit.unit ((finCongr (hEdgeCount φ).symm) r) answers
  validProof := fun φ π =>
    ((verifier.{0, 0, 0} (G φ)).padProofSize (familyProofLen_le_uniformProofSize Vtx φ)).validProof
      PUnit.unit π

omit [DecidableEq Stmt] [DecidableEq S] [∀ φ, DecidableEq (Vtx φ)] in
@[simp]
theorem familyVerifierCommonEdgeCount_accepts
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (edgeCount : ℕ) (hEdgeCount : ∀ φ : Stmt, (G φ).edgeList.length = edgeCount)
    (φ : Stmt)
    (π : PCP.QueryProof
      (PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx)) (verifierAnswerBits S))
    (r : Fin edgeCount) :
    (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).accepts φ π r ↔
      ((verifier.{0, 0, 0} (G φ)).padProofSize
        (familyProofLen_le_uniformProofSize Vtx φ)).accepts PUnit.unit π
          ((finCongr (hEdgeCount φ).symm) r) := by
  rfl

omit [DecidableEq S] [∀ φ, DecidableEq (Vtx φ)] in
/-- The uniform family verifier has a valid proof exactly when the selected
fixed graph is satisfiable, transported through the caller's statement
predicate. -/
theorem familyVerifier_hasValidProof_iff
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) (Good : Stmt → Prop)
    (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ) (φ : Stmt) :
    (familyVerifier Vtx G).HasValidProof φ ↔ Good φ := by
  unfold familyVerifier
  -- `rw` cannot match this pattern: the application's implicit arguments are
  -- only defeq to `familyProofLen`/`familyRand`/`familyRandFintype` after
  -- unfolding those local `def`s, which `rw`'s reducible-transparency matcher
  -- will not do on its own.  Applying the lemma as a term lets ordinary
  -- (default-transparency) elaboration find the defeq instead.
  exact (PCP.QueryPCPVerifier.fiberwisePadded_hasValidProof_iff
    (familyProofLen Vtx) (familyRand Vtx G) (fun φ => verifier.{0, 0, 0} (G φ)) φ).trans
    ((verifier_hasValidProof_iff (G φ)).trans (hGood φ))

omit [DecidableEq Stmt] [DecidableEq S] [∀ φ, DecidableEq (Vtx φ)] in
/-- The common-edge-count family verifier has a valid proof exactly when the
selected fixed graph is satisfiable, transported through the caller's statement
predicate. -/
theorem familyVerifierCommonEdgeCount_hasValidProof_iff
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (edgeCount : ℕ) (hEdgeCount : ∀ φ : Stmt, (G φ).edgeList.length = edgeCount)
    (Good : Stmt → Prop)
    (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ) (φ : Stmt) :
    (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).HasValidProof φ ↔ Good φ := by
  unfold familyVerifierCommonEdgeCount
  change ((verifier.{0, 0, 0} (G φ)).padProofSize
      (familyProofLen_le_uniformProofSize Vtx φ)).HasValidProof PUnit.unit ↔ Good φ
  rw [PCP.QueryPCPVerifier.padProofSize_hasValidProof_iff]
  exact (verifier_hasValidProof_iff (G φ)).trans (hGood φ)

omit [DecidableEq S] [∀ φ, DecidableEq (Vtx φ)] in
/-- Perfect completeness is preserved by finite graph-family uniformization. -/
theorem familyVerifier_completenessOne
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) :
    (familyVerifier Vtx G).CompletenessOne := by
  unfold familyVerifier
  apply PCP.QueryPCPVerifier.fiberwisePadded_completenessOne
  intro φ
  exact verifier_completenessOne (G φ)

omit [DecidableEq Stmt] [DecidableEq S] [∀ φ, DecidableEq (Vtx φ)] in
/-- Perfect completeness is preserved by common-edge-count graph-family
uniformization. -/
theorem familyVerifierCommonEdgeCount_completenessOne
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (edgeCount : ℕ) (hEdgeCount : ∀ φ : Stmt, (G φ).edgeList.length = edgeCount) :
    (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).CompletenessOne := by
  intro φ hvalid
  unfold familyVerifierCommonEdgeCount at hvalid ⊢
  have hcomplete :=
    PCP.QueryPCPVerifier.padProofSize_completenessOne (verifier.{0, 0, 0} (G φ))
      (familyProofLen_le_uniformProofSize Vtx φ)
      (verifier_completenessOne (G φ))
  obtain ⟨π, hπ⟩ := hcomplete PUnit.unit hvalid
  exact ⟨π, fun r => hπ ((finCongr (hEdgeCount φ).symm) r)⟩

omit [Fintype Stmt] [DecidableEq Stmt] [Fintype S] [DecidableEq S] [Nonempty S]
  [∀ φ, Fintype (Vtx φ)] [∀ φ, DecidableEq (Vtx φ)] in
/-- Positive edge count makes every edge-sampling fiber nonempty. -/
theorem familyRand_nonempty
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges) (φ : Stmt) :
    Nonempty (familyRand Vtx G φ) := by
  refine ⟨⟨0, ?_⟩⟩
  simpa [familyRand, edgeList_length] using hEdges φ

/-- Soundness is preserved by finite graph-family uniformization.  The graph
soundness hypothesis is needed only for statements whose graph is unsatisfiable,
matching the usual verifier soundness condition. -/
theorem familyVerifier_soundness
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) (Good : Stmt → Prop)
    (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges)
    {ε : ℝ} (hSound : ∀ φ : Stmt, ¬ Good φ → 1 - (G φ).UNSAT ≤ ε) :
    (familyVerifier Vtx G).Soundness ε := by
  classical
  let : ∀ φ : Stmt, Nonempty (familyRand Vtx G φ) :=
    fun φ => familyRand_nonempty Vtx G hEdges φ
  unfold familyVerifier
  apply PCP.QueryPCPVerifier.fiberwisePadded_soundness
  intro φ _ hno π
  have hnoSat : ¬ (G φ).Satisfiable := by
    intro hsat
    exact hno ((verifier_hasValidProof_iff (G φ)).mpr hsat)
  have hnoGood : ¬ Good φ := by
    intro hgood
    exact hnoSat ((hGood φ).mpr hgood)
  exact verifier_soundness (G φ) (hEdges φ) (hSound φ hnoGood) PUnit.unit hno π

/-- Common `1/2`-soundness corollary for the graph-family verifier `familyVerifier`. -/
theorem familyVerifier_soundness_half
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S) (Good : Stmt → Prop)
    (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges)
    (hGap : ∀ φ : Stmt, ¬ Good φ → (1 : ℝ) / 2 ≤ (G φ).UNSAT) :
    (familyVerifier Vtx G).Soundness ((1 : ℝ) / 2) := by
  apply familyVerifier_soundness Vtx G Good hGood hEdges
  intro φ hnoGood
  have hgap := hGap φ hnoGood
  linarith

omit [DecidableEq Stmt] in
/-- Soundness is preserved by common-edge-count graph-family uniformization.
The shared `Fin edgeCount` random space is transported to each graph's own edge
index by a `Fin` equivalence, so the fixed-graph verifier's acceptance
probability is unchanged. -/
theorem familyVerifierCommonEdgeCount_soundness
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (edgeCount : ℕ) (hEdgeCount : ∀ φ : Stmt, (G φ).edgeList.length = edgeCount)
    (Good : Stmt → Prop)
    (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges)
    {ε : ℝ} (hSound : ∀ φ : Stmt, ¬ Good φ → 1 - (G φ).UNSAT ≤ ε) :
    (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).Soundness ε := by
  classical
  intro φ hno π
  let hpad := familyProofLen_le_uniformProofSize Vtx φ
  let Vφ : PCP.QueryPCPVerifier PUnit
      (PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx))
      (verifierAnswerBits S) 2 (Fin (G φ).edgeList.length) :=
    (verifier.{0, 0, 0} (G φ)).padProofSize hpad
  have hnoSat : ¬ (G φ).Satisfiable := by
    intro hsat
    exact hno ((familyVerifierCommonEdgeCount_hasValidProof_iff Vtx G edgeCount hEdgeCount Good
      hGood φ).mpr ((hGood φ).mp hsat))
  have hnoGood : ¬ Good φ := by
    intro hgood
    exact hnoSat ((hGood φ).mpr hgood)
  have hbaseSound : Vφ.Soundness ε :=
    PCP.QueryPCPVerifier.padProofSize_soundness (verifier.{0, 0, 0} (G φ)) hpad
      (verifier_soundness (G φ) (hEdges φ) (hSound φ hnoGood))
  have hbaseNo : ¬ Vφ.HasValidProof PUnit.unit := by
    intro hvalid
    exact hno ((familyVerifierCommonEdgeCount_hasValidProof_iff Vtx G edgeCount hEdgeCount Good
      hGood φ).mpr ((hGood φ).mp
        ((verifier_hasValidProof_iff (G φ)).mp
          ((PCP.QueryPCPVerifier.padProofSize_hasValidProof_iff
            (verifier.{0, 0, 0} (G φ)) hpad PUnit.unit).mp hvalid))))
  have hprob :
      (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).acceptanceProb φ π =
        Vφ.acceptanceProb PUnit.unit π := by
    unfold PCP.QueryPCPVerifier.acceptanceProb
    refine Probability.eventProb_equiv (finCongr (hEdgeCount φ).symm)
      (fun r : Fin edgeCount =>
        (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).accepts φ π r)
      (fun r : Fin (G φ).edgeList.length => Vφ.accepts PUnit.unit π r) ?_
    intro r
    exact familyVerifierCommonEdgeCount_accepts Vtx G edgeCount hEdgeCount φ π r
  rw [hprob]
  exact hbaseSound PUnit.unit hbaseNo π

omit [DecidableEq Stmt] in
/-- Common `1/2`-soundness corollary for the common-edge-count graph-family verifier
`familyVerifierCommonEdgeCount`. -/
theorem familyVerifierCommonEdgeCount_soundness_half
    (G : ∀ φ : Stmt, ConstraintGraph (Vtx φ) S)
    (edgeCount : ℕ) (hEdgeCount : ∀ φ : Stmt, (G φ).edgeList.length = edgeCount)
    (Good : Stmt → Prop)
    (hGood : ∀ φ : Stmt, (G φ).Satisfiable ↔ Good φ)
    (hEdges : ∀ φ : Stmt, 0 < (G φ).numEdges)
    (hGap : ∀ φ : Stmt, ¬ Good φ → (1 : ℝ) / 2 ≤ (G φ).UNSAT) :
    (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).Soundness ((1 : ℝ) / 2) := by
  apply familyVerifierCommonEdgeCount_soundness Vtx G edgeCount hEdgeCount Good hGood hEdges
  intro φ hnoGood
  have hgap := hGap φ hnoGood
  linarith

end

end ConstraintGraph
end
end PCP.Dinur
