import PCP.BGHSV04.Verifier.IdentityPartition
import PCP.BGHSV04.Verifier.ProofOracle

/-!
# Finite query positions for the partition-based Short tests

This file records the proof-table positions read by the Edge Consistency and Identity tests,
together with the corresponding field-valued views.  The Low-Degree and Zero Propagation tests use
different sample types and are treated in `PCP.BGHSV04.Verifier.QuerySlots` and
`PCP.BGHSV04.Verifier.ZeroQueries`; nothing here concerns soundness of the verifier.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The five positions read by the Edge Consistency test for layer `i` at `x`: the two components of
`P_{i,0}` at `x`, the value `A_i x`, and `A_{nextLayer i}` at the neighbours `gamma₀ i x` and
`gamma₁ i x`. -/
def edgeConsistencyQueryPositions
    {F : Type*} [Fintype F] {l d : ℕ}
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin d → F) → (Fin d → F))
    (i : Fin l) (x : Fin d → F) :
    Fin 5 → Fin (proofOracleLength F l d) :=
  ![ proofOraclePosition x (constraintSlot i (0 : Fin (d + 1)) 0),
     proofOraclePosition x (constraintSlot i (0 : Fin (d + 1)) 1),
     proofOraclePosition x (assignmentSlot i),
     proofOraclePosition (gamma₀ i x) (assignmentSlot (nextLayer i)),
     proofOraclePosition (gamma₁ i x) (assignmentSlot (nextLayer i)) ]

/-- The five field values at the positions of `edgeConsistencyQueryPositions`, read from a
field-valued table. -/
def edgeConsistencyFieldView
    {F : Type*} {l d : ℕ}
    (table : (Fin d → F) → proofOracleSlot l d → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin d → F) → (Fin d → F))
    (i : Fin l) (x : Fin d → F) : Fin 5 → F :=
  ![ table x (constraintSlot i (0 : Fin (d + 1)) 0),
     table x (constraintSlot i (0 : Fin (d + 1)) 1),
     table x (assignmentSlot i),
     table (gamma₀ i x) (assignmentSlot (nextLayer i)),
     table (gamma₁ i x) (assignmentSlot (nextLayer i)) ]

theorem edgeConsistencyFieldView_eq_bundledFieldOracle
    {F : Type*} {l d : ℕ}
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin d → F) → (Fin d → F))
    (i : Fin l) (x : Fin d → F) :
    edgeConsistencyFieldView (bundledFieldOracle assignment constraint)
        nextLayer gamma₀ gamma₁ i x =
      ![ constraint i (0 : Fin (d + 1)) 0 x,
         constraint i (0 : Fin (d + 1)) 1 x,
         assignment i x,
         assignment (nextLayer i) (gamma₀ i x),
         assignment (nextLayer i) (gamma₁ i x) ] := by
  rfl

/-- On `bundledBinaryProof`, the Edge Consistency positions hold the encodings of
`edgeConsistencyFieldView`. -/
theorem bundledBinaryProof_edgeConsistencyView
    {F : Type*} [Fintype F] {l d answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin d → F) → (Fin d → F))
    (i : Fin l) (x : Fin d → F) :
    (fun r => bundledBinaryProof hcard assignment constraint
      (edgeConsistencyQueryPositions nextLayer gamma₀ gamma₁ i x r)) =
      (fun r => fieldSymbolEncode hcard
        (edgeConsistencyFieldView (bundledFieldOracle assignment constraint)
          nextLayer gamma₀ gamma₁ i x r)) := by
  funext r
  fin_cases r <;>
    simp [edgeConsistencyQueryPositions, bundledBinaryProof, proofOraclePosition,
      bundledBinaryOracle, edgeConsistencyFieldView]

/-- The position of component `b` of the last constraint oracle `P_{i,m+1}` at `x`, read by the
Identity test. -/
def identityTestQueryPositions
    {F : Type*} [Fintype F] {l m : ℕ}
    (i : Fin l) (x : Fin (m + 1) → F)
    (b : Fin 2) : Fin (proofOracleLength F l (m + 1)) :=
  proofOraclePosition x
    (constraintSlot i (Fin.last (m + 1)) b)

/-- The two components of `P_{i,m+1}` at a fiber point, read from a field-valued table. -/
def identityTestFieldView
    {F : Type*} {l m : ℕ}
    (table : (Fin (m + 1) → F) → proofOracleSlot l (m + 1) → F)
    (fiberIndex : Fin m → F) (i : Fin l)
    (x : lastCoordinateFiber fiberIndex) : F × F :=
  (table x.1 (constraintSlot i (Fin.last (m + 1)) 0),
    table x.1 (constraintSlot i (Fin.last (m + 1)) 1))

/-- The Identity test on a field-valued table: for every layer `i`, both components of `P_{i,m+1}`
vanish at every point of the fiber selected by `fiberIndex`. -/
def identityTestFieldAccepts
    {F : Type*} [OfNat F 0] {l m : ℕ}
    (table : (Fin (m + 1) → F) → proofOracleSlot l (m + 1) → F)
    (fiberIndex : Fin m → F) : Prop :=
  ∀ q : Fin l × lastCoordinateFiber fiberIndex,
    identityTestFieldView table fiberIndex q.1 q.2 = (0, 0)

end

end
end PCP.BGHSV04
