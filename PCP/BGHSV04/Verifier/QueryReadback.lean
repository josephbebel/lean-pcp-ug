import PCP.BGHSV04.Verifier.RandomCarriers

/-!
# Binary readback for the algebraic Short test queries

The proof oracle is stored as one flattened binary table, while the four algebraic tests
(Low-Degree, Edge Consistency, Zero Propagation and Identity) are stated over field-valued local
views.  This file proves that the position map of each test reads, from `bundledBinaryProof`, the
encoding of the intended field value.  These are statements about local views of a
`QueryPCPVerifier`; no acceptance predicate or soundness statement is involved.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The field value read by a Low-Degree query on `line`: an assignment value or a constraint
component of the bundled field oracle at the line point `linePoint line t`. -/
def lowDegreeFieldView
    {F Line : Type*} {l d : ℕ}
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (linePoint : Line → F → (Fin d → F))
    (line : Line) (q : lowDegreeQuerySlot F l d) : F :=
  match q with
  | Sum.inl ⟨i, t⟩ =>
      bundledFieldOracle assignment constraint (linePoint line t) (assignmentSlot i)
  | Sum.inr ⟨i, j, b, t⟩ =>
      bundledFieldOracle assignment constraint (linePoint line t) (constraintSlot i j b)

theorem bundledBinaryProof_lowDegreeQuery
    {F Line : Type*} [Fintype F] {l d answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (linePoint : Line → F → (Fin d → F))
    (line : Line) (q : lowDegreeQuerySlot F l d) :
    bundledBinaryProof hcard assignment constraint
        (lowDegreeQueryPosition linePoint line q) =
      fieldSymbolEncode hcard (lowDegreeFieldView assignment constraint linePoint line q) := by
  cases q with
  | inl q =>
      rcases q with ⟨i, t⟩
      simpa [lowDegreeQueryPosition, lowDegreeFieldView, bundledBinaryOracle] using
        (bundledBinaryProof_at hcard assignment constraint
          (linePoint line t) (assignmentSlot i))
  | inr q =>
      rcases q with ⟨i, j, b, t⟩
      simpa [lowDegreeQueryPosition, lowDegreeFieldView, bundledBinaryOracle] using
        (bundledBinaryProof_at hcard assignment constraint
          (linePoint line t) (constraintSlot i j b))

theorem bundledBinaryProof_partitionEdgeQuery
    {F : Type*} [Field F] [Fintype F] {l n answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (fiberIndex : partitionRandom F n) (q : edgeQuerySlot F l) :
    bundledBinaryProof hcard assignment constraint
        (partitionEdgeQueryPosition nextLayer gamma₀ gamma₁ fiberIndex q) =
      fieldSymbolEncode hcard
        (edgeConsistencyFieldView (bundledFieldOracle assignment constraint)
          nextLayer gamma₀ gamma₁ q.1
          (lastCoordinateFiberPoint fiberIndex q.2.2) q.2.1) := by
  simpa [partitionEdgeQueryPosition, edgeQueryPosition] using
    congrFun
      (bundledBinaryProof_edgeConsistencyView hcard assignment constraint
        nextLayer gamma₀ gamma₁ q.1
        (lastCoordinateFiberPoint fiberIndex q.2.2)) q.2.1

/-- `zeroPropagationFieldView` of the bundled field oracle, with the random sample
`r = ⟨j, i, b, base⟩` unpacked. -/
def zeroPropagationFieldViewOfRandom
    {F : Type*} [OfNat F 0] {l d h : ℕ}
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (nodes : Fin h → F) (r : zeroPropagationRandom F l d)
    (q : zeroPropagationQueryIndex F h) : F :=
  zeroPropagationFieldView (bundledFieldOracle assignment constraint)
    nodes r.2.1 r.1 r.2.2.2 r.2.2.1 q

theorem bundledBinaryProof_zeroPropagationQuery
    {F : Type*} [Field F] [Fintype F] {l d h answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (nodes : Fin h → F) (r : zeroPropagationRandom F l d)
    (q : zeroPropagationQueryIndex F h) :
    bundledBinaryProof hcard assignment constraint
        (zeroPropagationQueryPositionOfRandom nodes r q) =
      fieldSymbolEncode hcard (zeroPropagationFieldViewOfRandom
        assignment constraint nodes r q) := by
  cases q with
  | inl q =>
      rcases q with ⟨side, t⟩
      simpa [zeroPropagationQueryPositionOfRandom, zeroPropagationQueryPosition,
        zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
        bundledBinaryOracle] using
        (bundledBinaryProof_at hcard assignment constraint
          (axisLinePoint r.1 r.2.2.2 t)
          (constraintSlot r.2.1
            (if side = 0 then r.1.succ else r.1.castSucc) r.2.2.1))
  | inr k =>
      simpa [zeroPropagationQueryPositionOfRandom, zeroPropagationQueryPosition,
        zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
        bundledBinaryOracle] using
        (bundledBinaryProof_at hcard assignment constraint
          (axisLinePoint r.1 r.2.2.2 (nodes k))
          (constraintSlot r.2.1 r.1.castSucc r.2.2.1))

/-- In the binary proof, the node query `k` and the previous-line query at `nodes k` read the same
position. -/
theorem bundledBinaryProof_zeroPropagationNode_eq_previous
    {F : Type*} [Field F] [Fintype F] {l d h answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin d → F) → F)
    (constraint : Fin l → Fin (d + 1) → Fin 2 → (Fin d → F) → F)
    (nodes : Fin h → F) (r : zeroPropagationRandom F l d) (k : Fin h) :
    bundledBinaryProof hcard assignment constraint
        (zeroPropagationQueryPositionOfRandom nodes r (Sum.inr k)) =
      bundledBinaryProof hcard assignment constraint
        (zeroPropagationQueryPositionOfRandom nodes r
          (Sum.inl ((1 : Fin 2), nodes k))) := by
  unfold zeroPropagationQueryPositionOfRandom
  apply congrArg (bundledBinaryProof hcard assignment constraint)
  exact zeroPropagationQueryPosition_inr_eq_previous
    nodes r.2.1 r.1 r.2.2.2 r.2.2.1 k

/-- The field value read by an Identity query `(i, b, t)`: component `b` of the last constraint
oracle `P_{i,n+1}` at the fiber point with last coordinate `t`. -/
def identityQueryFieldValue
    {F : Type*} {l n : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (fiberIndex : partitionRandom F n) (q : identityQuerySlot F l) : F :=
  bundledFieldOracle assignment
    constraint
    (lastCoordinateFiberPoint fiberIndex q.2.2)
    (constraintSlot q.1 (Fin.last (n + 1)) q.2.1)

/-- The Identity query positions of `bundledBinaryProof` hold the encodings of
`identityQueryFieldValue`. -/
theorem bundledBinaryProof_partitionIdentityQuery
    {F : Type*} [Field F] [Fintype F] {l n answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (fiberIndex : partitionRandom F n) (q : identityQuerySlot F l) :
    bundledBinaryProof hcard assignment constraint
        (partitionIdentityQueryPosition fiberIndex q) =
      fieldSymbolEncode hcard
    (identityQueryFieldValue assignment constraint fiberIndex q) := by
  rcases q with ⟨i, b, t⟩
  simpa [partitionIdentityQueryPosition, identityQueryPosition,
    identityQueryFieldValue, bundledBinaryOracle] using
    (bundledBinaryProof_at hcard assignment
      constraint
      (lastCoordinateFiberPoint fiberIndex t)
      (constraintSlot i (Fin.last (n + 1)) b))

end

end
end PCP.BGHSV04
