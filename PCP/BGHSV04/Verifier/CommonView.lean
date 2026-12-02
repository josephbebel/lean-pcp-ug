import PCP.BGHSV04.Verifier.QueryReadback

/-!
# The common local view of the four algebraic tests

One run of the verifier performs the Low-Degree, Edge Consistency, Zero Propagation and Identity
tests. This file bundles their four random samples into `AlgebraicTestRandom`, and defines on the
disjoint union of their query slots the proof position each query reads
(`algebraicTestQueryPosition`) and the field value it returns on an honest proof
(`algebraicTestFieldView`). The Proximity test is treated separately because it also reads the
input oracle.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The random string of the four algebraic tests: a line `lowLine` for the Low-Degree test,
fibers `edgeFiber` and `identityFiber` for the Edge Consistency and Identity tests, and a sample
`zeroLine` for the Zero Propagation test. -/
structure AlgebraicTestRandom
    (F Y : Type*) [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    (l n h : ℕ) (pivot : Y → Fin (n + 1)) where
  lowLine : canonicalLineCarrier (F := F) pivot
  edgeFiber : partitionRandom F n
  zeroLine : zeroPropagationRandom F l (n + 1)
  identityFiber : partitionRandom F n

/-- `AlgebraicTestRandom` is equivalent to the product of its four samples. -/
noncomputable def algebraicTestRandomEquivProduct
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)} :
    canonicalLineCarrier (F := F) pivot × partitionRandom F n ×
        zeroPropagationRandom F l (n + 1) × partitionRandom F n ≃
      AlgebraicTestRandom F Y l n h pivot where
  toFun p :=
    { lowLine := p.1
      edgeFiber := p.2.1
      zeroLine := p.2.2.1
      identityFiber := p.2.2.2 }
  invFun r := (r.lowLine, r.edgeFiber, r.zeroLine, r.identityFiber)
  left_inv p := by
    rcases p with ⟨a, b, c, d⟩
    rfl
  right_inv r := by
    cases r
    rfl

noncomputable instance algebraicTestRandomFintype
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} {pivot : Y → Fin (n + 1)} :
    Fintype (AlgebraicTestRandom F Y l n h pivot) :=
  Fintype.ofEquiv _ algebraicTestRandomEquivProduct

/-- The position in the proof oracle read by each query slot of the four algebraic tests, for the
random string `r`. -/
def algebraicTestQueryPosition
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) :
    Fin (proofOracleLength F l (n + 1)) :=
  match q with
  | Sum.inl q =>
      canonicalLowDegreeQueryPosition direction pivot r.lowLine q
  | Sum.inr (Sum.inl q) =>
      partitionEdgeQueryPosition nextLayer gamma₀ gamma₁ r.edgeFiber q
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      zeroPropagationQueryPositionOfRandom nodes r.zeroLine q
  | Sum.inr (Sum.inr (Sum.inr q)) =>
      partitionIdentityQueryPosition r.identityFiber q

/-- The field value returned by each query slot of the four algebraic tests when the proof is the
field oracle built from `assignment` and `constraint`. -/
def algebraicTestFieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) : F :=
  match q with
  | Sum.inl q =>
      lowDegreeFieldView assignment constraint
        (fun line t => canonicalLinePoint direction pivot line t) r.lowLine q
  | Sum.inr (Sum.inl q) =>
      edgeConsistencyFieldView (bundledFieldOracle assignment constraint)
        nextLayer gamma₀ gamma₁ q.1
        (lastCoordinateFiberPoint r.edgeFiber q.2.2) q.2.1
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      zeroPropagationFieldViewOfRandom assignment constraint nodes r.zeroLine q
  | Sum.inr (Sum.inr (Sum.inr q)) =>
      identityQueryFieldValue assignment constraint r.identityFiber q

/-- In the field view, the Zero Propagation node query `k` returns the same value as the
previous-stage line query at the point `nodes k`: both read the same oracle symbol. The guarded
Equation (4) acceptance predicate relies on this identity. -/
theorem algebraicTestFieldView_zeroPropagationNode_eq_previous
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot) (k : Fin h) :
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))) =
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl
          (Sum.inl ((1 : Fin 2), nodes k))))) := by
  unfold algebraicTestFieldView zeroPropagationFieldViewOfRandom
  exact zeroPropagationFieldView_inr_eq_previous
    (bundledFieldOracle assignment constraint) nodes r.zeroLine.2.1 r.zeroLine.1
      r.zeroLine.2.2.2 r.zeroLine.2.2.1 k

/-- On the bundled binary proof, each algebraic query reads the binary encoding of its field
value `algebraicTestFieldView`. -/
theorem bundledBinaryProof_algebraicTestQuery
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : algebraicQuerySlot F l n h) :
    bundledBinaryProof hcard assignment constraint
        (algebraicTestQueryPosition direction pivot nodes nextLayer gamma₀ gamma₁ r q) =
      fieldSymbolEncode hcard
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r q) := by
  cases q with
  | inl q =>
      exact bundledBinaryProof_lowDegreeQuery hcard assignment constraint
        (fun line t => canonicalLinePoint direction pivot line t) r.lowLine q
  | inr q =>
      cases q with
      | inl q =>
          exact bundledBinaryProof_partitionEdgeQuery hcard assignment constraint
            nextLayer gamma₀ gamma₁ r.edgeFiber q
      | inr q =>
          cases q with
          | inl q =>
              exact bundledBinaryProof_zeroPropagationQuery hcard assignment constraint
                nodes r.zeroLine q
          | inr q =>
              exact bundledBinaryProof_partitionIdentityQuery hcard assignment constraint
                r.identityFiber q

end

end
end PCP.BGHSV04
