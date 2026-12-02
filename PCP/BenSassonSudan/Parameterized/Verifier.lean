import PCP.BenSassonSudan.Recursive.Soundness

/-!
# Structured child verifiers with an explicit column degree

One step of the recursive Reed–Solomon PCPP verifier of Ben-Sasson and Sudan runs a row child
verifier or a column child verifier. In the standard recursive family the column verifiers test
Reed–Solomon codes of degree `|columns| / 8`. The assignment verifier of
`PCP.BGHSV05.FieldCSP.AssignmentVerifier` needs a different column degree, so this file defines
child verifiers with an explicit column degree (`StructuredChildVerifiersAtDegree`). The query
translation and the randomness are those of the standard step; only the type of the column
verifiers and the acceptance predicate change.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-- The child verifiers of one recursive step with column degree `columnDegree`: for each row
`β ∈ L1`, a PCPP verifier for the Reed–Solomon code of degree below `|row| / 8` on that row, and
for each column `α ∈ L00`, a PCPP verifier for the Reed–Solomon code of degree below
`columnDegree` on the column coordinates. All make `q` queries, use randomness `Rand`, and have
soundness function `s`. -/
structure StructuredChildVerifiersAtDegree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α)) where
  row : ∀ β : L1,
    @PCPPVerifier (structuredRowCoordinates L0 L1 L00 extra β) (RowIndex β) F
      inferInstance inferInstance (rowFintype β) inferInstance inferInstance
      q Rand inferInstance
      (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
        ((structuredRowCoordinates L0 L1 L00 extra β).card / 8)) s
  column : ∀ α : L00,
    @PCPPVerifier (structuredColumnCoordinates L0 L1) (ColumnIndex α) F
      inferInstance inferInstance (columnFintype α) inferInstance inferInstance
      q Rand inferInstance
      (reedSolomonCode (structuredColumnCoordinates L0 L1) columnDegree) s

/-- The query map of the recursive step: a random string `(b, (β, R), (α, R'))` runs the row
verifier of `β` on `R` when `b = true` and the column verifier of `α` on `R'` otherwise, with its
queries translated into the parent oracle. -/
def structuredRecursiveQuery_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype) :
    structuredRecursiveRandom L1 L00 Rand → Fin q →
      structuredParentQueryIndex L0 L1 L00 extra RowIndex ColumnIndex := by
  intro r i
  if r.1 then
    exact structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex r.2.1.1
      ((V.row r.2.1.1).query r.2.1.2 i)
  else
    exact structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex r.2.2.1
      ((V.column r.2.2.1).query r.2.2.2 i)

/-- The acceptance predicate of the recursive step: that of the row or column child verifier
selected by the random string. -/
def structuredRecursiveAccept_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype)
    (r : structuredRecursiveRandom L1 L00 Rand)
    (answers : Fin q → F) : Prop :=
  if r.1 then
    (V.row r.2.1.1).accept r.2.1.2 answers
  else
    (V.column r.2.2.1).accept r.2.2.2 answers

theorem structuredRecursiveQuery_row_localView_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    (fun i =>
      structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand columnDegree s rowFintype columnFintype V
          (true, (β, R), (α, R')) i)) =
      PCPPVerifier.localView (V.row β)
        (structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β)
        (π.rowOracle β) R := by
  funext i
  cases hq : (V.row β).query R i with
  | inl x =>
      have hquery :
          structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand columnDegree s rowFintype columnFintype V
            (true, (β, R), (α, R')) i =
            structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
              (Sum.inl x) := by
        simp [structuredRecursiveQuery_at_degree, hq]
      rw [hquery, structuredParentOracle_row_input]
      simp [PCPPVerifier.localView, hq]
  | inr j =>
      have hquery :
          structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand columnDegree s rowFintype columnFintype V
            (true, (β, R), (α, R')) i =
            structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
              (Sum.inr j) := by
        simp [structuredRecursiveQuery_at_degree, hq]
      rw [hquery, structuredParentOracle_row_proof]
      simp [PCPPVerifier.localView, hq]

theorem structuredRecursiveQuery_column_localView_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    (fun i =>
      structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand columnDegree s rowFintype columnFintype V
          (false, (β, R), (α, R')) i)) =
      PCPPVerifier.localView (V.column α)
        (structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α)
        (π.columnOracle α) R' := by
  funext i
  cases hq : (V.column α).query R' i with
  | inl s0 =>
      have hquery :
          structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand columnDegree s rowFintype columnFintype V
            (false, (β, R), (α, R')) i =
            structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
              (Sum.inl s0) := by
        simp [structuredRecursiveQuery_at_degree, hq]
      rw [hquery, structuredParentOracle_column_input]
      simp [PCPPVerifier.localView, hq]
  | inr j =>
      have hquery :
          structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand columnDegree s rowFintype columnFintype V
            (false, (β, R), (α, R')) i =
            structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
              (Sum.inr j) := by
        simp [structuredRecursiveQuery_at_degree, hq]
      rw [hquery, structuredParentOracle_column_proof]
      simp [PCPPVerifier.localView, hq]

theorem structuredRecursiveAccept_row_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype V
      (true, (β, R), (α, R'))
      (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand columnDegree s rowFintype columnFintype V
          (true, (β, R), (α, R')) i)) =
      (V.row β).accept R
        (PCPPVerifier.localView (V.row β)
          (structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β)
          (π.rowOracle β) R) := by
  change (V.row β).accept R _ = _
  rw [structuredRecursiveQuery_row_localView_at_degree]

theorem structuredRecursiveAccept_column_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype V
      (false, (β, R), (α, R'))
      (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand columnDegree s rowFintype columnFintype V
          (false, (β, R), (α, R')) i)) =
      (V.column α).accept R'
        (PCPPVerifier.localView (V.column α)
          (structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α)
          (π.columnOracle α) R') := by
  change (V.column α).accept R' _ = _
  rw [structuredRecursiveQuery_column_localView_at_degree]

/-- The rejection event of the recursive step on the input `p` and structured proof `π`. -/
def structuredRecursiveReject_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (columnDegree : ℕ) (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      q Rand columnDegree s rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex) :
    structuredRecursiveRandom L1 L00 Rand → Prop :=
  fun r => ¬ structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
    q Rand columnDegree s rowFintype columnFintype V r
    (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
      (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
        q Rand columnDegree s rowFintype columnFintype V r i))

end
end
end PCP.BenSassonSudan
