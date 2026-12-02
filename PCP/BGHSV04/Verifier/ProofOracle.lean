import PCP.BGHSV04.Verifier.FieldEncoding
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PCP.Verifier.Query

/-!
# The finite bundled proof-oracle layout

Equation (5) of the paper bundles the assignment oracles and the two components of
each `P_{i,j}` oracle at one point of `F^m`.  This file gives that bundle an explicit finite slot
type and then transports its field symbols into the binary verifier alphabet componentwise.
`binaryProof_unbundle_or_invalid` shows that every binary proof table either contains a symbol
that is not a field element or is the encoding of such a bundle.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- One bundled proof-oracle slot: an assignment value or one component of a constraint value. -/
abbrev proofOracleSlot (l m : ℕ) :=
  Fin l ⊕ (Fin l × Fin (m + 1) × Fin 2)

/-- The slot holding the value of the assignment oracle `A_i`. -/
def assignmentSlot {l m : ℕ} (i : Fin l) : proofOracleSlot l m :=
  Sum.inl i

/-- The slot holding component `b` of the constraint oracle `P_{i,j}`. -/
def constraintSlot {l m : ℕ} (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) :
    proofOracleSlot l m :=
  Sum.inr (i, j, b)

theorem proofOracleSlot_card (l m : ℕ) :
    Fintype.card (proofOracleSlot l m) = l + (l * m + l) * 2 := by
  simp [proofOracleSlot, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]

/-- The field-valued Equation (5) bundle at every point of the ambient space. -/
def bundledFieldOracle
    {F : Type*} {l m : ℕ}
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    (Fin m → F) → proofOracleSlot l m → F
  | x, Sum.inl i => assignment i x
  | x, Sum.inr (i, j, b) => constraint i j b x

@[simp]
theorem bundledFieldOracle_assignment
    {F : Type*} {l m : ℕ}
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (i : Fin l) :
    bundledFieldOracle assignment constraint x (assignmentSlot i) = assignment i x := by
  rfl

@[simp]
theorem bundledFieldOracle_constraint
    {F : Type*} {l m : ℕ}
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) :
    bundledFieldOracle assignment constraint x (constraintSlot i j b) =
      constraint i j b x := by
  rfl

/-- The bundled field oracle encoded one slot at a time in the verifier's bit alphabet. -/
def bundledBinaryOracle
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    (Fin m → F) → proofOracleSlot l m → Fin (2 ^ answerBits) :=
  fun x s => fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s)

/-- The length of the flattened binary proof: one symbol for each point of `F^m` and each slot. -/
abbrev proofOracleLength (F : Type*) [Fintype F] (l m : ℕ) :=
  Fintype.card ((Fin m → F) × proofOracleSlot l m)

/-- The position of slot `s` at the point `x` in the flattened proof (via `Fintype.equivFin`). -/
def proofOraclePosition
    {F : Type*} [Fintype F] {l m : ℕ} (x : Fin m → F) (s : proofOracleSlot l m) :
    Fin (proofOracleLength F l m) :=
  Fintype.equivFin ((Fin m → F) × proofOracleSlot l m) (x, s)

theorem proofOracleLength_eq
    {F : Type*} [Fintype F] (l m : ℕ) :
    proofOracleLength F l m = Fintype.card F ^ m * (l + (l * m + l) * 2) := by
  simp [proofOracleLength, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]

/-- The bundled field table flattened into the proof-table layout of `QueryPCPVerifier`. -/
def bundledBinaryProof
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    PCP.QueryProof (proofOracleLength F l m) answerBits :=
  fun p =>
    let z := (Fintype.equivFin ((Fin m → F) × proofOracleSlot l m)).symm p
    bundledBinaryOracle hcard assignment constraint z.1 z.2

theorem bundledBinaryProof_at
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (s : proofOracleSlot l m) :
    bundledBinaryProof hcard assignment constraint (proofOraclePosition x s) =
      bundledBinaryOracle hcard assignment constraint x s := by
  simp [bundledBinaryProof, proofOraclePosition]

theorem bundledBinaryOracle_decode
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (s : proofOracleSlot l m) :
    fieldSymbolDecode (F := F) (bundledBinaryOracle hcard assignment constraint x s) =
      some (bundledFieldOracle assignment constraint x s) := by
  exact fieldSymbolDecode_encode hcard _

/-- Every binary proof table either contains a symbol that does not decode to a field element,
or decodes everywhere to the bundled field oracle of some assignment and constraint oracles and
is the encoding of that oracle. Soundness proofs split on this dichotomy. -/

theorem binaryProof_unbundle_or_invalid
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (proof : Fin (proofOracleLength F l m) → Fin (2 ^ answerBits)) :
    (∃ p, fieldSymbolDecode (F := F) (proof p) = none) ∨
      (∃ assignment : Fin l → (Fin m → F) → F,
        ∃ constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F,
          (∀ x s,
            fieldSymbolDecode (F := F) (proof (proofOraclePosition x s)) =
              some (bundledFieldOracle assignment constraint x s)) ∧
          (∀ x s,
            fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
              proof (proofOraclePosition x s))) := by
  classical
  by_cases hvalid : ∀ p, ∃ z, fieldSymbolDecode (F := F) (proof p) = some z
  · right
    let decoded : Fin (proofOracleLength F l m) → F := fun p =>
      Classical.choose (hvalid p)
    let assignment : Fin l → (Fin m → F) → F := fun i x =>
      decoded (proofOraclePosition x (assignmentSlot i))
    let constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F :=
      fun i j b x => decoded (proofOraclePosition x (constraintSlot i j b))
    refine ⟨assignment, constraint, ?_, ?_⟩
    · intro x s
      have hdecode := Classical.choose_spec (hvalid (proofOraclePosition x s))
      cases s with
      | inl i =>
          simpa [assignment, constraint, decoded, bundledFieldOracle, assignmentSlot] using hdecode
      | inr q =>
          rcases q with ⟨i, j, b⟩
          simpa [assignment, constraint, decoded, bundledFieldOracle, constraintSlot] using hdecode
    · intro x s
      apply fieldSymbolEncode_decode_of_some hcard
      have hdecode := Classical.choose_spec (hvalid (proofOraclePosition x s))
      cases s with
      | inl i =>
          simpa [assignment, constraint, decoded, bundledFieldOracle, assignmentSlot] using hdecode
      | inr q =>
          rcases q with ⟨i, j, b⟩
          simpa [assignment, constraint, decoded, bundledFieldOracle, constraintSlot] using hdecode
  · left
    have hbad : ∃ p, ¬ ∃ z, fieldSymbolDecode (F := F) (proof p) = some z :=
      Classical.not_forall.mp hvalid
    rcases hbad with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    cases hd : fieldSymbolDecode (F := F) (proof p) with
    | none => simp
    | some z => exact (hp ⟨z, hd⟩).elim

/-- A binary table that encodes the bundled field oracle at every position equals
`bundledBinaryProof` of that oracle, as a whole function. -/

theorem binaryProof_eq_bundledBinaryProof_of_encode
    {F : Type*} [Fintype F] {l m answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (proof : Fin (proofOracleLength F l m) → Fin (2 ^ answerBits))
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (proofOraclePosition x s)) :
    proof = bundledBinaryProof hcard assignment constraint := by
  funext p
  let e := Fintype.equivFin ((Fin m → F) × proofOracleSlot l m)
  let z := e.symm p
  have hz : proofOraclePosition z.1 z.2 = p := by
    exact e.apply_symm_apply p
  calc
    proof p = fieldSymbolEncode hcard (bundledFieldOracle assignment constraint z.1 z.2) := by
      rw [← hz]
      exact (hencode z.1 z.2).symm
    _ = bundledBinaryProof hcard assignment constraint p := by
      simp [bundledBinaryProof, bundledBinaryOracle, e, z]

end

end
end PCP.BGHSV04
