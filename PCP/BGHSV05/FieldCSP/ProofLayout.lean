import PCP.BGHSV04.Verifier.FieldEncoding
import PCP.BGHSV04.Binary.SymbolBits
import PCP.BGHSV04.Binary.ECC

/-!
# Field-valued §6.1 proof-table layout

The univariate CSP verifier of §6.1 of [BGHSV05] stores four field-valued blocks in one proof
oracle: the assignment table, the proof of its Reed--Solomon test, the constraint table, and the
proof of its vanishing Reed--Solomon test. This file defines that layout and the query map
`fieldCSPQuery` of the verifier. The slot maps are injective by construction, and an honest
assembled oracle decodes back to the four supplied field-valued blocks.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace FieldCSP

/-- The slots of the field-valued proof oracle: four disjoint blocks, the assignment table on `S`,
the assignment child's proof on `PA`, the constraint table on `S`, and the constraint child's proof
on `PB`. -/
abbrev fieldProofSlot (S PA PB : Type*) := S ⊕ (PA ⊕ (S ⊕ PB))

/-- The position of a proof slot in the binary proof, via `Fintype.equivFin`. -/
def fieldProofSlotIndex
    {S PA PB : Type*} [Fintype S] [Fintype PA] [Fintype PB]
    (i : fieldProofSlot S PA PB) :
    Fin (Fintype.card (fieldProofSlot S PA PB)) :=
  (Fintype.equivFin (fieldProofSlot S PA PB)) i

/-- The proof position of a query of the assignment child: its table on `S` or its proof on
`PA`. -/
def assignmentProofPosition
    {S PA PB : Type*} [Fintype S] [Fintype PA] [Fintype PB]
    (i : S ⊕ PA) : Fin (Fintype.card (fieldProofSlot S PA PB)) :=
  match i with
  | Sum.inl s => fieldProofSlotIndex (Sum.inl s)
  | Sum.inr p => fieldProofSlotIndex (Sum.inr (Sum.inl p))

/-- The proof position of a query of the constraint child: its table on `S` or its proof on
`PB`. -/
def constraintProofPosition
    {S PA PB : Type*} [Fintype S] [Fintype PA] [Fintype PB]
    (i : S ⊕ PB) : Fin (Fintype.card (fieldProofSlot S PA PB)) :=
  match i with
  | Sum.inl s => fieldProofSlotIndex (Sum.inr (Sum.inr (Sum.inl s)))
  | Sum.inr p => fieldProofSlotIndex (Sum.inr (Sum.inr (Sum.inr p)))

theorem fieldProofSlot_card
    {S PA PB : Type*} [Fintype S] [Fintype PA] [Fintype PB] :
    Fintype.card (fieldProofSlot S PA PB) =
      Fintype.card S + (Fintype.card PA +
        (Fintype.card S + Fintype.card PB)) := by
  simp [fieldProofSlot]

theorem assignmentProofPosition_injective
    {S PA PB : Type*} [Fintype S] [Fintype PA] [Fintype PB] :
    Function.Injective
      (@assignmentProofPosition S PA PB inferInstance inferInstance inferInstance) := by
  intro i j h
  cases i <;> cases j <;> simp_all [assignmentProofPosition, fieldProofSlotIndex]

theorem constraintProofPosition_injective
    {S PA PB : Type*} [Fintype S] [Fintype PA] [Fintype PB] :
    Function.Injective
      (@constraintProofPosition S PA PB inferInstance inferInstance inferInstance) := by
  intro i j h
  cases i <;> cases j <;> simp_all [constraintProofPosition, fieldProofSlotIndex]

/-- Decode the bit string at a proof position as a field element (`none` if it is not a valid
encoding). -/
def decodeFieldBlock
    {F S PA PB : Type*} [Fintype F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (i : Fin (Fintype.card (fieldProofSlot S PA PB))) : Option F :=
  PCP.BGHSV04.fieldSymbolDecode (Fin.ofBits (π i))

/-- The field value an honest proof stores at each slot, read from the four blocks. -/
def fieldProofBlockValue
    {F S PA PB : Type*} [Fintype F] [Fintype S] [Fintype PA] [Fintype PB]
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F) :
    fieldProofSlot S PA PB → F
  | Sum.inl s => assignment s
  | Sum.inr (Sum.inl p) => assignmentProof p
  | Sum.inr (Sum.inr (Sum.inl s)) => constraint s
  | Sum.inr (Sum.inr (Sum.inr p)) => constraintProof p

/-- The honest binary proof: the field value of each slot (`fieldProofBlockValue`), encoded in
`answerBits` bits. -/
def assembleFieldProof
    {F S PA PB : Type*} [Fintype F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F) :
    Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool :=
  fun i =>
    PCP.BGHSV04.symbolBits
      (PCP.BGHSV04.fieldSymbolEncode hcard
        (fieldProofBlockValue assignment assignmentProof constraint constraintProof
          ((Fintype.equivFin (fieldProofSlot S PA PB)).symm i)))

theorem decodeFieldBlock_assembleFieldProof
    {F S PA PB : Type*} [Fintype F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F)
    (i : fieldProofSlot S PA PB) :
    decodeFieldBlock
        (assembleFieldProof hcard assignment assignmentProof constraint constraintProof)
        (fieldProofSlotIndex i) =
      some (fieldProofBlockValue assignment assignmentProof constraint constraintProof i) := by
  unfold decodeFieldBlock assembleFieldProof fieldProofSlotIndex
  rw [Equiv.symm_apply_apply]
  rw [PCP.BGHSV04.ofBits_symbolBits]
  exact PCP.BGHSV04.fieldSymbolDecode_encode hcard _

theorem decode_assignmentProofPosition_assembleFieldProof
    {F S PA PB : Type*} [Fintype F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F)
    (i : S ⊕ PA) :
    decodeFieldBlock
        (assembleFieldProof hcard assignment assignmentProof constraint constraintProof)
        (assignmentProofPosition i) =
      some (match i with
      | Sum.inl s => assignment s
      | Sum.inr p => assignmentProof p) := by
  cases i with
  | inl s =>
      simpa [assignmentProofPosition, fieldProofBlockValue] using
        (decodeFieldBlock_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inl s))
  | inr p =>
      simpa [assignmentProofPosition, fieldProofBlockValue] using
        (decodeFieldBlock_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inr (Sum.inl p)))

theorem decode_constraintProofPosition_assembleFieldProof
    {F S PA PB : Type*} [Fintype F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F)
    (i : S ⊕ PB) :
    decodeFieldBlock
        (assembleFieldProof hcard assignment assignmentProof constraint constraintProof)
        (constraintProofPosition i) =
      some (match i with
      | Sum.inl s => constraint s
      | Sum.inr p => constraintProof p) := by
  cases i with
  | inl s =>
      simpa [constraintProofPosition, fieldProofBlockValue] using
        (decodeFieldBlock_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inr (Sum.inr (Sum.inl s))))
  | inr p =>
      simpa [constraintProofPosition, fieldProofBlockValue] using
        (decodeFieldBlock_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inr (Sum.inr (Sum.inr p))))

end FieldCSP

end

end
end PCP.BGHSV05


namespace PCP.BGHSV05
section
noncomputable section
namespace FieldCSP

/-! ### The shared query map

The field verifier spends its local query budget on the assignment child,
the constraint/vanishing child, the sampled assignment and constraint values,
the assignment neighborhood, the sampled input-table value, and the matching
implicit-input bit. -/

/-- The number of queries of the field verifier: `qA` for the assignment child, `qB` for the
constraint child, one each for the sampled assignment and constraint values, `d` for the
neighbourhood, one for the input-table value, and one for the bit of the input oracle. -/
abbrev fieldCSPQueryCount (qA qB d : ℕ) :=
  qA + (qB + (1 + (1 + (d + (1 + 1)))))

/-- **The query map of the §6.1 field verifier**, block by block as in `fieldCSPQueryCount`: the
two children's queries, the assignment and constraint tables at the sample point, the assignment
table at the `d` neighbours, the assignment table at the input point, and the input oracle at
position `inputIndex r`. -/
def fieldCSPQuery
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) :
    Fin (fieldCSPQueryCount qA qB d) →
      PCP.BGHSV04.MixedQueryTarget K (Fintype.card (fieldProofSlot S PA PB)) :=
  Fin.addCases
    (fun j : Fin qA =>
      Sum.inr (assignmentProofPosition (queryA x (randA r) j)))
    (Fin.addCases
      (fun j : Fin qB =>
        Sum.inr (constraintProofPosition (queryB x (randB r) j)))
      (Fin.addCases
        (fun _ : Fin 1 =>
          Sum.inr (assignmentProofPosition (Sum.inl (samplePoint r))))
        (Fin.addCases
          (fun _ : Fin 1 =>
            Sum.inr (constraintProofPosition (Sum.inl (samplePoint r))))
          (Fin.addCases
            (fun i : Fin d =>
              Sum.inr (assignmentProofPosition (Sum.inl (neighborPoint i r))))
            (Fin.addCases
              (fun _ : Fin 1 =>
                Sum.inr (assignmentProofPosition (Sum.inl (inputPoint r))))
              (fun _ : Fin 1 => Sum.inl (inputIndex r)))))))

theorem fieldCSPQuery_assignment
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) (j : Fin qA) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.castAdd (qB + (1 + (1 + (d + (1 + 1))))) j) =
      Sum.inr (assignmentProofPosition (queryA x (randA r) j)) := by
  simp [fieldCSPQuery]

theorem fieldCSPQuery_constraint
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) (j : Fin qB) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.natAdd qA
          (Fin.castAdd (1 + (1 + (d + (1 + 1)))) j)) =
      Sum.inr (constraintProofPosition (queryB x (randB r) j)) := by
  simp [fieldCSPQuery]

theorem fieldCSPQuery_sampledAssignment
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.castAdd (1 + (d + (1 + 1))) (0 : Fin 1)))) =
      Sum.inr (assignmentProofPosition (Sum.inl (samplePoint r))) := by
  simp [fieldCSPQuery]

theorem fieldCSPQuery_sampledConstraint
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1
              (Fin.castAdd (d + (1 + 1)) (0 : Fin 1))))) =
      Sum.inr (constraintProofPosition (Sum.inl (samplePoint r))) := by
  simp [fieldCSPQuery]

theorem fieldCSPQuery_neighbor
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) (i : Fin d) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1
              (Fin.natAdd 1 (Fin.castAdd (1 + 1) i))))) =
      Sum.inr (assignmentProofPosition (Sum.inl (neighborPoint i r))) := by
  simp [fieldCSPQuery]

theorem fieldCSPQuery_inputTable
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1
              (Fin.natAdd 1
                (Fin.natAdd d (Fin.castAdd 1 (0 : Fin 1))))))) =
      Sum.inr (assignmentProofPosition (Sum.inl (inputPoint r))) := by
  simp [fieldCSPQuery]
  have h : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := by rfl
  rw [h, Fin.addCases_left]

theorem fieldCSPQuery_input
    {X Rand RA RB S PA PB : Type*}
    {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) :
    fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1
              (Fin.natAdd 1
                (Fin.natAdd d (Fin.natAdd 1 (0 : Fin 1))))))) =
      Sum.inl (inputIndex r) := by
  simp [fieldCSPQuery]
  have h : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := by rfl
  rw [h, Fin.addCases_right]

/-- The number of queries of the field verifier for an empty input (`K = 0`): the layout of
`fieldCSPQueryCount` without the input-oracle query. -/

abbrev fieldCSPQueryCountZero (qA qB d : ℕ) :=
  qA + (qB + (1 + (1 + (d + 1))))

/-- The query map for an empty input (`K = 0`): `fieldCSPQuery` without the input-oracle
query. -/
def fieldCSPQuery_zero
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) :
    Fin (fieldCSPQueryCountZero qA qB d) →
      PCP.BGHSV04.MixedQueryTarget 0 (Fintype.card (fieldProofSlot S PA PB)) :=
  Fin.addCases
    (fun j : Fin qA =>
      Sum.inr (assignmentProofPosition (queryA x (randA r) j)))
    (Fin.addCases
      (fun j : Fin qB =>
        Sum.inr (constraintProofPosition (queryB x (randB r) j)))
      (Fin.addCases
        (fun _ : Fin 1 =>
          Sum.inr (assignmentProofPosition (Sum.inl (samplePoint r))))
        (Fin.addCases
          (fun _ : Fin 1 =>
            Sum.inr (constraintProofPosition (Sum.inl (samplePoint r))))
          (Fin.addCases
            (fun i : Fin d =>
              Sum.inr (assignmentProofPosition (Sum.inl (neighborPoint i r))))
            (fun _ : Fin 1 =>
              Sum.inr (assignmentProofPosition (Sum.inl (inputPoint r))))))))

theorem fieldCSPQuery_zero_assignment
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) (j : Fin qA) :
    fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint
        inputPoint x r
        (Fin.castAdd (qB + (1 + (1 + (d + 1)))) j) =
      Sum.inr (assignmentProofPosition (queryA x (randA r) j)) := by
  simp [fieldCSPQuery_zero]

theorem fieldCSPQuery_zero_constraint
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) (j : Fin qB) :
    fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint
        inputPoint x r
        (Fin.natAdd qA (Fin.castAdd (1 + (1 + (d + 1))) j)) =
      Sum.inr (constraintProofPosition (queryB x (randB r) j)) := by
  simp [fieldCSPQuery_zero]

theorem fieldCSPQuery_zero_sampledAssignment
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) :
    fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint
        inputPoint x r
        (Fin.natAdd qA
          (Fin.natAdd qB (Fin.castAdd (1 + (d + 1)) (0 : Fin 1)))) =
      Sum.inr (assignmentProofPosition (Sum.inl (samplePoint r))) := by
  simp [fieldCSPQuery_zero]

theorem fieldCSPQuery_zero_sampledConstraint
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA)
    (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) :
    fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint
        inputPoint x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1 (Fin.castAdd (d + 1) (0 : Fin 1))))) =
      Sum.inr (constraintProofPosition (Sum.inl (samplePoint r))) := by
  simp [fieldCSPQuery_zero]

theorem fieldCSPQuery_zero_neighbor
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) (i : Fin d) :
    fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint
        inputPoint x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1
              (Fin.natAdd 1 (Fin.castAdd 1 i))))) =
      Sum.inr (assignmentProofPosition (Sum.inl (neighborPoint i r))) := by
  simp [fieldCSPQuery_zero]

theorem fieldCSPQuery_zero_inputTable
    {X Rand RA RB S PA PB : Type*}
    {qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (x : X) (r : Rand) :
    fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint
        inputPoint x r
        (Fin.natAdd qA
          (Fin.natAdd qB
            (Fin.natAdd 1
              (Fin.natAdd 1
                (Fin.natAdd d (0 : Fin 1)))))) =
      Sum.inr (assignmentProofPosition (Sum.inl (inputPoint r))) := by
  simp [fieldCSPQuery_zero]

end FieldCSP
end
end
end PCP.BGHSV05
