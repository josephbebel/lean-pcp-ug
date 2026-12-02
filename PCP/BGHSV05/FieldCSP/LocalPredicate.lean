import PCP.BGHSV05.FieldCSP.ProofLayout
import PCP.BGHSV05.FieldCSP.Vanishing
import PCP.BenSassonSudan.Section5

/-!
# The field-valued §6.1 local predicate

This file defines the local test of the §6.1 field verifier of [BGHSV05] (Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*), which reads the
four-block field proof layout of `PCP.BGHSV05.FieldCSP.ProofLayout`. Proof answers are decoded only
at the queried positions, and an invalid field encoding rejects. The child tests therefore see
field-valued answer vectors, while the sampled constraint equation and the input test (the
corrected condition (2) of Definition 6.1, ERRATA.md E7) keep their decoded values until the final
equalities are checked. The file proves that honest proofs are accepted
(`fieldCSPMixedQueryVerifier_withInputProbe_accepts_of_honest`) and that acceptance of a local view
yields the corresponding facts about the decoded tables
(`fieldCSPAcceptLocal_withInputProbe_implies_decoded`).
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace FieldCSP

/-- Decode a mixed answer as a field element: a proof answer `Sum.inr bits` decodes through
`fieldSymbolDecode`, and an input answer `Sum.inl _` decodes to `none`. -/
def decodeMixedFieldAnswer
    {F : Type*} [Fintype F] {answerBits : ℕ} :
    PCP.BGHSV04.MixedQueryAnswer answerBits → Option F
  | Sum.inl _ => none
  | Sum.inr bits => PCP.BGHSV04.fieldSymbolDecode (Fin.ofBits bits)

/-- Decode a mixed answer as an input bit: `Sum.inl bit` decodes to `some bit`, and a proof
answer to `none`. -/
def decodeMixedInputAnswer {answerBits : ℕ} :
    PCP.BGHSV04.MixedQueryAnswer answerBits → Option Bool
  | Sum.inl bit => some bit
  | Sum.inr _ => none

theorem decodeMixedFieldAnswer_encode
    {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (x : F) :
    decodeMixedFieldAnswer
        (Sum.inr (PCP.BGHSV04.symbolBits (PCP.BGHSV04.fieldSymbolEncode hcard x))) =
      some x := by
  unfold decodeMixedFieldAnswer
  change PCP.BGHSV04.fieldSymbolDecode
      (Fin.ofBits (PCP.BGHSV04.symbolBits (PCP.BGHSV04.fieldSymbolEncode hcard x))) = some x
  rw [PCP.BGHSV04.ofBits_symbolBits]
  exact PCP.BGHSV04.fieldSymbolDecode_encode hcard x

theorem decodeMixedInputAnswer_bool {answerBits : ℕ} (bit : Bool) :
    decodeMixedInputAnswer (answerBits := answerBits)
        (Sum.inl bit : PCP.BGHSV04.MixedQueryAnswer answerBits) = some bit := by
  rfl

theorem decodeMixedFieldAnswer_assembleFieldProof
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F)
    (i : fieldProofSlot S PA PB) :
    decodeMixedFieldAnswer
        (Sum.inr
          (assembleFieldProof hcard assignment assignmentProof constraint constraintProof
            (fieldProofSlotIndex i))) =
      some (fieldProofBlockValue assignment assignmentProof constraint constraintProof i) := by
  unfold decodeMixedFieldAnswer assembleFieldProof fieldProofSlotIndex
  rw [Equiv.symm_apply_apply]
  change PCP.BGHSV04.fieldSymbolDecode
      (Fin.ofBits
        (PCP.BGHSV04.symbolBits
          (PCP.BGHSV04.fieldSymbolEncode hcard
            (fieldProofBlockValue assignment assignmentProof constraint constraintProof i)))) =
    some (fieldProofBlockValue assignment assignmentProof constraint constraintProof i)
  rw [PCP.BGHSV04.ofBits_symbolBits]
  exact PCP.BGHSV04.fieldSymbolDecode_encode hcard _

theorem decodeMixedFieldAnswer_assignmentProofPosition
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F)
    (i : S ⊕ PA) :
    decodeMixedFieldAnswer
        (Sum.inr (assembleFieldProof hcard assignment assignmentProof constraint constraintProof
          (assignmentProofPosition i))) =
      some (Sum.elim assignment assignmentProof i) := by
  cases i with
  | inl s =>
      simpa [assignmentProofPosition, fieldProofBlockValue] using
        (decodeMixedFieldAnswer_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inl s))
  | inr p =>
      simpa [assignmentProofPosition, fieldProofBlockValue] using
        (decodeMixedFieldAnswer_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inr (Sum.inl p)))

theorem decodeMixedFieldAnswer_constraintProofPosition
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (assignment : S → F) (assignmentProof : PA → F)
    (constraint : S → F) (constraintProof : PB → F)
    (i : S ⊕ PB) :
    decodeMixedFieldAnswer
        (Sum.inr (assembleFieldProof hcard assignment assignmentProof constraint constraintProof
          (constraintProofPosition i))) =
      some (Sum.elim constraint constraintProof i) := by
  cases i with
  | inl s =>
      simpa [constraintProofPosition, fieldProofBlockValue] using
        (decodeMixedFieldAnswer_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inr (Sum.inr (Sum.inl s))))
  | inr p =>
      simpa [constraintProofPosition, fieldProofBlockValue] using
        (decodeMixedFieldAnswer_assembleFieldProof hcard assignment assignmentProof
          constraint constraintProof (Sum.inr (Sum.inr (Sum.inr p))))

/-- A child test accepts the answers at the positions `position` when they all decode to field
values `values` and the child's predicate `accept` holds on `values`. -/
def fieldChildAccept
    {F : Type*} [Fintype F] {answerBits q n : ℕ}
    (position : Fin q → Fin n)
    (accept : (Fin q → F) → Prop)
    (answers : Fin n → PCP.BGHSV04.MixedQueryAnswer answerBits) : Prop :=
  ∃ values : Fin q → F,
    (∀ i, decodeMixedFieldAnswer (answers (position i)) = some (values i)) ∧
      accept values

/-- **The §6.1 local predicate.** On the answers to the `fieldCSPQueryCount qA qB d` queries:
the assignment child accepts its `qA` answers, the constraint child accepts its `qB` answers, the
sampled assignment and constraint values `a₀`, `b₀`, the `d` neighbour values `a` and the input-test
value all decode to field elements, the constraint equation
`b₀ = C(sampleValue r, a)` holds, and the last answer is an input bit `bit` with
`inputCondition r inputValue bit`. -/
def fieldCSPAcceptLocal
    {t d qA qB answerBits : ℕ} {Rand RA RB : Type*}
    (P : UniAlgCSP t d)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (r : Rand)
    (answers : Fin (fieldCSPQueryCount qA qB d) →
      PCP.BGHSV04.MixedQueryAnswer answerBits) : Prop :=
  fieldChildAccept
      (fun j : Fin qA =>
        Fin.castAdd (qB + (1 + (1 + (d + (1 + 1))))) j)
      (acceptA (randA r)) answers ∧
    fieldChildAccept
      (fun j : Fin qB =>
        Fin.natAdd qA
          (Fin.castAdd (1 + (1 + (d + (1 + 1)))) j))
      (acceptB (randB r)) answers ∧
    ∃ a₀ b₀ : P.𝔽, ∃ a : Fin d → P.𝔽, ∃ inputValue : P.𝔽,
      decodeMixedFieldAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.castAdd (1 + (d + (1 + 1))) (0 : Fin 1))))) =
            some a₀ ∧
      decodeMixedFieldAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.natAdd 1
                  (Fin.castAdd (d + (1 + 1)) (0 : Fin 1)))))) =
            some b₀ ∧
      (∀ i : Fin d,
        decodeMixedFieldAnswer
            (answers
              (Fin.natAdd qA
                (Fin.natAdd qB
                  (Fin.natAdd 1
                    (Fin.natAdd 1 (Fin.castAdd (1 + 1) i)))))) =
          some (a i)) ∧
      decodeMixedFieldAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.natAdd 1
                  (Fin.natAdd 1
                    (Fin.natAdd d (Fin.castAdd 1 (0 : Fin 1)))))))) =
        some inputValue ∧
      b₀ = MvPolynomial.eval (Fin.cons (sampleValue r) a) P.C.poly ∧
      (match decodeMixedInputAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.natAdd 1
                  (Fin.natAdd 1
                    (Fin.natAdd d (Fin.natAdd 1 (0 : Fin 1)))))))) with
        | some bit => inputCondition r inputValue bit
        | none => False)

/-- **The §6.1 field query verifier** with a probe of the input oracle: queries are given by
`fieldCSPQuery` and the local test by `fieldCSPAcceptLocal`. -/
def fieldCSPMixedQueryVerifier_withInputProbe
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand]
    [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop) :
    PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot S PA PB)) answerBits
      (fieldCSPQueryCount qA qB d) Rand :=
  { query := fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
      inputPoint inputIndex
    acceptLocal := fun _ r answers =>
      fieldCSPAcceptLocal P randA randB inputCondition sampleValue acceptA acceptB r answers }

/-- An honest proof (`assembleFieldProof` of tables accepted by both children, satisfying the
constraint equation at the sampled point and the input condition at the input point) is accepted at
the random string `r`. -/
theorem fieldCSPMixedQueryVerifier_withInputProbe_accepts_of_honest
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand]
    [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (assignment : S → P.𝔽) (assignmentProof : PA → P.𝔽)
    (constraint : S → P.𝔽) (constraintProof : PB → P.𝔽)
    (x : X) (y : Fin K → Bool) (r : Rand)
    (hA : acceptA (randA r)
      (fun j => Sum.elim assignment assignmentProof (queryA x (randA r) j)))
    (hB : acceptB (randB r)
      (fun j => Sum.elim constraint constraintProof (queryB x (randB r) j)))
    (hconstraint : constraint (samplePoint r) =
      MvPolynomial.eval
        (Fin.cons (sampleValue r)
          (fun i => assignment (neighborPoint i r))) P.C.poly)
    (hinput : inputCondition r (assignment (inputPoint r)) (y (inputIndex r))) :
    (fieldCSPMixedQueryVerifier_withInputProbe P queryA queryB randA randB
      samplePoint sampleValue neighborPoint inputPoint inputIndex inputCondition acceptA acceptB).accepts x y
        (assembleFieldProof hcard assignment assignmentProof constraint constraintProof) r := by
  unfold PCP.BGHSV04.MixedQueryPCPVerifier.accepts
  unfold fieldCSPMixedQueryVerifier_withInputProbe
  change fieldCSPAcceptLocal P randA randB inputCondition sampleValue acceptA acceptB r
    (fun j =>
      Sum.elim (Sum.inl ∘ y)
        (Sum.inr ∘ assembleFieldProof hcard assignment assignmentProof constraint constraintProof)
        (fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint inputPoint inputIndex
          x r j))
  unfold fieldCSPAcceptLocal
  constructor
  · unfold fieldChildAccept
    refine ⟨(fun j => Sum.elim assignment assignmentProof (queryA x (randA r) j)), ?_, hA⟩
    intro j
    simp only []
    rw [fieldCSPQuery_assignment]
    simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
      (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
        constraint constraintProof (queryA x (randA r) j))
  · constructor
    · unfold fieldChildAccept
      refine ⟨(fun j => Sum.elim constraint constraintProof (queryB x (randB r) j)), ?_, hB⟩
      intro j
      simp only []
      rw [fieldCSPQuery_constraint]
      simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
        (decodeMixedFieldAnswer_constraintProofPosition hcard assignment assignmentProof
          constraint constraintProof (queryB x (randB r) j))
    · refine ⟨assignment (samplePoint r), constraint (samplePoint r),
        (fun i => assignment (neighborPoint i r)), assignment (inputPoint r), ?_, ?_, ?_, ?_,
        hconstraint, ?_⟩
      · simp only []
        rw [fieldCSPQuery_sampledAssignment]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (samplePoint r)))
      · simp only []
        rw [fieldCSPQuery_sampledConstraint]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_constraintProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (samplePoint r)))
      · intro i
        simp only []
        rw [fieldCSPQuery_neighbor]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (neighborPoint i r)))
      · simp only []
        rw [fieldCSPQuery_inputTable]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (inputPoint r)))
      · simp only []
        rw [fieldCSPQuery_input]
        simp only [Sum.elim_inl, Function.comp_apply]
        exact hinput

/-- The `K = 0` form of `fieldCSPAcceptLocal`: there is no input probe, and the input condition
is checked on the assignment value at the input point alone. -/
def fieldCSPAcceptLocal_zero
    {t d qA qB answerBits : ℕ} {Rand RA RB : Type*}
    (P : UniAlgCSP t d)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Prop)
    (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (r : Rand)
    (answers : Fin (fieldCSPQueryCountZero qA qB d) →
      PCP.BGHSV04.MixedQueryAnswer answerBits) : Prop :=
  fieldChildAccept
      (fun j : Fin qA =>
        Fin.castAdd (qB + (1 + (1 + (d + 1)))) j)
      (acceptA (randA r)) answers ∧
    fieldChildAccept
      (fun j : Fin qB =>
        Fin.natAdd qA
          (Fin.castAdd (1 + (1 + (d + 1))) j))
      (acceptB (randB r)) answers ∧
    ∃ a₀ b₀ : P.𝔽, ∃ a : Fin d → P.𝔽, ∃ inputValue : P.𝔽,
      decodeMixedFieldAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.castAdd (1 + (d + 1)) (0 : Fin 1))))) =
            some a₀ ∧
      decodeMixedFieldAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.natAdd 1
                  (Fin.castAdd (d + 1) (0 : Fin 1)))))) =
            some b₀ ∧
      (∀ i : Fin d,
        decodeMixedFieldAnswer
            (answers
              (Fin.natAdd qA
                (Fin.natAdd qB
                  (Fin.natAdd 1
                    (Fin.natAdd 1 (Fin.castAdd 1 i)))))) =
          some (a i)) ∧
      decodeMixedFieldAnswer
          (answers
            (Fin.natAdd qA
              (Fin.natAdd qB
                (Fin.natAdd 1
                  (Fin.natAdd 1
                    (Fin.natAdd d (0 : Fin 1))))))) =
        some inputValue ∧
      b₀ = MvPolynomial.eval (Fin.cons (sampleValue r) a) P.C.poly ∧
      inputCondition r inputValue

/-- The field query verifier for an empty input (`K = 0`), with local test
`fieldCSPAcceptLocal_zero`. -/
def fieldCSPMixedQueryVerifier_zero
    {X : Type*} {t d qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand]
    [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (inputCondition : Rand → P.𝔽 → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop) :
    PCP.BGHSV04.MixedQueryPCPVerifier X 0
      (Fintype.card (fieldProofSlot S PA PB)) answerBits
      (fieldCSPQueryCountZero qA qB d) Rand :=
  { query := fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint inputPoint
    acceptLocal := fun _ r answers =>
      fieldCSPAcceptLocal_zero P randA randB inputCondition sampleValue acceptA acceptB r answers }

theorem fieldCSPMixedQueryVerifier_zero_accepts_of_honest
    {X : Type*} {t d qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand]
    [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (inputCondition : Rand → P.𝔽 → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (assignment : S → P.𝔽) (assignmentProof : PA → P.𝔽)
    (constraint : S → P.𝔽) (constraintProof : PB → P.𝔽)
    (x : X) (y : Fin 0 → Bool) (r : Rand)
    (hA : acceptA (randA r)
      (fun j => Sum.elim assignment assignmentProof (queryA x (randA r) j)))
    (hB : acceptB (randB r)
      (fun j => Sum.elim constraint constraintProof (queryB x (randB r) j)))
    (hconstraint : constraint (samplePoint r) =
      MvPolynomial.eval
        (Fin.cons (sampleValue r)
          (fun i => assignment (neighborPoint i r))) P.C.poly)
    (hinput : inputCondition r (assignment (inputPoint r))) :
    (fieldCSPMixedQueryVerifier_zero P queryA queryB randA randB samplePoint sampleValue neighborPoint
      inputPoint inputCondition acceptA acceptB).accepts x y
        (assembleFieldProof hcard assignment assignmentProof constraint constraintProof) r := by
  unfold PCP.BGHSV04.MixedQueryPCPVerifier.accepts
  unfold fieldCSPMixedQueryVerifier_zero
  change fieldCSPAcceptLocal_zero P randA randB inputCondition sampleValue acceptA acceptB r
    (fun j =>
      Sum.elim (Sum.inl ∘ y)
        (Sum.inr ∘ assembleFieldProof hcard assignment assignmentProof constraint constraintProof)
        (fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint inputPoint x r j))
  unfold fieldCSPAcceptLocal_zero
  constructor
  · unfold fieldChildAccept
    refine ⟨(fun j => Sum.elim assignment assignmentProof (queryA x (randA r) j)), ?_, hA⟩
    intro j
    simp only []
    rw [fieldCSPQuery_zero_assignment]
    simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
      (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
        constraint constraintProof (queryA x (randA r) j))
  · constructor
    · unfold fieldChildAccept
      refine ⟨(fun j => Sum.elim constraint constraintProof (queryB x (randB r) j)), ?_, hB⟩
      intro j
      simp only []
      rw [fieldCSPQuery_zero_constraint]
      simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
        (decodeMixedFieldAnswer_constraintProofPosition hcard assignment assignmentProof
          constraint constraintProof (queryB x (randB r) j))
    · refine ⟨assignment (samplePoint r), constraint (samplePoint r),
        (fun i => assignment (neighborPoint i r)), assignment (inputPoint r), ?_, ?_, ?_, ?_,
        hconstraint, hinput⟩
      · simp only []
        rw [fieldCSPQuery_zero_sampledAssignment]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (samplePoint r)))
      · simp only []
        rw [fieldCSPQuery_zero_sampledConstraint]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_constraintProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (samplePoint r)))
      · intro i
        simp only []
        rw [fieldCSPQuery_zero_neighbor]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (neighborPoint i r)))
      · simp only []
        rw [fieldCSPQuery_zero_inputTable]
        simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply] using
          (decodeMixedFieldAnswer_assignmentProofPosition hcard assignment assignmentProof
            constraint constraintProof (Sum.inl (inputPoint r)))

/-- Decode one proof slot as a field element, defaulting to `0` when its bit string is not a valid
field encoding. -/
def decodeFieldProofValue
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (i : fieldProofSlot S PA PB) : F :=
  (decodeMixedFieldAnswer (Sum.inr (π (fieldProofSlotIndex i)))).getD 0

/-- The assignment table `S → F` decoded from a binary proof. -/
def decodeAssignmentTable
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool) : S → F :=
  fun s => decodeFieldProofValue π (Sum.inl s)

/-- The assignment child's proof `PA → F` decoded from a binary proof. -/
def decodeAssignmentProof
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool) : PA → F :=
  fun p => decodeFieldProofValue π (Sum.inr (Sum.inl p))

/-- The constraint table `S → F` decoded from a binary proof. -/
def decodeConstraintTable
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool) : S → F :=
  fun s => decodeFieldProofValue π (Sum.inr (Sum.inr (Sum.inl s)))

/-- The constraint child's proof `PB → F` decoded from a binary proof. -/
def decodeConstraintProof
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool) : PB → F :=
  fun p => decodeFieldProofValue π (Sum.inr (Sum.inr (Sum.inr p)))

theorem decodeFieldProofValue_eq_of_decode
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (i : fieldProofSlot S PA PB) (value : F)
    (h : decodeMixedFieldAnswer
        (Sum.inr (π (fieldProofSlotIndex i))) = some value) :
    decodeFieldProofValue π i = value := by
  unfold decodeFieldProofValue
  rw [h]
  rfl

theorem decodeAssignmentValue_eq_of_decode
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (i : S ⊕ PA) (value : F)
    (h : decodeMixedFieldAnswer
        (Sum.inr (π (assignmentProofPosition i))) = some value) :
    Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π) i = value := by
  cases i with
  | inl s =>
      have hi := decodeFieldProofValue_eq_of_decode π (Sum.inl s) value (by
        simpa [assignmentProofPosition] using h)
      simpa [decodeAssignmentTable, decodeAssignmentProof] using hi
  | inr p =>
      have hi := decodeFieldProofValue_eq_of_decode π (Sum.inr (Sum.inl p)) value (by
        simpa [assignmentProofPosition] using h)
      simpa [decodeAssignmentTable, decodeAssignmentProof] using hi

theorem decodeConstraintValue_eq_of_decode
    {F S PA PB : Type*} [Fintype F] [Zero F] [Fintype S] [Fintype PA] [Fintype PB]
    {answerBits : ℕ}
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (i : S ⊕ PB) (value : F)
    (h : decodeMixedFieldAnswer
        (Sum.inr (π (constraintProofPosition i))) = some value) :
    Sum.elim (decodeConstraintTable π) (decodeConstraintProof π) i = value := by
  cases i with
  | inl s =>
      have hi := decodeFieldProofValue_eq_of_decode π
        (Sum.inr (Sum.inr (Sum.inl s))) value (by
          simpa [constraintProofPosition] using h)
      simpa [decodeConstraintTable, decodeConstraintProof] using hi
  | inr p =>
      have hi := decodeFieldProofValue_eq_of_decode π
        (Sum.inr (Sum.inr (Sum.inr p))) value (by
          simpa [constraintProofPosition] using h)
      simpa [decodeConstraintTable, decodeConstraintProof] using hi

/-- An accepted local view of the §6.1 verifier, read against the input oracle `y` and a
binary proof `π`, gives: both children accept on the decoded tables and proofs, the decoded tables
satisfy the constraint equation at the sampled point, and the decoded assignment value at the input
point satisfies the input condition with the bit `y (inputIndex r)`. -/
theorem fieldCSPAcceptLocal_withInputProbe_implies_decoded
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand]
    [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (x : X) (y : Fin K → Bool) (r : Rand)
    (hacc : fieldCSPAcceptLocal P randA randB inputCondition sampleValue acceptA acceptB r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint inputPoint
            inputIndex x r j))) :
    ∃ a₀ b₀ : P.𝔽, ∃ a : Fin d → P.𝔽, ∃ inputValue : P.𝔽,
      acceptA (randA r)
          (fun j => Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π)
            (queryA x (randA r) j)) ∧
      acceptB (randB r)
          (fun j => Sum.elim (decodeConstraintTable π) (decodeConstraintProof π)
            (queryB x (randB r) j)) ∧
      decodeAssignmentTable π (samplePoint r) = a₀ ∧
      decodeConstraintTable π (samplePoint r) = b₀ ∧
      (∀ i : Fin d, decodeAssignmentTable π (neighborPoint i r) = a i) ∧
      decodeAssignmentTable π (inputPoint r) = inputValue ∧
      b₀ = MvPolynomial.eval (Fin.cons (sampleValue r) a) P.C.poly ∧
      inputCondition r inputValue (y (inputIndex r)) := by
  unfold fieldCSPAcceptLocal at hacc
  rcases hacc with ⟨hA, hB, hrest⟩
  rcases hA with ⟨valuesA, hvaluesA, hacceptA⟩
  rcases hB with ⟨valuesB, hvaluesB, hacceptB⟩
  rcases hrest with ⟨a₀, b₀, a, inputValue, ha₀, hb₀, ha, hinput, hconstraint, hguard⟩
  have hvecA :
      (fun j => Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π)
        (queryA x (randA r) j)) = valuesA := by
    funext j
    have hj := hvaluesA j
    simp only [] at hj
    rw [fieldCSPQuery_assignment queryA queryB randA randB samplePoint neighborPoint inputPoint
      inputIndex x r j] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    exact decodeAssignmentValue_eq_of_decode π (queryA x (randA r) j) (valuesA j) hj
  have hvecB :
      (fun j => Sum.elim (decodeConstraintTable π) (decodeConstraintProof π)
        (queryB x (randB r) j)) = valuesB := by
    funext j
    have hj := hvaluesB j
    simp only [] at hj
    rw [fieldCSPQuery_constraint queryA queryB randA randB samplePoint neighborPoint inputPoint
      inputIndex x r j] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    exact decodeConstraintValue_eq_of_decode π (queryB x (randB r) j) (valuesB j) hj
  have hacceptA' : acceptA (randA r)
      (fun j => Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π)
        (queryA x (randA r) j)) := by
    rw [hvecA]
    exact hacceptA
  have hacceptB' : acceptB (randB r)
      (fun j => Sum.elim (decodeConstraintTable π) (decodeConstraintProof π)
        (queryB x (randB r) j)) := by
    rw [hvecB]
    exact hacceptB
  have hsampleA : decodeAssignmentTable π (samplePoint r) = a₀ := by
    have hj := ha₀
    simp only [] at hj
    rw [fieldCSPQuery_sampledAssignment queryA queryB randA randB samplePoint neighborPoint
      inputPoint inputIndex x r] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeAssignmentTable, decodeAssignmentProof] using
      (decodeAssignmentValue_eq_of_decode π (Sum.inl (samplePoint r)) a₀ hj)
  have hsampleB : decodeConstraintTable π (samplePoint r) = b₀ := by
    have hj := hb₀
    simp only [] at hj
    rw [fieldCSPQuery_sampledConstraint queryA queryB randA randB samplePoint neighborPoint
      inputPoint inputIndex x r] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeConstraintTable, decodeConstraintProof] using
      (decodeConstraintValue_eq_of_decode π (Sum.inl (samplePoint r)) b₀ hj)
  have hneighbor : ∀ i : Fin d,
      decodeAssignmentTable π (neighborPoint i r) = a i := by
    intro i
    have hj := ha i
    simp only [] at hj
    rw [fieldCSPQuery_neighbor queryA queryB randA randB samplePoint neighborPoint inputPoint
      inputIndex x r i] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeAssignmentTable, decodeAssignmentProof] using
      (decodeAssignmentValue_eq_of_decode π (Sum.inl (neighborPoint i r)) (a i) hj)
  have hinputTable : decodeAssignmentTable π (inputPoint r) = inputValue := by
    have hj := hinput
    simp only [] at hj
    rw [fieldCSPQuery_inputTable queryA queryB randA randB samplePoint neighborPoint inputPoint
      inputIndex x r] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeAssignmentTable, decodeAssignmentProof] using
      (decodeAssignmentValue_eq_of_decode π (Sum.inl (inputPoint r)) inputValue hj)
  have hguard' : inputCondition r inputValue (y (inputIndex r)) := by
    have hg := hguard
    simp only [] at hg
    rw [fieldCSPQuery_input queryA queryB randA randB samplePoint neighborPoint inputPoint
      inputIndex x r] at hg
    simpa only [decodeMixedInputAnswer, Sum.elim_inl, Function.comp_apply] using hg
  exact ⟨a₀, b₀, a, inputValue, hacceptA', hacceptB', hsampleA, hsampleB, hneighbor,
    hinputTable, hconstraint, hguard'⟩

/-- The `K = 0` form of `fieldCSPAcceptLocal_withInputProbe_implies_decoded`. -/
theorem fieldCSPAcceptLocal_zero_implies_decoded
    {X : Type*} {t d qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand]
    [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → S ⊕ PA)
    (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S)
    (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S)
    (inputCondition : Rand → P.𝔽 → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (π : Fin (Fintype.card (fieldProofSlot S PA PB)) → Fin answerBits → Bool)
    (x : X) (y : Fin 0 → Bool) (r : Rand)
    (hacc : fieldCSPAcceptLocal_zero P randA randB inputCondition sampleValue acceptA acceptB r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery_zero queryA queryB randA randB samplePoint neighborPoint inputPoint
            x r j))) :
    ∃ a₀ b₀ : P.𝔽, ∃ a : Fin d → P.𝔽, ∃ inputValue : P.𝔽,
      acceptA (randA r)
          (fun j => Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π)
            (queryA x (randA r) j)) ∧
      acceptB (randB r)
          (fun j => Sum.elim (decodeConstraintTable π) (decodeConstraintProof π)
            (queryB x (randB r) j)) ∧
      decodeAssignmentTable π (samplePoint r) = a₀ ∧
      decodeConstraintTable π (samplePoint r) = b₀ ∧
      (∀ i : Fin d, decodeAssignmentTable π (neighborPoint i r) = a i) ∧
      decodeAssignmentTable π (inputPoint r) = inputValue ∧
      b₀ = MvPolynomial.eval (Fin.cons (sampleValue r) a) P.C.poly ∧
      inputCondition r inputValue := by
  unfold fieldCSPAcceptLocal_zero at hacc
  rcases hacc with ⟨hA, hB, hrest⟩
  rcases hA with ⟨valuesA, hvaluesA, hacceptA⟩
  rcases hB with ⟨valuesB, hvaluesB, hacceptB⟩
  rcases hrest with ⟨a₀, b₀, a, inputValue, ha₀, hb₀, ha, hinput, hconstraint, hguard⟩
  have hvecA :
      (fun j => Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π)
        (queryA x (randA r) j)) = valuesA := by
    funext j
    have hj := hvaluesA j
    simp only [] at hj
    rw [fieldCSPQuery_zero_assignment queryA queryB randA randB samplePoint neighborPoint
      inputPoint x r j] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    exact decodeAssignmentValue_eq_of_decode π (queryA x (randA r) j) (valuesA j) hj
  have hvecB :
      (fun j => Sum.elim (decodeConstraintTable π) (decodeConstraintProof π)
        (queryB x (randB r) j)) = valuesB := by
    funext j
    have hj := hvaluesB j
    simp only [] at hj
    rw [fieldCSPQuery_zero_constraint queryA queryB randA randB samplePoint neighborPoint
      inputPoint x r j] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    exact decodeConstraintValue_eq_of_decode π (queryB x (randB r) j) (valuesB j) hj
  have hacceptA' : acceptA (randA r)
      (fun j => Sum.elim (decodeAssignmentTable π) (decodeAssignmentProof π)
        (queryA x (randA r) j)) := by
    rw [hvecA]
    exact hacceptA
  have hacceptB' : acceptB (randB r)
      (fun j => Sum.elim (decodeConstraintTable π) (decodeConstraintProof π)
        (queryB x (randB r) j)) := by
    rw [hvecB]
    exact hacceptB
  have hsampleA : decodeAssignmentTable π (samplePoint r) = a₀ := by
    have hj := ha₀
    simp only [] at hj
    rw [fieldCSPQuery_zero_sampledAssignment queryA queryB randA randB samplePoint
      neighborPoint inputPoint x r] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeAssignmentTable, decodeAssignmentProof] using
      (decodeAssignmentValue_eq_of_decode π (Sum.inl (samplePoint r)) a₀ hj)
  have hsampleB : decodeConstraintTable π (samplePoint r) = b₀ := by
    have hj := hb₀
    simp only [] at hj
    rw [fieldCSPQuery_zero_sampledConstraint queryA queryB randA randB samplePoint
      neighborPoint inputPoint x r] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeConstraintTable, decodeConstraintProof] using
      (decodeConstraintValue_eq_of_decode π (Sum.inl (samplePoint r)) b₀ hj)
  have hneighbor : ∀ i : Fin d,
      decodeAssignmentTable π (neighborPoint i r) = a i := by
    intro i
    have hj := ha i
    simp only [] at hj
    rw [fieldCSPQuery_zero_neighbor queryA queryB randA randB samplePoint neighborPoint
      inputPoint x r i] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeAssignmentTable, decodeAssignmentProof] using
      (decodeAssignmentValue_eq_of_decode π (Sum.inl (neighborPoint i r)) (a i) hj)
  have hinputTable : decodeAssignmentTable π (inputPoint r) = inputValue := by
    have hj := hinput
    simp only [] at hj
    rw [fieldCSPQuery_zero_inputTable queryA queryB randA randB samplePoint neighborPoint
      inputPoint x r] at hj
    simp only [Sum.elim_inr, Function.comp_apply] at hj
    simpa [decodeAssignmentTable, decodeAssignmentProof] using
      (decodeAssignmentValue_eq_of_decode π (Sum.inl (inputPoint r)) inputValue hj)
  exact ⟨a₀, b₀, a, inputValue, hacceptA', hacceptB', hsampleA, hsampleB, hneighbor,
    hinputTable, hconstraint, hguard⟩

end FieldCSP

end
end
end PCP.BGHSV05
