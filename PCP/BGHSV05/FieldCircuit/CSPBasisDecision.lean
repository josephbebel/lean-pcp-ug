import PCP.BGHSV05.FieldCircuit.MixedBasisDecision

/-!
# Composition of the algebraic CSP decision circuit

The two child predicates, constraint equation, and input condition have
independent decision circuits. The combined circuit reads their exact query
positions, checks the answer tags, and conjoins the decisions. Its semantics
are the existing field CSP local predicate on the re-encoded answers.
-/

namespace PCP.BGHSV05

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV05.FieldCSP

noncomputable section

variable {F : Type} [Fintype F]
variable {f answerBits qA qB d : ℕ}

/-- Send a semantic answer to the wire encoding used by the original predicate. -/
def reencodeFieldCSPAnswer (hcard : Fintype.card F ≤ 2 ^ answerBits) (a : Bool ⊕ F) :
    PCP.BGHSV04.MixedQueryAnswer answerBits :=
  a.map id (fun v => PCP.BGHSV04.symbolBits (PCP.BGHSV04.fieldSymbolEncode hcard v))

@[simp] theorem decodeMixedFieldAnswer_reencode_iff (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (a : Bool ⊕ F) (v : F) :
    decodeMixedFieldAnswer (reencodeFieldCSPAnswer hcard a) = some v ↔ a = Sum.inr v := by
  cases a with
  | inl b => simp [reencodeFieldCSPAnswer, decodeMixedFieldAnswer]
  | inr x => simp [reencodeFieldCSPAnswer, decodeMixedFieldAnswer_encode]

@[simp] theorem decodeMixedInputAnswer_reencode (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (a : Bool ⊕ F) :
    decodeMixedInputAnswer (reencodeFieldCSPAnswer hcard a) =
      a.elim some (fun _ => none) := by
  cases a <;> rfl

theorem fieldChildAccept_reencode_iff {q n : ℕ} (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (position : Fin q → Fin n) (accept : (Fin q → F) → Prop)
    (answers : Fin n → Bool ⊕ F) :
    fieldChildAccept position accept (fun i => reencodeFieldCSPAnswer hcard (answers i)) ↔
      ∃ values : Fin q → F, (∀ i, answers (position i) = Sum.inr (values i)) ∧ accept values := by
  simp only [fieldChildAccept, decodeMixedFieldAnswer_reencode_iff]

/-- The seven blocks of the positive-input CSP query layout. -/
structure FieldCSPDecisionPositions (qA qB d : ℕ) where
  childA : Fin qA → Fin (fieldCSPQueryCount qA qB d)
  childB : Fin qB → Fin (fieldCSPQueryCount qA qB d)
  assignment : Fin (fieldCSPQueryCount qA qB d)
  constraint : Fin (fieldCSPQueryCount qA qB d)
  neighbors : Fin d → Fin (fieldCSPQueryCount qA qB d)
  inputValue : Fin (fieldCSPQueryCount qA qB d)
  inputBit : Fin (fieldCSPQueryCount qA qB d)

/-- The positions used by `fieldCSPAcceptLocal`. -/
def fieldCSPDecisionPositions (qA qB d : ℕ) : FieldCSPDecisionPositions qA qB d where
  childA := Fin.castAdd (qB + (1 + (1 + (d + (1 + 1)))))
  childB j := Fin.natAdd qA (Fin.castAdd (1 + (1 + (d + (1 + 1)))) j)
  assignment := Fin.natAdd qA (Fin.natAdd qB (Fin.castAdd (1 + (d + (1 + 1))) (0 : Fin 1)))
  constraint := Fin.natAdd qA (Fin.natAdd qB
    (Fin.natAdd 1 (Fin.castAdd (d + (1 + 1)) (0 : Fin 1))))
  neighbors i := Fin.natAdd qA (Fin.natAdd qB
    (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd (1 + 1) i))))
  inputValue := Fin.natAdd qA (Fin.natAdd qB
    (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd d (Fin.castAdd 1 (0 : Fin 1))))))
  inputBit := Fin.natAdd qA (Fin.natAdd qB
    (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd d (Fin.natAdd 1 (0 : Fin 1))))))

/-- Assemble the positive-input local decision from its four component
circuits. The tail input is the claimed constraint value followed by the
neighbor values. The sampled assignment answer is checked for its field tag. -/
def fieldCSPBasisSharedCircuit
    (A : SharedBinaryEncoderCircuit (qA * f) 1)
    (B : SharedBinaryEncoderCircuit (qB * f) 1)
    (tail : SharedBinaryEncoderCircuit ((d + 1) * f) 1)
    (input : SharedBinaryEncoderCircuit (f + 1) 1) :
    SharedBinaryEncoderCircuit (fieldCSPQueryCount qA qB d * (f + 2)) 1 :=
  let p := fieldCSPDecisionPositions qA qB d
  sharedDecisionAnd (mixedFieldDecisionCircuit p.childA A)
    (sharedDecisionAnd (mixedFieldDecisionCircuit p.childB B)
      (sharedDecisionAnd (mixedFieldTagCircuit f p.assignment)
        (sharedDecisionAnd (mixedFieldDecisionCircuit (Fin.cons p.constraint p.neighbors) tail)
          (mixedFieldBitDecisionCircuit p.inputValue p.inputBit input))))

theorem fieldCSPBasisSharedCircuit_size_le
    (A : SharedBinaryEncoderCircuit (qA * f) 1)
    (B : SharedBinaryEncoderCircuit (qB * f) 1)
    (tail : SharedBinaryEncoderCircuit ((d + 1) * f) 1)
    (input : SharedBinaryEncoderCircuit (f + 1) 1) :
    (fieldCSPBasisSharedCircuit A B tail input).size ≤
      A.size + B.size + tail.size + input.size + qA + qB + d + 14 := by
  simp only [fieldCSPBasisSharedCircuit, sharedDecisionAnd_size, mixedFieldTagCircuit_size,
    mixedFieldBitDecisionCircuit_size]
  let p := fieldCSPDecisionPositions qA qB d
  have hA := mixedFieldDecisionCircuit_size_le p.childA A
  have hB := mixedFieldDecisionCircuit_size_le p.childB B
  have hT := mixedFieldDecisionCircuit_size_le (Fin.cons p.constraint p.neighbors) tail
  change (mixedFieldDecisionCircuit p.childA A).size + ((mixedFieldDecisionCircuit p.childB B).size +
    (0 + ((mixedFieldDecisionCircuit (Fin.cons p.constraint p.neighbors) tail).size +
      (input.size + 3) + 1) + 1) + 1) + 1 ≤ _
  omega

/-- The assembled circuit decides the existing local predicate evaluated
on the canonical field symbols corresponding to the input's basis words. -/
theorem fieldCSPBasisSharedCircuit_eval {t : ℕ} {Rand RA RB : Type*}
    (P : UniAlgCSP t d) [Algebra (ZMod 2) P.𝔽]
    (basis : Module.Basis (Fin f) (ZMod 2) P.𝔽)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (r : Rand)
    (A : SharedBinaryEncoderCircuit (qA * f) 1)
    (B : SharedBinaryEncoderCircuit (qB * f) 1)
    (tail : SharedBinaryEncoderCircuit ((d + 1) * f) 1)
    (input : SharedBinaryEncoderCircuit (f + 1) 1)
    (hA : ∀ x, A.evalOutputs (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
      (finProdFinEquiv.symm i).2) 0 = true ↔ acceptA (randA r) x)
    (hB : ∀ x, B.evalOutputs (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
      (finProdFinEquiv.symm i).2) 0 = true ↔ acceptB (randB r) x)
    (hTail : ∀ x : Fin (d + 1) → P.𝔽,
      tail.evalOutputs (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
        (finProdFinEquiv.symm i).2) 0 = true ↔
      x 0 = MvPolynomial.eval (Fin.cons (sampleValue r) (Fin.tail x)) P.C.poly)
    (hInput : ∀ v bit, input.evalOutputs (Fin.snoc (fieldBasisBitsEquiv basis v) bit)
      0 = true ↔ inputCondition r v bit)
    (answers : Fin (fieldCSPQueryCount qA qB d) → Bool ⊕ P.𝔽) :
    (fieldCSPBasisSharedCircuit A B tail input).evalOutputs (basisMixedWord basis answers) 0 = true ↔
      fieldCSPAcceptLocal P randA randB inputCondition sampleValue acceptA acceptB r
        (fun i => reencodeFieldCSPAnswer hcard (answers i)) := by
  let p := fieldCSPDecisionPositions qA qB d
  unfold fieldCSPBasisSharedCircuit
  simp only [sharedDecisionAnd_eval]
  rw [mixedFieldDecisionCircuit_eval basis p.childA A (acceptA (randA r)) hA answers,
    mixedFieldDecisionCircuit_eval basis p.childB B (acceptB (randB r)) hB answers,
    mixedFieldTagCircuit_eval basis answers p.assignment,
    mixedFieldDecisionCircuit_eval basis (Fin.cons p.constraint p.neighbors) tail _ hTail answers,
    mixedFieldBitDecisionCircuit_eval basis p.inputValue p.inputBit input
      (inputCondition r) hInput answers]
  unfold fieldCSPAcceptLocal
  simp only [fieldChildAccept_reencode_iff, decodeMixedFieldAnswer_reencode_iff,
    decodeMixedInputAnswer_reencode]
  constructor
  · rintro ⟨hLeft, hRight, ⟨a₀, ha₀⟩, ⟨x, hx, heq⟩, ⟨v, bit, hv, hbit, hin⟩⟩
    refine ⟨hLeft, hRight, a₀, x 0, Fin.tail x, v, ha₀, hx 0, ?_, hv, heq, ?_⟩
    · intro i
      exact hx i.succ
    · change (match (answers p.inputBit).elim some (fun _ => none) with
        | some b => inputCondition r v b
        | none => False)
      simpa [hbit] using hin
  · rintro ⟨hLeft, hRight, a₀, b₀, a, v, ha₀, hb₀, ha, hv, heq, hin⟩
    change (match (answers p.inputBit).elim some (fun _ => none) with
      | some b => inputCondition r v b
      | none => False) at hin
    cases hbit : answers p.inputBit with
    | inl bit =>
      refine ⟨hLeft, hRight, ⟨a₀, ha₀⟩, ⟨Fin.cons b₀ a, ?_, ?_⟩,
        ⟨v, bit, hv, rfl, ?_⟩⟩
      · intro i
        exact Fin.cases hb₀ ha i
      · simpa using heq
      · simpa [hbit] using hin
    | inr value => simp [hbit] at hin

end

end PCP.BGHSV05
