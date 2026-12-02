import PCP.BGHSV05.FieldCircuit.ChildBasisDecision

/-!
# Decision circuits on mixed Boolean and binary-basis field answers

Each block retains its field tag, the field coordinates, and the Boolean
answer bit. The field-only child circuits ignore the final wire.
-/

namespace PCP.BGHSV05

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV05.ColoringPredicateBoolCircuit

noncomputable section

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f q n : ℕ}

/-- Flatten typed mixed answers into tagged blocks with a separate Boolean wire. -/
def basisMixedWord (basis : Module.Basis (Fin f) (ZMod 2) F)
    (answers : Fin n → Bool ⊕ F) : Fin (n * (f + 2)) → Bool := fun p =>
  let (i, j) := finProdFinEquiv.symm p
  let a := answers i
  Fin.snoc (α := fun _ => Bool) (mixedAnswerBits (a.map id (fieldBasisBitsEquiv basis)))
    (a.elim id (fun _ => false)) j

/-- Conjoin two shared one-output decisions on the same input word. -/
def sharedDecisionAnd {k : ℕ} (A B : SharedBinaryEncoderCircuit k 1) :
    SharedBinaryEncoderCircuit k 1 :=
  compose (parallel A B) andGateSharedCircuit

@[simp] theorem sharedDecisionAnd_eval {k : ℕ} (A B : SharedBinaryEncoderCircuit k 1)
    (w : Fin k → Bool) :
    (sharedDecisionAnd A B).evalOutputs w 0 = true ↔
      A.evalOutputs w 0 = true ∧ B.evalOutputs w 0 = true :=
  parallelDecisionAnd_eval_eq_true_iff A B w

@[simp] theorem sharedDecisionAnd_size {k : ℕ} (A B : SharedBinaryEncoderCircuit k 1) :
    (sharedDecisionAnd A B).size = A.size + B.size + 1 := by
  rw [sharedDecisionAnd, compose_size, parallel_size, andGateSharedCircuit_size]

/-- The field tag of a selected answer. -/
def mixedFieldTagCircuit (f : ℕ) (position : Fin n) :
    SharedBinaryEncoderCircuit (n * (f + 2)) 1 :=
  wireCircuit (fun _ => finProdFinEquiv (position, (0 : Fin (f + 1)).castSucc))

@[simp] theorem mixedFieldTagCircuit_size (f : ℕ) (position : Fin n) :
    (mixedFieldTagCircuit f position).size = 0 :=
  wireCircuit_size _

omit [Fintype F] in
theorem mixedFieldTagCircuit_eval (basis : Module.Basis (Fin f) (ZMod 2) F)
    (answers : Fin n → Bool ⊕ F) (position : Fin n) :
    (mixedFieldTagCircuit f position).evalOutputs (basisMixedWord basis answers) 0 = true ↔
      ∃ value, answers position = Sum.inr value := by
  rw [mixedFieldTagCircuit, wireCircuit_evalOutputs]
  cases h : answers position <;> simp [basisMixedWord, h, mixedAnswerBits]

/-- Apply a field-only child circuit to selected mixed-answer positions. -/
def mixedFieldDecisionCircuit (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    SharedBinaryEncoderCircuit (n * (f + 2)) 1 :=
  compose (wireCircuit (fun p : Fin (n * (f + 1)) =>
    finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2.castSucc)))
    (fieldChildBasisCircuit position acceptCircuit)

theorem mixedFieldDecisionCircuit_size_le (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    (mixedFieldDecisionCircuit position acceptCircuit).size ≤ q + 2 + acceptCircuit.size := by
  rw [mixedFieldDecisionCircuit, compose_size, wireCircuit_size, Nat.zero_add]
  exact fieldChildBasisCircuit_size_le position acceptCircuit

theorem mixedFieldDecisionCircuit_eval (basis : Module.Basis (Fin f) (ZMod 2) F)
    (position : Fin q → Fin n) (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1)
    (accept : (Fin q → F) → Prop)
    (hacc : ∀ values, acceptCircuit.evalOutputs
      (fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) 0 = true ↔ accept values)
    (answers : Fin n → Bool ⊕ F) :
    (mixedFieldDecisionCircuit position acceptCircuit).evalOutputs (basisMixedWord basis answers)
        0 = true ↔
      ∃ values : Fin q → F, (∀ i, answers (position i) = Sum.inr (values i)) ∧ accept values := by
  rw [mixedFieldDecisionCircuit, compose_evalOutputs, wireCircuit_evalOutputs]
  simp only [basisMixedWord, Equiv.symm_apply_apply, Fin.snoc_castSucc]
  let recoded (i : Fin n) : PCP.BGHSV04.MixedQueryAnswer f :=
    (answers i).map id (fieldBasisBitsEquiv basis)
  rw [fieldChildBasisCircuit_eval_eq_true_iff basis position acceptCircuit accept hacc recoded]
  have hmap (a : Bool ⊕ F) (v : F) :
      a.map id (fieldBasisBitsEquiv basis) = Sum.inr (fieldBasisBitsEquiv basis v) ↔
        a = Sum.inr v := by
    cases a <;> simp [(fieldBasisBitsEquiv basis).injective.eq_iff]
  simp only [recoded, hmap]

/-- Test a predicate of one field value and one Boolean answer. The input
circuit reads the field coordinates followed by the Boolean bit. -/
def mixedFieldBitDecisionCircuit (valuePosition bitPosition : Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (f + 1) 1) :
    SharedBinaryEncoderCircuit (n * (f + 2)) 1 :=
  sharedDecisionAnd
    (mixedFieldTagCircuit f valuePosition)
    (sharedDecisionAnd (compose (mixedFieldTagCircuit f bitPosition) notGateSharedCircuit)
      (compose (wireCircuit (Fin.snoc
        (fun j : Fin f => finProdFinEquiv (valuePosition, j.succ.castSucc))
        (finProdFinEquiv (bitPosition, Fin.last (f + 1))))) acceptCircuit))

theorem mixedFieldBitDecisionCircuit_size (valuePosition bitPosition : Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (f + 1) 1) :
    (mixedFieldBitDecisionCircuit valuePosition bitPosition acceptCircuit).size =
      acceptCircuit.size + 3 := by
  simp [mixedFieldBitDecisionCircuit, compose_size, wireCircuit_size, notGateSharedCircuit_size]
  omega

omit [Fintype F] in
theorem mixedFieldBitDecisionCircuit_eval (basis : Module.Basis (Fin f) (ZMod 2) F)
    (valuePosition bitPosition : Fin n) (acceptCircuit : SharedBinaryEncoderCircuit (f + 1) 1)
    (accept : F → Bool → Prop)
    (hacc : ∀ value bit, acceptCircuit.evalOutputs (Fin.snoc (fieldBasisBitsEquiv basis value) bit)
      0 = true ↔ accept value bit)
    (answers : Fin n → Bool ⊕ F) :
    (mixedFieldBitDecisionCircuit valuePosition bitPosition acceptCircuit).evalOutputs
        (basisMixedWord basis answers) 0 = true ↔
      ∃ value bit, answers valuePosition = Sum.inr value ∧ answers bitPosition = Sum.inl bit ∧
        accept value bit := by
  simp only [mixedFieldBitDecisionCircuit, sharedDecisionAnd_eval, compose_evalOutputs,
    notGateSharedCircuit_eval, mixedFieldTagCircuit, wireCircuit_evalOutputs]
  rcases hv : answers valuePosition with badValue | value <;>
    rcases hb : answers bitPosition with bit | badBit
  · simp [basisMixedWord, hv, hb, mixedAnswerBits]
  · simp [basisMixedWord, hv, hb, mixedAnswerBits]
  · have hpayload :
        (fun j => basisMixedWord basis answers
          (Fin.snoc (α := fun _ => Fin (n * (f + 2)))
            (fun k : Fin f => finProdFinEquiv (valuePosition, k.succ.castSucc))
            (finProdFinEquiv (bitPosition, Fin.last (f + 1))) j)) =
          Fin.snoc (fieldBasisBitsEquiv basis value) bit := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [basisMixedWord, hb]
      · simp only [Fin.snoc_castSucc, basisMixedWord, Equiv.symm_apply_apply, hv,
          Sum.map_inr, Sum.elim_inr, mixedAnswerBits_succ]
    rw [hpayload]
    simpa [basisMixedWord, hv, hb, mixedAnswerBits] using hacc value bit
  · simp [basisMixedWord, hv, hb, mixedAnswerBits]

end

end PCP.BGHSV05
