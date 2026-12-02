import PCP.BGHSV05.FieldCircuit.RawFieldDecode
import PCP.BGHSV05.FieldCircuit.MixedBasisDecision

/-!
# Basis conversion for tagged raw answers

A block consists of a field tag, the raw field payload, and a separate
wire for a Boolean input answer. The shared decoder preserves the tag and
Boolean wire, converts the field payload, and appends a validity bit.
-/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04 PCP.BGHSV05.FieldCSP

noncomputable section

/-- The raw answer block retains both the field tag and the input bit. -/
def rawMixedAnswerBits {b : ℕ} (a : MixedQueryAnswer b) : Fin (b + 2) → Bool :=
  Fin.snoc (mixedAnswerBits a) (a.elim id (fun _ => false))

/-- An input answer is always valid. A field answer must decode successfully. -/
def decodeRawMixedAnswer {F : Type*} [Fintype F] {b : ℕ} :
    MixedQueryAnswer b → Option (Bool ⊕ F)
  | Sum.inl bit => some (.inl bit)
  | Sum.inr word => (fieldSymbolDecode (Fin.ofBits word)).map Sum.inr

section Output

variable (f : ℕ)

/-- Order the two tag wires and the shared decoder outputs into a basis block
and a final validity bit. The basis payload is zero on Boolean answers. -/
def mixedBasisOutputBit : Fin (f + 3) → SharedBinaryEncoderCircuit (2 + (f + 1)) 1 :=
  let tag := wireCircuit (fun _ : Fin 1 => Fin.castAdd (f + 1) (0 : Fin 2))
  let valid := wireCircuit (fun _ : Fin 1 => Fin.natAdd 2 (0 : Fin (f + 1)))
  let validSlot := compose (sharedDecisionAnd tag (compose valid notGateSharedCircuit))
    notGateSharedCircuit
  Fin.lastCases validSlot (fun j =>
    Fin.lastCases (wireCircuit (fun _ : Fin 1 => Fin.castAdd (f + 1) (1 : Fin 2))) (fun i =>
      Fin.cases tag (fun k => sharedDecisionAnd tag (wireCircuit (fun _ : Fin 1 =>
        Fin.natAdd 2 k.succ))) i) j)

theorem mixedBasisOutputBit_size_le (j : Fin (f + 3)) :
    (mixedBasisOutputBit f j).size ≤ 3 := by
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [mixedBasisOutputBit, Fin.lastCases_last, compose_size, sharedDecisionAnd_size,
      wireCircuit_size, notGateSharedCircuit_size]
    decide
  · refine Fin.lastCases ?_ (fun i => ?_) j'
    · simp only [mixedBasisOutputBit, Fin.lastCases_castSucc, Fin.lastCases_last, wireCircuit_size]
      decide
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp only [mixedBasisOutputBit, Fin.lastCases_castSucc, Fin.cases_zero, wireCircuit_size]
        decide
      · simp only [mixedBasisOutputBit, Fin.lastCases_castSucc, Fin.cases_succ,
          sharedDecisionAnd_size, wireCircuit_size]
        decide

theorem mixedBasisOutputBit_eval (x : Fin (2 + (f + 1)) → Bool) (j : Fin (f + 3)) :
    (mixedBasisOutputBit f j).evalOutputs x 0 =
      Fin.snoc (α := fun _ : Fin (f + 3) => Bool) (Fin.snoc
        (Fin.cons (x (Fin.castAdd (f + 1) (0 : Fin 2)))
          (fun k : Fin f => x (Fin.castAdd (f + 1) (0 : Fin 2)) && x (Fin.natAdd 2 k.succ)))
        (x (Fin.castAdd (f + 1) (1 : Fin 2))))
        (!(x (Fin.castAdd (f + 1) (0 : Fin 2)) && !(x (Fin.natAdd 2 (0 : Fin (f + 1)))))) j := by
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [mixedBasisOutputBit, Fin.lastCases_last, Fin.snoc_last,
      compose_evalOutputs, notGateSharedCircuit_eval, sharedDecisionAnd, andGateSharedCircuit_eval,
      parallel_evalOutputs, wireCircuit_evalOutputs]
    rfl
  · refine Fin.lastCases ?_ (fun i => ?_) j'
    · simp only [mixedBasisOutputBit, Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.snoc_castSucc, Fin.snoc_last, wireCircuit_evalOutputs]
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp only [mixedBasisOutputBit, Fin.lastCases_castSucc, Fin.cases_zero,
          Fin.snoc_castSucc, Fin.cons_zero, wireCircuit_evalOutputs]
      · rw [Bool.eq_iff_iff]
        simp only [mixedBasisOutputBit, Fin.lastCases_castSucc, Fin.cases_succ,
          Fin.snoc_castSucc, Fin.cons_succ, sharedDecisionAnd_eval, wireCircuit_evalOutputs,
          Bool.and_eq_true]

end Output

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {b f : ℕ}

/-- The decoded slot followed by its validity bit. An invalid field word
retains the field tag and has a zero payload. -/
def decodedMixedBasisBits (basis : Module.Basis (Fin f) (ZMod 2) F) :
    Option (Bool ⊕ F) → Fin (f + 3) → Bool
  | some v => Fin.snoc (rawMixedAnswerBits (v.map id (fieldBasisBitsEquiv basis))) true
  | none => Fin.snoc (rawMixedAnswerBits (Sum.inr (fun _ : Fin f => false))) false

/-- Decode one raw answer block, with a final validity output. -/
def rawMixedBasisDecoder (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) : SharedBinaryEncoderCircuit (b + 2) (f + 3) :=
  compose
    (parallel (wireCircuit (Fin.cases (0 : Fin (b + 1)).castSucc (fun _ => Fin.last (b + 1))))
      (compose (wireCircuit (fun i : Fin b => i.succ.castSucc)) (rawFieldBasisDecoder hcard basis)))
    (compose (parallelFixedOutput (mixedBasisOutputBit f))
      (wireCircuit (fun i : Fin (f + 3) => parallelFixedOutputIndex i (0 : Fin 1))))

theorem rawMixedBasisDecoder_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (rawMixedBasisDecoder hcard basis).size ≤ Fintype.card F * (2 * b + f + 2) + 3 * (f + 3) := by
  simp only [rawMixedBasisDecoder, compose_size, parallel_size, wireCircuit_size,
    Nat.zero_add, Nat.add_zero]
  have h := parallelFixedOutput_size_le (mixedBasisOutputBit f) 3 (mixedBasisOutputBit_size_le f)
  rw [Nat.mul_comm (f + 3)] at h
  exact Nat.add_le_add (rawFieldBasisDecoder_size_le hcard basis) h

theorem rawMixedBasisDecoder_eval (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (a : MixedQueryAnswer b) :
    (rawMixedBasisDecoder hcard basis).evalOutputs (rawMixedAnswerBits a) =
      decodedMixedBasisBits basis (decodeRawMixedAnswer (F := F) a) := by
  funext j
  simp only [rawMixedBasisDecoder, compose_evalOutputs, wireCircuit_evalOutputs,
    parallelFixedOutput_evalOutputs_apply, mixedBasisOutputBit_eval, parallel_evalOutputs,
    Fin.append_left, Fin.append_right, Fin.cases_zero]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cases_succ]
  cases a with
  | inl bit =>
      simp [rawMixedAnswerBits, mixedAnswerBits, decodeRawMixedAnswer, decodedMixedBasisBits]
  | inr word =>
      have hw : (fun i : Fin b => rawMixedAnswerBits (Sum.inr word) i.succ.castSucc) = word := by
        funext i
        simp only [rawMixedAnswerBits, Fin.snoc_castSucc, mixedAnswerBits_succ]
      rw [hw, rawFieldBasisDecoder_eval hcard basis word]
      cases hd : fieldSymbolDecode (F := F) (Fin.ofBits word) <;>
        simp [rawMixedAnswerBits, mixedAnswerBits, decodeRawMixedAnswer, decodedMixedBasisBits, hd]

end

end PCP.BGHSV05
