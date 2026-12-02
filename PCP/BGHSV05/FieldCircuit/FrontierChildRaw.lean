import ForMathlib.Complexity.SparseWordLookup
import ForMathlib.Complexity.TaggedCircuitBlocks
import PCP.BGHSV05.FieldCircuit.ChildCompactRaw

/-!
# Frontier circuits for raw field-child decisions

Only encodings of actual field elements are stored in the lookup circuit.
The decoder outputs validity and basis coordinates together, preserving the
field-size bound when the raw alphabet contains unused words.
-/

namespace PCP.BGHSV05

open Cslib.Circuits.Boolean
open PCP.BGHSV04 PCP.BGHSV05.FieldCSP

noncomputable section

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {b f n q : ℕ}

/-- Decode a raw field symbol in Frontier, with a leading validity bit. -/
def frontierRawFieldDecoder (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) : Cslib.Circuits.Circuit signature b (f + 1) :=
  ForMathlib.sparseWordLookupCircuit
    (fun i => symbolBits (fieldSymbolEncode hcard ((Fintype.equivFin F).symm i)))
    (fun i => Fin.cons true (fieldBasisBitsEquiv basis ((Fintype.equivFin F).symm i)))

theorem frontierRawFieldDecoder_eval (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (word : Fin b → Bool) :
    (frontierRawFieldDecoder hcard basis).eval interpretation word =
      match fieldSymbolDecode (F := F) (Fin.ofBits word) with
      | some v => Fin.cons true (fieldBasisBitsEquiv basis v)
      | none => fun _ => false := by
  unfold frontierRawFieldDecoder
  cases hdecode : fieldSymbolDecode (F := F) (Fin.ofBits word) with
  | some v =>
    have hword : word = symbolBits (fieldSymbolEncode hcard v) := by
      rw [fieldSymbolEncode_decode_of_some hcard hdecode, symbolBits_ofBits]
    rw [hword]
    have hkeys : Function.Injective (fun i =>
        symbolBits (fieldSymbolEncode hcard ((Fintype.equivFin F).symm i))) :=
      symbolBits_injective.comp
        ((fieldSymbolEncode_injective hcard).comp (Fintype.equivFin F).symm.injective)
    simpa only [Equiv.symm_apply_apply] using
      ForMathlib.eval_sparseWordLookupCircuit_key _
        (fun i => Fin.cons true (fieldBasisBitsEquiv basis ((Fintype.equivFin F).symm i)))
        hkeys (Fintype.equivFin F v)
  | none =>
    apply ForMathlib.eval_sparseWordLookupCircuit_missing
    intro i hi
    rw [hi, ofBits_symbolBits, fieldSymbolDecode_encode] at hdecode
    contradiction

theorem frontierRawFieldDecoder_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (frontierRawFieldDecoder hcard basis).size ≤ Fintype.card F * (2 * b + f + 2) := by
  unfold frontierRawFieldDecoder
  refine (ForMathlib.size_sparseWordLookupCircuit_le _ _).trans_eq ?_
  rw [max_eq_right (Nat.succ_le_of_lt Fintype.card_pos)]
  ring

/-- Decide a field child on compact raw replies using native Frontier circuits. -/
def frontierFieldChildRawCircuit (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : Cslib.Circuits.Circuit signature (q * f) 1) :
    Cslib.Circuits.Circuit signature (n * (b + 1)) 1 :=
  ForMathlib.taggedBlockCircuit position (frontierRawFieldDecoder hcard basis) acceptCircuit

theorem frontierFieldChildRawCircuit_eval_iff (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : Cslib.Circuits.Circuit signature (q * f) 1)
    (accept : (Fin q → F) → Prop)
    (hacc : ∀ values : Fin q → F, acceptCircuit.eval interpretation
      (fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) 0 = true ↔ accept values)
    (answers : Fin n → MixedQueryAnswer b) :
    (frontierFieldChildRawCircuit hcard basis position acceptCircuit).eval interpretation
        (fun p => mixedAnswerBits (answers (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) 0 = true ↔
      fieldChildAccept position accept answers := by
  simp only [frontierFieldChildRawCircuit, ForMathlib.eval_taggedBlockCircuit,
    Equiv.symm_apply_apply, mixedAnswerBits_zero]
  refine fieldChildAccept_iff_decodedOutputs basis position
    (fun bits => acceptCircuit.eval interpretation bits 0 = true) accept hacc answers _ ?_
  intro i bits hi j
  simp only [hi, mixedAnswerBits_succ, frontierRawFieldDecoder_eval]
  rfl

theorem frontierFieldChildRawCircuit_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : Cslib.Circuits.Circuit signature (q * f) 1) :
    (frontierFieldChildRawCircuit hcard basis position acceptCircuit).size ≤
      q * (Fintype.card F * (2 * b + f + 2) + 2) + acceptCircuit.size := by
  rw [frontierFieldChildRawCircuit, ForMathlib.size_taggedBlockCircuit, Nat.mul_add, Nat.mul_comm q 2]
  have h := Nat.mul_le_mul_left q (frontierRawFieldDecoder_size_le hcard basis)
  omega

end

end PCP.BGHSV05
