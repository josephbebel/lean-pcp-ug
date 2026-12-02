import Codes.Spielman.Circuit.TableLookup
import PCP.BGHSV04.Binary.SymbolBits
import PCP.BGHSV04.Verifier.FieldEncoding
import PCP.BGHSV05.FieldCircuit.Arithmetic

/-!
# Decoding raw field symbols into binary basis coordinates

The decoder tabulates exactly the valid field symbols. The leading output
bit distinguishes valid symbols from unassigned words. Its size depends on
the number of field elements, even when the raw word is wider than necessary.
-/

namespace PCP.BGHSV05

open Codes.Spielman
open PCP.BGHSV04

noncomputable section

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {b f : ℕ}

/-- Convert a raw field payload to a validity bit followed by basis coordinates. -/
def rawFieldBasisDecoder (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) : SharedBinaryEncoderCircuit b (f + 1) :=
  lookupSharedCircuit
    (fun i => symbolBits (fieldSymbolEncode hcard ((Fintype.equivFin F).symm i)))
    (fun i => Fin.cons true (fieldBasisBitsEquiv basis ((Fintype.equivFin F).symm i)))

theorem rawFieldBasisDecoder_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (rawFieldBasisDecoder hcard basis).size ≤ Fintype.card F * (2 * b + f + 2) := by
  unfold rawFieldBasisDecoder
  simpa only [show 2 * b + 1 + (f + 1) = 2 * b + f + 2 by omega] using
    lookupSharedCircuit_size_le
      (fun i => symbolBits (fieldSymbolEncode hcard ((Fintype.equivFin F).symm i)))
      (fun i => Fin.cons true (fieldBasisBitsEquiv basis ((Fintype.equivFin F).symm i)))

theorem rawFieldBasisDecoder_eval_encode (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (v : F) :
    (rawFieldBasisDecoder hcard basis).evalOutputs (symbolBits (fieldSymbolEncode hcard v)) =
      Fin.cons true (fieldBasisBitsEquiv basis v) := by
  let keys := fun i => symbolBits (fieldSymbolEncode hcard ((Fintype.equivFin F).symm i))
  have hkeys : Function.Injective keys := by
    intro i j h
    apply (Fintype.equivFin F).symm.injective
    apply fieldSymbolEncode_injective hcard
    simpa only [keys, ofBits_symbolBits] using congrArg Fin.ofBits h
  let rows : Fin (Fintype.card F) → Fin (f + 1) → Bool :=
    fun i => Fin.cons true (fieldBasisBitsEquiv basis ((Fintype.equivFin F).symm i))
  simpa only [rawFieldBasisDecoder, keys, rows, Equiv.symm_apply_apply] using
    lookupSharedCircuit_eval_key keys rows hkeys (Fintype.equivFin F v)

/-- Correctness on the entire raw answer alphabet, including unused symbols. -/
theorem rawFieldBasisDecoder_eval (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (w : Fin b → Bool) :
    (rawFieldBasisDecoder hcard basis).evalOutputs w =
      match fieldSymbolDecode (F := F) (Fin.ofBits w) with
      | some v => Fin.cons true (fieldBasisBitsEquiv basis v)
      | none => fun _ => false := by
  cases hd : fieldSymbolDecode (F := F) (Fin.ofBits w) with
  | some v =>
      have hsymbol := fieldSymbolEncode_decode_of_some hcard hd
      have hword : symbolBits (fieldSymbolEncode hcard v) = w := by
        rw [hsymbol, symbolBits_ofBits]
      rw [← hword]
      exact rawFieldBasisDecoder_eval_encode hcard basis v
  | none =>
      apply lookupSharedCircuit_eval_missing
      intro i h
      rw [h, ofBits_symbolBits, fieldSymbolDecode_encode] at hd
      contradiction

end

end PCP.BGHSV05
