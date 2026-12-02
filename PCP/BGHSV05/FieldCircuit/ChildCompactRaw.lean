import PCP.BGHSV05.FieldCircuit.MixedBasisDecision
import PCP.BGHSV05.FieldCircuit.RawFieldDecode

/-!
# Field child decisions on compact raw answers

A child that reads field elements can discard the Boolean payload of each input
answer. Its input blocks have one tag bit followed by the raw field payload.
A shared decoder supplies both validity and basis coordinates for each selected slot.
-/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04 PCP.BGHSV05.FieldCSP

noncomputable section

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {b f n q : ℕ}

/-- Read one raw field decoder for each selected payload. -/
def fieldChildPayloadBatch (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n) :
    SharedBinaryEncoderCircuit (n * (b + 1)) ((f + 1) * q) :=
  decodeSelectedBlocks position (rawFieldBasisDecoder hcard basis)

theorem fieldChildPayloadBatch_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n) :
    (fieldChildPayloadBatch hcard basis position).size ≤ q * (Fintype.card F * (2 * b + f + 2)) := by
  exact (decodeSelectedBlocks_size_le position (rawFieldBasisDecoder hcard basis)).trans
    (Nat.mul_le_mul_left q (rawFieldBasisDecoder_size_le hcard basis))

/-- Check the field tags and payload validity and apply the child decision to the decoded
coordinates. -/
def fieldChildCompactRawCircuit (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    SharedBinaryEncoderCircuit (n * (b + 1)) 1 :=
  taggedBlockDecision position (rawFieldBasisDecoder hcard basis) acceptCircuit

theorem fieldChildCompactRawCircuit_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    (fieldChildCompactRawCircuit hcard basis position acceptCircuit).size ≤
      q * (Fintype.card F * (2 * b + f + 2) + 2) + acceptCircuit.size + 4 := by
  refine (taggedBlockDecision_size_le position (rawFieldBasisDecoder hcard basis)
    acceptCircuit).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left q (Nat.add_le_add_right (rawFieldBasisDecoder_size_le hcard basis) 2))
    acceptCircuit.size) 4

/-- A block decoder with a validity flag and binary basis coordinates suffices
to decide the field-child predicate on selected raw replies. -/
theorem fieldChildAccept_iff_decodedOutputs
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (decision : (Fin (q * f) → Bool) → Prop)
    (accept : (Fin q → F) → Prop)
    (hacc : ∀ values : Fin q → F, decision
      (fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) ↔ accept values)
    (answers : Fin n → MixedQueryAnswer b) (decoded : Fin q → Fin (f + 1) → Bool)
    (hrow : ∀ (i : Fin q) (bits : Fin b → Bool), answers (position i) = Sum.inr bits →
      ∀ j : Fin (f + 1),
      decoded i j =
        (match fieldSymbolDecode (F := F) (Fin.ofBits bits) with
        | some v => Fin.cons true (fieldBasisBitsEquiv basis v)
        | none => fun _ => false) j) :
    (∀ i, ∃ bits, answers (position i) = Sum.inr bits) ∧ (∀ i, decoded i 0 = true) ∧
      decision (fun p => decoded (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.succ) ↔
      fieldChildAccept position accept answers := by
  have hcoords (bits : Fin q → Fin b → Bool)
      (htag : ∀ i, answers (position i) = Sum.inr (bits i))
      (values : Fin q → F)
      (hdecode : ∀ i, fieldSymbolDecode (Fin.ofBits (bits i)) = some (values i)) :
      (fun p : Fin (q * f) => decoded (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.succ) =
      fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2 := by
    funext p
    rw [hrow _ _ (htag _), hdecode]
    rfl
  constructor
  · rintro ⟨htag, hvalid, hdecision⟩
    choose bits hbits using htag
    have hex (i : Fin q) : ∃ v : F, fieldSymbolDecode (Fin.ofBits (bits i)) = some v := by
      have hi := hvalid i
      rw [hrow i (bits i) (hbits i)] at hi
      cases hd : fieldSymbolDecode (F := F) (Fin.ofBits (bits i)) with
      | none => simp [hd] at hi
      | some v => exact ⟨v, rfl⟩
    choose values hvalues using hex
    refine ⟨values, fun i => ?_, (hacc values).mp ?_⟩
    · simpa only [hbits i, decodeMixedFieldAnswer] using hvalues i
    · rwa [hcoords bits hbits values hvalues] at hdecision
  · rintro ⟨values, hvalues, haccept⟩
    have htag (i : Fin q) : ∃ bits, answers (position i) = Sum.inr bits := by
      cases hi : answers (position i) with
      | inl bit => have hd := hvalues i; simp [hi, decodeMixedFieldAnswer] at hd
      | inr bits => exact ⟨bits, rfl⟩
    choose bits hbits using htag
    have hdecode (i : Fin q) : fieldSymbolDecode (Fin.ofBits (bits i)) = some (values i) := by
      simpa only [hbits i, decodeMixedFieldAnswer] using hvalues i
    refine ⟨fun i => ⟨bits i, hbits i⟩, fun i => ?_, ?_⟩
    · rw [hrow i (bits i) (hbits i), hdecode]
      rfl
    · rw [hcoords bits hbits values hdecode]
      exact (hacc values).mpr haccept

/-- The compact circuit decides the child predicate even if the raw alphabet has unused words. -/
theorem fieldChildCompactRawCircuit_eval_iff (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1)
    (accept : (Fin q → F) → Prop)
    (hacc : ∀ values : Fin q → F, acceptCircuit.evalOutputs
      (fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) 0 = true ↔ accept values)
    (answers : Fin n → MixedQueryAnswer b) :
    (fieldChildCompactRawCircuit hcard basis position acceptCircuit).evalOutputs
        (fun p => mixedAnswerBits (answers (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) 0 = true ↔
      fieldChildAccept position accept answers := by
  simp only [fieldChildCompactRawCircuit, taggedBlockDecision_eval_iff, Equiv.symm_apply_apply,
    mixedAnswerBits_zero]
  refine fieldChildAccept_iff_decodedOutputs basis position
    (fun bits => acceptCircuit.evalOutputs bits 0 = true) accept hacc answers _ ?_
  intro i bits hi j
  simp only [hi, mixedAnswerBits_succ, rawFieldBasisDecoder_eval]
  rfl

end

end PCP.BGHSV05
