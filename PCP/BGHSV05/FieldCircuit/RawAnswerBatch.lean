import PCP.BGHSV05.FieldCircuit.RawMixedDecode

/-!
# Shared decisions on decoded raw answer slots

Decode just the requested slots, run a decision circuit on their basis
blocks, and require all of their validity bits. This composes with any
predicate on packed mixed basis answers.
-/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04 PCP.BGHSV05.FieldCSP

noncomputable section

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {b f n q : ℕ}

/-- Pack raw tagged answers in the same slot order as the basis answers. -/
def rawMixedWord (answers : Fin n → MixedQueryAnswer b) : Fin (n * (b + 2)) → Bool :=
  fun p => rawMixedAnswerBits (answers (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

/-- Share one decoder per requested answer slot. -/
def rawBasisBatch (hcard : Fintype.card F ≤ 2 ^ b) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (position : Fin q → Fin n) : SharedBinaryEncoderCircuit (n * (b + 2)) ((f + 3) * q) :=
  parallelFixedOutput fun i =>
    compose (wireCircuit (fun j => finProdFinEquiv (position i, j))) (rawMixedBasisDecoder hcard basis)

theorem rawBasisBatch_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n) :
    (rawBasisBatch hcard basis position).size ≤ q * (Fintype.card F * (2 * b + f + 2) + 3 * (f + 3)) := by
  unfold rawBasisBatch
  apply parallelFixedOutput_size_le
  intro i
  rw [compose_size, wireCircuit_size, Nat.zero_add]
  exact rawMixedBasisDecoder_size_le hcard basis

theorem rawBasisBatch_eval_apply (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (answers : Fin n → MixedQueryAnswer b) (i : Fin q) (j : Fin (f + 3)) :
    (rawBasisBatch hcard basis position).evalOutputs (rawMixedWord answers)
      (parallelFixedOutputIndex i j) =
      (rawMixedBasisDecoder hcard basis).evalOutputs (rawMixedAnswerBits (answers (position i))) j := by
  rw [rawBasisBatch, parallelFixedOutput_evalOutputs_apply, compose_evalOutputs, wireCircuit_evalOutputs]
  simp only [rawMixedWord, Equiv.symm_apply_apply]

/-- Apply a basis decision to selected raw slots and reject any invalid selected payload. -/
def rawMixedDecisionCircuit (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (accept : SharedBinaryEncoderCircuit (q * (f + 2)) 1) :
    SharedBinaryEncoderCircuit (n * (b + 2)) 1 :=
  compose (rawBasisBatch hcard basis position)
    (sharedDecisionAnd
      (andDecisionFamilySharedCircuit fun i : Fin q =>
        wireCircuit (fun _ : Fin 1 => parallelFixedOutputIndex i (Fin.last (f + 2))))
      (compose (wireCircuit (fun p =>
        parallelFixedOutputIndex (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.castSucc))
        accept))

theorem rawMixedDecisionCircuit_size_le (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (accept : SharedBinaryEncoderCircuit (q * (f + 2)) 1) :
    (rawMixedDecisionCircuit hcard basis position accept).size ≤
      q * (Fintype.card F * (2 * b + f + 2) + 3 * (f + 3) + 1) + 2 + accept.size := by
  simp only [rawMixedDecisionCircuit, compose_size, sharedDecisionAnd_size, wireCircuit_size, Nat.zero_add]
  have hbatch := rawBasisBatch_size_le hcard basis position
  have hflags := andDecisionFamilySharedCircuit_size_le (inputs := (f + 3) * q)
    (fun i : Fin q => wireCircuit (fun _ : Fin 1 => parallelFixedOutputIndex i (Fin.last (f + 2))))
    (B := 0) (fun _ => (wireCircuit_size _).le)
  simp only [Nat.mul_zero, Nat.zero_add] at hflags
  let cost := Fintype.card F * (2 * b + f + 2) + 3 * (f + 3)
  have hmul : q * (cost + 1) = q * cost + q := Nat.mul_succ _ _
  dsimp only [cost] at hmul
  omega

theorem rawMixedDecisionCircuit_eval_iff (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (accept : SharedBinaryEncoderCircuit (q * (f + 2)) 1)
    (answers : Fin n → MixedQueryAnswer b) :
    (rawMixedDecisionCircuit hcard basis position accept).evalOutputs (rawMixedWord answers) 0 = true ↔
      ∃ values : Fin q → Bool ⊕ F,
        (∀ i, decodeRawMixedAnswer (answers (position i)) = some (values i)) ∧
          accept.evalOutputs (basisMixedWord basis values) 0 = true := by
  simp only [rawMixedDecisionCircuit, compose_evalOutputs, sharedDecisionAnd_eval,
    andDecisionFamilySharedCircuit_eval_eq_true_iff, wireCircuit_evalOutputs,
    rawBasisBatch_eval_apply, rawMixedBasisDecoder_eval]
  have hword (values : Fin q → Bool ⊕ F)
      (hvalues : ∀ i, decodeRawMixedAnswer (answers (position i)) = some (values i)) :
      (fun p : Fin (q * (f + 2)) =>
        decodedMixedBasisBits basis
          (decodeRawMixedAnswer (answers (position (finProdFinEquiv.symm p).1)))
          (finProdFinEquiv.symm p).2.castSucc) = basisMixedWord basis values := by
    funext p
    rw [hvalues]
    simp only [decodedMixedBasisBits, Fin.snoc_castSucc, basisMixedWord, rawMixedAnswerBits]
    cases values (finProdFinEquiv.symm p).1 <;> rfl
  constructor
  · rintro ⟨hvalid, hacc⟩
    have hex (i : Fin q) : ∃ v : Bool ⊕ F, decodeRawMixedAnswer (answers (position i)) = some v := by
      have hi := hvalid i
      cases he : decodeRawMixedAnswer (F := F) (answers (position i)) with
      | some v => exact ⟨v, rfl⟩
      | none => simp [he, decodedMixedBasisBits] at hi
    choose values hvalues using hex
    rw [hword values hvalues] at hacc
    exact ⟨values, hvalues, hacc⟩
  · rintro ⟨values, hvalues, hacc⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hvalues, decodedMixedBasisBits, Fin.snoc_last]
    · rwa [hword values hvalues]

omit [Field F] [Algebra (ZMod 2) F] in
/-- The generic decoder and the original field predicate agree on which values are present. -/
theorem decodeRawMixedAnswer_inr_iff (answer : MixedQueryAnswer b) (v : F) :
    decodeRawMixedAnswer answer = some (Sum.inr v) ↔ decodeMixedFieldAnswer answer = some v := by
  cases answer with
  | inl bit => simp [decodeRawMixedAnswer, decodeMixedFieldAnswer]
  | inr word =>
      cases hd : fieldSymbolDecode (F := F) (Fin.ofBits word) <;>
        simp [decodeRawMixedAnswer, decodeMixedFieldAnswer, hd]

/-- Raw field child decision, including rejection of unused symbols and Boolean tags. -/
theorem rawFieldChildDecision_eval_iff (hcard : Fintype.card F ≤ 2 ^ b)
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1)
    (accept : (Fin q → F) → Prop)
    (hacc : ∀ values, acceptCircuit.evalOutputs
      (fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) 0 = true ↔ accept values)
    (answers : Fin n → MixedQueryAnswer b) :
    (rawMixedDecisionCircuit hcard basis position (mixedFieldDecisionCircuit id acceptCircuit)).evalOutputs
      (rawMixedWord answers) 0 = true ↔ fieldChildAccept position accept answers := by
  rw [rawMixedDecisionCircuit_eval_iff]
  constructor
  · rintro ⟨values, hvalues, hdec⟩
    obtain ⟨fields, hfields, ha⟩ :=
      (mixedFieldDecisionCircuit_eval basis id acceptCircuit accept hacc values).mp hdec
    exact ⟨fields, fun i => (decodeRawMixedAnswer_inr_iff _ _).mp ((hvalues i).trans
      (congrArg some (hfields i))), ha⟩
  · rintro ⟨fields, hfields, ha⟩
    refine ⟨fun i => Sum.inr (fields i), fun i => (decodeRawMixedAnswer_inr_iff _ _).2 (hfields i), ?_⟩
    exact (mixedFieldDecisionCircuit_eval basis id acceptCircuit accept hacc _).2 ⟨fields, fun _ => rfl, ha⟩

end

end PCP.BGHSV05
