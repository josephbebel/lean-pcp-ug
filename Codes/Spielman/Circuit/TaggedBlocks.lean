import Codes.Spielman.Circuit.BooleanGates
import Codes.Spielman.Circuit.IndexedBlocks

/-!
# Decision circuits on tagged blocks

Each input block starts with a tag. A local decoder emits a validity bit
followed by the decoded payload. The decision requires every selected tag
and validity bit, and applies the given predicate to the decoded tuple.
-/

namespace Codes.Spielman

open SharedBinaryEncoderCircuit

noncomputable section

/-- Test all selected leading tag bits. -/
def selectedTagsCircuit (width : ℕ) {q n : ℕ} (position : Fin q → Fin n) :
    SharedBinaryEncoderCircuit (n * (width + 1)) 1 :=
  andDecisionFamilySharedCircuit fun i =>
    wireCircuit fun _ : Fin 1 => finProdFinEquiv (position i, (0 : Fin (width + 1)))

theorem selectedTagsCircuit_eval_iff (width : ℕ) {q n : ℕ}
    (position : Fin q → Fin n) (word : Fin (n * (width + 1)) → Bool) :
    (selectedTagsCircuit width position).evalOutputs word 0 = true ↔
      ∀ i, word (finProdFinEquiv (position i, (0 : Fin (width + 1)))) = true := by
  simp only [selectedTagsCircuit, andDecisionFamilySharedCircuit_eval_eq_true_iff,
    wireCircuit_evalOutputs]

theorem selectedTagsCircuit_size_le (width : ℕ) {q n : ℕ} (position : Fin q → Fin n) :
    (selectedTagsCircuit width position).size ≤ q + 1 := by
  simpa only [selectedTagsCircuit, Nat.mul_zero, Nat.zero_add] using
    (andDecisionFamilySharedCircuit_size_le (B := 0)
      (fun i : Fin q =>
        wireCircuit fun _ : Fin 1 => finProdFinEquiv (position i, (0 : Fin (width + 1))))
      (fun _ => (wireCircuit_size _).le))

/-- Decode the selected payloads. Output bit zero of each block records validity. -/
def decodeSelectedBlocks {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : SharedBinaryEncoderCircuit width (decodedWidth + 1)) :
    SharedBinaryEncoderCircuit (n * (width + 1)) ((decodedWidth + 1) * q) :=
  mapIndexedBlocks (fun i j => finProdFinEquiv (position i, j.succ)) (fun _ => decoder)

theorem decodeSelectedBlocks_eval_apply {width decodedWidth q n : ℕ}
    (position : Fin q → Fin n) (decoder : SharedBinaryEncoderCircuit width (decodedWidth + 1))
    (word : Fin (n * (width + 1)) → Bool) (i : Fin q) (j : Fin (decodedWidth + 1)) :
    (decodeSelectedBlocks position decoder).evalOutputs word (parallelFixedOutputIndex i j) =
      decoder.evalOutputs (fun k => word (finProdFinEquiv (position i, k.succ))) j :=
  mapIndexedBlocks_eval_apply _ _ _ _ _

theorem decodeSelectedBlocks_size_le {width decodedWidth q n : ℕ}
    (position : Fin q → Fin n) (decoder : SharedBinaryEncoderCircuit width (decodedWidth + 1)) :
    (decodeSelectedBlocks position decoder).size ≤ q * decoder.size :=
  mapIndexedBlocks_size_le _ _ (fun _ => le_rfl)

/-- Check the selected input tags, then decode the payloads and check both
decoder validity and acceptance. The decoder outputs are shared by these checks. -/
def taggedBlockDecision {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : SharedBinaryEncoderCircuit width (decodedWidth + 1))
    (accept : SharedBinaryEncoderCircuit (q * decodedWidth) 1) :
    SharedBinaryEncoderCircuit (n * (width + 1)) 1 :=
  compose (parallel (selectedTagsCircuit width position)
    (compose (decodeSelectedBlocks position decoder)
      (compose
        (parallel
          (andDecisionFamilySharedCircuit fun i : Fin q =>
            wireCircuit fun _ : Fin 1 => parallelFixedOutputIndex i (0 : Fin (decodedWidth + 1)))
          (compose (wireCircuit fun p =>
            parallelFixedOutputIndex (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.succ)
            accept))
        andGateSharedCircuit)))
    andGateSharedCircuit

theorem taggedBlockDecision_eval_iff {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : SharedBinaryEncoderCircuit width (decodedWidth + 1))
    (accept : SharedBinaryEncoderCircuit (q * decodedWidth) 1)
    (word : Fin (n * (width + 1)) → Bool) :
    let decoded (i : Fin q) := decoder.evalOutputs
      (fun k => word (finProdFinEquiv (position i, k.succ)))
    (taggedBlockDecision position decoder accept).evalOutputs word 0 = true ↔
      (∀ i, word (finProdFinEquiv (position i, (0 : Fin (width + 1)))) = true) ∧
      (∀ i, decoded i 0 = true) ∧
      accept.evalOutputs
        (fun p => decoded (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.succ) 0 = true := by
  rw [taggedBlockDecision, parallelDecisionAnd_eval_eq_true_iff, selectedTagsCircuit_eval_iff,
    compose_evalOutputs, parallelDecisionAnd_eval_eq_true_iff]
  simp only [compose_evalOutputs, andDecisionFamilySharedCircuit_eval_eq_true_iff,
    wireCircuit_evalOutputs, decodeSelectedBlocks_eval_apply]

/-- Two tag conjunctions and two AND gates supplement the decoders and predicate. -/
theorem taggedBlockDecision_size_le {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : SharedBinaryEncoderCircuit width (decodedWidth + 1))
    (accept : SharedBinaryEncoderCircuit (q * decodedWidth) 1) :
    (taggedBlockDecision position decoder accept).size ≤ q * (decoder.size + 2) + accept.size + 4 := by
  have htags := selectedTagsCircuit_size_le width position
  have hbatch := decodeSelectedBlocks_size_le position decoder
  have hvalid := andDecisionFamilySharedCircuit_size_le (inputs := (decodedWidth + 1) * q)
    (fun i : Fin q =>
      wireCircuit fun _ : Fin 1 => parallelFixedOutputIndex i (0 : Fin (decodedWidth + 1)))
    (B := 0) (fun _ => (wireCircuit_size _).le)
  simp only [taggedBlockDecision, compose_size, parallel_size, andGateSharedCircuit_size,
    wireCircuit_size, Nat.mul_zero, Nat.zero_add, Nat.mul_add] at *
  omega

end

end Codes.Spielman
