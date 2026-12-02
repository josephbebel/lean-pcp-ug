import PCP.BGHSV05.AdditiveFFT.Butterfly
import Codes.Spielman.TannerCircuit

/-!
# A parallel layer of inverse additive FFT butterflies

This module applies the inverse butterfly with fixed parameters `a, c` independently at every
coefficient position `v < n`, as a Boolean circuit of size at most `n · (2b)²`. Its input and output
are each two field-major encoded blocks (all `b` bits of position `0`, then of position `1`, ...),
matching the recursive lower/upper layout of `inverseAdditiveFFT`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- Select the two encoded field elements at coefficient position `v`. -/
def additiveButterflyLayerInputIndex {b n : ℕ} (v : Fin n) :
    Fin (b + b) → Fin ((n * b) + (n * b)) :=
  Fin.addCases
    (fun j => Fin.castAdd (n * b) (finProdFinEquiv (v, j)))
    (fun j => Fin.natAdd (n * b) (finProdFinEquiv (v, j)))

/-- One selected coefficient pair followed by its inverse butterfly. -/
noncomputable def additiveButterflyAtCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) (v : Fin n) :
    SharedBinaryEncoderCircuit ((n * b) + (n * b)) (b + b) :=
  compose
    (wireCircuit (additiveButterflyLayerInputIndex v))
    (additiveButterflySharedCircuit enc hinj hcard a c)

/-- Reorder pair-major parallel outputs into lower-then-upper field-major blocks. -/
def additiveButterflyLayerOutputIndex {b n : ℕ} :
    Fin ((n * b) + (n * b)) → Fin ((b + b) * n) :=
  Fin.addCases
    (fun k =>
      let p := finProdFinEquiv.symm k
      parallelFixedOutputIndex p.1 (Fin.castAdd b p.2))
    (fun k =>
      let p := finProdFinEquiv.symm k
      parallelFixedOutputIndex p.1 (Fin.natAdd b p.2))

/-- Apply one inverse-additive-FFT butterfly in parallel at all `n` coefficient positions. -/
noncomputable def additiveButterflyLayerSharedCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    SharedBinaryEncoderCircuit ((n * b) + (n * b)) ((n * b) + (n * b)) :=
  compose
    (parallelFixedOutput (fun v =>
      additiveButterflyAtCircuit enc hinj hcard a c v))
    (wireCircuit additiveButterflyLayerOutputIndex)

/-- Encode a field vector in field-major order. -/
def additiveEncodedFieldBlock
    {F : Type} {b n : ℕ} (enc : F → Fin b → Bool)
    (q : Fin n → F) : Fin (n * b) → Bool :=
  fun k =>
    let p := finProdFinEquiv.symm k
    enc (q p.1) p.2

/-- The selector at `v` extracts exactly the two encoded field values at `v`. -/
theorem additiveButterflyLayerInputIndex_encode
    {F : Type} {b n : ℕ} (enc : F → Fin b → Bool)
    (q0 q1 : Fin n → F) (v : Fin n) :
    (fun k =>
      Fin.append (additiveEncodedFieldBlock enc q0)
          (additiveEncodedFieldBlock enc q1)
        (additiveButterflyLayerInputIndex v k)) =
      Fin.append (enc (q0 v)) (enc (q1 v)) := by
  funext k
  induction k using Fin.addCases with
  | left j =>
      simp [additiveButterflyLayerInputIndex, additiveEncodedFieldBlock]
  | right j =>
      simp only [additiveButterflyLayerInputIndex, Fin.addCases_right]
      rw [Fin.append_right, Fin.append_right]
      simp [additiveEncodedFieldBlock]

/-- The selected pair circuit computes the field butterfly at its coefficient position. -/
theorem additiveButterflyAtCircuit_eval_encode_blocks
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (q0 q1 : Fin n → F) (v : Fin n) :
    (additiveButterflyAtCircuit enc hinj hcard a c v).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc q0)
          (additiveEncodedFieldBlock enc q1)) =
      let p := inverseAdditiveButterfly a c (q0 v) (q1 v)
      Fin.append (enc p.1) (enc p.2) := by
  rw [additiveButterflyAtCircuit, compose_evalOutputs, wireCircuit_evalOutputs,
    additiveButterflyLayerInputIndex_encode enc q0 q1 v]
  exact additiveButterflySharedCircuit_eval_encode_pair
    enc hinj hadd hcard a c (q0 v) (q1 v)

theorem additiveButterflyAtCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) (v : Fin n) :
    (additiveButterflyAtCircuit enc hinj hcard a c v).size ≤
      (b + b) * (b + b) := by
  rw [additiveButterflyAtCircuit, compose_size, wireCircuit_size, Nat.zero_add]
  exact additiveButterflySharedCircuit_size_le enc hinj hcard a c

/-- The lower output block contains the lower butterfly coefficient at every position. -/
theorem additiveButterflyLayerSharedCircuit_eval_lower
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (q0 q1 : Fin n → F) (v : Fin n) (j : Fin b) :
    (additiveButterflyLayerSharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc q0)
          (additiveEncodedFieldBlock enc q1))
        (Fin.castAdd (n * b) (finProdFinEquiv (v, j))) =
      enc (inverseAdditiveButterfly a c (q0 v) (q1 v)).1 j := by
  rw [additiveButterflyLayerSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs]
  simp only [additiveButterflyLayerOutputIndex, Fin.addCases_left,
    Equiv.symm_apply_apply]
  rw [parallelFixedOutput_evalOutputs_apply,
    additiveButterflyAtCircuit_eval_encode_blocks enc hinj hadd hcard]
  exact Fin.append_left _ _ j

/-- The upper output block contains the upper butterfly coefficient at every position. -/
theorem additiveButterflyLayerSharedCircuit_eval_upper
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (q0 q1 : Fin n → F) (v : Fin n) (j : Fin b) :
    (additiveButterflyLayerSharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc q0)
          (additiveEncodedFieldBlock enc q1))
        (Fin.natAdd (n * b) (finProdFinEquiv (v, j))) =
      enc (inverseAdditiveButterfly a c (q0 v) (q1 v)).2 j := by
  rw [additiveButterflyLayerSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs]
  simp only [additiveButterflyLayerOutputIndex, Fin.addCases_right,
    Equiv.symm_apply_apply]
  rw [parallelFixedOutput_evalOutputs_apply,
    additiveButterflyAtCircuit_eval_encode_blocks enc hinj hadd hcard]
  exact Fin.append_right _ _ j

/-- On the encoded blocks of `q₀` and `q₁`, the layer outputs the encoded blocks of the low and high
butterfly outputs `(inverseAdditiveButterfly a c (q₀ v) (q₁ v)).1` and `.2`. -/
theorem additiveButterflyLayerSharedCircuit_eval_encode_blocks
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (q0 q1 : Fin n → F) :
    (additiveButterflyLayerSharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc q0)
          (additiveEncodedFieldBlock enc q1)) =
      Fin.append
        (additiveEncodedFieldBlock enc (fun v =>
          (inverseAdditiveButterfly a c (q0 v) (q1 v)).1))
        (additiveEncodedFieldBlock enc (fun v =>
          (inverseAdditiveButterfly a c (q0 v) (q1 v)).2)) := by
  funext k
  induction k using Fin.addCases with
  | left k =>
      rw [Fin.append_left]
      let p := finProdFinEquiv.symm k
      have hp : finProdFinEquiv (p.1, p.2) = k := by
        exact Equiv.apply_symm_apply finProdFinEquiv k
      rw [← hp]
      simpa [additiveEncodedFieldBlock, p] using
        (additiveButterflyLayerSharedCircuit_eval_lower
          enc hinj hadd hcard a c q0 q1 p.1 p.2)
  | right k =>
      rw [Fin.append_right]
      let p := finProdFinEquiv.symm k
      have hp : finProdFinEquiv (p.1, p.2) = k := by
        exact Equiv.apply_symm_apply finProdFinEquiv k
      rw [← hp]
      simpa [additiveEncodedFieldBlock, p] using
        (additiveButterflyLayerSharedCircuit_eval_upper
          enc hinj hadd hcard a c q0 q1 p.1 p.2)

/-- A layer of `n` butterflies costs at most `n * (2b)^2` shared gates. -/
theorem additiveButterflyLayerSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    (additiveButterflyLayerSharedCircuit (n := n) enc hinj hcard a c).size ≤
      n * ((b + b) * (b + b)) := by
  rw [additiveButterflyLayerSharedCircuit, compose_size,
    wireCircuit_size, Nat.add_zero]
  exact parallelFixedOutput_size_le _ _ (fun v =>
    additiveButterflyAtCircuit_size_le enc hinj hcard a c v)

end

end
end PCP.BGHSV05
