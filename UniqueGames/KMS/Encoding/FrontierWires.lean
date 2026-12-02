import UniqueGames.KMS.Encoding.FrontierVariableCopy
import UniqueGames.KMS.Encoding.SourceCanonical
import UniqueGames.KMS.Encoding.VariableMajorWire

/-! Frontier computability of the exact KMS wire in both variable orders. -/

namespace UniqueGames.KMS.ComputationalEncoding

open UniqueGames.DKKMS ExecutableSourceEncoding ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Run the checked source parser, variable-major copy, and catalogue writer. -/
def frontierKmsVariableMajorMap (m₀ ell k : ℕ) (input : List Bool) : List Bool :=
  let checked := frontierCheckedSource input
  let r := max k m₀
  let p := checked.2
  if checked.1 then frontierGameEncoding ell k (p.1 * r, r * p.2.1, frontierVariableMajorSource r p)
  else TransitiveGame.encode trivialBundledGame

theorem frontierKmsVariableMajorMap_computableInPolyTime (m₀ ell k : ℕ) :
    ComputableInPolyTime (frontierKmsVariableMajorMap m₀ ell k) encBits encBits := by
  let r := max k m₀
  have h := frontierCheckedSource_computableInPolyTime
  have hp := h.snd'
  have hc := (frontierVariableMajorSource_computableInPolyTime r).comp hp
  have hn := unary_mul' hp.fst' (const r)
  have hm := unary_mul' (const r) hp.snd'.fst'
  exact h.fst'.ite ((frontierGameEncoding_computableInPolyTime ell k).comp
    (hn.prod (hm.prod hc))) (const (TransitiveGame.encode trivialBundledGame))

theorem frontierKmsVariableMajorMap_on_source (m₀ ell k : ℕ) (I : BundledThreeLin) :
    frontierKmsVariableMajorMap m₀ ell k (bundledThreeLinInputWire I) =
      explicitKmsEncodedReductionMapVariableMajor (m₀ := m₀) (ell := ell) (k := k)
        (bundledThreeLinInputWire I) := by
  let input := bundledThreeLinInputWire I
  have hv : (frontierCheckedSource input).1 = true :=
    (frontierCheckedSource_valid_iff input).2 (by simp [input, bundledThreeLinInputDecode_encode])
  have hp : (frontierSourceParse input).2 =
      (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) := by
    have h := rawSourceThinInputWord_decodeInput (encodeBundledThreeLinBits I)
    change rawSourceThinDecodeInput input = some _ at h
    rw [rawSourceThinDecodeInput_eq_frontier] at h
    split at h <;> simp_all
  unfold frontierKmsVariableMajorMap explicitKmsEncodedReductionMapVariableMajor
  change (if (frontierCheckedSource input).1 then _ else _) = _
  rw [ite_eq_left hv, bundledThreeLinInputDecode_encode]
  have hc : (frontierCheckedSource input).2 = (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) := hp
  rw [hc, frontierVariableMajorSource_eq_encode, frontierGameEncoding_eq_raw,
    rawSourceBitsOfList_ofFn, sourceTableDecode_encode]
  exact rawCanonicalDataEncoding_eq_dataEncoding _
    (disjointCopySourceTableVariableMajor_promises (max k m₀) I).1
    (disjointCopySourceTableVariableMajor_promises (max k m₀) I).2.1
    (disjointCopySourceTableVariableMajor_promises (max k m₀) I).2.2

/-- The Frontier machine agrees on the entire bit-string domain. Successful
inputs have a canonical encoding and failed inputs take the same fallback. -/
theorem frontierKmsVariableMajorMap_eq_wire (m₀ ell k : ℕ) (input : List Bool) :
    frontierKmsVariableMajorMap m₀ ell k input =
      explicitKmsEncodedReductionMapVariableMajor (m₀ := m₀) (ell := ell) (k := k) input := by
  cases h : bundledThreeLinInputDecode input with
  | none =>
    have hv : ¬ (frontierCheckedSource input).1 = true := by
      rw [frontierCheckedSource_valid_iff, h]
      decide
    simp [frontierKmsVariableMajorMap, explicitKmsEncodedReductionMapVariableMajor, hv, h]
  | some I =>
    rw [bundledThreeLinInputDecode_eq_some_iff.mp h]
    exact frontierKmsVariableMajorMap_on_source m₀ ell k I

theorem explicitKmsEncodedReductionMapVariableMajor_computableInPolyTime (m₀ ell k : ℕ) :
    ComputableInPolyTime
      (explicitKmsEncodedReductionMapVariableMajor (m₀ := m₀) (ell := ell) (k := k))
      encBits encBits :=
  (frontierKmsVariableMajorMap_computableInPolyTime m₀ ell k).of_enc_eq
    fun input => (frontierKmsVariableMajorMap_eq_wire m₀ ell k input).symm

/-- The row-major Frontier encoder also agrees with its exact wire on
arbitrary input, with the same fallback on parsing failure. -/
theorem frontierKmsEncodedReductionMap_eq_explicit (m₀ ell k : ℕ) (input : List Bool) :
    frontierKmsEncodedReductionMap m₀ ell k input =
      explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) input := by
  cases h : bundledThreeLinInputDecode input with
  | none => exact frontierKmsEncodedReductionMap_on_malformed m₀ ell k input h
  | some I =>
    rw [bundledThreeLinInputDecode_eq_some_iff.mp h]
    exact frontierKmsEncodedReductionMap_on_source m₀ ell k I

theorem explicitKmsEncodedReductionMap_computableInPolyTime (m₀ ell k : ℕ) :
    ComputableInPolyTime
      (explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k))
      encBits encBits :=
  (frontierKmsEncodedReductionMap_computableInPolyTime m₀ ell k).of_enc_eq
    fun input => (frontierKmsEncodedReductionMap_eq_explicit m₀ ell k input).symm

end UniqueGames.KMS.ComputationalEncoding
