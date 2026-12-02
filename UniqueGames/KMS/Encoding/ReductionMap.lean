import UniqueGames.KMS.Raw.EncodedInput
import UniqueGames.KMS.Encoding.ReductionOutput
import UniqueGames.KMS.Encoding.CopySource
import UniqueGames.KMS.ExplicitGame.Basic
import UniqueGames.KMS.ExplicitGame.Data
import UniqueGames.KMS.ExplicitGame.RawData
import UniqueGames.KMS.Transitive.Encoding
import UniqueGames.KMS.Transitive.EncodingLength
import UniqueGames.KMS.Encoding.FrontierEdgeTable
import UniqueGames.KMS.Encoding.FrontierCopySource

/-!
# KMS: self-delimiting source wire and the encoded reduction map

This file fixes the bit representation of the bundled regular `3`-Lin source instance used as
the input of the polynomial-time reduction.  The source wire records the two dimensions and every
row-major source bit.  Its decoder checks the exact source length and the three source promises
before returning a `BundledThreeLin`, and rejects malformed wires.  Two total output maps are
defined on arbitrary Boolean input: `kmsEncodedReductionMap`, which applies the semantic
copied-source reduction, and `explicitKmsEncodedReductionMap`, which writes the explicitly indexed
catalogue game.  Both output a trivial game on inputs that do not decode.

No machine is constructed here.  The equations of this file on encoded sources are what the
`Complexity.FP` membership proof `explicitKmsEncodedReductionMap_mem_FP` uses, and
`gapReducesPoly_of_explicitKmsEncodedReductionMap_mem_FP` turns that membership into a
polynomial-time gap reduction.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open ExecutableCandidateEnumeration
open ExecutableExplicitGame
open OuterPoints
open Reduction

noncomputable section

/-- The total semantic KMS output map on arbitrary Boolean input. -/
def kmsEncodedReductionMap
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) : List Bool :=
  match rawSourceThinDecodeInput input with
  | some (n, m, source) =>
      if _hlength : source.length = m * (n + 1) then
        match decodeBundledThreeLin? (rawSourceBitsOfList n m source) with
        | some I => kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I
        | none => TransitiveGame.encode trivialBundledGame
      else TransitiveGame.encode trivialBundledGame
  | none => TransitiveGame.encode trivialBundledGame

/-- On every encoded source, the total map selects the copied semantic reduction output. -/
theorem kmsEncodedReductionMap_on_source
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    kmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) hell
      (bundledThreeLinInputWire I) =
      kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I := by
  unfold kmsEncodedReductionMap bundledThreeLinInputWire
  rw [rawSourceThinInputWord_decodeInput]
  simp only
  have hlength : (List.ofFn (ExecutableSourceEncoding.encodeBundledThreeLinBits I)).length =
      I.m * (I.n + 1) := by simp
  split
  · next h =>
      rw [rawSourceBitsOfList_ofFn]
      rw [decodeBundledThreeLin?_encode]
  · next h =>
      exact (h hlength).elim

/-- `kmsEncodedReductionMap_on_source`, with the output written as `transitiveGameEncoding.encode`
of the copied-source reduction `Reduction.kmsMap_of_copyCount`. -/
theorem kmsEncodedReductionMap_on_source_eq_encode
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    kmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) hell
      (bundledThreeLinInputWire I) =
      transitiveGameEncoding.encode (Reduction.kmsMap_of_copyCount m₀ ell k hell I) := by
  rw [kmsEncodedReductionMap_on_source]
  exact kmsMapOfCopyCountEncoding_eq_encode hell I

/-! ## The explicit catalogue-game output -/

/- The serializer below takes no proofs as input, so it is defined outside the
`noncomputable section` and remains available to code generation. -/
end

/-- The total output map of the reduction to the explicitly indexed catalogue game, on arbitrary
Boolean input.

A decoded source is copied `max k m₀` times into a row-major table, whose local promises are
proved once and for all by `disjointCopySourceTable_promises`.  On malformed input the map emits
the same trivial fallback game as `kmsEncodedReductionMap`.  The vertex numbering of the output is
the catalogue order of the data, not a chosen enumeration of a `Fintype`. -/
def explicitKmsEncodedReductionMap
    {m₀ ell k : ℕ} (input : List Bool) : List Bool :=
  let r : ℕ := max k m₀
  match bundledThreeLinInputDecode input with
  | some I =>
      rawCanonicalDataEncoding (ell := ell) (k := k)
        (disjointCopySourceTable r I)
  | none => TransitiveGame.encode trivialBundledGame

/-- On every encoded source, the explicit output map is the exact nested encoding of its
row-major copied catalogue game. -/
theorem explicitKmsEncodedReductionMap_on_source_eq_encode
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k)
      (bundledThreeLinInputWire I) =
      transitiveGameEncoding.encode
        (canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
          (disjointCopySourceTable (max k m₀) I)
          (disjointCopySourceTable_promises (max k m₀) I).1
          (disjointCopySourceTable_promises (max k m₀) I).2.1
          (disjointCopySourceTable_promises (max k m₀) I).2.2 hell) := by
  unfold explicitKmsEncodedReductionMap
  rw [bundledThreeLinInputDecode_encode]
  simp only
  rw [rawCanonicalDataEncoding_eq_directEncoding (ell := ell) (k := k)
    (disjointCopySourceTable (max k m₀) I)
      (disjointCopySourceTable_promises (max k m₀) I).1
      (disjointCopySourceTable_promises (max k m₀) I).2.1
      (disjointCopySourceTable_promises (max k m₀) I).2.2 hell]
  exact canonicalCatalogueDirectEncoding_eq_encode
    (disjointCopySourceTable (max k m₀) I)
      (disjointCopySourceTable_promises (max k m₀) I).1
      (disjointCopySourceTable_promises (max k m₀) I).2.1
      (disjointCopySourceTable_promises (max k m₀) I).2.2 hell

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Run the explicit reduction with the CSLib Frontier parser, copier and catalogue writer. -/
def frontierKmsEncodedReductionMap (m₀ ell k : ℕ) (input : List Bool) : List Bool :=
  let checked := frontierCheckedSource input
  let r := max k m₀
  let p := checked.2
  if checked.1 then frontierGameEncoding ell k (r * p.1, r * p.2.1, frontierCopiedSource r p)
  else TransitiveGame.encode trivialBundledGame

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierKmsEncodedReductionMap_computableInPolyTime (m₀ ell k : ℕ) :
    ComputableInPolyTime (frontierKmsEncodedReductionMap m₀ ell k) encBits encBits := by
  let r := max k m₀
  have h := frontierCheckedSource_computableInPolyTime
  have hp := h.snd'
  have hc := (frontierCopiedSource_computableInPolyTime r).comp hp
  have hn := unary_mul' (const r) hp.fst'
  have hm := unary_mul' (const r) hp.snd'.fst'
  exact h.fst'.ite ((frontierGameEncoding_computableInPolyTime ell k).comp
    (hn.prod (hm.prod hc))) (const (TransitiveGame.encode trivialBundledGame))

theorem frontierKmsEncodedReductionMap_on_source (m₀ ell k : ℕ) (I : BundledThreeLin) :
    frontierKmsEncodedReductionMap m₀ ell k (bundledThreeLinInputWire I) =
      explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k)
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
  unfold frontierKmsEncodedReductionMap explicitKmsEncodedReductionMap
  change (if (frontierCheckedSource input).1 then _ else _) = _
  rw [ite_eq_left hv, bundledThreeLinInputDecode_encode]
  change frontierGameEncoding ell k _ = _
  have hc : (frontierCheckedSource input).2 = (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) := hp
  rw [hc, frontierCopiedSource_eq_encode, frontierGameEncoding_eq_raw,
    rawSourceBitsOfList_ofFn, sourceTableDecode_encode]

theorem frontierKmsEncodedReductionMap_on_malformed (m₀ ell k : ℕ) (input : List Bool)
    (h : bundledThreeLinInputDecode input = none) :
    frontierKmsEncodedReductionMap m₀ ell k input =
      explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) input := by
  have hv : ¬ (frontierCheckedSource input).1 = true := by
    rw [frontierCheckedSource_valid_iff, h]
    decide
  simp [frontierKmsEncodedReductionMap, explicitKmsEncodedReductionMap, hv, h]

/-! ## Explicit target wire size

The direct catalogue has the same vertex cardinality as the semantic global-block vertex type.
The fixed-parameter bound on that cardinality therefore bounds the complete ordered edge table
written by `TransitiveGame.encode`.  The results of this section bound output length only. -/

/-- On an encoded source, the output of `explicitKmsEncodedReductionMap` has length at most
`kmsTargetEncodingLengthBound m₀ ell k I.m`. -/
theorem explicitKmsEncodedReductionMap_on_source_length_le
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    (explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k)
      (bundledThreeLinInputWire I)).length ≤
      kmsTargetEncodingLengthBound m₀ ell k I.m := by
  rw [explicitKmsEncodedReductionMap_on_source_eq_encode hell I]
  let r : ℕ := max k m₀
  let T := disjointCopySourceTable r I
  let hp := disjointCopySourceTable_promises r I
  let J := sourceTableToBundled T hp.1 hp.2.1 hp.2.2
  let G := canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T hp.1 hp.2.1 hp.2.2 hell
  have hJm : J.m = r * I.m := by
    rfl
  have hGcard : G.vertexCard = Fintype.card (GlobalBlockVertex J.inst ell k) := by
    dsimp [G, canonicalCatalogueDirectBundledGame]
    exact rawCandidateCanonicalCodeCatalogue_length_eq T hp.1 hp.2.1 hp.2.2
  have hV : G.vertexCard ≤ kmsGameSizeBound m₀ ell k I.m := by
    rw [hGcard]
    have hpow := globalBlockVertex_card_le_pow (inst := J.inst) (ell := ell) (k := k)
    simp only [Fintype.card_fin] at hpow
    have hmul : r * I.m ≤ r * (I.m + 1) :=
      Nat.mul_le_mul_left r (Nat.le_succ _)
    have hpow' : Fintype.card (GlobalBlockVertex J.inst ell k) ≤
        (r * I.m) ^ k * Grassmann.grCard (2 * k) ell := by
      calc
        Fintype.card (GlobalBlockVertex J.inst ell k) ≤
            J.m ^ k * Grassmann.grCard (2 * k) ell := hpow
        _ = (r * I.m) ^ k * Grassmann.grCard (2 * k) ell := by
          rw [hJm]
    have hpow'' : (r * I.m) ^ k * Grassmann.grCard (2 * k) ell ≤
        (r * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmul k)
    calc
      Fintype.card (GlobalBlockVertex J.inst ell k) ≤
          (r * I.m) ^ k * Grassmann.grCard (2 * k) ell := hpow'
      _ ≤ (r * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell := hpow''
      _ ≤ 1 + (r * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell := by omega
      _ = kmsGameSizeBound m₀ ell k I.m := by
        simp [kmsGameSizeBound, r]
  have henc := TransitiveGame.encode_length_le G
  rw [show G.alphabetCard = 2 ^ ell by rfl,
    show G.quotientCard = 2 ^ (ell - 1) by rfl] at henc
  dsimp [kmsTargetEncodingLengthBound]
  have hVsq : G.vertexCard * G.vertexCard ≤
      kmsGameSizeBound m₀ ell k I.m * kmsGameSizeBound m₀ ell k I.m :=
    Nat.mul_le_mul hV hV
  have hquad : G.vertexCard * G.vertexCard *
      (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) ≤
      kmsGameSizeBound m₀ ell k I.m * kmsGameSizeBound m₀ ell k I.m *
        (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) :=
    Nat.mul_le_mul_right _ hVsq
  calc
    (TransitiveGame.encode G).length ≤
        2 * G.vertexCard + 2 * (2 ^ ell) + 2 * (2 ^ (ell - 1)) +
          (G.vertexCard * G.vertexCard) *
            (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) + 6 := henc
    _ ≤ 2 * kmsGameSizeBound m₀ ell k I.m + 2 * (2 ^ ell) +
          2 * (2 ^ (ell - 1)) +
          (kmsGameSizeBound m₀ ell k I.m * kmsGameSizeBound m₀ ell k I.m) *
            (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) + 6 := by
      omega
    _ = kmsTargetEncodingLengthBound m₀ ell k I.m := by
      unfold kmsTargetEncodingLengthBound
      rw [pow_two]

/-- The output-length bound of `explicitKmsEncodedReductionMap_on_source_length_le`, stated for the
proof-free data serializer `canonicalCatalogueDirectDataEncoding` applied to the copied source.
This form applies when a total evaluator has already decoded its input to a bundled source. -/

theorem canonicalCatalogueDirectDataEncoding_length_le
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    (canonicalCatalogueDirectDataEncoding (ell := ell) (k := k)
      (disjointCopySourceTable (max k m₀) I)
      (disjointCopySourceTable_promises (max k m₀) I).1
      (disjointCopySourceTable_promises (max k m₀) I).2.1
      (disjointCopySourceTable_promises (max k m₀) I).2.2).length ≤
      kmsTargetEncodingLengthBound m₀ ell k I.m := by
  have h := explicitKmsEncodedReductionMap_on_source_length_le
    (m₀ := m₀) (ell := ell) (k := k) hell I
  unfold explicitKmsEncodedReductionMap at h
  rw [bundledThreeLinInputDecode_encode] at h
  have hdata := rawCanonicalDataEncoding_eq_dataEncoding (ell := ell) (k := k)
    (disjointCopySourceTable (max k m₀) I)
    (disjointCopySourceTable_promises (max k m₀) I).1
    (disjointCopySourceTable_promises (max k m₀) I).2.1
    (disjointCopySourceTable_promises (max k m₀) I).2.2
  change (rawCanonicalDataEncoding (ell := ell) (k := k)
    (disjointCopySourceTable (max k m₀) I)).length ≤ _ at h
  rw [hdata] at h
  exact h

/-! ## The polynomial-time gap reduction -/

/-- The game emitted by `explicitKmsEncodedReductionMap` on the encoding of `I`: the direct
catalogue game of the `max k m₀`-fold disjoint copy of `I`. -/
noncomputable def explicitKmsTargetGame
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    TransitiveGame.BundledGame :=
  let hp := disjointCopySourceTable_promises (max k m₀) I
  canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
    (disjointCopySourceTable (max k m₀) I)
    hp.1 hp.2.1 hp.2.2 hell


end ComputationalEncoding
end UniqueGames.KMS
