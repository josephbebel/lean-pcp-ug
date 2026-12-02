import UniqueGames.KMS.Raw.Transport.EncodedMap
import UniqueGames.KMS.Raw.Transport.LocalRelation

/-!
# UniqueGames.KMS: decoding the deterministic raw output wire

Section 4 identifies each vertex's `2 ^ ell` eligible linear functions with a common color
alphabet but does not prescribe a canonical enumeration.  The executable reduction uses the
ordered raw color coordinates and emits a concatenation of fixed-width conflict words.  This leaf
proves that the physical list output can be decoded using only its length and the fixed word width,
and that the decoded table is exactly the raw relation table already transported to the paper's
semantic conflict relation.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding

/-- Decode a list-valued fixed-width wire.  A trailing partial word is ignored; outputs produced by
the UniqueGames.KMS evaluator have exact multiple-of-width length. -/
def rawFixedWidthWordsDecodeBits (w : ℕ) (bits : List Bool) :
    List (Fin w → Bool) :=
  fixedWidthWordsDecode (bits.length / w) w
    (fun q => bits.getD q.val false)

/-- The list-valued serializer and length-derived decoder recover exactly the input word set.
Duplicate words are removed by the serializer's prescribed terminal `dedup`. -/
theorem rawFixedWidthWordsDecodeBits_encode_toFinset
    {w : ℕ} (hw : 0 < w) (words : List (Fin w → Bool)) :
    (rawFixedWidthWordsDecodeBits w
      (List.ofFn (fixedWidthWordsEncode words.dedup))).toFinset =
        words.toFinset := by
  unfold rawFixedWidthWordsDecodeBits
  have hlength :
      (List.ofFn (fixedWidthWordsEncode words.dedup)).length / w =
        words.dedup.length := by
    simp [hw]
  rw [hlength]
  have hbits :
      (fun q : Fin (words.dedup.length * w) =>
        (List.ofFn (fixedWidthWordsEncode words.dedup)).getD q.val false) =
      fixedWidthWordsEncode words.dedup := by
    funext q
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  rw [hbits]
  exact fixedWidthWordsDecode_dedup_encode_toFinset words

/-- Decoding by the physical wire length recovers a relation table serialized by
`fixedWidthRelationTableWire`.  This is the length-accounting boundary used by the
canonical encoded output equation below. -/
theorem rawFixedWidthWordsDecodeBits_relationTableWire_decode
    {w : ℕ} (hw : 0 < w)
    (table : Finset (Fin w → Bool)) :
    (rawFixedWidthWordsDecodeBits w
      (List.ofFn (fixedWidthRelationTableWire table))).toFinset = table := by
  unfold rawFixedWidthWordsDecodeBits
  have hlength :
      (List.ofFn (fixedWidthRelationTableWire table)).length / w =
        table.toList.length := by
    rw [fixedWidthRelationTableWire]
    simp only [List.length_ofFn]
    rw [Finset.length_toList]
    exact Nat.mul_div_cancel table.card hw
  rw [hlength]
  change (fixedWidthWordsDecode table.toList.length w
      (fun q => (List.ofFn (fixedWidthRelationTableWire table)).getD q.val false)).toFinset = table
  have hbits :
      (fun q : Fin (table.toList.length * w) =>
        (List.ofFn (fixedWidthRelationTableWire table)).getD q.val false) =
      fixedWidthRelationTableWire table := by
    funext q
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hq : q.val < table.card * w := by
      simpa [Finset.length_toList] using q.isLt
    simp [hq]
  rw [hbits]
  exact fixedWidthRelationTableWire_decode table

/-- On every exactly encoded source, decoding the proof-free total output by its physical length
recovers the complete deterministic raw-coordinate relation table.  Promise failures are included:
both sides are empty in those branches. -/
theorem rawEncodedKMSRawOutputDirect_decode_toFinset
    {n m ell k : ℕ} (hell : 1 ≤ ell) (bits : SourceBitString n m) :
    (rawFixedWidthWordsDecodeBits
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
      (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell
        (rawSourceThinInputWord bits))).toFinset =
      rawEncodedKMSRawRelationTable (ell := ell) (k := k) hell bits := by
  rw [rawEncodedKMSRawOutputDirect_eq_rawEncodedKMSRawOutput]
  rw [rawEncodedKMSRawOutput_rawSourceThinInputWord_of_valid]
  have hwidth : 0 < 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell) := by
    positivity
  simpa [rawEncodedKMSRawRelationTable] using
    (rawFixedWidthWordsDecodeBits_encode_toFinset hwidth
      (rawEncodedKMSRawRelationWords (ell := ell) (k := k) hell bits))

/-- The canonical total output map has the paper-facing decoded relation table on every valid
source wire.  This theorem only decodes the already-defined canonical wire; it does not identify
the canonical coordinates with the separately executable raw-coordinate evaluator. -/
theorem rawEncodedKMSOutput_decode_toFinset
    {n m ell k : ℕ} (hell : 1 ≤ ell) (bits : SourceBitString n m) :
    (rawFixedWidthWordsDecodeBits
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
      (rawEncodedKMSOutput (ell := ell) (k := k)
        (rawSourceThinInputWord bits))).toFinset =
      rawCanonicalSourceRelationTableOutputTable
        (ell := ell) (k := k) bits := by
  rw [rawEncodedKMSOutput_rawSourceThinInputWord bits]
  have hw : 0 < localCharacteristicBLCOrderedPairBitWidthAt ell k m := by
    dsimp [localCharacteristicBLCOrderedPairBitWidthAt]
    positivity
  change (rawFixedWidthWordsDecodeBits
      (localCharacteristicBLCOrderedPairBitWidthAt ell k m)
      (List.ofFn (fixedWidthRelationTableWire
        (rawCanonicalSourceRelationTableOutputTable
          (ell := ell) (k := k) bits)))).toFinset =
      rawCanonicalSourceRelationTableOutputTable (ell := ell) (k := k) bits
  exact rawFixedWidthWordsDecodeBits_relationTableWire_decode hw
    (rawCanonicalSourceRelationTableOutputTable
      (ell := ell) (k := k) bits)

end ComputationalEncoding
end UniqueGames.KMS
