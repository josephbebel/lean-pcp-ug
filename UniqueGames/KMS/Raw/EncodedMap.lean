import UniqueGames.KMS.Raw.Physical.UniversalInput
import UniqueGames.KMS.Encoding.Source
import UniqueGames.KMS.SourceCheck.Materialization
import UniqueGames.KMS.Encoding.RelationWire

/-!
# The encoded Khot–Minzer–Safra reduction as a total map on Boolean lists

The reduction of Khot–Minzer–Safra (KMS) is implemented by a machine that does not depend on the
source dimensions, so it must compute a total function on arbitrary Boolean input.  This file
defines that function, `rawEncodedKMSOutput`: the input is decoded in the self-delimiting format
(`rawSourceThinDecodeInput`), an input that does not decode, or whose source word does not have
length `m * (n + 1)`, is sent to the empty list, and a valid input is sent to the fixed-width
encoding of the canonical relation table of the reduction.
`rawEncodedKMSOutput_rawSourceThinInputWord` computes it on encoded sources.  The file says
nothing about running time.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding

noncomputable section

/-- The encoded KMS output map at fixed parameters `ell`, `k`.  Inputs that do not decode to two
self-delimiting dimensions followed by exactly `m * (n + 1)` source bits produce the empty list. -/
def rawEncodedKMSOutput {ell k : ℕ} (input : List Bool) : List Bool :=
  match rawSourceThinDecodeInput input with
  | none => []
  | some (n, m, source) =>
      if _ : source.length = m * (n + 1) then
        let bits := rawSourceBitsOfList n m source
        let table := rawCanonicalSourceRelationTableOutputTable
          (ell := ell) (k := k) bits
        List.ofFn (fixedWidthRelationTableWire table)
      else []

/-- An exactly sized decoded source list is recovered by its fixed-width bit view. -/
theorem rawSourceBitsOfList_toList {n m : ℕ} (source : List Bool)
    (hsource : source.length = m * (n + 1)) :
    List.ofFn (rawSourceBitsOfList n m source) = source := by
  apply List.ext_getElem
  · simp [hsource]
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    dsimp [rawSourceBitsOfList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    rfl

/-- On the encoding `rawSourceThinInputWord bits` of a source, the map outputs the fixed-width
encoding of the canonical relation table of `bits`.  This is the output equation needed for a
`TM.ComputesInTime` statement about the map. -/
theorem rawEncodedKMSOutput_rawSourceThinInputWord
    {n m ell k : ℕ}
    (bits : SourceBitString n m) :
    rawEncodedKMSOutput (ell := ell) (k := k) (rawSourceThinInputWord bits) =
      List.ofFn (fixedWidthRelationTableWire
        (rawCanonicalSourceRelationTableOutputTable
          (ell := ell) (k := k) bits)) := by
  unfold rawEncodedKMSOutput
  rw [rawSourceThinInputWord_decodeInput]
  have hlength : (List.ofFn bits).length = m * (n + 1) := by simp
  simp [hlength]
  rw [rawSourceBitsOfList_ofFn]

end
end ComputationalEncoding
end UniqueGames.KMS
