import UniqueGames.KMS.Raw.EncodedMap
import UniqueGames.KMS.Raw.Transport.CanonicalWords

/-!
# UniqueGames.KMS: source-valid encoded output envelope

The public encoded map emits the fixed-width table built by the proof-free slot carrier.  This
leaf transports its source-valid table cardinality to the already-proved direct evaluator work
bound, and then lifts the result to the literal output wire.  The bound is an output envelope for
the downstream transducer; it is not used as a replacement for the branch-sensitive runtime count.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- On a source passing all three physical checks, the public fixed-width table has no more rows
than the direct relation-table evaluator's source-independent work majorant. -/
theorem rawCanonicalSourceRelationTableOutputTable_card_le_work
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (hcard : rawSourceRowsCardMachineValid? source = true)
    (hthin : rawSourceThinPhysical? source = true)
    (hdegree : rawSourceDegreePhysical? source = true) :
    (rawCanonicalSourceRelationTableOutputTable
      (ell := ell) (k := k) source).card ≤
      rawDirectRelationTableMachineWorkAt ell k m := by
  let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcard
  let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthin
  let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegree
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let hcard' : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
    ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
  let hthin' : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
    ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
  let hdegree' : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
    ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard' hthin' hdegree'
  let hI : I.m = m := by
    change (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard' hthin' hdegree').m = m
    rfl
  let fixedTable := rawCanonicalSourceRelationTableOutputTable
    (ell := ell) (k := k) source
  have hdirect := rawCanonicalWordFromAtFinsetImage_rawBitsDirect_eq_some
    (n := n) (m := m) (ell := ell) (k := k) source hell hcard hthin hdegree
  have hresult :
      rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical
          n m ell k source =
        some ⟨I, rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I hI
          fixedTable⟩ := by
    rw [rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_eq_direct]
    simpa [I, hI, fixedTable, rawCanonicalSourceRelationTableOutputTable] using hdirect
  have hcardImage :
      (rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I hI
        fixedTable).card ≤ rawDirectRelationTableMachineWorkAt ell k m :=
    rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_card_le_work
      (ell := ell) (k := k) hell source hresult
  have himage : (rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I hI
      fixedTable).card = fixedTable.card := by
    unfold rawCanonicalWordFromAtFinsetImage
    rw [Finset.card_image_of_injective]
    exact rawCanonicalWordFromAt_injective I hI
  simpa [fixedTable, himage] using hcardImage

/-- The valid-source canonical wire has exactly one fixed-width block per table row. -/
theorem rawEncodedKMSOutput_rawSourceThinInputWord_length_eq_table_card_mul_width
    {n m ell k : ℕ} (hell : 1 ≤ ell) (bits : SourceBitString n m) :
    (rawEncodedKMSOutput (ell := ell) (k := k)
      (rawSourceThinInputWord bits)).length =
      (rawCanonicalSourceRelationTableOutputTable
        (ell := ell) (k := k) bits).card *
        localCharacteristicBLCOrderedPairBitWidthAt ell k m := by
  rw [rawEncodedKMSOutput_rawSourceThinInputWord bits]
  simp only [List.length_ofFn]
  exact (fixedWidthRelationTableWire_length
    (rawCanonicalSourceRelationTableOutputTable
      (ell := ell) (k := k) bits)).symm

/-- On a valid encoded source wire, the emitted relation-table wire is bounded by the direct
relation-table work majorant times its fixed word width. -/
theorem rawEncodedKMSOutput_sourceValid_length_le_work_width
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m)
    (hcard : rawSourceRowsCardMachineValid? bits = true)
    (hthin : rawSourceThinPhysical? bits = true)
    (hdegree : rawSourceDegreePhysical? bits = true) :
    (rawEncodedKMSOutput (ell := ell) (k := k)
      (rawSourceThinInputWord bits)).length ≤
      rawDirectRelationTableMachineWorkAt ell k m *
        localCharacteristicBLCOrderedPairBitWidthAt ell k m := by
  let table := rawCanonicalSourceRelationTableOutputTable
    (ell := ell) (k := k) bits
  have hcardTable := rawCanonicalSourceRelationTableOutputTable_card_le_work
    (k := k) hell bits hcard hthin hdegree
  rw [rawEncodedKMSOutput_rawSourceThinInputWord_length_eq_table_card_mul_width hell bits]
  change table.card * localCharacteristicBLCOrderedPairBitWidthAt ell k m ≤ _
  exact fixedWidthRelationTableWire_length_le table hcardTable

/-- On a valid source wire, the public encoded output has an explicit polynomial length envelope.
This is the output-size bound consumed by the downstream fixed-control output-emission phase. -/
theorem rawEncodedKMSOutput_sourceValid_length_le_poly_bound
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m)
    (hm : 2 ≤ m)
    (hcard : rawSourceRowsCardMachineValid? bits = true)
    (hthin : rawSourceThinPhysical? bits = true)
    (hdegree : rawSourceDegreePhysical? bits = true) :
    (rawEncodedKMSOutput (ell := ell) (k := k)
      (rawSourceThinInputWord bits)).length ≤
      rawDirectRelationTableMachineWorkPolyBoundAt ell k *
        (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m ^ (4 * k + 6) := by
  have hlen := rawEncodedKMSOutput_sourceValid_length_le_work_width
    (k := k) hell bits hcard hthin hdegree
  have hwork := rawDirectRelationTableMachineWorkAt_le_polyBound
    (ell := ell) (k := k) hm
  have hm1 : 1 ≤ m := by omega
  have hA : 2 ^ (3 * k) ≤ 2 ^ (3 * k) * m := by
    calc
      2 ^ (3 * k) = 2 ^ (3 * k) * 1 := by simp
      _ ≤ 2 ^ (3 * k) * m := Nat.mul_le_mul_left _ hm1
  have hB : 2 ^ ell ≤ 2 ^ ell * m := by
    calc
      2 ^ ell = 2 ^ ell * 1 := by simp
      _ ≤ 2 ^ ell * m := Nat.mul_le_mul_left _ hm1
  have hinner : (m + 2 ^ (3 * k)) + 2 ^ ell ≤
      (m + 2 ^ (3 * k) * m) + 2 ^ ell * m := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl m) hA) hB
  have hwidth : localCharacteristicBLCOrderedPairBitWidthAt ell k m ≤
      (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m := by
    rw [localCharacteristicBLCOrderedPairBitWidthAt]
    calc
      2 * ((m + 2 ^ (3 * k)) + 2 ^ ell) ≤
          2 * ((m + 2 ^ (3 * k) * m) + 2 ^ ell * m) :=
        Nat.mul_le_mul_left _ hinner
      _ = (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m := by ring
  calc
    (rawEncodedKMSOutput (ell := ell) (k := k)
        (rawSourceThinInputWord bits)).length ≤
        rawDirectRelationTableMachineWorkAt ell k m *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m := hlen
    _ ≤ (rawDirectRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5)) *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m :=
      Nat.mul_le_mul_right _ hwork
    _ ≤ (rawDirectRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5)) *
          ((2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m) :=
      Nat.mul_le_mul_left _ hwidth
    _ = rawDirectRelationTableMachineWorkPolyBoundAt ell k *
          (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m ^ (4 * k + 6) := by
      rw [pow_succ]
      ring

end
end ComputationalEncoding
end UniqueGames.KMS
