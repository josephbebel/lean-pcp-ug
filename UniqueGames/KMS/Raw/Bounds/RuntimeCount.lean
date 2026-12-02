import UniqueGames.KMS.Raw.Transport.DecodedOutput
import UniqueGames.KMS.Raw.Bounds.EncodedLength
import UniqueGames.KMS.Raw.Transport.TransitionCount

/-!
# UniqueGames.KMS: polynomial aggregate time for the encoded runtime

The paper states that the Section 4 construction is a polynomial-time reduction.  This leaf
records the corresponding branch-sensitive transition budget for the validated encoded runtime.
It does not introduce a second machine model: the exact runtime and its physical phase count are
already the executable boundaries consumed here.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- The number of operational transitions used by the encoded evaluator on a successfully decoded
source wire.  Malformed inputs and source-length failures use the empty evaluator branch and have
zero transitions in this accounting. -/
def rawEncodedKMSRuntimeTransitionCount {ell k : ℕ} (hell : 1 ≤ ell)
    (input : List Bool) : ℕ :=
  match rawSourceThinDecodeInput input with
  | none => 0
  | some (n, m, source) =>
      if _hlength : source.length = m * (n + 1) then
        let bits := rawSourceBitsOfList n m source
        (rawSourceThinInputWord bits).length + 1 +
          rawPhysicalSourceRelationTableOutputTransitionCount
            (ell := ell) (k := k) bits
      else 0

/-- The expanded phase majorant used for the encoded runtime.  Its nested shape follows the
cardinality, thinness, degree, candidate-slot, and fixed-width emission phases in their execution
order. -/
def rawEncodedKMSRuntimeExpandedPhaseCount {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m) : ℕ :=
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) (Raw.sourceTableDecode bits)
  let table := rawCanonicalSourceRelationTableOutputTable
    (ell := ell) (k := k) bits
  let emitSteps := table.toList.length *
    localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1
  let slotSteps := slots.length + 1 + (1 + emitSteps)
  let canonicalSteps := slotSteps + 1
  let degreeSteps := (Raw.finList n).length + 1 + (1 + canonicalSteps)
  let thinSteps := (rawSourceThinIndexPairs m).length + 1 + (1 + degreeSteps)
  (rawSourceRowsTapeWord bits).length + 1 + (1 + thinSteps)

/-- A fixed-parameter polynomial envelope for the aggregate encoded-runtime transition count.
The argument is a natural-number size parameter; the input-length theorem below instantiates it
with the actual encoded input length. -/
def rawEncodedKMSRuntimePolynomialBound (ell k N : ℕ) : ℕ :=
  30 * N ^ 2 +
    (rawCandidatePairSlotMachineWorkPolyBoundAt ell k + 1) * N ^ (2 * k + 3) +
    (rawDirectRelationTableMachineWorkPolyBoundAt ell k *
      (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) + 1) * N ^ (4 * k + 6)

/-- On a valid decoded source, the encoded runtime count unfolds to its input-load count followed
by the branch-sensitive physical runtime count. -/
theorem rawEncodedKMSRuntimeTransitionCount_eq_valid
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hlength : source.length = m * (n + 1)) :
    rawEncodedKMSRuntimeTransitionCount (k := k) hell input =
      (rawSourceThinInputWord (rawSourceBitsOfList n m source)).length + 1 +
        rawPhysicalSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) (rawSourceBitsOfList n m source) := by
  simp [rawEncodedKMSRuntimeTransitionCount, hdecode, hlength]

/-- The encoded runtime count is bounded by the exact expanded phase majorant. -/
theorem rawEncodedKMSRuntimeTransitionCount_le_expanded
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hlength : source.length = m * (n + 1)) :
    rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
      (rawSourceThinInputWord (rawSourceBitsOfList n m source)).length + 1 +
        rawEncodedKMSRuntimeExpandedPhaseCount
          (k := k) hell (rawSourceBitsOfList n m source) := by
  rw [rawEncodedKMSRuntimeTransitionCount_eq_valid hell input hdecode hlength]
  simpa [rawEncodedKMSRuntimeExpandedPhaseCount] using
    (Nat.add_le_add_left
      (rawPhysicalSourceRelationTableOutputTransitionCount_le_expanded_phase_count
        (k := k) hell (rawSourceBitsOfList n m source))
      ((rawSourceThinInputWord (rawSourceBitsOfList n m source)).length + 1))

/-- The canonical encoded output has the polynomial envelope on correctly decoded inputs
with `2 ≤ m`.

The source-length guard is part of the total map: malformed payload lengths emit `[]`.  On an
exactly sized payload, the three physical source checks either give the existing valid-source
wire bound or, by the runtime's source-buffer preservation theorem, an empty canonical table. -/
theorem rawEncodedKMSOutput_length_le_poly_bound_of_decoded
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hm : 2 ≤ m) :
    (rawEncodedKMSOutput (ell := ell) (k := k) input).length ≤
      rawDirectRelationTableMachineWorkPolyBoundAt ell k *
        (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m ^ (4 * k + 6) := by
  unfold rawEncodedKMSOutput
  rw [hdecode]
  dsimp
  by_cases hlength : source.length = m * (n + 1)
  · simp only [hlength, ↓reduceIte]
    let bits := rawSourceBitsOfList n m source
    let table := rawCanonicalSourceRelationTableOutputTable
      (ell := ell) (k := k) bits
    change (List.ofFn (fixedWidthRelationTableWire table)).length ≤ _
    by_cases hcard : rawSourceRowsCardMachineValid? bits = true
    · by_cases hthin : rawSourceThinPhysical? bits = true
      · by_cases hdegree : rawSourceDegreePhysical? bits = true
        · have hlen := rawEncodedKMSOutput_sourceValid_length_le_poly_bound
              (k := k) hell bits hm hcard hthin hdegree
          have heq := rawEncodedKMSOutput_rawSourceThinInputWord (ell := ell) (k := k) bits
          dsimp [table] at heq ⊢
          rw [← heq]
          exact hlen
        · have htable := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
              (n := n) (m := m) (ell := ell) (k := k) hell bits
              (Or.inr (Or.inr hdegree))
          simp [table, htable]
      · have htable := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
            (n := n) (m := m) (ell := ell) (k := k) hell bits
            (Or.inr (Or.inl hthin))
        simp [table, htable]
    · have htable := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
          (n := n) (m := m) (ell := ell) (k := k) hell bits (Or.inl hcard)
      simp [table, htable]
  · simp [hlength]

/-- The same total output envelope expressed in the actual encoded input length. -/
theorem rawEncodedKMSOutput_length_le_poly_bound_in_input_length
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hm : 2 ≤ m) :
    (rawEncodedKMSOutput (ell := ell) (k := k) input).length ≤
      rawDirectRelationTableMachineWorkPolyBoundAt ell k *
        (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * input.length ^ (4 * k + 6) := by
  have hout := rawEncodedKMSOutput_length_le_poly_bound_of_decoded
    (k := k) hell input hdecode hm
  have hmInput : m ≤ input.length := by
    rw [rawSourceThinDecodeInput_success_length hdecode]
    omega
  have hpowOutput : m ^ (4 * k + 6) ≤ input.length ^ (4 * k + 6) := by
    exact Nat.pow_le_pow_left hmInput _
  calc
    (rawEncodedKMSOutput (ell := ell) (k := k) input).length ≤
        rawDirectRelationTableMachineWorkPolyBoundAt ell k *
          (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m ^ (4 * k + 6) := hout
    _ ≤ rawDirectRelationTableMachineWorkPolyBoundAt ell k *
          (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * input.length ^ (4 * k + 6) :=
      Nat.mul_le_mul_left _ hpowOutput

/-- The expanded encoded-runtime count is polynomial in the equation count for correctly
decoded, exactly sized sources with `n ≤ m` and `2 ≤ m`.
The regularity inequality `n ≤ m` controls the source-row and degree scans, while
the existing slot and output envelopes control the two higher-degree carriers.  On a failed
cardinality, thinness, or degree check the canonical relation table is empty, so the table-width
part of the same bound is discharged without assuming the source promises. -/
theorem rawEncodedKMSRuntimeTransitionCount_le_polynomial
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hlength : source.length = m * (n + 1))
    (hnm : n ≤ m) (hm : 2 ≤ m) :
    rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
      rawEncodedKMSRuntimePolynomialBound ell k m := by
  let bits := rawSourceBitsOfList n m source
  let T := Raw.sourceTableDecode bits
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) T
  let table := rawCanonicalSourceRelationTableOutputTable
    (ell := ell) (k := k) bits
  let width := localCharacteristicBLCOrderedPairBitWidthAt ell k m
  let D := 4 * k + 6
  have hcount := rawEncodedKMSRuntimeTransitionCount_le_expanded
    (k := k) hell input hdecode hlength
  have hword : (rawSourceThinInputWord bits).length = input.length := by
    rw [rawSourceThinDecodeInput_success_length hdecode]
    simp [bits, rawSourceThinInputWord, universalUnaryNat, universalEncodeWord,
      List.length_append, hlength]
    omega
  have hinput : (rawSourceThinInputWord bits).length + 1 ≤ 8 * m ^ 2 := by
    rw [hword, rawSourceThinDecodeInput_success_length hdecode]
    have hsource : m * (n + 1) ≤ 2 * m ^ 2 := by
      calc
        m * (n + 1) ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
        _ ≤ m * (2 * m) := Nat.mul_le_mul_left m (by omega)
        _ = 2 * m ^ 2 := by ring
    have hn1 : n + 1 ≤ 2 * m := by omega
    have hm2 : m ≤ m ^ 2 := by
      calc
        m = m * 1 := by simp
        _ ≤ m * m := Nat.mul_le_mul_left m (by omega)
        _ = m ^ 2 := by ring
    have hconst : 4 ≤ m ^ 2 := by nlinarith
    simp
    omega
  have hrows : (rawSourceRowsTapeWord bits).length + 1 ≤ 4 * m ^ 2 := by
    have hrows0 := rawSourceRowsTapeWord_length_le bits
    have hrowfactor : n + 2 ≤ 2 * m := by omega
    have hrows1 : m * (n + 2) ≤ 2 * m ^ 2 := by
      calc
        m * (n + 2) ≤ m * (2 * m) := Nat.mul_le_mul_left m hrowfactor
        _ = 2 * m ^ 2 := by ring
    have hconst : 2 ≤ 2 * m ^ 2 := by nlinarith
    omega
  have hpairs : (rawSourceThinIndexPairs m).length + 1 ≤ 2 * m ^ 2 := by
    rw [rawSourceThinIndexPairs_length]
    simp [pow_two]
    have hmprod : 1 ≤ m * m := by nlinarith
    omega
  have hnfin : (Raw.finList n).length + 1 ≤ 2 * m ^ 2 := by
    simp only [rawFinList_length]
    have hm2 : m ≤ m ^ 2 := by
      calc
        m = m * 1 := by simp
        _ ≤ m * m := Nat.mul_le_mul_left m (by omega)
        _ = m ^ 2 := by ring
    omega
  have hslots : slots.length + 1 ≤
      (rawCandidatePairSlotMachineWorkPolyBoundAt ell k + 1) *
        m ^ (2 * k + 3) := by
    have hscan := rawCandidatePairScanSlots_length_eq_work
      (ell := ell) (k := k) T
    have hslot := rawCandidatePairScanWork_le_slotMachineWork
      (ell := ell) (k := k) T
    have hslotAt := rawCandidatePairSlotMachineWork_le_at
      (ell := ell) (k := k) T
    have hslotPoly := rawCandidatePairSlotMachineWorkAt_le_polyBound
      (ell := ell) (k := k) (m := m) hm
    dsimp [slots]
    rw [hscan]
    have hmain : rawCandidatePairScanWork (ell := ell) (k := k) T ≤
        rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) :=
      hslot.trans (hslotAt.trans hslotPoly)
    have hpowpos : 1 ≤ m ^ (2 * k + 3) := by
      exact one_le_pow₀ (by omega)
    calc
      rawCandidatePairScanWork (ell := ell) (k := k) T + 1 ≤
          rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) + 1 :=
        Nat.add_le_add_right hmain 1
      _ ≤ (rawCandidatePairSlotMachineWorkPolyBoundAt ell k + 1) *
          m ^ (2 * k + 3) := by
        calc
          rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) + 1 ≤
              rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) +
                m ^ (2 * k + 3) := Nat.add_le_add_left hpowpos _
          _ = (rawCandidatePairSlotMachineWorkPolyBoundAt ell k + 1) *
              m ^ (2 * k + 3) := by ring
  have htableWidth : table.toList.length * width ≤
      rawDirectRelationTableMachineWorkPolyBoundAt ell k *
        (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m ^ (4 * k + 6) := by
    have hout := rawEncodedKMSOutput_length_le_poly_bound_of_decoded
      (k := k) hell input hdecode hm
    have heq : table.toList.length * width =
        (rawEncodedKMSOutput (ell := ell) (k := k) input).length := by
      dsimp [table, width]
      unfold rawEncodedKMSOutput
      rw [hdecode]
      dsimp
      simp only [hlength, ↓reduceIte]
      simp [bits, fixedWidthRelationTableWire, fixedWidthWordsEncode]
    rw [heq]
    simpa [D] using hout
  have hinput' : (rawSourceThinInputWord bits).length + 1 ≤ 8 * m ^ 2 := by
    simpa [hword] using hinput
  dsimp [rawEncodedKMSRuntimeExpandedPhaseCount,
    rawEncodedKMSRuntimePolynomialBound] at hcount ⊢
  dsimp [bits, T, slots, table, width, D] at hcount hrows hpairs hnfin hslots htableWidth hinput'
  have hlower : 1 ≤ m ^ (4 * k + 6) := by
    exact one_le_pow₀ (by omega)
  have hpow : m ^ 2 ≤ m ^ (4 * k + 6) := by
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hslotPow : m ^ (2 * k + 3) ≤ m ^ (4 * k + 6) := by
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hru : rawDirectRelationTableMachineWorkPolyBoundAt ell k *
        (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) * m ^ (4 * k + 6) ≤
      (rawDirectRelationTableMachineWorkPolyBoundAt ell k *
        (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) + 1) * m ^ (4 * k + 6) := by
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The same bound expressed in the actual encoded input length, as required by the polynomial-time
reduction statement. -/
theorem rawEncodedKMSRuntimeTransitionCount_le_polynomial_in_input_length
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hlength : source.length = m * (n + 1))
    (hnm : n ≤ m) (hm : 2 ≤ m) :
    rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
      rawEncodedKMSRuntimePolynomialBound ell k input.length := by
  have hmain := rawEncodedKMSRuntimeTransitionCount_le_polynomial
    (k := k) hell input hdecode hlength hnm hm
  have hmInput : m ≤ input.length := by
    rw [rawSourceThinDecodeInput_success_length hdecode]
    omega
  have hpow2 : m ^ 2 ≤ input.length ^ 2 := by
    exact Nat.pow_le_pow_left hmInput 2
  have hpowSlot : m ^ (2 * k + 3) ≤ input.length ^ (2 * k + 3) := by
    exact Nat.pow_le_pow_left hmInput _
  have hpowOutput : m ^ (4 * k + 6) ≤ input.length ^ (4 * k + 6) := by
    exact Nat.pow_le_pow_left hmInput _
  calc
    rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
        rawEncodedKMSRuntimePolynomialBound ell k m := hmain
    _ ≤ rawEncodedKMSRuntimePolynomialBound ell k input.length := by
      unfold rawEncodedKMSRuntimePolynomialBound
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.mul_le_mul_left 30 hpow2)
          (Nat.mul_le_mul_left
            (rawCandidatePairSlotMachineWorkPolyBoundAt ell k + 1) hpowSlot))
        (Nat.mul_le_mul_left
          (rawDirectRelationTableMachineWorkPolyBoundAt ell k *
            (2 * (1 + 2 ^ (3 * k) + 2 ^ ell)) + 1) hpowOutput)

/-!
## Scope of this leaf

The bound counts work units for the modeled runtime of `rawEncodedKMSOutput`.
The raw-coordinate output map `rawEncodedKMSRawOutput` runs the executable
cardinality, thinness, and degree folds, deduplicates the raw relation words,
and emits the fixed-width wire. Its decode theorem gives the raw relation table.

A polynomial-time result for the encoded reduction also requires a machine
implementation of the relevant wire with a verified runtime.
-/

end
end ComputationalEncoding
end UniqueGames.KMS
