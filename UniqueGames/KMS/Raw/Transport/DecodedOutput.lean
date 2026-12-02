import UniqueGames.KMS.Raw.EncodedInput
import UniqueGames.KMS.SourceCheck.Materialization
import UniqueGames.KMS.Encoding.RelationWire

/-!
# UniqueGames.KMS: arbitrary-input runtime output

The fixed physical runtime is parameterized by the dimensions because its control state stores
finite cursors over those dimensions.  This leaf exposes the output selected by that runtime
after the self-delimiting input has been decoded.  The output equation is proved for every input:
malformed and incorrectly sized branches are empty on both sides, and the canonical map's
physically invalid branches are shown to have empty slot streams.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- The wire emitted by the fixed-control physical runtime selected by an arbitrary decoded input.

Its control state depends on the dimensions and source bits decoded from the input. -/
def rawEncodedKMSRuntimeOutput {ell k : ℕ} (hell : 1 ≤ ell)
    (input : List Bool) : List Bool :=
  match rawSourceThinDecodeInput input with
  | none => []
  | some (n, m, source) =>
      if hlength : source.length = m * (n + 1) then
        let bits := rawSourceBitsOfList n m source
        let final :=
          TapeConfig.run
            (rawFinitePhysicalSourceRelationTableOutputInputMachine
              (n := n) (m := m) (ell := ell) (k := k) hell)
            ((rawSourceThinInputWord bits).length + 1 +
              rawPhysicalSourceRelationTableOutputTransitionCount
                (n := n) (m := m) (ell := ell) (k := k) bits)
            (TapeConfig.loadWord false
              (rawFinitePhysicalSourceRelationTableOutputInputInitial
                (n := n) (m := m) (ell := ell) (k := k))
              (rawSourceThinInputWord bits))
        match final.state with
        | .runtime _ (.halted (some ⟨_, wire⟩)) => List.ofFn wire
        | _ => []
      else []

/-- Every decoded slot buffer retains the source wire from which it was built. -/
theorem rawRelationSlotWireBuffers_sourceBits_eq
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k))
    {buffer : RawRelationSlotWireBuffer n m ell k}
    (hbuffer : buffer ∈ rawRelationSlotWireBuffers source slots) :
    buffer.sourceBits = source := by
  simp only [rawRelationSlotWireBuffers, List.mem_map] at hbuffer
  obtain ⟨slot, hslot, hEq⟩ := hbuffer
  rw [← hEq]
  rw [rawRelationSlotWireDecode_input]

/-- A failed physical source check empties the canonical slot-word stream. -/
theorem rawRelationSlotCanonicalWords_empty_of_source_invalid
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (buffers : List (RawRelationSlotWireBuffer n m ell k))
    (hsource : ∀ buffer ∈ buffers, buffer.sourceBits = source)
    (hbad : rawSourceRowsCardMachineValid? source ≠ true ∨
      rawSourceThinPhysical? source ≠ true ∨
      rawSourceDegreePhysical? source ≠ true) :
    rawRelationSlotCanonicalWords? buffers = [] := by
  induction buffers with
  | nil => rfl
  | cons buffer buffers ih =>
      have hbsource : buffer.sourceBits = source := hsource buffer (by simp)
      have htail : ∀ b ∈ buffers, b.sourceBits = source := by
        intro b hb
        exact hsource b (by simp [hb])
      change List.filterMap (rawRelationSlotCanonicalWord?) (buffer :: buffers) = []
      simp only [List.filterMap_cons]
      have hword : rawRelationSlotCanonicalWord? buffer = none := by
        rcases hbad with hcard | hthin | hdegree
        · simp [rawRelationSlotCanonicalWord?, hbsource, hcard]
        · simp [rawRelationSlotCanonicalWord?, hbsource, hthin]
        · simp [rawRelationSlotCanonicalWord?, hbsource, hdegree]
      rw [hword]
      exact ih htail

/-- A failed physical source check makes the canonical relation table empty. -/
theorem rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : SourceBitString n m)
    (hbad : rawSourceRowsCardMachineValid? source ≠ true ∨
      rawSourceThinPhysical? source ≠ true ∨
      rawSourceDegreePhysical? source ≠ true) :
    rawCanonicalSourceRelationTableOutputTable (ell := ell) (k := k) source = ∅ := by
  let slots : List (RawCandidatePairScanSlot m ell k) :=
    rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableDecode source)
  let buffers : List (RawRelationSlotWireBuffer n m ell k) :=
    rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source slots
  have hbuffers : ∀ buffer ∈ buffers, buffer.sourceBits = source := by
    intro buffer hbuffer
    exact rawRelationSlotWireBuffers_sourceBits_eq _ _ hbuffer
  have hempty := rawRelationSlotCanonicalWords_empty_of_source_invalid
    (n := n) (m := m) (ell := ell) (k := k) hell source buffers hbuffers hbad
  unfold rawCanonicalSourceRelationTableOutputTable
  have hraw : rawRelationSlotCanonicalWords?
      (n := n) (m := m) (ell := ell) (k := k)
      (rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source
        (rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))) = [] := by
    simpa [slots, buffers] using hempty
  rw [hraw]
  rfl

theorem rawEncodedKMSRuntimeOutput_eq_rawEncodedKMSOutput_of_valid
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hlength : source.length = m * (n + 1))
    (hcard : rawSourceRowsCardMachineValid?
      (rawSourceBitsOfList n m source) = true)
    (hthin : rawSourceThinPhysical?
      (rawSourceBitsOfList n m source) = true)
    (hdegree : rawSourceDegreePhysical?
      (rawSourceBitsOfList n m source) = true) :
    rawEncodedKMSRuntimeOutput (ell := ell) (k := k) hell input =
      rawEncodedKMSOutput (ell := ell) (k := k) input := by
  unfold rawEncodedKMSRuntimeOutput rawEncodedKMSOutput
  rw [hdecode]
  dsimp
  let bits := rawSourceBitsOfList n m source
  have hsource : List.ofFn bits = source := by
    simpa [bits] using rawSourceBitsOfList_toList source hlength
  have hrun := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_initial_eq_wire
    (n := n) (m := m) (ell := ell) (k := k) hell bits
  dsimp [bits] at hrun
  rw [hrun]
  simp [hlength, hcard, hthin, hdegree]

/-- The dependent physical runtime agrees with the canonical total output on every input.

Malformed self-delimiting inputs and incorrectly sized payloads are rejected by both maps.  On a
correctly sized payload, a failed source-promise check yields no canonical slot words, so the
canonical wire is empty just like the physical runtime's halted `none` branch. -/
theorem rawEncodedKMSRuntimeOutput_eq_rawEncodedKMSOutput
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    rawEncodedKMSRuntimeOutput (ell := ell) (k := k) hell input =
      rawEncodedKMSOutput (ell := ell) (k := k) input := by
  unfold rawEncodedKMSRuntimeOutput rawEncodedKMSOutput
  cases hdecode : rawSourceThinDecodeInput input with
  | none =>
      rfl
  | some value =>
      obtain ⟨n, m, source⟩ := value
      dsimp
      by_cases hlength : source.length = m * (n + 1)
      · simp only [hlength]
        let bits := rawSourceBitsOfList n m source
        have hsource : List.ofFn bits = source := by
          simpa [bits] using rawSourceBitsOfList_toList source hlength
        have hrun := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_initial_eq_wire
          (n := n) (m := m) (ell := ell) (k := k) hell bits
        dsimp [bits] at hrun
        rw [hrun]
        dsimp [bits]
        by_cases hcard : rawSourceRowsCardMachineValid?
            (rawSourceBitsOfList n m source) = true
        · by_cases hthin : rawSourceThinPhysical?
              (rawSourceBitsOfList n m source) = true
          · by_cases hdegree : rawSourceDegreePhysical?
                (rawSourceBitsOfList n m source) = true
            · simp [hcard, hthin, hdegree]
            · have htable := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
                  (n := n) (m := m) (ell := ell) (k := k) hell
                  (rawSourceBitsOfList n m source) (Or.inr (Or.inr hdegree))
              simp [hcard, hthin, hdegree, htable]
          · have htable := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
                (n := n) (m := m) (ell := ell) (k := k) hell
                (rawSourceBitsOfList n m source) (Or.inr (Or.inl hthin))
            simp [hcard, hthin, htable]
        · have htable := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
              (n := n) (m := m) (ell := ell) (k := k) hell
              (rawSourceBitsOfList n m source) (Or.inl hcard)
          simp [hcard, htable]
      · simp [hlength]

end
end ComputationalEncoding
end UniqueGames.KMS
