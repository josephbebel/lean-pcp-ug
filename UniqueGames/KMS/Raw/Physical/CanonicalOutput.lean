import UniqueGames.KMS.Raw.Slot.CanonicalRuntime
import UniqueGames.KMS.Raw.RelationOutput

/-!
# KMS: source-to-output machine with canonical emission

This file defines a transition system that runs on the raw bits of a 3-Lin source table and
produces the fixed-width wire of the relation table of the Khot–Minzer–Safra (KMS) reduction.
It runs the three source checks (`rawSourceRowsCardMachineValid?`, `rawSourceThinPhysical?`,
`rawSourceDegreePhysical?`), then the slot-by-slot relation-table scan
`rawCanonicalRuntimeRelationTableStep`, which emits each slot's word in canonical coordinates,
and finally the bit-by-bit output pass `rawFixedWidthRelationTableOutputStep`. The scan state
carries no proofs; the source checks only decide which phase comes next, and the output buffer
is created only once the scan has halted with its table.

The main result, `rawCanonicalSourceRelationTableOutputRun_scanning_initial_eq_table`, says
that on a source passing the three checks the scan phase halts after one step per slot (plus
one) with the table of canonical words `rawRelationSlotCanonicalWords?`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- The result of the source-to-output machine: `none` if a source check fails, and otherwise
the relation table together with its wire, the concatenation of its words in `Finset.toList`
order. -/
abbrev RawCanonicalSourceRelationTableOutputResult (m ell k : ℕ) :=
  Option (Σ table : Finset (RawFixedRelationWord m ell k),
    Fin (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool)

/-- States of the source-to-output machine: the three source checks, the relation-table scan
over the slot buffers of the decoded source, the bit-by-bit output pass for a halted table, or
halted with the result. -/
inductive RawCanonicalSourceRelationTableOutputState (n m ell k : ℕ) where
  | checkCard (source : Fin (m * (n + 1)) → Bool) :
      RawCanonicalSourceRelationTableOutputState n m ell k
  | checkThin (source : Fin (m * (n + 1)) → Bool) :
      RawCanonicalSourceRelationTableOutputState n m ell k
  | checkDegree (source : Fin (m * (n + 1)) → Bool) :
      RawCanonicalSourceRelationTableOutputState n m ell k
  | scanning (source : Fin (m * (n + 1)) → Bool)
      (state : RawCanonicalRuntimeRelationTableState
        ((rawRelationSlotWireBuffers source
          (rawCandidatePairScanSlots
            (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
        n m ell k) :
      RawCanonicalSourceRelationTableOutputState n m ell k
  | output (table : Finset (RawFixedRelationWord m ell k))
      (state : RawFixedWidthRelationTableOutputState table) :
      RawCanonicalSourceRelationTableOutputState n m ell k
  | halted (result : RawCanonicalSourceRelationTableOutputResult m ell k) :
      RawCanonicalSourceRelationTableOutputState n m ell k
  deriving DecidableEq, Fintype

/-- One transition of the source-to-output machine. Each source check takes one step and halts
with `none` on failure; the scan and output phases advance their own machines, and a halted
output pass ends the run with `some ⟨table, bits⟩`. -/
noncomputable def rawCanonicalSourceRelationTableOutputStep
    {n m ell k : ℕ} :
    RawCanonicalSourceRelationTableOutputState n m ell k →
      RawCanonicalSourceRelationTableOutputState n m ell k
  | .checkCard source =>
      if rawSourceRowsCardMachineValid? source = true then .checkThin source else .halted none
  | .checkThin source =>
      if rawSourceThinPhysical? source = true then .checkDegree source else .halted none
  | .checkDegree source =>
      if rawSourceDegreePhysical? source = true then
        .scanning source rawCanonicalRuntimeRelationTableInitial
      else .halted none
  | .scanning source (.running cursor emitted) =>
      match rawCanonicalRuntimeRelationTableStep
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source)))
          (.running cursor emitted) with
      | .running cursor' emitted' => .scanning source (.running cursor' emitted')
      | .halted table => .scanning source (.halted table)
  | .scanning _ (.halted table) =>
      .output table (rawFixedWidthRelationTableOutputInitial table)
  | .output table state =>
      match rawFixedWidthRelationTableOutputStep table state with
      | .running cursor bits => .output table (.running cursor bits)
      | .halted bits => .halted (some ⟨table, bits⟩)
  | .halted result => .halted result

/-- The initial state of the source-to-output machine on the source bits: the cardinality
check. -/
def rawCanonicalSourceRelationTableOutputInitial
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool) :
    RawCanonicalSourceRelationTableOutputState n m ell k :=
  .checkCard source

/-- The source-to-output machine iterated for the given number of steps. -/
def rawCanonicalSourceRelationTableOutputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    ℕ → RawCanonicalSourceRelationTableOutputState n m ell k →
      RawCanonicalSourceRelationTableOutputState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawCanonicalSourceRelationTableOutputRun hell steps
        (rawCanonicalSourceRelationTableOutputStep state)

theorem rawCanonicalSourceRelationTableOutputRun_add
    {n m ell k : ℕ} (hell : 1 ≤ ell) (a b : ℕ)
    (state : RawCanonicalSourceRelationTableOutputState n m ell k) :
    rawCanonicalSourceRelationTableOutputRun hell (a + b) state =
      rawCanonicalSourceRelationTableOutputRun hell b
        (rawCanonicalSourceRelationTableOutputRun hell a state) := by
  induction a generalizing state with
  | zero => simp [rawCanonicalSourceRelationTableOutputRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawCanonicalSourceRelationTableOutputRun] using
        ih (state := rawCanonicalSourceRelationTableOutputStep state)

/-- While the slot cursor plus the number of steps stays within the number of slots, running the
source-to-output machine in its scan phase is the same as running the relation-table scan. -/
theorem rawCanonicalSourceRelationTableOutputRun_scanning_segment
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (cursor : Fin ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1))
    (steps : ℕ) (emitted : Finset (RawFixedRelationWord m ell k))
    (hsteps : cursor.val + steps ≤
      (rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length) :
    rawCanonicalSourceRelationTableOutputRun hell steps
        (RawCanonicalSourceRelationTableOutputState.scanning source
          (.running cursor emitted)) =
      RawCanonicalSourceRelationTableOutputState.scanning source
        (rawCanonicalRuntimeRelationTableRun hell
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source)))
          steps (.running cursor emitted)) := by
  induction steps generalizing cursor emitted with
  | zero => rfl
  | succ steps ih =>
      have hcursor : cursor.val <
          (rawRelationSlotWireBuffers source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
        omega
      rw [rawCanonicalSourceRelationTableOutputRun,
        rawCanonicalRuntimeRelationTableRun]
      simp only [rawCanonicalSourceRelationTableOutputStep,
        rawCanonicalRuntimeRelationTableStep, dite_eq_left hcursor]
      cases hword : rawRelationSlotRuntimeCanonicalWord?
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))
            ⟨cursor.val, hcursor⟩) with
      | none =>
          simp only
          have hnext : cursor.val + 1 + steps ≤
              (rawRelationSlotWireBuffers source
                (rawCandidatePairScanSlots
                  (n := n) (m := m) (ell := ell) (k := k)
                    (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
            omega
          exact ih (cursor := ⟨cursor.val + 1, by omega⟩)
            (emitted := emitted) (by simpa using hnext)
      | some word =>
          simp only
          have hnext : cursor.val + 1 + steps ≤
              (rawRelationSlotWireBuffers source
                (rawCandidatePairScanSlots
                  (n := n) (m := m) (ell := ell) (k := k)
                    (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
            omega
          exact ih (cursor := ⟨cursor.val + 1, by omega⟩)
            (emitted := insert word emitted) (by simpa using hnext)

/-- On a source passing the three checks, the scan phase started at its initial state halts after
`buffers.length + 1` steps with the `Finset` of canonical slot words
`rawRelationSlotCanonicalWords? buffers`. -/
theorem rawCanonicalSourceRelationTableOutputRun_scanning_initial_eq_table
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (hcard : rawSourceRowsCardMachineValid? source = true)
    (hthin : rawSourceThinPhysical? source = true)
    (hdegree : rawSourceDegreePhysical? source = true) :
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
    let buffers := rawRelationSlotWireBuffers source slots
    rawCanonicalSourceRelationTableOutputRun hell (buffers.length + 1)
        (.scanning source
          rawCanonicalRuntimeRelationTableInitial) =
      .scanning source (.halted (rawRelationSlotCanonicalWords? buffers).toFinset) := by
  dsimp
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) T
  let buffers := rawRelationSlotWireBuffers source slots
  have hinitial : rawCanonicalRuntimeRelationTableInitial
      (N := buffers.length) (n := n) (m := m) (ell := ell) (k := k) =
        (.running (0 : Fin (buffers.length + 1)) ∅) := by
    rfl
  rw [hinitial]
  rw [rawCanonicalSourceRelationTableOutputRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell buffers.length 1]
  have hsegment := rawCanonicalSourceRelationTableOutputRun_scanning_segment
    (n := n) (m := m) (ell := ell) (k := k) hell source
    ⟨0, by simp⟩ buffers.length ∅ (by simp [T, slots, buffers])
  have hsegment' :
      rawCanonicalSourceRelationTableOutputRun hell buffers.length
          (.scanning source
            (.running (0 : Fin (buffers.length + 1)) ∅)) =
        .scanning source
          (rawCanonicalRuntimeRelationTableRun hell
            (rawRelationSlotWireBuffersAt source slots) buffers.length
            (.running (0 : Fin (buffers.length + 1)) ∅)) := by
    simpa [T, slots, buffers] using hsegment
  rw [hsegment']
  have hraw := rawCanonicalRuntimeRelationTableRun_running_segment
    (N := buffers.length) (n := n) (m := m) (ell := ell) (k := k)
    hell (rawRelationSlotWireBuffersAt source slots) (0 : Fin (buffers.length + 1))
    buffers.length (by simp [buffers]) ∅
  rw [hraw]
  have htable := rawCanonicalRuntimeRelationTableSegment_buffersAt_eq_canonicalWords_toFinset
    (n := n) (m := m) (ell := ell) (k := k) hell source slots hcard hthin hdegree
  rw [htable]
  have hnot : ¬ (rawRelationSlotWireBuffers source slots).length <
      (rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
    simp [T, slots]
  simp [rawCanonicalSourceRelationTableOutputRun,
    rawCanonicalSourceRelationTableOutputStep,
    rawCanonicalRuntimeRelationTableStep, T, slots, buffers]

end
end ComputationalEncoding
end UniqueGames.KMS
