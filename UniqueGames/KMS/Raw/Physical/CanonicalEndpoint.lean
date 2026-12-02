import UniqueGames.KMS.Raw.Physical.CanonicalOutput

/-!
# KMS: source-to-output machine, end to end

This file computes the exact running time of the source-to-output machine
`rawCanonicalSourceRelationTableOutputStep` on raw source bits and shows that it ends in the
expected terminal state: `halted none` if one of the three source checks fails, and otherwise
`halted (some ⟨table, wire⟩)` with the canonical relation table and its fixed-width wire. The
output pass starts only from the halted table, so rejection and successful output are distinct
terminal states.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

theorem rawCanonicalSourceRelationTableOutputRun_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (result : RawCanonicalSourceRelationTableOutputResult m ell k) :
    rawCanonicalSourceRelationTableOutputRun hell steps
        (.halted (n := n) (m := m) (ell := ell) (k := k) result) =
      .halted result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawCanonicalSourceRelationTableOutputRun,
        rawCanonicalSourceRelationTableOutputStep] using ih

theorem rawCanonicalSourceRelationTableOutputFixedWidthRun_halted
    {w : ℕ} (table : Finset (Fin w → Bool)) (steps : ℕ)
    (bits : Fin (table.toList.length * w) → Bool) :
    rawFixedWidthRelationTableOutputRun table steps (.halted bits) = .halted bits := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rawFixedWidthRelationTableOutputRun]
      simp [rawFixedWidthRelationTableOutputStep, ih]

/-- In the output phase, the source-to-output machine follows the fixed-width output pass
`rawFixedWidthRelationTableOutputRun`, and halts with `some ⟨table, bits⟩` when it does. -/
theorem rawCanonicalSourceRelationTableOutputRun_output_eq_outputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (table : Finset (RawFixedRelationWord m ell k))
    (cursor₀ : Fin (table.toList.length *
      localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))
    (bits₀ : Fin (table.toList.length *
      localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :
    rawCanonicalSourceRelationTableOutputRun hell steps
        (.output (n := n) (m := m) (ell := ell) (k := k) table
          (.running cursor₀ bits₀)) =
      match rawFixedWidthRelationTableOutputRun table steps (.running cursor₀ bits₀) with
      | .running cursor' bits' =>
          RawCanonicalSourceRelationTableOutputState.output
            (n := n) (m := m) (ell := ell) (k := k) table (.running cursor' bits')
      | .halted bits' =>
          RawCanonicalSourceRelationTableOutputState.halted
            (n := n) (m := m) (ell := ell) (k := k) (some ⟨table, bits'⟩) := by
  induction steps generalizing cursor₀ bits₀ with
  | zero => rfl
  | succ steps ih =>
      rw [rawCanonicalSourceRelationTableOutputRun,
        rawFixedWidthRelationTableOutputRun]
      cases hstep : rawFixedWidthRelationTableOutputStep table (.running cursor₀ bits₀) with
      | running cursor' bits' =>
          simp only [rawCanonicalSourceRelationTableOutputStep, hstep]
          rw [← rawFixedWidthRelationTableOutputRun_step_commute table steps
            (.running cursor₀ bits₀), hstep]
          exact ih cursor' bits'
      | halted bits' =>
          simp only [rawCanonicalSourceRelationTableOutputStep, hstep]
          rw [← rawFixedWidthRelationTableOutputRun_step_commute table steps
            (.running cursor₀ bits₀), hstep]
          rw [rawCanonicalSourceRelationTableOutputRun_halted,
            rawCanonicalSourceRelationTableOutputFixedWidthRun_halted]

/-- Started at the beginning of the output phase, the machine halts with the table's wire
`fixedWidthRelationTableWire table` after one step per output bit, plus one. -/
theorem rawCanonicalSourceRelationTableOutputRun_output_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (table : Finset (RawFixedRelationWord m ell k)) :
    rawCanonicalSourceRelationTableOutputRun hell
        (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)
        (.output (n := n) (m := m) (ell := ell) (k := k) table
          (rawFixedWidthRelationTableOutputInitial table)) =
      .halted (some ⟨table, fixedWidthRelationTableWire table⟩) := by
  have hrun := rawCanonicalSourceRelationTableOutputRun_output_eq_outputRun
    (n := n) (m := m) (ell := ell) (k := k) hell
    (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)
    table ⟨0, by omega⟩ (fun _ => false)
  rw [show rawFixedWidthRelationTableOutputInitial table =
      .running ⟨0, by omega⟩ (fun _ => false) by rfl]
  have hraw :
      rawFixedWidthRelationTableOutputRun table
          (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)
          (.running ⟨0, by omega⟩ (fun _ => false)) =
        .halted (fixedWidthRelationTableWire table) := by
    simpa [rawFixedWidthRelationTableOutputInitial] using
      (rawFixedWidthRelationTableOutputRun_initial_eq_wire table)
  rw [hrun, hraw]

/-- The relation table computed from the source bits: the `Finset` of canonical words of the
slots of the decoded source table. -/
noncomputable def rawCanonicalSourceRelationTableOutputTable
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool) : Finset (RawFixedRelationWord m ell k) :=
  (rawRelationSlotCanonicalWords?
    (rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source)))).toFinset

/-- The number of transitions of the source-to-output machine: `1`, `2` or `3` if the cardinality,
thinness or degree check fails; otherwise the three checks, one scan step per slot plus one,
one step into the output phase, and one output step per bit plus one. -/
noncomputable def rawCanonicalSourceRelationTableOutputTransitionCount
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool) : ℕ :=
  if rawSourceRowsCardMachineValid? source = true then
    if rawSourceThinPhysical? source = true then
      if rawSourceDegreePhysical? source = true then
        3 + ((rawRelationSlotWireBuffers source
          (rawCandidatePairScanSlots
            (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1) +
          (1 + ((rawCanonicalSourceRelationTableOutputTable
            (ell := ell) (k := k) source).toList.length *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))
      else 3
    else 2
  else 1

/-- The source-to-output machine on raw source bits, run for
`rawCanonicalSourceRelationTableOutputTransitionCount` steps, halts with `none` if a source
check fails and otherwise with the relation table
`rawCanonicalSourceRelationTableOutputTable source` and its wire. -/
theorem rawCanonicalSourceRelationTableOutputRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    rawCanonicalSourceRelationTableOutputRun hell
        (rawCanonicalSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) source)
        (rawCanonicalSourceRelationTableOutputInitial source) =
      if _ : rawSourceRowsCardMachineValid? source = true then
        if _ : rawSourceThinPhysical? source = true then
          if _ : rawSourceDegreePhysical? source = true then
            .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                (ell := ell) (k := k) source,
              fixedWidthRelationTableWire
                (rawCanonicalSourceRelationTableOutputTable
                  (ell := ell) (k := k) source)⟩)
          else .halted none
        else .halted none
      else .halted none := by
  classical
  by_cases hcard : rawSourceRowsCardMachineValid? source = true
  · by_cases hthin : rawSourceThinPhysical? source = true
    · by_cases hdegree : rawSourceDegreePhysical? source = true
      · let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
        let slots := rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k) T
        let buffers := rawRelationSlotWireBuffers source slots
        let table := rawCanonicalSourceRelationTableOutputTable
          (ell := ell) (k := k) source
        have hpre :
            rawCanonicalSourceRelationTableOutputRun (k := k) hell 3
                (rawCanonicalSourceRelationTableOutputInitial source) =
              .scanning source
                (rawCanonicalRuntimeRelationTableInitial (n := n) (m := m)
                  (ell := ell) (k := k)) := by
          simp [rawCanonicalSourceRelationTableOutputRun,
            rawCanonicalSourceRelationTableOutputStep,
            rawCanonicalSourceRelationTableOutputInitial, hcard, hthin, hdegree]
        have hscan := rawCanonicalSourceRelationTableOutputRun_scanning_initial_eq_table
          (n := n) (m := m) (ell := ell) (k := k) hell source hcard hthin hdegree
        dsimp at hscan
        have hsource :
            rawCanonicalSourceRelationTableOutputRun hell
                (3 + (buffers.length + 1))
                (rawCanonicalSourceRelationTableOutputInitial source) =
              .scanning source (.halted table) := by
          rw [rawCanonicalSourceRelationTableOutputRun_add
            (n := n) (m := m) (ell := ell) (k := k) hell 3 (buffers.length + 1)]
          rw [hpre]
          simpa [table, rawCanonicalSourceRelationTableOutputTable] using hscan
        have hcount : rawCanonicalSourceRelationTableOutputTransitionCount
              (ell := ell) (k := k) source =
            3 + (buffers.length + 1) +
              (1 + (table.toList.length *
                localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)) := by
          simp [rawCanonicalSourceRelationTableOutputTransitionCount,
            rawCanonicalSourceRelationTableOutputTable, hcard, hthin, hdegree,
            T, slots, buffers, table]
        rw [hcount]
        rw [rawCanonicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell
          (3 + (buffers.length + 1))
          (1 + (table.toList.length *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))]
        rw [hsource]
        rw [rawCanonicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell 1
          (table.toList.length *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)]
        have hstep :
            rawCanonicalSourceRelationTableOutputRun hell 1
                (.scanning source (.halted table)) =
              .output table (rawFixedWidthRelationTableOutputInitial table) := by
          rfl
        rw [hstep]
        simpa [hcard, hthin, hdegree, table, Nat.add_comm] using
          (rawCanonicalSourceRelationTableOutputRun_output_initial_eq_wire hell table)
      · simp [rawCanonicalSourceRelationTableOutputTransitionCount,
          rawCanonicalSourceRelationTableOutputRun,
          rawCanonicalSourceRelationTableOutputStep,
          rawCanonicalSourceRelationTableOutputInitial, hcard, hthin, hdegree]
    · simp [rawCanonicalSourceRelationTableOutputTransitionCount,
        rawCanonicalSourceRelationTableOutputRun,
        rawCanonicalSourceRelationTableOutputStep,
        rawCanonicalSourceRelationTableOutputInitial, hcard, hthin]
  · simp [rawCanonicalSourceRelationTableOutputTransitionCount,
      rawCanonicalSourceRelationTableOutputRun,
      rawCanonicalSourceRelationTableOutputStep,
      rawCanonicalSourceRelationTableOutputInitial, hcard]

end
end ComputationalEncoding
end UniqueGames.KMS
