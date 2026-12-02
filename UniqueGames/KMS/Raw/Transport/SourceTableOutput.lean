import UniqueGames.KMS.Raw.Transport.SourceTable
import UniqueGames.KMS.Raw.RelationOutput

/-!
# UniqueGames.KMS: source relation-table output composition

This leaf composes the validated proof-free source phase with the fixed-width relation-table
output pass.  The composite state keeps the source validation and ordered carrier scan as an
explicit phase, then emits the complete fixed-width wire and halts.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

abbrev RawFiniteSourceRelationTableOutputResult (m ell k : ℕ) :=
  Option (Σ table : Finset (RawFixedRelationWord m ell k),
    Fin (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool)

inductive RawFiniteSourceRelationTableOutputState (n m ell k : ℕ) where
  | source (state : RawFiniteSourceRelationTableState n m ell k) :
      RawFiniteSourceRelationTableOutputState n m ell k
  | output (table : Finset (RawFixedRelationWord m ell k))
      (state : RawFixedWidthRelationTableOutputState table) :
      RawFiniteSourceRelationTableOutputState n m ell k
  | halted (result : RawFiniteSourceRelationTableOutputResult m ell k) :
      RawFiniteSourceRelationTableOutputState n m ell k
  deriving DecidableEq, Fintype

noncomputable def rawFiniteSourceRelationTableOutputStep
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    RawFiniteSourceRelationTableOutputState n m ell k →
      RawFiniteSourceRelationTableOutputState n m ell k
  | .source state =>
      match state with
      | .checkCard source =>
          .source (rawFiniteSourceRelationTableStep hell state)
      | .checkThin source =>
          .source (rawFiniteSourceRelationTableStep hell state)
      | .checkDegree source =>
          .source (rawFiniteSourceRelationTableStep hell state)
      | .scanning source cursor emitted =>
          .source (rawFiniteSourceRelationTableStep hell state)
      | .halted none => .halted none
      | .halted (some table) =>
          .output table (rawFixedWidthRelationTableOutputInitial table)
  | .output table state =>
      match rawFixedWidthRelationTableOutputStep table state with
      | .running cursor bits => .output table (.running cursor bits)
      | .halted bits => .halted (some ⟨table, bits⟩)
  | .halted result => .halted result

def rawFiniteSourceRelationTableOutputInitial
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool) :
    RawFiniteSourceRelationTableOutputState n m ell k :=
  .source (rawFiniteSourceRelationTableInitial source)

def rawFiniteSourceRelationTableOutputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    ℕ → RawFiniteSourceRelationTableOutputState n m ell k →
      RawFiniteSourceRelationTableOutputState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawFiniteSourceRelationTableOutputRun hell steps
        (rawFiniteSourceRelationTableOutputStep hell state)

theorem rawFiniteSourceRelationTableOutputRun_add
    {n m ell k : ℕ} (hell : 1 ≤ ell) (a b : ℕ)
    (state : RawFiniteSourceRelationTableOutputState n m ell k) :
    rawFiniteSourceRelationTableOutputRun hell (a + b) state =
      rawFiniteSourceRelationTableOutputRun hell b
        (rawFiniteSourceRelationTableOutputRun hell a state) := by
  induction a generalizing state with
  | zero => simp [rawFiniteSourceRelationTableOutputRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawFiniteSourceRelationTableOutputRun] using
        ih (state := rawFiniteSourceRelationTableOutputStep hell state)

theorem rawFiniteSourceRelationTableOutputRun_source_scanning_segment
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
    rawFiniteSourceRelationTableOutputRun hell steps
        (RawFiniteSourceRelationTableOutputState.source
          (n := n) (m := m) (ell := ell) (k := k)
          (.scanning source cursor emitted)) =
      RawFiniteSourceRelationTableOutputState.source
        (n := n) (m := m) (ell := ell) (k := k)
        (rawFiniteSourceRelationTableRun hell steps
          (.scanning source cursor emitted)) := by
  induction steps generalizing cursor emitted with
  | zero => rfl
  | succ steps ih =>
      have hcursor : cursor.val <
          (rawRelationSlotWireBuffers source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
        omega
      rw [rawFiniteSourceRelationTableOutputRun,
        rawFiniteSourceRelationTableRun]
      simp only [rawFiniteSourceRelationTableOutputStep]
      simp only [rawFiniteSourceRelationTableStep, dite_eq_left hcursor]
      cases hword : rawRelationSlotCanonicalWord?
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))
            ⟨cursor.val, hcursor⟩) with
      | none =>
          simp only [hword]
          have hnext : cursor.val + 1 + steps ≤
              (rawRelationSlotWireBuffers source
                (rawCandidatePairScanSlots
                  (n := n) (m := m) (ell := ell) (k := k)
                    (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
            omega
          exact ih (cursor := ⟨cursor.val + 1, by omega⟩)
            (emitted := emitted) (by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext)
      | some word =>
          simp only [hword]
          have hnext : cursor.val + 1 + steps ≤
              (rawRelationSlotWireBuffers source
                (rawCandidatePairScanSlots
                  (n := n) (m := m) (ell := ell) (k := k)
                    (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
            omega
          exact ih (cursor := ⟨cursor.val + 1, by omega⟩)
            (emitted := insert word emitted) (by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext)

theorem rawFiniteSourceRelationTableOutputRun_source_scanning_initial_eq_words
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
    let buffers := rawRelationSlotWireBuffers source slots
    rawFiniteSourceRelationTableOutputRun hell (buffers.length + 1)
        (RawFiniteSourceRelationTableOutputState.source
          (n := n) (m := m) (ell := ell) (k := k)
          (.scanning source ⟨0, by simp [buffers]⟩ ∅)) =
      RawFiniteSourceRelationTableOutputState.source
        (n := n) (m := m) (ell := ell) (k := k)
        (.halted (some (List.toFinset (rawRelationSlotCanonicalWords? buffers)))) := by
  dsimp
  have hcompN := rawFiniteSourceRelationTableOutputRun_source_scanning_segment
    (n := n) (m := m) (ell := ell) (k := k) hell source
    ⟨0, by simp⟩
    ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
    ∅ (by simp)
  have hrawN := rawFiniteSourceRelationTableRun_scanning_eq_carrier
    (n := n) (m := m) (ell := ell) (k := k) hell source
    ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
    ⟨0, by simp⟩ ∅
  have hseg := rawFiniteRelationTableRun_running_segment
    (N := (rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
    (n := n) (m := m) (ell := ell) (k := k) hell
    (rawRelationSlotWireBuffersAt source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source)))
    ⟨0, by simp⟩
    ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
    (by simp) ∅
  rw [hseg] at hrawN
  simp only [Fin.val_zero, Nat.zero_add, Finset.empty_union] at hrawN
  have hfull := rawFiniteSourceRelationTableRun_scanning_initial_eq_words
    (n := n) (m := m) (ell := ell) (k := k) hell source
  dsimp at hfull
  have hzero :
      (0 : Fin ((rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1)) =
        ⟨0, by simp⟩ := by
    apply Fin.ext
    rfl
  rw [hzero] at hfull
  rw [rawFiniteSourceRelationTableRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell
    ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length) 1
    (RawFiniteSourceRelationTableState.scanning
      (n := n) (m := m) (ell := ell) (k := k) source ⟨0, by simp⟩ ∅),
    hrawN] at hfull
  simp only [rawFiniteSourceRelationTableRun] at hfull
  rw [rawFiniteSourceRelationTableOutputRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell
    ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length) 1]
  rw [hzero, hcompN, hrawN]
  rw [rawFiniteSourceRelationTableOutputRun]
  simp only [rawFiniteSourceRelationTableOutputStep]
  exact congrArg
    (fun state => RawFiniteSourceRelationTableOutputState.source
      (n := n) (m := m) (ell := ell) (k := k) state) hfull
theorem rawFixedWidthRelationTableOutputRun_halted
    {w : ℕ} (table : Finset (Fin w → Bool)) (steps : ℕ)
    (bits : Fin (table.toList.length * w) → Bool) :
    rawFixedWidthRelationTableOutputRun table steps (.halted bits) = .halted bits := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rawFixedWidthRelationTableOutputRun]
      simp [rawFixedWidthRelationTableOutputStep, ih]

theorem rawFiniteSourceRelationTableOutputRun_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (result : RawFiniteSourceRelationTableOutputResult m ell k) :
    rawFiniteSourceRelationTableOutputRun hell steps
        (RawFiniteSourceRelationTableOutputState.halted
          (n := n) (m := m) (ell := ell) (k := k) result) =
      .halted result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawFiniteSourceRelationTableOutputRun,
        rawFiniteSourceRelationTableOutputStep] using ih

theorem rawFiniteSourceRelationTableOutputRun_output_eq_outputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (table : Finset (RawFixedRelationWord m ell k))
    (cursor₀ : Fin (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))
    (bits₀ : Fin (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :
    rawFiniteSourceRelationTableOutputRun hell steps
        (RawFiniteSourceRelationTableOutputState.output
          (n := n) (m := m) (ell := ell) (k := k) table
          (.running cursor₀ bits₀)) =
      match rawFixedWidthRelationTableOutputRun table steps (.running cursor₀ bits₀) with
      | .running cursor' bits' =>
          RawFiniteSourceRelationTableOutputState.output
            (n := n) (m := m) (ell := ell) (k := k) table (.running cursor' bits')
      | .halted bits' =>
          RawFiniteSourceRelationTableOutputState.halted
            (n := n) (m := m) (ell := ell) (k := k) (some ⟨table, bits'⟩) := by
  induction steps generalizing cursor₀ bits₀ with
  | zero => rfl
  | succ steps ih =>
      rw [rawFiniteSourceRelationTableOutputRun,
        rawFixedWidthRelationTableOutputRun]
      cases hstep : rawFixedWidthRelationTableOutputStep table (.running cursor₀ bits₀) with
      | running cursor' bits' =>
          simp only [rawFiniteSourceRelationTableOutputStep, hstep]
          rw [← rawFixedWidthRelationTableOutputRun_step_commute table steps
            (.running cursor₀ bits₀), hstep]
          exact ih cursor' bits'
      | halted bits' =>
          simp only [rawFiniteSourceRelationTableOutputStep, hstep]
          rw [← rawFixedWidthRelationTableOutputRun_step_commute table steps
            (.running cursor₀ bits₀), hstep]
          rw [rawFiniteSourceRelationTableOutputRun_halted,
            rawFixedWidthRelationTableOutputRun_halted]

theorem rawFiniteSourceRelationTableOutputRun_output_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (table : Finset (RawFixedRelationWord m ell k)) :
    rawFiniteSourceRelationTableOutputRun hell
        (table.toList.length * localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)
        (RawFiniteSourceRelationTableOutputState.output
          (n := n) (m := m) (ell := ell) (k := k) table
          (rawFixedWidthRelationTableOutputInitial table)) =
      RawFiniteSourceRelationTableOutputState.halted
        (n := n) (m := m) (ell := ell) (k := k)
        (some ⟨table, fixedWidthRelationTableWire table⟩) := by
  have hrun := rawFiniteSourceRelationTableOutputRun_output_eq_outputRun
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

noncomputable def rawFiniteSourceRelationTableOutputTable
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) : Finset (RawFixedRelationWord m ell k) :=
  List.toFinset (rawRelationSlotCanonicalWords?
    (rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))))

noncomputable def rawFiniteSourceRelationTableOutputTransitionCount
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) : ℕ :=
  if rawSourceRowsCardMachineValid? source = true then
    if rawSourceThinPhysical? source = true then
      if rawSourceDegreePhysical? source = true then
        rawFiniteSourceRelationTableTransitionCount (ell := ell) (k := k) source +
          (1 + ((rawFiniteSourceRelationTableOutputTable
            (ell := ell) (k := k) hell source).toList.length *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))
      else 4
    else 3
  else 2

theorem rawFiniteSourceRelationTableOutputRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    rawFiniteSourceRelationTableOutputRun hell
        (rawFiniteSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) hell source)
        (rawFiniteSourceRelationTableOutputInitial source) =
      if hcard : rawSourceRowsCardMachineValid? source = true then
        if hthin : rawSourceThinPhysical? source = true then
          if hdegree : rawSourceDegreePhysical? source = true then
            .halted (some ⟨rawFiniteSourceRelationTableOutputTable
                (ell := ell) (k := k) hell source,
              fixedWidthRelationTableWire
                (rawFiniteSourceRelationTableOutputTable
                  (ell := ell) (k := k) hell source)⟩)
          else .halted none
        else .halted none
      else .halted none := by
  classical
  by_cases hcard : rawSourceRowsCardMachineValid? source = true
  · by_cases hthin : rawSourceThinPhysical? source = true
    · by_cases hdegree : rawSourceDegreePhysical? source = true
      · have hpre :
            rawFiniteSourceRelationTableOutputRun
                (n := n) (m := m) (ell := ell) (k := k) hell 3
                (rawFiniteSourceRelationTableOutputInitial
                  (n := n) (m := m) (ell := ell) (k := k) source) =
              RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (.scanning source ⟨0, by simp⟩ ∅) := by
          have hstep₁ :
              rawFiniteSourceRelationTableOutputStep hell
                  (rawFiniteSourceRelationTableOutputInitial
                    (n := n) (m := m) (ell := ell) (k := k) source) =
                RawFiniteSourceRelationTableOutputState.source
                  (n := n) (m := m) (ell := ell) (k := k)
                  (.checkThin source) := by
            simp only [rawFiniteSourceRelationTableOutputInitial,
              rawFiniteSourceRelationTableInitial,
              rawFiniteSourceRelationTableOutputStep]
            rw [rawFiniteSourceRelationTableStep_checkCard hell source hcard]
          have hstep₂ :
              rawFiniteSourceRelationTableOutputStep hell
                  (RawFiniteSourceRelationTableOutputState.source
                    (n := n) (m := m) (ell := ell) (k := k) (.checkThin source)) =
                RawFiniteSourceRelationTableOutputState.source
                  (n := n) (m := m) (ell := ell) (k := k)
                  (.checkDegree source) := by
            simp only [rawFiniteSourceRelationTableOutputStep]
            rw [rawFiniteSourceRelationTableStep_checkThin hell source hthin]
          have hstep₃ :
              rawFiniteSourceRelationTableOutputStep hell
                  (RawFiniteSourceRelationTableOutputState.source
                    (n := n) (m := m) (ell := ell) (k := k) (.checkDegree source)) =
                RawFiniteSourceRelationTableOutputState.source
                  (n := n) (m := m) (ell := ell) (k := k)
                  (.scanning source ⟨0, by simp⟩ ∅) := by
            simp only [rawFiniteSourceRelationTableOutputStep]
            rw [rawFiniteSourceRelationTableStep_checkDegree hell source hdegree]
          simp only [rawFiniteSourceRelationTableOutputRun]
          rw [hstep₁, hstep₂, hstep₃]
        have hscan := rawFiniteSourceRelationTableOutputRun_source_scanning_initial_eq_words
          (n := n) (m := m) (ell := ell) (k := k) hell source
        dsimp at hscan
        have hsource :
            rawFiniteSourceRelationTableOutputRun hell
                (rawFiniteSourceRelationTableTransitionCount
                  (ell := ell) (k := k) source)
                (rawFiniteSourceRelationTableOutputInitial source) =
              RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (.halted (some (rawFiniteSourceRelationTableOutputTable
                  (ell := ell) (k := k) hell source))) := by
          rw [rawFiniteSourceRelationTableTransitionCount_eq_valid
            (ell := ell) (k := k) source hcard hthin hdegree]
          rw [rawFiniteSourceRelationTableOutputRun_add
            (n := n) (m := m) (ell := ell) (k := k) hell 3
            ((rawRelationSlotWireBuffers source
              (rawCandidatePairScanSlots
                (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1)
            (rawFiniteSourceRelationTableOutputInitial source)]
          rw [hpre]
          simpa [rawFiniteSourceRelationTableOutputTable] using hscan
        have hcount : rawFiniteSourceRelationTableOutputTransitionCount
              (ell := ell) (k := k) hell source =
            rawFiniteSourceRelationTableTransitionCount
                (ell := ell) (k := k) source +
              (1 + ((rawFiniteSourceRelationTableOutputTable
                (ell := ell) (k := k) hell source).toList.length *
                localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)) := by
          simp [rawFiniteSourceRelationTableOutputTransitionCount,
            rawFiniteSourceRelationTableTransitionCount, hcard, hthin, hdegree]
        rw [hcount]
        rw [rawFiniteSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell
          (rawFiniteSourceRelationTableTransitionCount
            (ell := ell) (k := k) source)
          (1 + ((rawFiniteSourceRelationTableOutputTable
            (ell := ell) (k := k) hell source).toList.length *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))
          (rawFiniteSourceRelationTableOutputInitial source)]
        rw [hsource]
        simp only [rawFiniteSourceRelationTableOutputRun,
          rawFiniteSourceRelationTableOutputStep, hcard, hthin, hdegree]
        simpa [Nat.add_comm] using
          (rawFiniteSourceRelationTableOutputRun_output_initial_eq_wire hell
            (rawFiniteSourceRelationTableOutputTable
              (ell := ell) (k := k) hell source))
      · have hcount : rawFiniteSourceRelationTableOutputTransitionCount
            (ell := ell) (k := k) hell source = 4 := by
          simp [rawFiniteSourceRelationTableOutputTransitionCount, hcard, hthin,
            hdegree]
        rw [hcount]
        have hstep₁ :
            rawFiniteSourceRelationTableOutputStep hell
                (rawFiniteSourceRelationTableOutputInitial
                  (n := n) (m := m) (ell := ell) (k := k) source) =
              RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (.checkThin source) := by
          simp only [rawFiniteSourceRelationTableOutputInitial,
            rawFiniteSourceRelationTableInitial,
            rawFiniteSourceRelationTableOutputStep]
          rw [rawFiniteSourceRelationTableStep_checkCard hell source hcard]
        have hstep₂ :
            rawFiniteSourceRelationTableOutputStep hell
                (RawFiniteSourceRelationTableOutputState.source
                  (n := n) (m := m) (ell := ell) (k := k)
                  (.checkThin source)) =
              RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (.checkDegree source) := by
          simp only [rawFiniteSourceRelationTableOutputStep]
          rw [rawFiniteSourceRelationTableStep_checkThin hell source hthin]
        have hstep₃ :
            rawFiniteSourceRelationTableOutputStep hell
                (RawFiniteSourceRelationTableOutputState.source
                  (n := n) (m := m) (ell := ell) (k := k)
                  (.checkDegree source)) =
              RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (RawFiniteSourceRelationTableState.halted none) := by
          simp only [rawFiniteSourceRelationTableOutputStep]
          simp [rawFiniteSourceRelationTableStep, hdegree]
        have hstep₄ :
            rawFiniteSourceRelationTableOutputStep hell
                (RawFiniteSourceRelationTableOutputState.source
                  (n := n) (m := m) (ell := ell) (k := k)
                  (RawFiniteSourceRelationTableState.halted none)) =
              RawFiniteSourceRelationTableOutputState.halted
                (n := n) (m := m) (ell := ell) (k := k) none := by
          rfl
        simp only [rawFiniteSourceRelationTableOutputRun]
        rw [hstep₁, hstep₂, hstep₃, hstep₄]
        simp [hcard, hthin, hdegree]
    · have hcount : rawFiniteSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) hell source = 3 := by
        simp [rawFiniteSourceRelationTableOutputTransitionCount, hcard, hthin]
      rw [hcount]
      have hstep₁ :
          rawFiniteSourceRelationTableOutputStep hell
              (rawFiniteSourceRelationTableOutputInitial
                (n := n) (m := m) (ell := ell) (k := k) source) =
            RawFiniteSourceRelationTableOutputState.source
              (n := n) (m := m) (ell := ell) (k := k)
              (.checkThin source) := by
        simp only [rawFiniteSourceRelationTableOutputInitial,
          rawFiniteSourceRelationTableInitial,
          rawFiniteSourceRelationTableOutputStep]
        rw [rawFiniteSourceRelationTableStep_checkCard hell source hcard]
      have hstep₂ :
          rawFiniteSourceRelationTableOutputStep hell
              (RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (.checkThin source)) =
            RawFiniteSourceRelationTableOutputState.source
              (n := n) (m := m) (ell := ell) (k := k)
              (RawFiniteSourceRelationTableState.halted none) := by
        simp only [rawFiniteSourceRelationTableOutputStep]
        simp [rawFiniteSourceRelationTableStep, hthin]
      have hstep₃ :
          rawFiniteSourceRelationTableOutputStep hell
              (RawFiniteSourceRelationTableOutputState.source
                (n := n) (m := m) (ell := ell) (k := k)
                (RawFiniteSourceRelationTableState.halted none)) =
            RawFiniteSourceRelationTableOutputState.halted
              (n := n) (m := m) (ell := ell) (k := k) none := by
        rfl
      simp only [rawFiniteSourceRelationTableOutputRun]
      rw [hstep₁, hstep₂, hstep₃]
      simp [hcard, hthin]
  · have hcount : rawFiniteSourceRelationTableOutputTransitionCount
        (ell := ell) (k := k) hell source = 2 := by
      simp [rawFiniteSourceRelationTableOutputTransitionCount, hcard]
    rw [hcount]
    have hstep₁ :
        rawFiniteSourceRelationTableOutputStep hell
            (rawFiniteSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) source) =
          RawFiniteSourceRelationTableOutputState.source
            (n := n) (m := m) (ell := ell) (k := k)
            (RawFiniteSourceRelationTableState.halted none) := by
      simp [rawFiniteSourceRelationTableOutputInitial,
        rawFiniteSourceRelationTableInitial,
        rawFiniteSourceRelationTableOutputStep,
        rawFiniteSourceRelationTableStep, hcard]
    have hstep₂ :
        rawFiniteSourceRelationTableOutputStep hell
            (RawFiniteSourceRelationTableOutputState.source
              (n := n) (m := m) (ell := ell) (k := k)
              (RawFiniteSourceRelationTableState.halted none)) =
          RawFiniteSourceRelationTableOutputState.halted
            (n := n) (m := m) (ell := ell) (k := k) none := by
      rfl
    simp only [rawFiniteSourceRelationTableOutputRun]
    rw [hstep₁, hstep₂]
    simp [hcard]


def rawFiniteSourceRelationTableOutputMachine
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    TuringMachine Bool (RawFiniteSourceRelationTableOutputState n m ell k) :=
  { δ := fun state cell =>
      (rawFiniteSourceRelationTableOutputStep hell state, cell, .stay) }

theorem rawFiniteSourceRelationTableOutputRun_step_commute
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (state : RawFiniteSourceRelationTableOutputState n m ell k) :
    rawFiniteSourceRelationTableOutputRun hell steps
        (rawFiniteSourceRelationTableOutputStep hell state) =
      rawFiniteSourceRelationTableOutputStep hell
        (rawFiniteSourceRelationTableOutputRun hell steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawFiniteSourceRelationTableOutputRun]
      exact ih (state := rawFiniteSourceRelationTableOutputStep hell state)

theorem rawFiniteSourceRelationTableOutputMachine_run
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (config : TapeConfig Bool (RawFiniteSourceRelationTableOutputState n m ell k)) :
    TapeConfig.run (rawFiniteSourceRelationTableOutputMachine hell) steps config =
      { tape := config.tape
        head := config.head
        state := rawFiniteSourceRelationTableOutputRun hell steps config.state } := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run, ih]
      simp [rawFiniteSourceRelationTableOutputMachine, TapeConfig.step,
        TapeConfig.move, rawFiniteSourceRelationTableOutputRun,
        Function.update_eq_self]

noncomputable def rawFiniteSourceRelationTableOutputUniversalTable
  {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) : UniversalMachineTable :=
  universalTableOfTuringMachine
    (rawFiniteSourceRelationTableOutputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell)
    (rawFiniteSourceRelationTableOutputInitial
      (n := n) (m := m) (ell := ell) (k := k) source)

theorem rawFiniteSourceRelationTableOutputUniversalRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    universalTableRun
        (rawFiniteSourceRelationTableOutputUniversalTable
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawFiniteSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) hell source)
        (UniversalTableConfig.load
          (rawFiniteSourceRelationTableOutputUniversalTable
            (n := n) (m := m) (ell := ell) (k := k) hell source) [] []) =
      universalTableConfigOfTape
        (rawFiniteSourceRelationTableOutputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell)
        (rawFiniteSourceRelationTableOutputInitial
          (n := n) (m := m) (ell := ell) (k := k) source)
        { tape := (TapeConfig.loadWord false
            (rawFiniteSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) source) []).tape
          head := 0
          state := rawFiniteSourceRelationTableOutputRun hell
            (rawFiniteSourceRelationTableOutputTransitionCount
              (ell := ell) (k := k) hell source)
            (rawFiniteSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) source) } := by
  unfold rawFiniteSourceRelationTableOutputUniversalTable
  rw [universalTableRun_loaded_of_tape
    (rawFiniteSourceRelationTableOutputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell)
    (rawFiniteSourceRelationTableOutputInitial
      (n := n) (m := m) (ell := ell) (k := k) source) []
    (rawFiniteSourceRelationTableOutputTransitionCount
      (ell := ell) (k := k) hell source)]
  have hrun := rawFiniteSourceRelationTableOutputMachine_run
    (n := n) (m := m) (ell := ell) (k := k) hell
    (rawFiniteSourceRelationTableOutputTransitionCount
      (ell := ell) (k := k) hell source)
    (TapeConfig.loadWord false
      (rawFiniteSourceRelationTableOutputInitial
        (n := n) (m := m) (ell := ell) (k := k) source) [])
  simp only [TapeConfig.loadWord] at hrun ⊢
  rw [hrun]


end
end UniqueGames.KMS.ComputationalEncoding
