import UniqueGames.KMS.Raw.Transport.RuntimeCarrier
import UniqueGames.KMS.Raw.RelationOutput

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

abbrev RawSourceRawRelationTableOutputResult (m ell k : ℕ) :=
  Option (Σ table : Finset (RawRelationSlotRuntimeWord m ell k),
    Fin (table.toList.length * (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))) → Bool)

inductive RawSourceRawRelationTableOutputState (n m ell k : ℕ) where
  | scan (source : SourceBitString n m)
      (state : RawRuntimeRelationTableState
        (rawRelationSlotWireBuffers source
          (rawCandidatePairScanSlots
            (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length
        n m ell k) :
      RawSourceRawRelationTableOutputState n m ell k
  | output (table : Finset (RawRelationSlotRuntimeWord m ell k))
      (state : RawFixedWidthRelationTableOutputState table) :
      RawSourceRawRelationTableOutputState n m ell k
  | halted (result : RawSourceRawRelationTableOutputResult m ell k) :
      RawSourceRawRelationTableOutputState n m ell k
  deriving DecidableEq, Fintype

def rawSourceRawRelationTableOutputStep
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    RawSourceRawRelationTableOutputState n m ell k →
      RawSourceRawRelationTableOutputState n m ell k
  | .scan _source (.halted table) =>
      .output table (rawFixedWidthRelationTableOutputInitial table)
  | .scan source state =>
      let slots := rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
      let buffers := rawRelationSlotWireBuffersAt source slots
      match rawRuntimeRelationTableStep hell buffers state with
      | .running cursor emitted => .scan source (.running cursor emitted)
      | .halted table => .scan source (.halted table)
  | .output table state =>
      match rawFixedWidthRelationTableOutputStep table state with
      | .running cursor bits => .output table (.running cursor bits)
      | .halted bits => .halted (some ⟨table, bits⟩)
  | .halted result => .halted result

def rawSourceRawRelationTableOutputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    ℕ → RawSourceRawRelationTableOutputState n m ell k →
      RawSourceRawRelationTableOutputState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawSourceRawRelationTableOutputRun hell steps
        (rawSourceRawRelationTableOutputStep hell state)

def rawSourceRawRelationTableOutputInitial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    RawSourceRawRelationTableOutputState n m ell k :=
  .scan source
    (rawRuntimeRelationTableInitial hell
      (rawRelationSlotWireBuffersAt source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))))

theorem rawSourceRawRelationTableOutputRun_add
    {n m ell k : ℕ} (hell : 1 ≤ ell) (a b : ℕ)
    (state : RawSourceRawRelationTableOutputState n m ell k) :
    rawSourceRawRelationTableOutputRun hell (a + b) state =
      rawSourceRawRelationTableOutputRun hell b
        (rawSourceRawRelationTableOutputRun hell a state) := by
  induction a generalizing state with
  | zero => simp [rawSourceRawRelationTableOutputRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawSourceRawRelationTableOutputRun] using
        ih (state := rawSourceRawRelationTableOutputStep hell state)

theorem rawSourceRawRelationTableOutputRun_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (result : RawSourceRawRelationTableOutputResult m ell k) :
    rawSourceRawRelationTableOutputRun hell steps
        (.halted (n := n) result) =
      .halted result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawSourceRawRelationTableOutputRun,
        rawSourceRawRelationTableOutputStep] using ih

theorem rawSourceRawRelationTableOutputFixedWidthRun_halted
    {w : ℕ} (table : Finset (Fin w → Bool)) (steps : ℕ)
    (bits : Fin (table.toList.length * w) → Bool) :
    rawFixedWidthRelationTableOutputRun table steps (.halted bits) =
      .halted bits := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rawFixedWidthRelationTableOutputRun]
      simp [rawFixedWidthRelationTableOutputStep, ih]

theorem rawSourceRawRelationTableOutputRun_output_eq_outputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (table : Finset (RawRelationSlotRuntimeWord m ell k))
    (cursor₀ : Fin (table.toList.length *
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1))
    (bits₀ : Fin (table.toList.length *
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))) → Bool) :
    rawSourceRawRelationTableOutputRun hell steps
        (.output (n := n) table (.running cursor₀ bits₀)) =
      match rawFixedWidthRelationTableOutputRun table steps (.running cursor₀ bits₀) with
      | .running cursor' bits' =>
          RawSourceRawRelationTableOutputState.output
            (n := n) table (.running cursor' bits')
      | .halted bits' =>
          RawSourceRawRelationTableOutputState.halted
            (n := n) (some ⟨table, bits'⟩) := by
  induction steps generalizing cursor₀ bits₀ with
  | zero => rfl
  | succ steps ih =>
      rw [rawSourceRawRelationTableOutputRun,
        rawFixedWidthRelationTableOutputRun]
      cases hstep : rawFixedWidthRelationTableOutputStep table (.running cursor₀ bits₀) with
      | running cursor' bits' =>
          simp only [rawSourceRawRelationTableOutputStep, hstep]
          rw [← rawFixedWidthRelationTableOutputRun_step_commute table steps
            (.running cursor₀ bits₀), hstep]
          exact ih cursor' bits'
      | halted bits' =>
          simp only [rawSourceRawRelationTableOutputStep, hstep]
          rw [← rawFixedWidthRelationTableOutputRun_step_commute table steps
            (.running cursor₀ bits₀), hstep]
          rw [rawSourceRawRelationTableOutputRun_halted
              (n := n) hell steps (some ⟨table, bits'⟩),
            rawSourceRawRelationTableOutputFixedWidthRun_halted table steps bits']

theorem rawSourceRawRelationTableOutputRun_scan_running
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (cursor : Fin ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1))
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤
      (rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length) :
    rawSourceRawRelationTableOutputRun hell steps
        (.scan source (.running cursor emitted)) =
      .scan source
        (rawRuntimeRelationTableRun hell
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
      rw [rawSourceRawRelationTableOutputRun,
        rawRuntimeRelationTableRun]
      simp only [rawSourceRawRelationTableOutputStep,
        rawRuntimeRelationTableStep, dite_eq_left hcursor]
      cases hword : rawRelationSlotRuntimeRawWord?
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source))
            ⟨cursor.val, hcursor⟩) with
      | none =>
          simp
          simpa [rawRuntimeRelationTableRun] using
            (ih (cursor := ⟨cursor.val + 1, by omega⟩)
            (emitted := emitted)
              (by
                change cursor.val + 1 + steps ≤
                    (rawRelationSlotWireBuffers source
                      (rawCandidatePairScanSlots
                        (n := n) (m := m) (ell := ell) (k := k)
                        (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length
                omega))
      | some word =>
          simp
          simpa [rawRuntimeRelationTableRun] using
            (ih (cursor := ⟨cursor.val + 1, by omega⟩)
            (emitted := insert word emitted)
              (by
                change cursor.val + 1 + steps ≤
                    (rawRelationSlotWireBuffers source
                      (rawCandidatePairScanSlots
                        (n := n) (m := m) (ell := ell) (k := k)
                        (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length
                omega))

theorem rawSourceRawRelationTableOutputRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : SourceBitString n m)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
    let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthinPhysical
    let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
      ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
    let hthin : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
      ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
    let hdegree : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
      ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k) T
    let bufferList := rawRelationSlotWireBuffers source slots
    let table := (rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T).toFinset
    rawSourceRawRelationTableOutputRun hell
        (bufferList.length + 2 + table.toList.length *
          (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1)
        (rawSourceRawRelationTableOutputInitial hell source) =
      .halted (some ⟨table, fixedWidthRelationTableWire table⟩) := by
  dsimp only
  let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
  let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthinPhysical
  let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
    ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
  let hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
    ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
  let hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
    ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) T
  let bufferList := rawRelationSlotWireBuffers source slots
  let buffers := rawRelationSlotWireBuffersAt source slots
  let table := (rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T).toFinset
  have hrunN := rawRuntimeRelationTableRun_running_segment
    (N := (rawRelationSlotWireBuffers source slots).length)
    (n := n) (m := m) (ell := ell) (k := k) hell buffers
    (0 : Fin ((rawRelationSlotWireBuffers source slots).length + 1))
    (rawRelationSlotWireBuffers source slots).length (by simp) ∅
  have hseg := rawRuntimeRelationTableSegment_buffersAt_eq_rawSlotWords_toFinset
    (n := n) (m := m) (ell := ell) (k := k) hell source slots
  have hsource := rawRuntimeSlotWords_filterMap_eq_rawScan
    (n := n) (m := m) (ell := ell) (k := k) source hell
    hcardMachine hthinPhysical hdegreePhysical
  dsimp only at hsource
  have hsegment :
      rawRuntimeRelationTableSegment
          (N := (rawRelationSlotWireBuffers source slots).length)
          (n := n) (m := m) (ell := ell) (k := k) hell buffers
          (0 : Fin ((rawRelationSlotWireBuffers source slots).length + 1))
          (rawRelationSlotWireBuffers source slots).length (by simp) = table := by
    rw [show buffers = rawRelationSlotWireBuffersAt source slots by rfl]
    rw [hseg]
    have hbuffers :
        (rawRelationSlotWireBuffers source slots).filterMap
            (rawRelationSlotRuntimeRawWord?) =
          slots.filterMap (fun slot =>
            rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k)
              (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
                (fun i => (rawRelationSlotWireInput source slot).getD i.val false))) := by
      simp [rawRelationSlotWireBuffers, List.filterMap_map]
    rw [hbuffers, hsource]
  have hscanRunning :
      rawRuntimeRelationTableRun hell buffers
          (rawRelationSlotWireBuffers source slots).length
          (rawRuntimeRelationTableInitial hell buffers) =
        .running ⟨(rawRelationSlotWireBuffers source slots).length, by simp⟩ table := by
    have hrunN' :
        rawRuntimeRelationTableRun hell buffers
            (rawRelationSlotWireBuffers source slots).length
            (rawRuntimeRelationTableInitial hell buffers) =
          RawRuntimeRelationTableState.running
            ⟨(rawRelationSlotWireBuffers source slots).length, by simp⟩
            (∅ ∪ rawRuntimeRelationTableSegment
              (N := (rawRelationSlotWireBuffers source slots).length)
              (n := n) (m := m) (ell := ell) (k := k) hell buffers
              (0 : Fin ((rawRelationSlotWireBuffers source slots).length + 1))
              (rawRelationSlotWireBuffers source slots).length (by simp)) := by
      simpa [rawRuntimeRelationTableInitial] using hrunN
    rw [hrunN']
    simp only [Finset.empty_union, hsegment]
  let scanSteps := (rawRelationSlotWireBuffers source slots).length
  let outputSteps := table.toList.length * (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1
  have hrun := rawSourceRawRelationTableOutputRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell scanSteps (2 + outputSteps)
    (rawSourceRawRelationTableOutputInitial hell source)
  have hrun' :
      rawSourceRawRelationTableOutputRun
          (n := n) (m := m) (ell := ell) (k := k) hell
          (bufferList.length + 2 + table.toList.length *
            (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1)
          (rawSourceRawRelationTableOutputInitial
            (n := n) (m := m) (ell := ell) (k := k) hell source) =
        rawSourceRawRelationTableOutputRun
            (n := n) (m := m) (ell := ell) (k := k) hell (2 + outputSteps)
          (rawSourceRawRelationTableOutputRun
            (n := n) (m := m) (ell := ell) (k := k) hell scanSteps
            (rawSourceRawRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) hell source)) := by
    simpa [scanSteps, outputSteps, Nat.add_assoc] using hrun
  rw [hrun']
  have hinitial :
      rawSourceRawRelationTableOutputInitial
          (n := n) (m := m) (ell := ell) (k := k) hell source =
        .scan source (.running ⟨0, by simp⟩ ∅) := by
    rfl
  rw [hinitial]
  have hscanOuter := rawSourceRawRelationTableOutputRun_scan_running
    (n := n) (m := m) (ell := ell) (k := k) hell source
    ⟨0, by simp⟩ ∅ scanSteps (by simp [scanSteps, slots, T])
  rw [hscanOuter]
  rw [show rawRelationSlotWireBuffersAt source slots = buffers by rfl]
  have hscanRunning' :
      rawRuntimeRelationTableRun hell buffers scanSteps
          (.running ⟨0, by simp⟩ ∅) =
        .running ⟨(rawRelationSlotWireBuffers source slots).length, by simp⟩ table := by
    simpa [scanSteps, rawRuntimeRelationTableInitial] using hscanRunning
  rw [hscanRunning']
  rw [show (2 + outputSteps : ℕ) = 1 + (1 + outputSteps) by omega]
  rw [rawSourceRawRelationTableOutputRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell 1 (1 + outputSteps)]
  have hlen :
      (rawRelationSlotWireBuffers source slots).length =
        (rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source
          (rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
    rfl
  have hscanStep :
      rawSourceRawRelationTableOutputStep hell
          (.scan source
            (.running ⟨(rawRelationSlotWireBuffers source slots).length,
              Nat.lt_succ_of_le hlen.le⟩ table)) =
        .scan source (.halted table) := by
    simp [rawSourceRawRelationTableOutputStep,
      rawRuntimeRelationTableStep, hlen]
  have hscanOne :
      rawSourceRawRelationTableOutputRun hell 1
          (.scan source
            (.running ⟨(rawRelationSlotWireBuffers source slots).length,
              Nat.lt_succ_of_le hlen.le⟩ table)) =
        .scan source (.halted table) := by
    simpa [rawSourceRawRelationTableOutputRun] using hscanStep
  rw [hscanOne]
  rw [rawSourceRawRelationTableOutputRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell 1 outputSteps]
  simp only [rawSourceRawRelationTableOutputRun,
    rawSourceRawRelationTableOutputStep]
  rw [show outputSteps = table.toList.length *
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1 by rfl]
  have hrunOutput := rawSourceRawRelationTableOutputRun_output_eq_outputRun
    (n := n) (m := m) (ell := ell) (k := k) hell
    (table.toList.length * (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1)
    table ⟨0, by omega⟩ (fun _ => false)
  rw [show rawFixedWidthRelationTableOutputInitial table =
      .running ⟨0, by omega⟩ (fun _ => false) by rfl]
  rw [hrunOutput]
  have hraw :
      rawFixedWidthRelationTableOutputRun table
          (table.toList.length * (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) + 1)
          (.running ⟨0, by omega⟩ (fun _ => false)) =
        .halted (fixedWidthRelationTableWire table) := by
    simpa [rawFixedWidthRelationTableOutputInitial] using
      (rawFixedWidthRelationTableOutputRun_initial_eq_wire table)
  rw [hraw]
