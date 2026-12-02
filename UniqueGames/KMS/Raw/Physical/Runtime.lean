import UniqueGames.KMS.SourceCheck.Card.StreamRuntime
import UniqueGames.KMS.SourceCheck.Thinness.StreamRuntime
import UniqueGames.KMS.SourceCheck.Degree.StreamRuntime
import UniqueGames.KMS.Raw.Physical.CanonicalEndpoint

/-!
# KMS: source checks followed by the relation-table output

This file assembles one state machine, `rawPhysicalSourceRelationTableOutputStep`, on a source wire
`source : SourceBitString n m` (a 3LIN instance written row by row, one block of `n + 1` bits per
equation). It runs in sequence the machine-level checks that every equation has exactly three
variables (the card check), that two distinct equations share at most one variable (the thinness
check) and that every variable occurs in exactly five equations (the degree check), and then the
canonical runtime that computes the relation table and writes it as a fixed-width wire. A failed
check halts with `none`.

The states hold `Nat` heads and `List` suffixes; `UniqueGames.KMS.Raw.Physical.Finite` gives a
finite-state version. The main result, `rawPhysicalSourceRelationTableOutputRun_initial_eq_wire`,
gives the state after `rawPhysicalSourceRelationTableOutputTransitionCount source` steps.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration

noncomputable section

/-- State of the combined runtime on a fixed source wire: one of the three check phases, the
canonical relation-table runtime, or a halted result (`none` when a check fails, otherwise the
relation table with its wire). -/
inductive RawPhysicalSourceRelationTableOutputState
    (n m ell k : ℕ) (source : SourceBitString n m) where
  | card (state : RawSourceCardStreamState source) :
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | thin (state : RawSourceThinPairStreamState source) :
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | degree (state : RawSourceDegreeVariableStreamState source) :
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | canonical (state : RawCanonicalSourceRelationTableOutputState n m ell k) :
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | halted (result : RawCanonicalSourceRelationTableOutputResult m ell k) :
      RawPhysicalSourceRelationTableOutputState n m ell k source

/-- The state in which the canonical runtime starts once the three checks have passed: scanning
the relation slots of `source`, with cursor `0` and an empty table. -/
def rawPhysicalSourceRelationTableOutputCanonicalInitial
    {n m ell k : ℕ}
    (source : SourceBitString n m) :
    RawCanonicalSourceRelationTableOutputState n m ell k :=
  .scanning source
    rawCanonicalRuntimeRelationTableInitial

/-- Include a state of the canonical runtime, sending its halted states to the outer `halted`
constructor. -/
def rawPhysicalSourceRelationTableOutputCanonicalEmbed
    {n m ell k : ℕ} (source : SourceBitString n m) :
    RawCanonicalSourceRelationTableOutputState n m ell k →
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | .checkCard source' => .canonical (.checkCard source')
  | .checkThin source' => .canonical (.checkThin source')
  | .checkDegree source' => .canonical (.checkDegree source')
  | .scanning source' state' => .canonical (.scanning source' state')
  | .output table state' => .canonical (.output table state')
  | .halted result => .halted result

/-- One step of the combined runtime: run the card check, then the thinness check over
`rawSourceThinIndexPairs m`, then the degree check over `Raw.finList n`, halting with `none` as soon
as a check fails; once all three pass, run the canonical runtime from
`rawPhysicalSourceRelationTableOutputCanonicalInitial source`. -/
def rawPhysicalSourceRelationTableOutputStep
    {n m ell k : ℕ} (source : SourceBitString n m) :
    RawPhysicalSourceRelationTableOutputState n m ell k source →
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | .card (.running head state) =>
      match rawSourceCardStreamStep source (.running head state) with
      | .running head' state' => .card (.running head' state')
      | .halted valid => .card (.halted valid)
  | .card (.halted valid) =>
      if valid = true then
        .thin (.running (rawSourceThinIndexPairs m) true)
      else
        .halted none
  | .thin (.running pairs valid) =>
      match rawSourceThinPairStreamStep source (.running pairs valid) with
      | .running pairs' valid' => .thin (.running pairs' valid')
      | .halted valid' => .thin (.halted valid')
  | .thin (.halted valid) =>
      if valid = true then
        .degree (.running (Raw.finList n) true)
      else
        .halted none
  | .degree (.running indices valid) =>
      match rawSourceDegreeVariableStreamStep source (.running indices valid) with
      | .running indices' valid' => .degree (.running indices' valid')
      | .halted valid' => .degree (.halted valid')
  | .degree (.halted valid) =>
      if valid = true then
        .canonical (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source)
      else
        .halted none
  | .canonical state =>
      rawPhysicalSourceRelationTableOutputCanonicalEmbed source
        (rawCanonicalSourceRelationTableOutputStep state)
  | .halted result => .halted result

/-- `steps` iterations of `rawPhysicalSourceRelationTableOutputStep`. -/
def rawPhysicalSourceRelationTableOutputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    ℕ → RawPhysicalSourceRelationTableOutputState n m ell k source →
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | 0, state => state
  | steps + 1, state =>
      rawPhysicalSourceRelationTableOutputRun hell source steps
        (rawPhysicalSourceRelationTableOutputStep source state)

/-- The initial state: the card check with head `0` and the row checker in its start state.
The hypothesis `1 ≤ ell` is not used. -/
def rawPhysicalSourceRelationTableOutputInitial
    {n m ell k : ℕ} (_hell : 1 ≤ ell) (source : SourceBitString n m) :
    RawPhysicalSourceRelationTableOutputState n m ell k source :=
  .card (.running 0 .start)

theorem rawPhysicalSourceRelationTableOutputRun_add
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (a b : ℕ) (state : RawPhysicalSourceRelationTableOutputState n m ell k source) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source (a + b) state =
      rawPhysicalSourceRelationTableOutputRun hell source b
        (rawPhysicalSourceRelationTableOutputRun hell source a state) := by
  induction a generalizing state with
  | zero => simp [rawPhysicalSourceRelationTableOutputRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawPhysicalSourceRelationTableOutputRun] using
        ih (state := rawPhysicalSourceRelationTableOutputStep source state)

theorem rawPhysicalSourceRelationTableOutputStep_canonical_embed
    {n m ell k : ℕ} (source : SourceBitString n m)
    (state : RawCanonicalSourceRelationTableOutputState n m ell k) :
    rawPhysicalSourceRelationTableOutputStep
        (n := n) (m := m) (ell := ell) (k := k) source
        (rawPhysicalSourceRelationTableOutputCanonicalEmbed source state) =
      rawPhysicalSourceRelationTableOutputCanonicalEmbed source
        (rawCanonicalSourceRelationTableOutputStep state) := by
  cases state <;> rfl

theorem rawPhysicalSourceRelationTableOutputRun_canonical_embed
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (steps : ℕ) (state : RawCanonicalSourceRelationTableOutputState n m ell k) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source steps
        (rawPhysicalSourceRelationTableOutputCanonicalEmbed source state) =
      rawPhysicalSourceRelationTableOutputCanonicalEmbed source
        (rawCanonicalSourceRelationTableOutputRun hell steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [rawPhysicalSourceRelationTableOutputRun,
        rawPhysicalSourceRelationTableOutputStep_canonical_embed]
      rw [ih (state := rawCanonicalSourceRelationTableOutputStep state)]
      rfl

theorem rawPhysicalSourceRelationTableOutputRun_card_running
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (head steps : ℕ) (state : RawSourceRowState)
    (hbound : head + steps ≤ (rawSourceRowsTapeWord source).length + 1) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source steps
        (RawPhysicalSourceRelationTableOutputState.card
          (n := n) (m := m) (ell := ell) (k := k) (.running head state)) =
      RawPhysicalSourceRelationTableOutputState.card
        (n := n) (m := m) (ell := ell) (k := k)
        (rawSourceCardStreamRun source steps (.running head state)) := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      have hprefix : head + steps ≤ (rawSourceRowsTapeWord source).length := by
        omega
      by_cases hhead : head < (rawSourceRowsTapeWord source).length
      · have hrun := rawSourceCardStreamRun_running source head steps state (by omega)
        rw [rawPhysicalSourceRelationTableOutputRun]
        simp [rawPhysicalSourceRelationTableOutputStep,
          rawSourceCardStreamRun, rawSourceCardStreamStep, hhead]
        exact ih (head := head + 1)
          (state := rawSourceRowNext state
            (rawSourceRowTape (rawSourceRowsTapeWord source) head)) (by omega)
      · have hzero : steps = 0 := by omega
        subst steps
        simp [rawPhysicalSourceRelationTableOutputRun,
          rawPhysicalSourceRelationTableOutputStep, rawSourceCardStreamRun,
          rawSourceCardStreamStep, hhead]

theorem rawPhysicalSourceRelationTableOutputRun_thin_running
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (pairs : List (Fin m × Fin m)) (valid : Bool) (steps : ℕ)
    (hbound : steps ≤ pairs.length + 1) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source steps
        (RawPhysicalSourceRelationTableOutputState.thin
          (n := n) (m := m) (ell := ell) (k := k) (.running pairs valid)) =
      RawPhysicalSourceRelationTableOutputState.thin
        (n := n) (m := m) (ell := ell) (k := k)
        (rawSourceThinPairStreamRun source steps (.running pairs valid)) := by
  induction pairs generalizing valid steps with
  | nil =>
      cases steps with
      | zero => rfl
      | succ steps =>
          simp at hbound
          have hzero : steps = 0 := by omega
          subst steps
          simp [rawPhysicalSourceRelationTableOutputRun,
            rawPhysicalSourceRelationTableOutputStep,
            rawSourceThinPairStreamRun, rawSourceThinPairStreamStep]
  | cons pair pairs ih =>
      cases steps with
      | zero => rfl
      | succ steps =>
          rw [rawPhysicalSourceRelationTableOutputRun]
          simp only [rawPhysicalSourceRelationTableOutputStep,
            rawSourceThinPairStreamStep]
          simp only [rawSourceThinPairStreamRun, rawSourceThinPairStreamStep]
          rw [ih (valid := valid && rawSourceThinPairPhysical? source pair)
            (steps := steps) (by simp_all)]

theorem rawPhysicalSourceRelationTableOutputRun_degree_running
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (indices : List (Fin n)) (valid : Bool) (steps : ℕ)
    (hbound : steps ≤ indices.length + 1) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source steps
        (RawPhysicalSourceRelationTableOutputState.degree
          (n := n) (m := m) (ell := ell) (k := k) (.running indices valid)) =
      RawPhysicalSourceRelationTableOutputState.degree
        (n := n) (m := m) (ell := ell) (k := k)
        (rawSourceDegreeVariableStreamRun source steps (.running indices valid)) := by
  induction indices generalizing valid steps with
  | nil =>
      cases steps with
      | zero => rfl
      | succ steps =>
          simp at hbound
          have hzero : steps = 0 := by omega
          subst steps
          simp [rawPhysicalSourceRelationTableOutputRun,
            rawPhysicalSourceRelationTableOutputStep,
            rawSourceDegreeVariableStreamRun, rawSourceDegreeVariableStreamStep]
  | cons i indices ih =>
      cases steps with
      | zero => rfl
      | succ steps =>
          rw [rawPhysicalSourceRelationTableOutputRun]
          simp only [rawPhysicalSourceRelationTableOutputStep,
            rawSourceDegreeVariableStreamStep]
          simp only [rawSourceDegreeVariableStreamRun,
            rawSourceDegreeVariableStreamStep]
          rw [ih (valid := valid && rawSourceDegreeVariablePhysical? source i)
            (steps := steps) (by simp_all)]

theorem rawPhysicalSourceRelationTableOutputRun_card_initial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source
        ((rawSourceRowsTapeWord source).length + 1)
        (rawPhysicalSourceRelationTableOutputInitial hell source) =
      RawPhysicalSourceRelationTableOutputState.card
        (n := n) (m := m) (ell := ell) (k := k)
        (.halted (rawSourceRowsCardMachineValid? source)) := by
  have hrun := rawPhysicalSourceRelationTableOutputRun_card_running
    (n := n) (m := m) (ell := ell) (k := k) hell source 0
    ((rawSourceRowsTapeWord source).length + 1) .start (by omega)
  rw [show rawPhysicalSourceRelationTableOutputInitial hell source =
      .card (.running 0 .start) by rfl]
  rw [hrun]
  rw [rawSourceCardStreamRun_initial_eq_physical]

theorem rawPhysicalSourceRelationTableOutputRun_card_handoff
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (valid : Bool) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source 1
        (.card (.halted valid)) =
      if valid = true then
        .thin (.running (rawSourceThinIndexPairs m) true)
      else
        .halted none := by
  simp [rawPhysicalSourceRelationTableOutputRun,
    rawPhysicalSourceRelationTableOutputStep]

theorem rawPhysicalSourceRelationTableOutputRun_thin_initial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source
        ((rawSourceThinIndexPairs m).length + 1)
        (.thin (.running (rawSourceThinIndexPairs m) true)) =
      .thin (.halted (rawSourceThinPhysical? source)) := by
  have hrun := rawPhysicalSourceRelationTableOutputRun_thin_running
    (n := n) (m := m) (ell := ell) (k := k) hell source
    (rawSourceThinIndexPairs m) true
    ((rawSourceThinIndexPairs m).length + 1) (by omega)
  rw [hrun]
  rw [rawSourceThinPairStreamRun_initial_eq_physical]

theorem rawPhysicalSourceRelationTableOutputRun_thin_handoff
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (valid : Bool) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source 1
        (.thin (.halted valid)) =
      if valid = true then
        .degree (.running (Raw.finList n) true)
      else
        .halted none := by
  simp [rawPhysicalSourceRelationTableOutputRun,
    rawPhysicalSourceRelationTableOutputStep]

theorem rawPhysicalSourceRelationTableOutputRun_degree_initial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source
        ((Raw.finList n).length + 1)
        (.degree (.running (Raw.finList n) true)) =
      .degree (.halted (rawSourceDegreePhysical? source)) := by
  have hrun := rawPhysicalSourceRelationTableOutputRun_degree_running
    (n := n) (m := m) (ell := ell) (k := k) hell source
    (Raw.finList n) true ((Raw.finList n).length + 1) (by omega)
  rw [hrun]
  rw [rawSourceDegreeVariableStreamRun_initial_eq_physical]

theorem rawPhysicalSourceRelationTableOutputRun_degree_handoff
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (valid : Bool) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source 1
        (.degree (.halted valid)) =
      if valid = true then
        .canonical (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source)
      else
        .halted none := by
  simp [rawPhysicalSourceRelationTableOutputRun,
    rawPhysicalSourceRelationTableOutputStep]

/-- The number of steps the canonical runtime takes from
`rawPhysicalSourceRelationTableOutputCanonicalInitial source` to its halted state: one step per
slot buffer and one to end the scan, one to start the output pass, and one step per output bit and
one to end the output pass. -/
noncomputable def rawPhysicalSourceRelationTableOutputCanonicalSteps
    {n m ell k : ℕ} (source : SourceBitString n m) : ℕ :=
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) (Raw.sourceTableDecode source)
  let buffers := rawRelationSlotWireBuffers source slots
  buffers.length + 1 +
    (1 + ((rawCanonicalSourceRelationTableOutputTable
      (ell := ell) (k := k) source).toList.length *
      localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))

/-- The number of steps from `rawPhysicalSourceRelationTableOutputInitial` to a halted state. Each
check phase that runs takes the length of its list plus one step, each change of phase takes one
step, and the count stops after the first failed check; when all checks pass it ends with the
steps of the canonical runtime and one further step, taken in the halted state. -/
noncomputable def rawPhysicalSourceRelationTableOutputTransitionCount
    {n m ell k : ℕ} (source : SourceBitString n m) : ℕ :=
  if rawSourceRowsCardMachineValid? source = true then
    if rawSourceThinPhysical? source = true then
      if rawSourceDegreePhysical? source = true then
        (rawSourceRowsTapeWord source).length + 1 +
          (1 + ((rawSourceThinIndexPairs m).length + 1 +
            (1 + ((Raw.finList n).length + 1 +
              (1 + (rawPhysicalSourceRelationTableOutputCanonicalSteps
                (n := n) (m := m) (ell := ell) (k := k) source + 1))))))
      else
        (rawSourceRowsTapeWord source).length + 1 +
          (1 + ((rawSourceThinIndexPairs m).length + 1 +
            (1 + ((Raw.finList n).length + 1 + 1))))
    else
      (rawSourceRowsTapeWord source).length + 1 +
        (1 + ((rawSourceThinIndexPairs m).length + 1 + 1))
  else
    (rawSourceRowsTapeWord source).length + 1 + 1

/-- On a source that passes the three checks, the canonical runtime halts after
`rawPhysicalSourceRelationTableOutputCanonicalSteps source` steps with the canonical relation table
and its fixed-width wire. -/
theorem rawPhysicalSourceRelationTableOutputRun_canonical_initial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (hcard : rawSourceRowsCardMachineValid? source = true)
    (hthin : rawSourceThinPhysical? source = true)
    (hdegree : rawSourceDegreePhysical? source = true) :
    rawCanonicalSourceRelationTableOutputRun hell
        (rawPhysicalSourceRelationTableOutputCanonicalSteps
          (n := n) (m := m) (ell := ell) (k := k) source)
        (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source) =
      .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
          (ell := ell) (k := k) source,
        fixedWidthRelationTableWire
          (rawCanonicalSourceRelationTableOutputTable
            (ell := ell) (k := k) source)⟩) := by
  let T := Raw.sourceTableDecode source
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) T
  let buffers := rawRelationSlotWireBuffers source slots
  let table := rawCanonicalSourceRelationTableOutputTable
    (ell := ell) (k := k) source
  have hscan := rawCanonicalSourceRelationTableOutputRun_scanning_initial_eq_table
    (n := n) (m := m) (ell := ell) (k := k) hell source hcard hthin hdegree
  dsimp at hscan
  have hsource :
      rawCanonicalSourceRelationTableOutputRun hell (buffers.length + 1)
          (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source) =
        .scanning source (.halted table) := by
    simpa [rawPhysicalSourceRelationTableOutputCanonicalInitial,
      T, slots, buffers, table,
      rawCanonicalSourceRelationTableOutputTable] using hscan
  have hcount : rawPhysicalSourceRelationTableOutputCanonicalSteps
          (n := n) (m := m) (ell := ell) (k := k) source =
      buffers.length + 1 +
        (1 + (table.toList.length *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1)) := by
    simp [rawPhysicalSourceRelationTableOutputCanonicalSteps,
      T, slots, buffers, table]
  rw [hcount]
  rw [rawCanonicalSourceRelationTableOutputRun_add
    (n := n) (m := m) (ell := ell) (k := k) hell
    (buffers.length + 1)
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
  simpa [table] using
    (rawCanonicalSourceRelationTableOutputRun_output_initial_eq_wire hell table)

/-- After `rawPhysicalSourceRelationTableOutputTransitionCount source` steps from its initial
state, the combined runtime halts with the canonical relation table of `source` and its fixed-width
wire when the card, thinness and degree checks all pass, and with `none` otherwise. -/
theorem rawPhysicalSourceRelationTableOutputRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawPhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source
        (rawPhysicalSourceRelationTableOutputTransitionCount
          (n := n) (m := m) (ell := ell) (k := k) source)
        (rawPhysicalSourceRelationTableOutputInitial hell source) =
      if _hcard : rawSourceRowsCardMachineValid? source = true then
        if _hthin : rawSourceThinPhysical? source = true then
          if _hdegree : rawSourceDegreePhysical? source = true then
            .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                (ell := ell) (k := k) source,
              fixedWidthRelationTableWire
                (rawCanonicalSourceRelationTableOutputTable
                  (ell := ell) (k := k) source)⟩)
          else .halted none
        else .halted none
      else .halted none := by
  classical
  let cardSteps := (rawSourceRowsTapeWord source).length + 1
  let thinSteps := (rawSourceThinIndexPairs m).length + 1
  let degreeSteps := (Raw.finList n).length + 1
  let canonicalSteps := rawPhysicalSourceRelationTableOutputCanonicalSteps
    (n := n) (m := m) (ell := ell) (k := k) source
  by_cases hcard : rawSourceRowsCardMachineValid? source = true
  · by_cases hthin : rawSourceThinPhysical? source = true
    · by_cases hdegree : rawSourceDegreePhysical? source = true
      · have hcount : rawPhysicalSourceRelationTableOutputTransitionCount
            (n := n) (m := m) (ell := ell) (k := k) source =
          cardSteps + (1 + (thinSteps + (1 +
            (degreeSteps + (1 + (canonicalSteps + 1)))))) := by
          simp [rawPhysicalSourceRelationTableOutputTransitionCount,
            cardSteps, thinSteps, degreeSteps, canonicalSteps,
            hcard, hthin, hdegree]
        rw [hcount]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          cardSteps (1 + (thinSteps + (1 + (degreeSteps +
            (1 + (canonicalSteps + 1))))))]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          1 (thinSteps + (1 + (degreeSteps + (1 + (canonicalSteps + 1)))))]
        rw [show rawPhysicalSourceRelationTableOutputRun hell source cardSteps
            (rawPhysicalSourceRelationTableOutputInitial hell source) =
              .card (.halted (rawSourceRowsCardMachineValid? source)) by
          simpa [cardSteps] using
            (rawPhysicalSourceRelationTableOutputRun_card_initial
              (n := n) (m := m) (ell := ell) (k := k) hell source)]
        rw [rawPhysicalSourceRelationTableOutputRun_card_handoff]
        simp [hcard]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          thinSteps (1 + (degreeSteps + (1 + (canonicalSteps + 1))))]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          1 (degreeSteps + (1 + (canonicalSteps + 1)))]
        rw [show rawPhysicalSourceRelationTableOutputRun hell source thinSteps
            (.thin (.running (rawSourceThinIndexPairs m) true)) =
              .thin (.halted (rawSourceThinPhysical? source)) by
          simpa [thinSteps] using
            (rawPhysicalSourceRelationTableOutputRun_thin_initial
              (n := n) (m := m) (ell := ell) (k := k) hell source)]
        rw [rawPhysicalSourceRelationTableOutputRun_thin_handoff]
        simp [hthin]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          degreeSteps (1 + (canonicalSteps + 1))]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          1 (canonicalSteps + 1)]
        rw [show rawPhysicalSourceRelationTableOutputRun hell source degreeSteps
            (.degree (.running (Raw.finList n) true)) =
              .degree (.halted (rawSourceDegreePhysical? source)) by
          simpa [degreeSteps] using
            (rawPhysicalSourceRelationTableOutputRun_degree_initial
              (n := n) (m := m) (ell := ell) (k := k) hell source)]
        rw [rawPhysicalSourceRelationTableOutputRun_degree_handoff]
        simp [hdegree]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          canonicalSteps 1]
        have hcanonical := rawPhysicalSourceRelationTableOutputRun_canonical_embed
          (n := n) (m := m) (ell := ell) (k := k) hell source canonicalSteps
          (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source)
        rw [show RawPhysicalSourceRelationTableOutputState.canonical
              (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source) =
            rawPhysicalSourceRelationTableOutputCanonicalEmbed source
              (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source) by rfl]
        rw [hcanonical]
        rw [rawPhysicalSourceRelationTableOutputRun_canonical_initial
          (n := n) (m := m) (ell := ell) (k := k) hell source hcard hthin hdegree]
        simp [rawPhysicalSourceRelationTableOutputRun,
          rawPhysicalSourceRelationTableOutputStep,
          rawPhysicalSourceRelationTableOutputCanonicalEmbed]
      · have hcount : rawPhysicalSourceRelationTableOutputTransitionCount
            (n := n) (m := m) (ell := ell) (k := k) source =
          cardSteps + (1 + (thinSteps + (1 + (degreeSteps + 1)))) := by
          simp [rawPhysicalSourceRelationTableOutputTransitionCount,
            cardSteps, thinSteps, degreeSteps,
            hcard, hthin, hdegree]
        rw [hcount]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          cardSteps (1 + (thinSteps + (1 + (degreeSteps + 1))))]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          1 (thinSteps + (1 + (degreeSteps + 1)))]
        rw [show rawPhysicalSourceRelationTableOutputRun hell source cardSteps
            (rawPhysicalSourceRelationTableOutputInitial hell source) =
              .card (.halted (rawSourceRowsCardMachineValid? source)) by
          simpa [cardSteps] using
            (rawPhysicalSourceRelationTableOutputRun_card_initial
              (n := n) (m := m) (ell := ell) (k := k) hell source)]
        rw [rawPhysicalSourceRelationTableOutputRun_card_handoff]
        simp [hcard]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          thinSteps (1 + (degreeSteps + 1))]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          1 (degreeSteps + 1)]
        rw [show rawPhysicalSourceRelationTableOutputRun hell source thinSteps
            (.thin (.running (rawSourceThinIndexPairs m) true)) =
              .thin (.halted (rawSourceThinPhysical? source)) by
          simpa [thinSteps] using
            (rawPhysicalSourceRelationTableOutputRun_thin_initial
              (n := n) (m := m) (ell := ell) (k := k) hell source)]
        rw [rawPhysicalSourceRelationTableOutputRun_thin_handoff]
        simp [hthin]
        rw [rawPhysicalSourceRelationTableOutputRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell source
          degreeSteps 1]
        rw [show rawPhysicalSourceRelationTableOutputRun hell source degreeSteps
            (.degree (.running (Raw.finList n) true)) =
              .degree (.halted (rawSourceDegreePhysical? source)) by
          simpa [degreeSteps] using
            (rawPhysicalSourceRelationTableOutputRun_degree_initial
              (n := n) (m := m) (ell := ell) (k := k) hell source)]
        rw [rawPhysicalSourceRelationTableOutputRun_degree_handoff]
        simp [hdegree]
    · have hcount : rawPhysicalSourceRelationTableOutputTransitionCount
          (n := n) (m := m) (ell := ell) (k := k) source =
        cardSteps + (1 + (thinSteps + 1)) := by
        simp [rawPhysicalSourceRelationTableOutputTransitionCount,
          cardSteps, thinSteps,
          hcard, hthin]
      rw [hcount]
      rw [rawPhysicalSourceRelationTableOutputRun_add
        (n := n) (m := m) (ell := ell) (k := k) hell source
        cardSteps (1 + (thinSteps + 1))]
      rw [rawPhysicalSourceRelationTableOutputRun_add
        (n := n) (m := m) (ell := ell) (k := k) hell source
        1 (thinSteps + 1)]
      rw [show rawPhysicalSourceRelationTableOutputRun hell source cardSteps
          (rawPhysicalSourceRelationTableOutputInitial hell source) =
            .card (.halted (rawSourceRowsCardMachineValid? source)) by
        simpa [cardSteps] using
          (rawPhysicalSourceRelationTableOutputRun_card_initial
            (n := n) (m := m) (ell := ell) (k := k) hell source)]
      rw [rawPhysicalSourceRelationTableOutputRun_card_handoff]
      simp [hcard]
      rw [rawPhysicalSourceRelationTableOutputRun_add
        (n := n) (m := m) (ell := ell) (k := k) hell source
        thinSteps 1]
      rw [show rawPhysicalSourceRelationTableOutputRun hell source thinSteps
          (.thin (.running (rawSourceThinIndexPairs m) true)) =
            .thin (.halted (rawSourceThinPhysical? source)) by
        simpa [thinSteps] using
          (rawPhysicalSourceRelationTableOutputRun_thin_initial
            (n := n) (m := m) (ell := ell) (k := k) hell source)]
      rw [rawPhysicalSourceRelationTableOutputRun_thin_handoff]
      simp [hthin]
  · have hcount : rawPhysicalSourceRelationTableOutputTransitionCount
        (n := n) (m := m) (ell := ell) (k := k) source =
      cardSteps + 1 := by
      simp [rawPhysicalSourceRelationTableOutputTransitionCount,
        cardSteps, hcard]
    rw [hcount]
    rw [rawPhysicalSourceRelationTableOutputRun_add
      (n := n) (m := m) (ell := ell) (k := k) hell source cardSteps 1]
    rw [show rawPhysicalSourceRelationTableOutputRun hell source cardSteps
        (rawPhysicalSourceRelationTableOutputInitial hell source) =
          .card (.halted (rawSourceRowsCardMachineValid? source)) by
      simpa [cardSteps] using
        (rawPhysicalSourceRelationTableOutputRun_card_initial
          (n := n) (m := m) (ell := ell) (k := k) hell source)]
    rw [rawPhysicalSourceRelationTableOutputRun_card_handoff]
    simp [hcard]

end
end ComputationalEncoding
end UniqueGames.KMS
