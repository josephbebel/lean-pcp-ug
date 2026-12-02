import UniqueGames.KMS.Raw.Physical.Runtime

/-!
# KMS: finite-state form of the source-check and relation-table runtime

This file gives a version of the runtime `rawPhysicalSourceRelationTableOutputStep` of
`UniqueGames.KMS.Raw.Physical.Runtime` whose state type is finite. The `Nat` head of the card
check and the `List` suffixes of the thinness and degree scans are replaced by `Fin` cursors into
the fixed lists `rawSourceRowsTapeWord source`, `rawSourceThinIndexPairs m` and `Raw.finList n`.
The map `rawFinitePhysicalSourceRelationTableOutputEmbed` to the list-based states commutes with
one step (`rawFinitePhysicalSourceRelationTableOutputStep_embed`).

The main result, `rawFinitePhysicalSourceRelationTableOutputRun_initial_eq_wire`, states that
after `rawPhysicalSourceRelationTableOutputTransitionCount source` steps the finite runtime halts
with the canonical relation table and its fixed-width wire when the three source checks pass, and
with `none` otherwise.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration

noncomputable section

/-- State of a scan over a fixed list `carrier` that accumulates a Boolean: while running it
holds a cursor in `0, …, carrier.length` and the conjunction of the predicate over the entries
already read; when halted it holds the final conjunction. -/
inductive RawFiniteBoolCursorState (α : Type*) (carrier : List α) where
  | running : Fin (carrier.length + 1) → Bool →
      RawFiniteBoolCursorState α carrier
  | halted : Bool → RawFiniteBoolCursorState α carrier
  deriving DecidableEq, Fintype

/-- One step of the scan of `carrier` by `p`: at a cursor `i < carrier.length`, conjoin
`p carrier[i]` and advance; at the end of the list, halt with the accumulated value. -/
def rawFiniteBoolCursorStep
    {α : Type*} (carrier : List α) (p : α → Bool) :
    RawFiniteBoolCursorState α carrier → RawFiniteBoolCursorState α carrier
  | .running cursor valid =>
      if h : cursor.val < carrier.length then
        .running ⟨cursor.val + 1, by omega⟩
          (valid && p (carrier.get ⟨cursor.val, h⟩))
      else
        .halted valid
  | .halted valid => .halted valid

/-- Finite-state form of `RawSourceCardStreamState`: the head position on
`rawSourceRowsTapeWord source` is a `Fin`, paired with the state of the row checker. -/
inductive RawFiniteSourceCardState
    {n m : ℕ} (source : SourceBitString n m) where
  | running : Fin ((rawSourceRowsTapeWord source).length + 1) → RawSourceRowState →
      RawFiniteSourceCardState source
  | halted : Bool → RawFiniteSourceCardState source
  deriving DecidableEq, Fintype

/-- One step of the card check: feed the cell under the head to `rawSourceRowNext` and
advance; past the end of the tape word, halt with whether the row checker is in its accepting
state. -/
def rawFiniteSourceCardStep
    {n m : ℕ} (source : SourceBitString n m) :
    RawFiniteSourceCardState source → RawFiniteSourceCardState source
  | .running head state =>
      if h : head.val < (rawSourceRowsTapeWord source).length then
        .running ⟨head.val + 1, by omega⟩
          (rawSourceRowNext state
            (rawSourceRowTape (rawSourceRowsTapeWord source) head.val))
      else
        .halted (decide (state = .accept))
  | .halted valid => .halted valid

/-- The list-based card-check state with the same head position. -/
def rawFiniteSourceCardEmbed
    {n m : ℕ} (source : SourceBitString n m) :
    RawFiniteSourceCardState source → RawSourceCardStreamState source
  | .running head state => .running head.val state
  | .halted valid => .halted valid

theorem rawFiniteSourceCardStep_embed
    {n m : ℕ} (source : SourceBitString n m)
    (state : RawFiniteSourceCardState source) :
    rawSourceCardStreamStep source (rawFiniteSourceCardEmbed source state) =
      rawFiniteSourceCardEmbed source (rawFiniteSourceCardStep source state) := by
  cases state with
  | running head state =>
      by_cases h : head.val < (rawSourceRowsTapeWord source).length
      · simp [rawSourceCardStreamStep, rawFiniteSourceCardStep,
          rawFiniteSourceCardEmbed, h]
      · simp [rawSourceCardStreamStep, rawFiniteSourceCardStep,
          rawFiniteSourceCardEmbed, h]
  | halted valid => rfl

/-- `steps` iterations of `rawFiniteSourceCardStep`. -/
def rawFiniteSourceCardRun
    {n m : ℕ} (source : SourceBitString n m) :
    ℕ → RawFiniteSourceCardState source → RawFiniteSourceCardState source
  | 0, state => state
  | steps + 1, state =>
      rawFiniteSourceCardRun source steps
        (rawFiniteSourceCardStep source state)

theorem rawFiniteSourceCardRun_embed
    {n m : ℕ} (source : SourceBitString n m) (steps : ℕ)
    (state : RawFiniteSourceCardState source) :
    rawSourceCardStreamRun source steps (rawFiniteSourceCardEmbed source state) =
      rawFiniteSourceCardEmbed source (rawFiniteSourceCardRun source steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [rawSourceCardStreamRun, rawFiniteSourceCardRun]
      rw [rawFiniteSourceCardStep_embed]
      exact ih (state := rawFiniteSourceCardStep source state)

/-- Started at head `0` in the start state, the card check halts after
`(rawSourceRowsTapeWord source).length + 1` steps with `rawSourceRowsCardMachineValid? source`. -/
theorem rawFiniteSourceCardRun_initial_eq_halted
    {n m : ℕ} (source : SourceBitString n m) :
    rawFiniteSourceCardRun source
        ((rawSourceRowsTapeWord source).length + 1)
        (.running 0 .start) =
      .halted (rawSourceRowsCardMachineValid? source) := by
  have hstream := rawSourceCardStreamRun_initial_eq_physical source
  have hembed := rawFiniteSourceCardRun_embed source
    ((rawSourceRowsTapeWord source).length + 1) (.running 0 .start)
  have hfin :
      rawFiniteSourceCardEmbed source
          (rawFiniteSourceCardRun source
            ((rawSourceRowsTapeWord source).length + 1) (.running 0 .start)) =
        .halted (rawSourceRowsCardMachineValid? source) := by
    rw [← hembed]
    simpa [rawFiniteSourceCardEmbed] using hstream
  cases hstate : rawFiniteSourceCardRun source
      ((rawSourceRowsTapeWord source).length + 1) (.running 0 .start) with
  | running head state =>
      simp [hstate, rawFiniteSourceCardEmbed] at hfin
  | halted valid =>
      simp [hstate, rawFiniteSourceCardEmbed] at hfin
      exact congrArg (fun b => RawFiniteSourceCardState.halted b) hfin

/-- The list-based thinness-scan state of a cursor `i` into `rawSourceThinIndexPairs m`: the
suffix of pairs from position `i` on, with the same accumulated value. -/
def rawFiniteThinEmbed
    {n m : ℕ} (source : SourceBitString n m) :
    RawFiniteBoolCursorState (Fin m × Fin m) (rawSourceThinIndexPairs m) →
      RawSourceThinPairStreamState source
  | .running cursor valid =>
      .running ((rawSourceThinIndexPairs m).drop cursor.val) valid
  | .halted valid => .halted valid

theorem rawFiniteThinStep_embed
    {n m : ℕ} (source : SourceBitString n m)
    (state : RawFiniteBoolCursorState (Fin m × Fin m) (rawSourceThinIndexPairs m)) :
    rawSourceThinPairStreamStep source (rawFiniteThinEmbed source state) =
      rawFiniteThinEmbed source
        (rawFiniteBoolCursorStep (rawSourceThinIndexPairs m)
          (rawSourceThinPairPhysical? source) state) := by
  cases state with
  | running cursor valid =>
      by_cases h : cursor.val < (rawSourceThinIndexPairs m).length
      · simp only [rawSourceThinPairStreamStep, rawFiniteBoolCursorStep,
          rawFiniteThinEmbed, h]
        rw [List.drop_eq_getElem_cons h]
        rfl
      · have hcursor : cursor.val = (rawSourceThinIndexPairs m).length := by omega
        simp [rawSourceThinPairStreamStep, rawFiniteBoolCursorStep,
          rawFiniteThinEmbed, hcursor]
  | halted valid => rfl

/-- The list-based degree-scan state of a cursor `i` into `Raw.finList n`: the suffix of
variables from position `i` on, with the same accumulated value. -/
def rawFiniteDegreeEmbed
    {n m : ℕ} (source : SourceBitString n m) :
    RawFiniteBoolCursorState (Fin n) (Raw.finList n) →
      RawSourceDegreeVariableStreamState source
  | .running cursor valid =>
      .running ((Raw.finList n).drop cursor.val) valid
  | .halted valid => .halted valid

theorem rawFiniteDegreeStep_embed
    {n m : ℕ} (source : SourceBitString n m)
    (state : RawFiniteBoolCursorState (Fin n) (Raw.finList n)) :
    rawSourceDegreeVariableStreamStep source (rawFiniteDegreeEmbed source state) =
      rawFiniteDegreeEmbed source
        (rawFiniteBoolCursorStep (Raw.finList n)
          (rawSourceDegreeVariablePhysical? source) state) := by
  cases state with
  | running cursor valid =>
      by_cases h : cursor.val < (Raw.finList n).length
      · simp only [rawSourceDegreeVariableStreamStep, rawFiniteBoolCursorStep,
          rawFiniteDegreeEmbed, h]
        rw [List.drop_eq_getElem_cons h]
        rfl
      · have hcursor : cursor.val = (Raw.finList n).length := by omega
        simp [rawSourceDegreeVariableStreamStep, rawFiniteBoolCursorStep,
          rawFiniteDegreeEmbed, hcursor]
  | halted valid => rfl

/-- Finite-state form of `RawPhysicalSourceRelationTableOutputState`: the card, thinness and
degree phases use the cursor states above; the canonical relation-table phase and the halted
result are as in the list-based runtime. -/
inductive RawFinitePhysicalSourceRelationTableOutputState
    (n m ell k : ℕ) (source : SourceBitString n m) where
  | card (state : RawFiniteSourceCardState source) :
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | thin (state : RawFiniteBoolCursorState
      (Fin m × Fin m) (rawSourceThinIndexPairs m)) :
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | degree (state : RawFiniteBoolCursorState (Fin n) (Raw.finList n)) :
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | canonical (state : RawCanonicalSourceRelationTableOutputState n m ell k) :
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | halted (result : RawCanonicalSourceRelationTableOutputResult m ell k) :
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  deriving DecidableEq, Fintype

/-- Include a state of the canonical runtime `RawCanonicalSourceRelationTableOutputState`,
sending its halted states to the outer `halted` constructor. -/
def rawFinitePhysicalCanonicalEmbed
    {n m ell k : ℕ} (source : SourceBitString n m) :
    RawCanonicalSourceRelationTableOutputState n m ell k →
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | .checkCard source' => .canonical (.checkCard source')
  | .checkThin source' => .canonical (.checkThin source')
  | .checkDegree source' => .canonical (.checkDegree source')
  | .scanning source' state' => .canonical (.scanning source' state')
  | .output table state' => .canonical (.output table state')
  | .halted result => .halted result

/-- One step of the finite runtime. It runs the card check, then the thinness check over all
ordered pairs of equations, then the degree check over all variables, halting with `none` as soon
as a check fails; once all three pass, it runs the canonical relation-table runtime from
`rawPhysicalSourceRelationTableOutputCanonicalInitial source`. -/
def rawFinitePhysicalSourceRelationTableOutputStep
    {n m ell k : ℕ} (source : SourceBitString n m) :
    RawFinitePhysicalSourceRelationTableOutputState n m ell k source →
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | .card (.running head state) =>
      match rawFiniteSourceCardStep source (.running head state) with
      | .running head' state' => .card (.running head' state')
      | .halted valid => .card (.halted valid)
  | .card (.halted valid) =>
      if valid = true then
        .thin (.running 0 true)
      else
        .halted none
  | .thin (.running cursor valid) =>
      match rawFiniteBoolCursorStep (rawSourceThinIndexPairs m)
          (rawSourceThinPairPhysical? source) (.running cursor valid) with
      | .running cursor' valid' => .thin (.running cursor' valid')
      | .halted valid' => .thin (.halted valid')
  | .thin (.halted valid) =>
      if valid = true then
        .degree (.running 0 true)
      else
        .halted none
  | .degree (.running cursor valid) =>
      match rawFiniteBoolCursorStep (Raw.finList n)
          (rawSourceDegreeVariablePhysical? source) (.running cursor valid) with
      | .running cursor' valid' => .degree (.running cursor' valid')
      | .halted valid' => .degree (.halted valid')
  | .degree (.halted valid) =>
      if valid = true then
        .canonical (rawPhysicalSourceRelationTableOutputCanonicalInitial (ell := ell) (k := k) source)
      else
        .halted none
  | .canonical state =>
      rawFinitePhysicalCanonicalEmbed source
        (rawCanonicalSourceRelationTableOutputStep state)
  | .halted result => .halted result

/-- The initial state: the card check with head `0` and the row checker in its start state.
The hypothesis `1 ≤ ell` is not used. -/
def rawFinitePhysicalSourceRelationTableOutputInitial
    {n m ell k : ℕ} (_hell : 1 ≤ ell) (source : SourceBitString n m) :
    RawFinitePhysicalSourceRelationTableOutputState n m ell k source :=
  .card (.running 0 .start)

/-- `steps` iterations of `rawFinitePhysicalSourceRelationTableOutputStep`. -/
def rawFinitePhysicalSourceRelationTableOutputRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    ℕ → RawFinitePhysicalSourceRelationTableOutputState n m ell k source →
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source
  | 0, state => state
  | steps + 1, state =>
      rawFinitePhysicalSourceRelationTableOutputRun hell source steps
        (rawFinitePhysicalSourceRelationTableOutputStep source state)

theorem rawFinitePhysicalSourceRelationTableOutputRun_card_running
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (head : Fin ((rawSourceRowsTapeWord source).length + 1)) (steps : ℕ)
    (state : RawSourceRowState)
    (hbound : head.val + steps ≤ (rawSourceRowsTapeWord source).length + 1) :
    rawFinitePhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source steps
        (.card (.running head state)) =
      .card (rawFiniteSourceCardRun source steps (.running head state)) := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      have hprefix : head.val + steps ≤ (rawSourceRowsTapeWord source).length := by
        omega
      by_cases hhead : head.val < (rawSourceRowsTapeWord source).length
      · rw [rawFinitePhysicalSourceRelationTableOutputRun]
        simp [rawFinitePhysicalSourceRelationTableOutputStep,
          rawFiniteSourceCardRun, rawFiniteSourceCardStep, hhead]
        have hnext : (head.val + 1) + steps ≤
            (rawSourceRowsTapeWord source).length + 1 := by
          omega
        exact ih (head := ⟨head.val + 1, by omega⟩)
          (state := rawSourceRowNext state
            (rawSourceRowTape (rawSourceRowsTapeWord source) head.val)) (by
              simpa using hnext)
      · have hzero : steps = 0 := by omega
        subst steps
        simp [rawFinitePhysicalSourceRelationTableOutputRun,
          rawFinitePhysicalSourceRelationTableOutputStep,
          rawFiniteSourceCardRun, rawFiniteSourceCardStep, hhead]

theorem rawFinitePhysicalSourceRelationTableOutputRun_card_initial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawFinitePhysicalSourceRelationTableOutputRun
        (n := n) (m := m) (ell := ell) (k := k) hell source
        ((rawSourceRowsTapeWord source).length + 1)
        (rawFinitePhysicalSourceRelationTableOutputInitial hell source) =
      .card (.halted (rawSourceRowsCardMachineValid? source)) := by
  have hrun := rawFinitePhysicalSourceRelationTableOutputRun_card_running
    (n := n) (m := m) (ell := ell) (k := k) hell source
    (head := ⟨0, Nat.zero_lt_succ _⟩)
    (steps := (rawSourceRowsTapeWord source).length + 1)
    (state := .start) (by simp)
  have hcard :
      rawFiniteSourceCardRun source
          ((rawSourceRowsTapeWord source).length + 1)
          (.running ⟨0, Nat.zero_lt_succ _⟩ .start) =
        .halted (rawSourceRowsCardMachineValid? source) := by
    simpa using rawFiniteSourceCardRun_initial_eq_halted source
  calc
    rawFinitePhysicalSourceRelationTableOutputRun hell source
        ((rawSourceRowsTapeWord source).length + 1)
        (rawFinitePhysicalSourceRelationTableOutputInitial hell source) =
        rawFinitePhysicalSourceRelationTableOutputRun hell source
          ((rawSourceRowsTapeWord source).length + 1)
          (.card (.running ⟨0, Nat.zero_lt_succ _⟩ .start)) := by
      rfl
    _ = .card (rawFiniteSourceCardRun source
          ((rawSourceRowsTapeWord source).length + 1)
          (.running ⟨0, Nat.zero_lt_succ _⟩ .start)) := hrun
    _ = .card (.halted (rawSourceRowsCardMachineValid? source)) :=
      congrArg (fun state : RawFiniteSourceCardState source =>
        RawFinitePhysicalSourceRelationTableOutputState.card
          (n := n) (m := m) (ell := ell) (k := k) state) hcard

/-- The map to the list-based runtime state, replacing each cursor by the head position or list
suffix it stands for. -/
def rawFinitePhysicalSourceRelationTableOutputEmbed
    {n m ell k : ℕ} (source : SourceBitString n m) :
    RawFinitePhysicalSourceRelationTableOutputState n m ell k source →
      RawPhysicalSourceRelationTableOutputState n m ell k source
  | .card state => .card (rawFiniteSourceCardEmbed source state)
  | .thin state => .thin (rawFiniteThinEmbed source state)
  | .degree state => .degree (rawFiniteDegreeEmbed source state)
  | .canonical state =>
      rawPhysicalSourceRelationTableOutputCanonicalEmbed source state
  | .halted result => .halted result

/-- The embedding into the list-based runtime commutes with one step. -/
theorem rawFinitePhysicalSourceRelationTableOutputStep_embed
    {n m ell k : ℕ} (source : SourceBitString n m)
    (state : RawFinitePhysicalSourceRelationTableOutputState n m ell k source) :
    rawPhysicalSourceRelationTableOutputStep source
        (rawFinitePhysicalSourceRelationTableOutputEmbed source state) =
      rawFinitePhysicalSourceRelationTableOutputEmbed source
        (rawFinitePhysicalSourceRelationTableOutputStep source state) := by
  cases state with
  | card state =>
      cases state with
      | running head state =>
          have hstep := rawFiniteSourceCardStep_embed source (.running head state)
          simp only [rawFiniteSourceCardEmbed] at hstep
          simp only [rawPhysicalSourceRelationTableOutputStep,
            rawFinitePhysicalSourceRelationTableOutputStep,
            rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawFiniteSourceCardEmbed]
          rw [hstep]
          cases hstate : rawFiniteSourceCardStep source (.running head state) <;>
            simp
      | halted valid =>
          by_cases hvalid : valid = true <;>
            simp [rawPhysicalSourceRelationTableOutputStep,
              rawFinitePhysicalSourceRelationTableOutputStep,
              rawFinitePhysicalSourceRelationTableOutputEmbed,
              rawFiniteSourceCardEmbed, rawFiniteThinEmbed, hvalid]
  | thin state =>
      cases state with
      | running cursor valid =>
          have hstep := rawFiniteThinStep_embed source (.running cursor valid)
          simp only [rawFiniteThinEmbed] at hstep
          simp only [rawPhysicalSourceRelationTableOutputStep,
            rawFinitePhysicalSourceRelationTableOutputStep,
            rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawFiniteThinEmbed]
          rw [hstep]
          cases hstate : rawFiniteBoolCursorStep (rawSourceThinIndexPairs m)
              (rawSourceThinPairPhysical? source) (.running cursor valid) <;>
            simp
      | halted valid =>
          by_cases hvalid : valid = true <;>
            simp [rawPhysicalSourceRelationTableOutputStep,
              rawFinitePhysicalSourceRelationTableOutputStep,
              rawFinitePhysicalSourceRelationTableOutputEmbed,
              rawFiniteThinEmbed, rawFiniteDegreeEmbed, hvalid]
  | degree state =>
      cases state with
      | running cursor valid =>
          have hstep := rawFiniteDegreeStep_embed source (.running cursor valid)
          simp only [rawFiniteDegreeEmbed] at hstep
          simp only [rawPhysicalSourceRelationTableOutputStep,
            rawFinitePhysicalSourceRelationTableOutputStep,
            rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawFiniteDegreeEmbed]
          rw [hstep]
          cases hstate : rawFiniteBoolCursorStep (Raw.finList n)
              (rawSourceDegreeVariablePhysical? source) (.running cursor valid) <;>
            simp
      | halted valid =>
          by_cases hvalid : valid = true <;>
            simp [rawPhysicalSourceRelationTableOutputStep,
              rawFinitePhysicalSourceRelationTableOutputStep,
              rawFinitePhysicalSourceRelationTableOutputEmbed,
              rawFiniteDegreeEmbed,
              rawPhysicalSourceRelationTableOutputCanonicalEmbed,
              rawPhysicalSourceRelationTableOutputCanonicalInitial, hvalid]
  | canonical state =>
      simp only [rawFinitePhysicalSourceRelationTableOutputStep,
        rawFinitePhysicalSourceRelationTableOutputEmbed]
      rw [rawPhysicalSourceRelationTableOutputStep_canonical_embed]
      cases hstate : rawCanonicalSourceRelationTableOutputStep state <;>
        simp [rawFinitePhysicalCanonicalEmbed,
          rawPhysicalSourceRelationTableOutputCanonicalEmbed]
  | halted result => rfl

/-- The embedding into the list-based runtime commutes with `steps` steps. -/
theorem rawFinitePhysicalSourceRelationTableOutputRun_embed
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (steps : ℕ) (state : RawFinitePhysicalSourceRelationTableOutputState n m ell k source) :
    rawPhysicalSourceRelationTableOutputRun hell source steps
        (rawFinitePhysicalSourceRelationTableOutputEmbed source state) =
      rawFinitePhysicalSourceRelationTableOutputEmbed source
        (rawFinitePhysicalSourceRelationTableOutputRun hell source steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [rawPhysicalSourceRelationTableOutputRun,
        rawFinitePhysicalSourceRelationTableOutputStep_embed]
      simpa [rawFinitePhysicalSourceRelationTableOutputRun] using
        (ih (state := rawFinitePhysicalSourceRelationTableOutputStep source state))

/-- A step never produces a halted state of the inner canonical runtime: those are always sent
to the outer `halted` constructor. -/
theorem rawFinitePhysicalSourceRelationTableOutputStep_ne_canonical_halted
    {n m ell k : ℕ} (source : SourceBitString n m)
    (state : RawFinitePhysicalSourceRelationTableOutputState n m ell k source)
    (result : RawCanonicalSourceRelationTableOutputResult m ell k) :
    rawFinitePhysicalSourceRelationTableOutputStep source state ≠
      .canonical (.halted result) := by
  cases state with
  | card state =>
      cases state with
      | running head state' =>
          cases hstep : rawFiniteSourceCardStep source (.running head state') <;>
            simp [rawFinitePhysicalSourceRelationTableOutputStep, hstep]
      | halted valid =>
          by_cases hvalid : valid = true <;>
            simp [rawFinitePhysicalSourceRelationTableOutputStep, hvalid]
  | thin state =>
      cases state with
      | running cursor valid =>
          cases hstep : rawFiniteBoolCursorStep (rawSourceThinIndexPairs m)
              (rawSourceThinPairPhysical? source) (.running cursor valid) <;>
            simp [rawFinitePhysicalSourceRelationTableOutputStep, hstep]
      | halted valid =>
          by_cases hvalid : valid = true <;>
            simp [rawFinitePhysicalSourceRelationTableOutputStep, hvalid]
  | degree state =>
      cases state with
      | running cursor valid =>
          cases hstep : rawFiniteBoolCursorStep (Raw.finList n)
              (rawSourceDegreeVariablePhysical? source) (.running cursor valid) <;>
            simp [rawFinitePhysicalSourceRelationTableOutputStep, hstep]
      | halted valid =>
          by_cases hvalid : valid = true <;>
            simp [rawFinitePhysicalSourceRelationTableOutputStep,
              rawPhysicalSourceRelationTableOutputCanonicalInitial, hvalid]
  | canonical state =>
      cases hstate : rawCanonicalSourceRelationTableOutputStep state <;>
        simp [rawFinitePhysicalSourceRelationTableOutputStep, hstate,
          rawFinitePhysicalCanonicalEmbed]
  | halted result' =>
      simp [rawFinitePhysicalSourceRelationTableOutputStep]

theorem rawFinitePhysicalSourceRelationTableOutputRun_ne_canonical_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (steps : ℕ) (state : RawFinitePhysicalSourceRelationTableOutputState n m ell k source)
    (hstate : ∀ result, state ≠ .canonical (.halted result)) :
    ∀ result, rawFinitePhysicalSourceRelationTableOutputRun hell source steps state ≠
      .canonical (.halted result) := by
  induction steps generalizing state with
  | zero => exact hstate
  | succ steps ih =>
      intro result
      apply ih (state := rawFinitePhysicalSourceRelationTableOutputStep source state)
      intro result'
      exact rawFinitePhysicalSourceRelationTableOutputStep_ne_canonical_halted source state result'

/-- If the list-based run from the embedded state halts with `result`, and the finite run is not
in an inner halted canonical state, then the finite run also halts with `result`. -/
theorem rawFinitePhysicalSourceRelationTableOutputRun_eq_of_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (steps : ℕ) (state : RawFinitePhysicalSourceRelationTableOutputState n m ell k source)
    (hnot : ∀ result',
      rawFinitePhysicalSourceRelationTableOutputRun hell source steps state ≠
        .canonical (.halted result'))
    (result : RawCanonicalSourceRelationTableOutputResult m ell k)
    (h : rawPhysicalSourceRelationTableOutputRun hell source steps
        (rawFinitePhysicalSourceRelationTableOutputEmbed source state) =
        .halted result) :
    rawFinitePhysicalSourceRelationTableOutputRun hell source steps state =
      .halted result := by
  have hembed := rawFinitePhysicalSourceRelationTableOutputRun_embed
    hell source steps state
  cases hstate : rawFinitePhysicalSourceRelationTableOutputRun hell source steps state with
  | card state' =>
      rw [hstate] at hembed
      rw [h] at hembed
      simp [rawFinitePhysicalSourceRelationTableOutputEmbed] at hembed
  | thin state' =>
      rw [hstate] at hembed
      rw [h] at hembed
      simp [rawFinitePhysicalSourceRelationTableOutputEmbed] at hembed
  | degree state' =>
      rw [hstate] at hembed
      rw [h] at hembed
      simp [rawFinitePhysicalSourceRelationTableOutputEmbed] at hembed
  | canonical state' =>
      cases state' with
      | checkCard source' =>
          rw [hstate] at hembed
          rw [h] at hembed
          simp [rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawPhysicalSourceRelationTableOutputCanonicalEmbed] at hembed
      | checkThin source' =>
          rw [hstate] at hembed
          rw [h] at hembed
          simp [rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawPhysicalSourceRelationTableOutputCanonicalEmbed] at hembed
      | checkDegree source' =>
          rw [hstate] at hembed
          rw [h] at hembed
          simp [rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawPhysicalSourceRelationTableOutputCanonicalEmbed] at hembed
      | scanning source' state'' =>
          rw [hstate] at hembed
          rw [h] at hembed
          simp [rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawPhysicalSourceRelationTableOutputCanonicalEmbed] at hembed
      | output table state'' =>
          rw [hstate] at hembed
          rw [h] at hembed
          simp [rawFinitePhysicalSourceRelationTableOutputEmbed,
            rawPhysicalSourceRelationTableOutputCanonicalEmbed] at hembed
      | halted result' =>
          exfalso
          exact hnot result' hstate
  | halted result' =>
      rw [hstate] at hembed
      rw [h] at hembed
      simpa [rawFinitePhysicalSourceRelationTableOutputEmbed] using hembed.symm

/-- After `rawPhysicalSourceRelationTableOutputTransitionCount source` steps from its initial
state, the finite runtime halts with the canonical relation table of `source` and its fixed-width
wire when the card, thinness and degree checks all pass, and with `none` otherwise. -/
theorem rawFinitePhysicalSourceRelationTableOutputRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawFinitePhysicalSourceRelationTableOutputRun hell source
        (rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source)
        (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source) =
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
  let steps := rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source
  have hrun := rawFinitePhysicalSourceRelationTableOutputRun_embed
    (k := k) hell source steps
      (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source)
  have hnot := rawFinitePhysicalSourceRelationTableOutputRun_ne_canonical_halted
    (k := k) hell source steps
      (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source)
      (by
        intro result
        simp [rawFinitePhysicalSourceRelationTableOutputInitial])
  have hinit : rawFinitePhysicalSourceRelationTableOutputEmbed source
        (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source) =
      rawPhysicalSourceRelationTableOutputInitial (k := k) hell source := by
    rfl
  rw [hinit] at hrun
  by_cases hcard : rawSourceRowsCardMachineValid? source = true
  · by_cases hthin : rawSourceThinPhysical? source = true
    · by_cases hdegree : rawSourceDegreePhysical? source = true
      · have htarget :
            rawPhysicalSourceRelationTableOutputRun hell source steps
              (rawPhysicalSourceRelationTableOutputInitial (k := k) hell source) =
              .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                (ell := ell) (k := k) source,
                fixedWidthRelationTableWire
                  (rawCanonicalSourceRelationTableOutputTable
                    (ell := ell) (k := k) source)⟩) := by
          simpa [steps, hcard, hthin, hdegree] using
            (rawPhysicalSourceRelationTableOutputRun_initial_eq_wire hell source)
        have hfin := rawFinitePhysicalSourceRelationTableOutputRun_eq_of_halted
          (k := k) hell source steps
          (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source)
          hnot
          (some ⟨rawCanonicalSourceRelationTableOutputTable
            (ell := ell) (k := k) source,
            fixedWidthRelationTableWire
              (rawCanonicalSourceRelationTableOutputTable
                (ell := ell) (k := k) source)⟩)
          (by rw [hinit]; exact htarget)
        simpa [steps, hcard, hthin, hdegree] using hfin
      · have htarget :
            rawPhysicalSourceRelationTableOutputRun hell source steps
              (rawPhysicalSourceRelationTableOutputInitial (k := k) hell source) =
              .halted none := by
          simpa [steps, hcard, hthin, hdegree] using
            (rawPhysicalSourceRelationTableOutputRun_initial_eq_wire hell source)
        have hfin := rawFinitePhysicalSourceRelationTableOutputRun_eq_of_halted
          (k := k) hell source steps
          (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source)
          hnot
          none (by rw [hinit]; exact htarget)
        simpa [steps, hcard, hthin, hdegree] using hfin
    · have htarget :
          rawPhysicalSourceRelationTableOutputRun hell source steps
            (rawPhysicalSourceRelationTableOutputInitial (k := k) hell source) =
            .halted none := by
        simpa [steps, hcard, hthin] using
          (rawPhysicalSourceRelationTableOutputRun_initial_eq_wire hell source)
      have hfin := rawFinitePhysicalSourceRelationTableOutputRun_eq_of_halted
        (k := k) hell source steps
        (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source)
        hnot
        none (by rw [hinit]; exact htarget)
      simpa [steps, hcard, hthin] using hfin
  · have htarget :
        rawPhysicalSourceRelationTableOutputRun hell source steps
          (rawPhysicalSourceRelationTableOutputInitial (k := k) hell source) =
          .halted none := by
      simpa [steps, hcard] using
        (rawPhysicalSourceRelationTableOutputRun_initial_eq_wire hell source)
    have hfin := rawFinitePhysicalSourceRelationTableOutputRun_eq_of_halted
      (k := k) hell source steps
      (rawFinitePhysicalSourceRelationTableOutputInitial (k := k) hell source)
      hnot
      none (by rw [hinit]; exact htarget)
    simpa [steps, hcard] using hfin

end
end ComputationalEncoding
end UniqueGames.KMS
