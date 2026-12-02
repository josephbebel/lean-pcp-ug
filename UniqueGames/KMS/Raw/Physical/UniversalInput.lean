import UniqueGames.KMS.Raw.Physical.FiniteInput
import PCP.BGHSV05.Machine.Universal.Compiler

/-!
# KMS: universal-table form of the input machine

The input machine of `UniqueGames.KMS.Raw.Physical.FiniteInput` depends on `n`, `m`, `ell` and `k`
but not on the source bits. This file compiles it to a universal machine table with
`universalTableOfTuringMachine` and computes its run on the encoded input
`rawSourceThinInputWord bits`
(`rawFinitePhysicalSourceRelationTableOutputInputUniversalRun_initial_eq_wire`): after
`(rawSourceThinInputWord bits).length + 1 + rawPhysicalSourceRelationTableOutputTransitionCount
bits` steps, the runtime has halted, with the canonical relation table and its wire when the three
source checks pass and with `none` otherwise.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration

noncomputable section

/-- In the runtime phase the input machine leaves the tape and head unchanged and advances the
finite runtime by one step per step. -/
theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_runtime
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (steps : ℕ) (tape : ℕ → Bool) (head : ℕ)
    (state : RawFinitePhysicalSourceRelationTableOutputState n m ell k source) :
    TapeConfig.run
        (rawFinitePhysicalSourceRelationTableOutputInputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell) steps
        { tape := tape
          head := head
          state := .runtime source state } =
      { tape := tape
        head := head
        state := .runtime source
          (rawFinitePhysicalSourceRelationTableOutputRun hell source steps state) } := by
  induction steps generalizing tape head state with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ]
      simp [rawFinitePhysicalSourceRelationTableOutputInputMachine,
        rawFinitePhysicalSourceRelationTableOutputInputNext,
        rawFinitePhysicalSourceRelationTableOutputInputMove,
        TapeConfig.step, TapeConfig.move, Function.update_eq_self]
      exact ih (tape := tape) (head := head)
        (state := rawFinitePhysicalSourceRelationTableOutputStep source state)

/-- On the encoded input, the input machine reaches, after reading the input and running the
finite runtime for `rawPhysicalSourceRelationTableOutputTransitionCount bits` steps, the halted
runtime state: the canonical relation table and its wire when the card, thinness and degree checks
pass, and `none` otherwise. -/
theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m) :
    TapeConfig.run
        (rawFinitePhysicalSourceRelationTableOutputInputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell)
        ((rawSourceThinInputWord bits).length + 1 +
          rawPhysicalSourceRelationTableOutputTransitionCount
            (n := n) (m := m) (ell := ell) (k := k) bits)
        (TapeConfig.loadWord false
          (rawFinitePhysicalSourceRelationTableOutputInputInitial
            (n := n) (m := m) (ell := ell) (k := k))
          (rawSourceThinInputWord bits)) =
      { tape := universalLoadTape (rawSourceThinInputWord bits)
        head := (rawSourceThinInputWord bits).length + 1
        state := .runtime bits
          (if _hcard : rawSourceRowsCardMachineValid? bits = true then
            if _hthin : rawSourceThinPhysical? bits = true then
              if _hdegree : rawSourceDegreePhysical? bits = true then
                .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                    (ell := ell) (k := k) bits,
                  fixedWidthRelationTableWire
                    (rawCanonicalSourceRelationTableOutputTable
                      (ell := ell) (k := k) bits)⟩)
              else .halted none
            else .halted none
          else .halted none) } := by
  rw [TapeConfig.run_add]
  rw [rawFinitePhysicalSourceRelationTableOutputInputMachine_run_encodedInput]
  rw [rawFinitePhysicalSourceRelationTableOutputInputMachine_run_runtime]
  rw [rawFinitePhysicalSourceRelationTableOutputRun_initial_eq_wire]

/-- The universal machine table compiled from the input machine, started in its initial state. -/
noncomputable def rawFinitePhysicalSourceRelationTableOutputInputUniversalTable
    {n m ell k : ℕ} (hell : 1 ≤ ell) : UniversalMachineTable :=
  universalTableOfTuringMachine
    (rawFinitePhysicalSourceRelationTableOutputInputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell)
    (rawFinitePhysicalSourceRelationTableOutputInputInitial
      (n := n) (m := m) (ell := ell) (k := k))

/-- The compiled table, loaded with `rawSourceThinInputWord bits`, reaches after the same number of
steps the configuration that encodes the halted run of the input machine described in
`rawFinitePhysicalSourceRelationTableOutputInputMachine_run_initial_eq_wire`. -/
theorem rawFinitePhysicalSourceRelationTableOutputInputUniversalRun_initial_eq_wire
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m) :
    universalTableRun
        (rawFinitePhysicalSourceRelationTableOutputInputUniversalTable
          (n := n) (m := m) (ell := ell) (k := k) hell)
        ((rawSourceThinInputWord bits).length + 1 +
          rawPhysicalSourceRelationTableOutputTransitionCount
            (n := n) (m := m) (ell := ell) (k := k) bits)
        (UniversalTableConfig.load
          (rawFinitePhysicalSourceRelationTableOutputInputUniversalTable
            (n := n) (m := m) (ell := ell) (k := k) hell)
          (rawSourceThinInputWord bits) []) =
      universalTableConfigOfTape
        (rawFinitePhysicalSourceRelationTableOutputInputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell)
        (rawFinitePhysicalSourceRelationTableOutputInputInitial
          (n := n) (m := m) (ell := ell) (k := k))
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := (rawSourceThinInputWord bits).length + 1
          state := .runtime bits
            (if _hcard : rawSourceRowsCardMachineValid? bits = true then
              if _hthin : rawSourceThinPhysical? bits = true then
                if _hdegree : rawSourceDegreePhysical? bits = true then
                  .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                      (ell := ell) (k := k) bits,
                    fixedWidthRelationTableWire
                      (rawCanonicalSourceRelationTableOutputTable
                        (ell := ell) (k := k) bits)⟩)
                else .halted none
              else .halted none
            else .halted none) } := by
  unfold rawFinitePhysicalSourceRelationTableOutputInputUniversalTable
  rw [universalTableRun_loaded_of_tape]
  rw [rawFinitePhysicalSourceRelationTableOutputInputMachine_run_initial_eq_wire]

end
end ComputationalEncoding
end UniqueGames.KMS
