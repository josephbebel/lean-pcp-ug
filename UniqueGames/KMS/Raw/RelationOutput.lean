import UniqueGames.KMS.Encoding.RelationWire
import PCP.BGHSV05.Machine.Universal.Compiler

/-!
# KMS: writing a relation table as a fixed-width wire

A relation table is a finite set of Boolean words of a fixed width `w`. This file defines a
finite-state pass that writes the row-major wire `fixedWidthRelationTableWire table` into a buffer,
one bit per step, and proves that it halts with that wire after `table.toList.length * w + 1`
steps (`rawFixedWidthRelationTableOutputRun_initial_eq_wire`). It then compiles the pass to a
universal machine table (`rawFixedWidthRelationTableOutputUniversalRun_initial_eq_wire`). The table
is a parameter of the pass, not computed by it: the state type depends on the table, and the step
count is the length of the wire.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

noncomputable section

/-- State of the output pass for `table`: running with a cursor in `0, …, |table| * w` and the
buffer written so far, or halted with the final buffer. -/
inductive RawFixedWidthRelationTableOutputState {w : ℕ}
    (table : Finset (Fin w → Bool)) where
  | running (cursor : Fin (table.toList.length * w + 1))
      (bits : Fin (table.toList.length * w) → Bool)
  | halted (bits : Fin (table.toList.length * w) → Bool)
  deriving DecidableEq, Fintype

/-- One step of the output pass: at a cursor `i` below the wire length, write bit `i` of
`fixedWidthRelationTableWire table` into the buffer and advance; at the end, halt. -/
def rawFixedWidthRelationTableOutputStep {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    RawFixedWidthRelationTableOutputState table →
      RawFixedWidthRelationTableOutputState table
  | .running cursor bits =>
      if h : cursor.val < table.toList.length * w then
        .running ⟨cursor.val + 1, by omega⟩
          (Function.update bits ⟨cursor.val, h⟩
            (fixedWidthRelationTableWire table ⟨cursor.val, h⟩))
      else
        .halted bits
  | .halted bits => .halted bits

/-- `steps` iterations of `rawFixedWidthRelationTableOutputStep`. -/
def rawFixedWidthRelationTableOutputRun {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    Nat → RawFixedWidthRelationTableOutputState table →
      RawFixedWidthRelationTableOutputState table
  | 0, state => state
  | steps + 1, state => rawFixedWidthRelationTableOutputStep table
      (rawFixedWidthRelationTableOutputRun table steps state)

/-- The initial state: cursor `0` and an all-`false` buffer. -/
def rawFixedWidthRelationTableOutputInitial {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    RawFixedWidthRelationTableOutputState table :=
  .running ⟨0, by omega⟩ (fun _ => false)

/-- The buffer after `filled` bits have been written: the first `filled` bits of the wire,
`false` elsewhere. -/
def rawFixedWidthRelationTableOutputPrefix {w : ℕ}
    (table : Finset (Fin w → Bool)) (filled : ℕ) :
    Fin (table.toList.length * w) → Bool :=
  fun i => if i.val < filled then fixedWidthRelationTableWire table i else false

theorem rawFixedWidthRelationTableOutputPrefix_succ {w : ℕ}
    (table : Finset (Fin w → Bool)) (filled : ℕ)
    (hfilled : filled < table.toList.length * w) :
    Function.update (rawFixedWidthRelationTableOutputPrefix table filled)
        ⟨filled, hfilled⟩ (fixedWidthRelationTableWire table ⟨filled, hfilled⟩) =
      rawFixedWidthRelationTableOutputPrefix table (filled + 1) := by
  funext i
  by_cases hi : i.val = filled
  · have hi' : i = ⟨filled, hfilled⟩ := Fin.ext hi
    subst i
    rw [Function.update_self]
    simp only [rawFixedWidthRelationTableOutputPrefix]
    rw [ite_eq_left (by omega)]
  · by_cases hlt : i.val < filled
    · have hne : i ≠ ⟨filled, hfilled⟩ := by
        intro h
        exact hi (Fin.ext_iff.mp h)
      rw [Function.update_of_ne hne]
      simp only [rawFixedWidthRelationTableOutputPrefix]
      rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · have hge : filled < i.val := by omega
      have hlt' : ¬ i.val < filled + 1 := by omega
      have hne : i ≠ ⟨filled, hfilled⟩ := by
        intro h
        exact hi (Fin.ext_iff.mp h)
      rw [Function.update_of_ne hne]
      simp only [rawFixedWidthRelationTableOutputPrefix]
      rw [ite_eq_right hlt, ite_eq_right hlt']

theorem rawFixedWidthRelationTableOutputRun_initial_eq_running {w : ℕ}
    (table : Finset (Fin w → Bool))
    {steps : ℕ} (hsteps : steps ≤ table.toList.length * w) :
    rawFixedWidthRelationTableOutputRun table steps
        (rawFixedWidthRelationTableOutputInitial table) =
      .running ⟨steps, by omega⟩
        (rawFixedWidthRelationTableOutputPrefix table steps) := by
  induction steps with
  | zero =>
      simp [rawFixedWidthRelationTableOutputRun,
        rawFixedWidthRelationTableOutputInitial]
      funext i
      simp [rawFixedWidthRelationTableOutputPrefix]
  | succ steps ih =>
      have hsteps' : steps ≤ table.toList.length * w := by omega
      have hlt : steps < table.toList.length * w := by omega
      have hlt' : steps < table.card * w := by
        simpa only [Finset.length_toList] using hlt
      rw [rawFixedWidthRelationTableOutputRun, ih hsteps']
      simp [rawFixedWidthRelationTableOutputStep, hlt',
        Finset.length_toList, rawFixedWidthRelationTableOutputPrefix_succ]

/-- Started from the initial state, the output pass halts after `table.toList.length * w + 1`
steps with the row-major wire `fixedWidthRelationTableWire table` in its buffer. -/
theorem rawFixedWidthRelationTableOutputRun_initial_eq_wire {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    rawFixedWidthRelationTableOutputRun table (table.toList.length * w + 1)
        (rawFixedWidthRelationTableOutputInitial table) =
      .halted (fixedWidthRelationTableWire table) := by
  rw [rawFixedWidthRelationTableOutputRun,
    rawFixedWidthRelationTableOutputRun_initial_eq_running table (le_refl _)]
  rw [rawFixedWidthRelationTableOutputStep, dite_eq_right (Nat.lt_irrefl _)]
  congr 1
  funext i
  change (if i.val < table.toList.length * w then fixedWidthRelationTableWire table i
    else false) = fixedWidthRelationTableWire table i
  rw [ite_eq_left i.isLt]

/-- The output pass as a `TuringMachine Bool`: all work happens in the finite control, and the
head writes back the scanned cell and does not move. -/
def rawFixedWidthRelationTableOutputMachine {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    TuringMachine Bool (RawFixedWidthRelationTableOutputState table) :=
  { δ := fun state cell =>
      (rawFixedWidthRelationTableOutputStep table state, cell, .stay) }

theorem rawFixedWidthRelationTableOutputRun_step_commute {w : ℕ}
    (table : Finset (Fin w → Bool)) (steps : ℕ)
    (state : RawFixedWidthRelationTableOutputState table) :
    rawFixedWidthRelationTableOutputRun table steps
        (rawFixedWidthRelationTableOutputStep table state) =
      rawFixedWidthRelationTableOutputStep table
        (rawFixedWidthRelationTableOutputRun table steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawFixedWidthRelationTableOutputRun]
      exact congrArg (rawFixedWidthRelationTableOutputStep table) (ih state)

theorem rawFixedWidthRelationTableOutputMachine_run {w : ℕ}
    (table : Finset (Fin w → Bool)) (steps : ℕ)
    (config : TapeConfig Bool (RawFixedWidthRelationTableOutputState table)) :
    TapeConfig.run (rawFixedWidthRelationTableOutputMachine table) steps config =
      { tape := config.tape
        head := config.head
        state := rawFixedWidthRelationTableOutputRun table steps config.state } := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run, ih]
      simp [rawFixedWidthRelationTableOutputMachine, TapeConfig.step, TapeConfig.move,
        rawFixedWidthRelationTableOutputRun, Function.update_eq_self]
      exact rawFixedWidthRelationTableOutputRun_step_commute table steps config.state

/-- The universal machine table compiled from `rawFixedWidthRelationTableOutputMachine`, started
in `rawFixedWidthRelationTableOutputInitial table`. -/
noncomputable def rawFixedWidthRelationTableOutputUniversalTable {w : ℕ}
    (table : Finset (Fin w → Bool)) : UniversalMachineTable :=
  universalTableOfTuringMachine (rawFixedWidthRelationTableOutputMachine table)
    (rawFixedWidthRelationTableOutputInitial table)

/-- On an empty input, the compiled table reaches, after `table.toList.length * w + 1` steps, the
configuration that encodes the halted output pass holding `fixedWidthRelationTableWire table`. -/
theorem rawFixedWidthRelationTableOutputUniversalRun_initial_eq_wire {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    universalTableRun (rawFixedWidthRelationTableOutputUniversalTable table)
        (table.toList.length * w + 1)
        (UniversalTableConfig.load
          (rawFixedWidthRelationTableOutputUniversalTable table) [] []) =
      universalTableConfigOfTape (rawFixedWidthRelationTableOutputMachine table)
        (rawFixedWidthRelationTableOutputInitial table)
        { tape := (TapeConfig.loadWord false
            (rawFixedWidthRelationTableOutputInitial table) []).tape
          head := 0
          state := .halted (fixedWidthRelationTableWire table) } := by
  unfold rawFixedWidthRelationTableOutputUniversalTable
  rw [universalTableRun_loaded_of_tape
    (rawFixedWidthRelationTableOutputMachine table)
    (rawFixedWidthRelationTableOutputInitial table) []
    (table.toList.length * w + 1)]
  have hrun := rawFixedWidthRelationTableOutputMachine_run table
    (table.toList.length * w + 1)
    (TapeConfig.loadWord false (rawFixedWidthRelationTableOutputInitial table) [])
  simp only [TapeConfig.loadWord] at hrun ⊢
  rw [hrun, rawFixedWidthRelationTableOutputRun_initial_eq_wire]

end
end UniqueGames.KMS.ComputationalEncoding
