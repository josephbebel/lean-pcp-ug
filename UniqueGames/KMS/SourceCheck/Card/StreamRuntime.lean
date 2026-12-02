import UniqueGames.KMS.SourceCheck.Card.Machine

/-!
# KMS: step-by-step runtime of the source-card check

This file presents the run of `rawSourceRowMachine` on the whole-table word
`rawSourceRowsTapeWord` as a cursor state machine: `rawSourceCardStreamStep` reads one cell per
step and, once the cursor has passed the end of the word, halts with the verdict. The run of
`length + 1` steps from position `0` halts with `rawSourceRowsCardMachineValid?`
(`rawSourceCardStreamRun_initial_eq_physical`). In this form the check can be run in sequence
with the pairwise-thinness and degree-five stream checks (`UniqueGames.KMS.Raw.Physical.Runtime`).
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- State of the cursor run of the source-card check: `running head state` (cursor position and
row-machine state) or `halted valid` with the final verdict. -/
inductive RawSourceCardStreamState
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) where
  | running : ℕ → RawSourceRowState → RawSourceCardStreamState bits
  | halted : Bool → RawSourceCardStreamState bits

/-- One step of the cursor run: inside the whole-table word, apply `rawSourceRowNext` to the
cell under the cursor and advance; past its end, halt with whether the state is `accept`.
Halted states are fixed. -/
def rawSourceCardStreamStep
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    RawSourceCardStreamState bits → RawSourceCardStreamState bits
  | .running head state =>
      if _h : head < (rawSourceRowsTapeWord bits).length then
        .running (head + 1) (rawSourceRowNext state
          (rawSourceRowTape (rawSourceRowsTapeWord bits) head))
      else
        .halted (decide (state = .accept))
  | .halted valid => .halted valid

/-- `steps` iterations of `rawSourceCardStreamStep`. -/
def rawSourceCardStreamRun
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    ℕ → RawSourceCardStreamState bits → RawSourceCardStreamState bits
  | 0, state => state
  | steps + 1, state =>
      rawSourceCardStreamRun bits steps
        (rawSourceCardStreamStep bits state)

theorem rawSourceCardStreamRun_running
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (head steps : ℕ) (state : RawSourceRowState)
    (hbound : head + steps ≤ (rawSourceRowsTapeWord bits).length) :
    rawSourceCardStreamRun bits steps (.running head state) =
      .running (head + steps)
        (rawSourceRowRunState (rawSourceRowsTapeWord bits) steps head state) := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      rw [rawSourceCardStreamRun]
      simp only [rawSourceCardStreamStep]
      split
      · rename_i hhead
        have hnext : head + 1 + steps ≤ (rawSourceRowsTapeWord bits).length := by omega
        rw [ih (head := head + 1)
          (state := rawSourceRowNext state
            (rawSourceRowTape (rawSourceRowsTapeWord bits) head)) hnext]
        simp [rawSourceRowRunState, rawSourceRowMove, TapeConfig.move]
        omega
      · rename_i hnot
        omega

theorem rawSourceCardStreamRun_add
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (a b : ℕ) (state : RawSourceCardStreamState bits) :
    rawSourceCardStreamRun bits (a + b) state =
      rawSourceCardStreamRun bits b
        (rawSourceCardStreamRun bits a state) := by
  induction a generalizing state with
  | zero => simp [rawSourceCardStreamRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawSourceCardStreamRun] using
        ih (state := rawSourceCardStreamStep bits state)

/-- From position `0` in state `start`, `length + 1` steps of the cursor run halt with the
one-tape machine verdict `rawSourceRowsCardMachineValid?`. -/
theorem rawSourceCardStreamRun_initial_eq_physical
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceCardStreamRun bits
        ((rawSourceRowsTapeWord bits).length + 1)
        (.running 0 .start) =
      .halted (rawSourceRowsCardMachineValid? bits) := by
  rw [rawSourceCardStreamRun_add]
  have hrun := rawSourceCardStreamRun_running bits 0
    (rawSourceRowsTapeWord bits).length .start (by omega)
  rw [hrun]
  simp only [rawSourceCardStreamRun, rawSourceCardStreamStep]
  have hrunState := rawSourceRowMachine_run_state
    (rawSourceRowsTapeWord bits) (rawSourceRowsTapeWord bits).length 0 .start
  simp [rawSourceRowsCardMachineValid?, hrunState]

end
end ComputationalEncoding
end UniqueGames.KMS
