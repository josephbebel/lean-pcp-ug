import UniqueGames.KMS.SourceCheck.Card.Machine
import PCP.BGHSV05.Machine.Universal.Compiler

/-!
# KMS: binary universal-machine form of source-card validation

The row-cardinality machine `rawSourceRowMachine` works over the tagged alphabet
`RawSourceRowCell`, while the universal machine `PCP.BGHSV05.universalMachine` reads binary
words. This file encodes each tagged cell by a fixed three-bit block (`rawSourceRowCellBits`),
builds a finite-control Boolean machine `rawSourceRowBinaryMachine` that decodes the blocks
online and simulates `rawSourceRowMachine`, and compiles it to a universal machine table. The
main theorem, `rawSourceRowBinaryUniversalMachine_accept_iff`, is an acceptance equivalence:
the universal machine, given this program and the binary encoding of the source table, accepts
after `3 * length` steps iff every row has exactly three variables. It gives no running-time
bound beyond that step count.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

noncomputable section

/-- Control states of the binary simulator: about to read the first, second or third bit of a
cell block (carrying the simulated row-machine state and the bits read so far), or `reject` after
an invalid block. -/
inductive RawSourceRowBinaryState where
  | first (state : RawSourceRowState)
  | second (state : RawSourceRowState) (firstBit : Bool)
  | third (state : RawSourceRowState) (prefixBits : Fin 4)
  | reject
  deriving DecidableEq, Fintype

/-- The three-bit code `0, …, 6` of a tagged cell. -/
def rawSourceRowCellCode : RawSourceRowCell → Fin 8
  | .data false => 0
  | .data true => 1
  | .rhs false => 2
  | .rhs true => 3
  | .separator => 4
  | .endMarker => 5
  | .blank => 6

/-- Decoding of three-bit codes; code `7` is not a cell. -/
def rawSourceRowCellOfCode : Fin 8 → Option RawSourceRowCell
  | ⟨0, _⟩ => some (.data false)
  | ⟨1, _⟩ => some (.data true)
  | ⟨2, _⟩ => some (.rhs false)
  | ⟨3, _⟩ => some (.rhs true)
  | ⟨4, _⟩ => some .separator
  | ⟨5, _⟩ => some .endMarker
  | ⟨6, _⟩ => some .blank
  | ⟨7, _⟩ => none

theorem rawSourceRowCellOfCode_cellCode (cell : RawSourceRowCell) :
    rawSourceRowCellOfCode (rawSourceRowCellCode cell) = some cell := by
  cases cell with
  | data bit => cases bit <;> rfl
  | rhs bit => cases bit <;> rfl
  | separator => rfl
  | endMarker => rfl
  | blank => rfl

/-- The three-bit block of a tagged cell, most significant bit first (the binary digits of
`rawSourceRowCellCode`). -/
def rawSourceRowCellBits : RawSourceRowCell → List Bool
  | .data false => [false, false, false]
  | .data true => [false, false, true]
  | .rhs false => [false, true, false]
  | .rhs true => [false, true, true]
  | .separator => [true, false, false]
  | .endMarker => [true, false, true]
  | .blank => [true, true, false]

/-- The binary encoding of a tagged word: the concatenation of the cell blocks. -/
def rawSourceRowBinaryWord (cells : List RawSourceRowCell) : List Bool :=
  cells.flatMap rawSourceRowCellBits

theorem rawSourceRowCellBits_length (cell : RawSourceRowCell) :
    (rawSourceRowCellBits cell).length = 3 := by
  cases cell with
  | data bit => cases bit <;> rfl
  | rhs bit => cases bit <;> rfl
  | separator => rfl
  | endMarker => rfl
  | blank => rfl

theorem rawSourceRowBinaryWord_length (cells : List RawSourceRowCell) :
    (rawSourceRowBinaryWord cells).length = 3 * cells.length := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
      change (rawSourceRowCellBits cell ++ rawSourceRowBinaryWord cells).length =
        3 * (cells.length + 1)
      rw [List.length_append, rawSourceRowCellBits_length, ih]
      omega

/-- The two-bit prefix `2 * firstBit + secondBit` of a block, as an element of `Fin 4`. -/
def rawSourceRowBinaryPrefix (firstBit secondBit : Bool) : Fin 4 :=
  ⟨(if firstBit then 2 else 0) + (if secondBit then 1 else 0), by
    cases firstBit <;> cases secondBit <;> decide⟩

/-- The full three-bit code `2 * prefixBits + lastBit`. -/
def rawSourceRowBinaryCode (prefixBits : Fin 4) (lastBit : Bool) : Fin 8 :=
  ⟨prefixBits.val * 2 + (if lastBit then 1 else 0), by
    cases lastBit
    · dsimp
      have hprefix : prefixBits.val < 4 := prefixBits.isLt
      omega
    · dsimp
      have hprefix : prefixBits.val < 4 := prefixBits.isLt
      omega⟩

/-- Transition of the binary simulator: buffer the first two bits of a block, and at the third bit
decode the cell and apply `rawSourceRowNext` to it (rejecting on code `7`). -/
def rawSourceRowBinaryNext : RawSourceRowBinaryState → Bool → RawSourceRowBinaryState
  | .first state, bit => .second state bit
  | .second state firstBit, secondBit =>
      .third state (rawSourceRowBinaryPrefix firstBit secondBit)
  | .third state prefixBits, lastBit =>
      match rawSourceRowCellOfCode (rawSourceRowBinaryCode prefixBits lastBit) with
      | some cell => .first (rawSourceRowNext state cell)
      | none => .reject
  | .reject, _ => .reject

/-- The head always moves right. -/
def rawSourceRowBinaryMove : RawSourceRowBinaryState → TMDir :=
  Function.const RawSourceRowBinaryState .right

/-- The binary simulator: it rewrites each bit unchanged, moves right, and updates its state by
`rawSourceRowBinaryNext`. -/
def rawSourceRowBinaryMachine : TuringMachine Bool RawSourceRowBinaryState :=
  { δ := fun state bit => (rawSourceRowBinaryNext state bit, bit,
      rawSourceRowBinaryMove state) }

/-- The tape holding the bit word `bits` from position `0`, `false` afterwards. -/
def rawSourceRowBinaryTape (bits : List Bool) : ℕ → Bool :=
  fun i => bits.getD i false

/-- The configuration with tape `rawSourceRowBinaryTape bits`, the given head and state. -/
def rawSourceRowBinaryConfig (bits : List Bool) (head : ℕ)
    (state : RawSourceRowBinaryState) : TapeConfig Bool RawSourceRowBinaryState :=
  { tape := rawSourceRowBinaryTape bits
    head := head
    state := state }

theorem rawSourceRowBinaryTape_cons_succ (bit : Bool) (bits : List Bool) (head : ℕ) :
    rawSourceRowBinaryTape (bit :: bits) (head + 1) =
      rawSourceRowBinaryTape bits head := by
  simp [rawSourceRowBinaryTape, List.getD_eq_getElem?_getD]

theorem rawSourceRowBinaryMachine_step_config
    (bits : List Bool) (head : ℕ) (state : RawSourceRowBinaryState) :
    TapeConfig.step rawSourceRowBinaryMachine (rawSourceRowBinaryConfig bits head state) =
      rawSourceRowBinaryConfig bits
        (TapeConfig.move head (rawSourceRowBinaryMove state))
        (rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head)) := by
  cases state <;> simp [rawSourceRowBinaryConfig, rawSourceRowBinaryMachine,
    TapeConfig.step, rawSourceRowBinaryMove, rawSourceRowBinaryNext]

/-- The state reached after `steps` steps of the binary simulator on `bits`, starting at `head` in
`state`, computed directly by recursion on `steps`. -/
def rawSourceRowBinaryRunState (bits : List Bool) :
    ℕ → ℕ → RawSourceRowBinaryState → RawSourceRowBinaryState
  | 0, _, state => state
  | steps + 1, head, state =>
      rawSourceRowBinaryRunState bits steps
        (TapeConfig.move head (rawSourceRowBinaryMove state))
        (rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head))

theorem rawSourceRowBinaryMachine_run_state
    (bits : List Bool) (steps head : ℕ) (state : RawSourceRowBinaryState) :
    (TapeConfig.run rawSourceRowBinaryMachine steps
      (rawSourceRowBinaryConfig bits head state)).state =
      rawSourceRowBinaryRunState bits steps head state := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ, rawSourceRowBinaryMachine_step_config]
      simpa [rawSourceRowBinaryRunState] using
        (ih (head := TapeConfig.move head (rawSourceRowBinaryMove state))
          (state := rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head)))

theorem rawSourceRowBinaryMachine_run_config
    (bits : List Bool) (steps head : ℕ) (state : RawSourceRowBinaryState) :
    TapeConfig.run rawSourceRowBinaryMachine steps
        (rawSourceRowBinaryConfig bits head state) =
      { tape := rawSourceRowBinaryTape bits
        head := head + steps
        state := rawSourceRowBinaryRunState bits steps head state } := by
  induction steps generalizing head state with
  | zero =>
      rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ, rawSourceRowBinaryMachine_step_config]
      simpa [rawSourceRowBinaryMove, TapeConfig.move, rawSourceRowBinaryRunState,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (head := head + 1)
          (state := rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head)))

theorem rawSourceRowBinaryRunState_encodeCell
    (cell : RawSourceRowCell) (bits : List Bool) (state : RawSourceRowState) :
    rawSourceRowBinaryRunState (rawSourceRowCellBits cell ++ bits) 3 0 (.first state) =
      .first (rawSourceRowNext state cell) := by
  cases cell with
  | data bit => cases bit <;> simp [rawSourceRowBinaryRunState, rawSourceRowCellBits,
      rawSourceRowBinaryTape, rawSourceRowBinaryNext, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellOfCode, rawSourceRowBinaryMove,
      TapeConfig.move, List.getD_eq_getElem?_getD]
  | rhs bit => cases bit <;> simp [rawSourceRowBinaryRunState, rawSourceRowCellBits,
      rawSourceRowBinaryTape, rawSourceRowBinaryNext, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellOfCode, rawSourceRowBinaryMove,
      TapeConfig.move, List.getD_eq_getElem?_getD]
  | separator => simp [rawSourceRowBinaryRunState, rawSourceRowCellBits,
      rawSourceRowBinaryTape, rawSourceRowBinaryNext, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellOfCode, rawSourceRowBinaryMove,
      TapeConfig.move, List.getD_eq_getElem?_getD]
  | endMarker => simp [rawSourceRowBinaryRunState, rawSourceRowCellBits,
      rawSourceRowBinaryTape, rawSourceRowBinaryNext, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellOfCode, rawSourceRowBinaryMove,
      TapeConfig.move, List.getD_eq_getElem?_getD]
  | blank => simp [rawSourceRowBinaryRunState, rawSourceRowCellBits,
      rawSourceRowBinaryTape, rawSourceRowBinaryNext, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellOfCode, rawSourceRowBinaryMove,
      TapeConfig.move, List.getD_eq_getElem?_getD]

theorem rawSourceRowBinaryTape_cellBits_shift
    (cell : RawSourceRowCell) (bits : List Bool) (head : ℕ) :
    rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ bits) (head + 3) =
      rawSourceRowBinaryTape bits head := by
  cases cell with
  | data bit => cases bit <;> simp [rawSourceRowCellBits, rawSourceRowBinaryTape,
      List.getD_eq_getElem?_getD]
  | rhs bit => cases bit <;> simp [rawSourceRowCellBits, rawSourceRowBinaryTape,
      List.getD_eq_getElem?_getD]
  | separator => simp [rawSourceRowCellBits, rawSourceRowBinaryTape,
      List.getD_eq_getElem?_getD]
  | endMarker => simp [rawSourceRowCellBits, rawSourceRowBinaryTape,
      List.getD_eq_getElem?_getD]
  | blank => simp [rawSourceRowCellBits, rawSourceRowBinaryTape,
      List.getD_eq_getElem?_getD]

theorem rawSourceRowBinaryRunState_shift_cell
    (cell : RawSourceRowCell) (bits : List Bool) (steps head : ℕ)
    (state : RawSourceRowBinaryState) :
    rawSourceRowBinaryRunState (rawSourceRowCellBits cell ++ bits) steps (head + 3) state =
      rawSourceRowBinaryRunState bits steps head state := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowBinaryRunState]
      rw [rawSourceRowBinaryTape_cellBits_shift]
      simpa [rawSourceRowBinaryMove, TapeConfig.move] using
        (ih (head := head + 1)
          (state := rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head)))

theorem rawSourceRowBinaryRunState_add
    (bits : List Bool) (a b head : ℕ) (state : RawSourceRowBinaryState) :
    rawSourceRowBinaryRunState bits (a + b) head state =
      rawSourceRowBinaryRunState bits b (head + a)
        (rawSourceRowBinaryRunState bits a head state) := by
  induction a generalizing b head state with
  | zero => simp [rawSourceRowBinaryRunState]
  | succ a ih =>
      simp only [Nat.succ_add, rawSourceRowBinaryRunState]
      change rawSourceRowBinaryRunState bits (a + b) (head + 1)
          (rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head)) = _
      rw [ih (head := head + 1)
        (state := rawSourceRowBinaryNext state (rawSourceRowBinaryTape bits head))]
      simp [rawSourceRowBinaryMove, TapeConfig.move, Nat.add_comm, Nat.add_left_comm]

/-- Reading the binary encoding of a tagged word, three steps per cell, simulates the left fold of
`rawSourceRowNext` over the word. -/
theorem rawSourceRowBinaryRunState_word
    (cells : List RawSourceRowCell) (state : RawSourceRowState) :
    rawSourceRowBinaryRunState (rawSourceRowBinaryWord cells) (3 * cells.length) 0
        (.first state) =
      .first (rawSourceRowFold state cells) := by
  induction cells generalizing state with
  | nil => simp [rawSourceRowBinaryWord, rawSourceRowBinaryRunState, rawSourceRowFold]
  | cons cell cells ih =>
      have hsteps : 3 * (cells.length + 1) = 3 + 3 * cells.length := by omega
      change rawSourceRowBinaryRunState
        (rawSourceRowCellBits cell ++ rawSourceRowBinaryWord cells)
        (3 * (cells.length + 1)) 0 (.first state) = _
      rw [hsteps, rawSourceRowBinaryRunState_add]
      rw [rawSourceRowBinaryRunState_encodeCell]
      rw [rawSourceRowBinaryRunState_shift_cell]
      simpa [rawSourceRowFold] using ih (state := rawSourceRowNext state cell)

theorem rawSourceRowBinaryMachine_run_sourceWord_config {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    TapeConfig.run rawSourceRowBinaryMachine
        (3 * (rawSourceRowsTapeWord bits).length)
        (rawSourceRowBinaryConfig
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) 0 (.first .start)) =
      { tape := rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
        head := 3 * (rawSourceRowsTapeWord bits).length
        state := .first (rawSourceRowFold .start (rawSourceRowsTapeWord bits)) } := by
  rw [rawSourceRowBinaryMachine_run_config, rawSourceRowBinaryRunState_word]
  simp

/-- The binary simulator, run on the encoding of the whole-table word for three steps per cell,
ends in `first accept` iff every row has exactly three variables. -/
theorem rawSourceRowBinaryMachine_run_tapeWord_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (TapeConfig.run rawSourceRowBinaryMachine
      (3 * (rawSourceRowsTapeWord bits).length)
      (rawSourceRowBinaryConfig
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) 0 (.first .start))).state =
        .first .accept ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [rawSourceRowBinaryMachine_run_sourceWord_config]
  simpa using rawSourceRowsFold_tapeWord_iff bits

theorem rawSourceRowBinaryConfig_loadWord (bits : List Bool) :
    rawSourceRowBinaryConfig bits 0 (.first .start) =
      TapeConfig.loadWord false (.first .start) bits := by
  rfl

/-- The universal machine table compiled from the binary simulator, with accept state
`first accept`. -/
noncomputable def rawSourceRowBinaryUniversalTable : UniversalMachineTable :=
  let A := universalTableOfTuringMachine rawSourceRowBinaryMachine (.first .start)
  let e := Fintype.equivFin RawSourceRowBinaryState
  { A with acceptState := e (.first .accept) }

/-- The universal-table configuration corresponding to a configuration of the binary simulator:
its tape and head on the left tape, an empty right tape, and the state renumbered by
`Fintype.equivFin`. -/
noncomputable def rawSourceRowBinaryUniversalConfig (c : TapeConfig Bool RawSourceRowBinaryState) :
    UniversalTableConfig rawSourceRowBinaryUniversalTable :=
  let e := Fintype.equivFin RawSourceRowBinaryState
  { leftTape := c.tape
    rightTape := universalLoadTape []
    leftHead := c.head
    rightHead := 0
    state := e c.state }

theorem rawSourceRowBinaryUniversalConfig_load (bits : List Bool) :
    rawSourceRowBinaryUniversalConfig
        (TapeConfig.loadWord false (.first .start) bits) =
      UniversalTableConfig.load rawSourceRowBinaryUniversalTable bits [] := by
  rfl

theorem rawSourceRowBinaryUniversalStep_of_tape
    (c : TapeConfig Bool RawSourceRowBinaryState) :
    universalTableStep (rawSourceRowBinaryUniversalConfig c) =
      rawSourceRowBinaryUniversalConfig (TapeConfig.step rawSourceRowBinaryMachine c) := by
  simp only [universalTableStep, rawSourceRowBinaryUniversalConfig,
    rawSourceRowBinaryUniversalTable, universalTableOfTuringMachine, TapeConfig.step,
    universalMove, TapeConfig.move]
  simp only [Equiv.symm_apply_apply, Function.update_eq_self]
  rfl

theorem rawSourceRowBinaryUniversalRun_of_tape
    (n : ℕ) (c : TapeConfig Bool RawSourceRowBinaryState) :
    universalTableRun rawSourceRowBinaryUniversalTable n
        (rawSourceRowBinaryUniversalConfig c) =
      rawSourceRowBinaryUniversalConfig
        (TapeConfig.run rawSourceRowBinaryMachine n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [universalTableRun, rawSourceRowBinaryUniversalStep_of_tape, ih]
      rfl

theorem rawSourceRowBinaryUniversalRun_loaded_of_tape
    (bits : List Bool) (n : ℕ) :
    universalTableRun rawSourceRowBinaryUniversalTable n
        (UniversalTableConfig.load rawSourceRowBinaryUniversalTable bits []) =
      rawSourceRowBinaryUniversalConfig
        (TapeConfig.run rawSourceRowBinaryMachine n
          (TapeConfig.loadWord false (.first .start) bits)) := by
  rw [← rawSourceRowBinaryUniversalConfig_load]
  exact rawSourceRowBinaryUniversalRun_of_tape n _

theorem rawSourceRowBinaryUniversalRun_sourceWord_config {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    universalTableRun rawSourceRowBinaryUniversalTable
        (3 * (rawSourceRowsTapeWord bits).length)
        (UniversalTableConfig.load rawSourceRowBinaryUniversalTable
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) []) =
      rawSourceRowBinaryUniversalConfig
        { tape := rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
          head := 3 * (rawSourceRowsTapeWord bits).length
          state := .first (rawSourceRowFold .start (rawSourceRowsTapeWord bits)) } := by
  rw [rawSourceRowBinaryUniversalRun_loaded_of_tape]
  rw [← rawSourceRowBinaryConfig_loadWord]
  rw [rawSourceRowBinaryMachine_run_sourceWord_config]

/-- The compiled table, loaded with the binary whole-table word and run for `3 * length` steps,
ends in its accept state iff every row has exactly three variables. -/
theorem rawSourceRowBinaryUniversal_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (universalTableRun rawSourceRowBinaryUniversalTable
      (3 * (rawSourceRowsTapeWord bits).length)
      (UniversalTableConfig.load rawSourceRowBinaryUniversalTable
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) [])).state =
        rawSourceRowBinaryUniversalTable.acceptState ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [rawSourceRowBinaryUniversalRun_sourceWord_config]
  simp only [rawSourceRowBinaryUniversalConfig, rawSourceRowBinaryUniversalTable]
  have hfold := rawSourceRowsFold_tapeWord_iff bits
  constructor
  · intro h
    apply hfold.mp
    have h' := (Fintype.equivFin RawSourceRowBinaryState).injective h
    simpa using h'
  · intro h
    exact congrArg (fun state =>
      Fintype.equivFin RawSourceRowBinaryState (.first state)) (hfold.mpr h)

/-- The universal machine, given the program of `rawSourceRowBinaryUniversalTable` followed by
the binary whole-table word, accepts at time `3 * length` iff `sourceCardValid?` holds, i.e. every
source row has exactly three variables. -/
theorem rawSourceRowBinaryUniversalMachine_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    universalMachine
        (universalEncodeProgram
          (universalTableProgram rawSourceRowBinaryUniversalTable) ++
          universalEncodeWord (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        (3 * (rawSourceRowsTapeWord bits).length) 0 (fun i => Fin.elim0 i) ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [universalMachine_tableProgram]
  exact rawSourceRowBinaryUniversal_accept_iff bits

end

end ComputationalEncoding
end UniqueGames.KMS
