import UniqueGames.KMS.SourceCheck.Thinness.RowLookup

/-!
# KMS: copying one source row with an end marker

A finite-control universal-machine table, `rawSourceRowCopyUniversalTable`, that copies one source
row (its data cells followed by its right-hand-side cell) from the binary tagged source-row tape
(right tape) onto the left tape, directly after the unary row cursor, and then writes the three
bits of an end-marker cell. The end marker is what the pair scanner of
`UniqueGames.KMS.SourceCheck.Thinness.Machine` expects at the end of each row. The main result,
`rawSourceRowCopyRunVisible_target`, gives the exact tapes, head positions and final state after
`1 + 3 * (n + 2)` steps when the right head starts at the selected row.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- Control states of the row copier: `seek` steps over the cursor's terminating `0`; `first`,
`second`, `third` copy the three bits of a cell; `writeEnd*` write the end marker; `done` accepts
and `reject` is absorbing. -/
inductive RawSourceRowCopyState where
  | seek
  | first
  | second (firstBit : Bool)
  | third (prefixBits : Fin 4)
  | writeEndFirst
  | writeEndSecond
  | writeEndThird
  | done
  | reject
  deriving DecidableEq

/-- An injective code of `RawSourceRowCopyState` into a finite sum type, used for `Fintype`. -/
def rawSourceRowCopyStateCode : RawSourceRowCopyState →
    Unit ⊕ (Unit ⊕ (Bool ⊕ (Fin 4 ⊕
      (Unit ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Unit)))))))
  | .seek => Sum.inl ()
  | .first => Sum.inr (Sum.inl ())
  | .second firstBit => Sum.inr (Sum.inr (Sum.inl firstBit))
  | .third prefixBits => Sum.inr (Sum.inr (Sum.inr (Sum.inl prefixBits)))
  | .writeEndFirst => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
  | .writeEndSecond => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
  | .writeEndThird =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
  | .done =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
  | .reject =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))

instance : Fintype RawSourceRowCopyState :=
  Fintype.ofInjective rawSourceRowCopyStateCode (by
    intro left right h
    cases left <;> cases right <;> simp_all [rawSourceRowCopyStateCode])

/-- One transition of the row copier: next state, the two bits written, and the two head moves. -/
structure RawSourceRowCopyAction where
  nextState : RawSourceRowCopyState
  writeLeft : Bool
  writeRight : Bool
  moveLeft : TMDir
  moveRight : TMDir

/-- The transition function of the row copier. Bits read on the right tape are copied to the left
tape; after each complete cell, a data cell continues the copy, a right-hand-side cell starts the
end marker, and any other cell rejects. The right tape is never modified. -/
def rawSourceRowCopyAction (state : RawSourceRowCopyState) (left right : Bool) :
    RawSourceRowCopyAction :=
  match state with
  | .seek =>
      if left then
        { nextState := .reject, writeLeft := left, writeRight := right,
          moveLeft := .stay, moveRight := .stay }
      else
        { nextState := .first, writeLeft := left, writeRight := right,
          moveLeft := .right, moveRight := .stay }
  | .first =>
      { nextState := .second right, writeLeft := right, writeRight := right,
        moveLeft := .right, moveRight := .right }
  | .second firstBit =>
      { nextState := .third (rawSourceRowBinaryPrefix firstBit right),
        writeLeft := right, writeRight := right,
        moveLeft := .right, moveRight := .right }
  | .third prefixBits =>
      match rawSourceRowCellOfCode (rawSourceRowBinaryCode prefixBits right) with
      | some (.data _) =>
          { nextState := .first, writeLeft := right, writeRight := right,
            moveLeft := .right, moveRight := .right }
      | some (.rhs _) =>
          { nextState := .writeEndFirst, writeLeft := right, writeRight := right,
            moveLeft := .right, moveRight := .right }
      | _ =>
          { nextState := .reject, writeLeft := right, writeRight := right,
            moveLeft := .stay, moveRight := .stay }
  | .writeEndFirst =>
      { nextState := .writeEndSecond, writeLeft := true, writeRight := right,
        moveLeft := .right, moveRight := .stay }
  | .writeEndSecond =>
      { nextState := .writeEndThird, writeLeft := false, writeRight := right,
        moveLeft := .right, moveRight := .stay }
  | .writeEndThird =>
      { nextState := .done, writeLeft := true, writeRight := right,
        moveLeft := .right, moveRight := .stay }
  | .done =>
      { nextState := .done, writeLeft := left, writeRight := right,
        moveLeft := .stay, moveRight := .stay }
  | .reject =>
      { nextState := .reject, writeLeft := left, writeRight := right,
        moveLeft := .stay, moveRight := .stay }

/-- A configuration of the row copier: both tapes, both heads and the control state. -/
structure RawSourceRowCopyRunConfig where
  leftTape : ℕ → Bool
  rightTape : ℕ → Bool
  leftHead : ℕ
  rightHead : ℕ
  state : RawSourceRowCopyState

theorem rawSourceRowCopyRunConfig_ext
    {left right : RawSourceRowCopyRunConfig}
    (hleft : left.leftTape = right.leftTape)
    (hright : left.rightTape = right.rightTape)
    (hleftHead : left.leftHead = right.leftHead)
    (hrightHead : left.rightHead = right.rightHead)
    (hstate : left.state = right.state) :
    left = right := by
  cases left
  cases right
  simp_all

/-- The configuration of the row copier after `steps` steps. -/
def rawSourceRowCopyRunState (steps : ℕ) :
    RawSourceRowCopyRunConfig → RawSourceRowCopyRunConfig
  | config => match steps with
    | 0 => config
    | steps + 1 =>
        let action := rawSourceRowCopyAction config.state
          (config.leftTape config.leftHead) (config.rightTape config.rightHead)
        rawSourceRowCopyRunState steps
          { leftTape := Function.update config.leftTape config.leftHead action.writeLeft
            rightTape := config.rightTape
            leftHead := universalMove config.leftHead action.moveLeft
            rightHead := universalMove config.rightHead action.moveRight
            state := action.nextState }

/-- The tape obtained from `tape` by writing the bits of a list at consecutive cells from `head`. -/
def rawSourceRowCopyWriteBits (tape : ℕ → Bool) (head : ℕ) : List Bool → ℕ → Bool
  | [], index => tape index
  | bit :: bits, index =>
      rawSourceRowCopyWriteBits (Function.update tape head bit) (head + 1) bits index

theorem rawSourceRowCopyAction_writeRight (state : RawSourceRowCopyState)
    (left right : Bool) :
    (rawSourceRowCopyAction state left right).writeRight = right := by
  cases state with
  | seek => by_cases h : left <;> simp [rawSourceRowCopyAction, h]
  | first => simp [rawSourceRowCopyAction]
  | second firstBit => simp [rawSourceRowCopyAction]
  | third prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceRowCopyAction, hcell]
      | some cell => cases cell <;> simp [rawSourceRowCopyAction, hcell]
  | writeEndFirst => simp [rawSourceRowCopyAction]
  | writeEndSecond => simp [rawSourceRowCopyAction]
  | writeEndThird => simp [rawSourceRowCopyAction]
  | done => simp [rawSourceRowCopyAction]
  | reject => simp [rawSourceRowCopyAction]

theorem rawSourceRowCopyRunState_step
    (steps : ℕ) (config : RawSourceRowCopyRunConfig) :
    rawSourceRowCopyRunState (steps + 1) config =
      rawSourceRowCopyRunState steps
        (let action := rawSourceRowCopyAction config.state
          (config.leftTape config.leftHead) (config.rightTape config.rightHead)
         { leftTape := Function.update config.leftTape config.leftHead action.writeLeft
           rightTape := config.rightTape
           leftHead := universalMove config.leftHead action.moveLeft
           rightHead := universalMove config.rightHead action.moveRight
           state := action.nextState }) := by
  rfl

/-- The row copier as a universal-machine table, with states `RawSourceRowCopyState` enumerated by
`Fintype.equivFin`, start state `seek` and accepting state `done`. -/
noncomputable def rawSourceRowCopyUniversalTable : UniversalMachineTable :=
  let e := Fintype.equivFin RawSourceRowCopyState
  { stateCount := Fintype.card RawSourceRowCopyState
    startState := e .seek
    acceptState := e .done
    transition := fun state left right =>
      let action := rawSourceRowCopyAction (e.symm state) left right
      { nextState := e action.nextState
        writeLeft := action.writeLeft
        writeRight := action.writeRight
        moveLeft := action.moveLeft
        moveRight := action.moveRight } }

/-- The configuration of `rawSourceRowCopyUniversalTable` with the given tapes, heads and state. -/
noncomputable def rawSourceRowCopyUniversalConfig
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourceRowCopyState) :
    UniversalTableConfig rawSourceRowCopyUniversalTable :=
  let e := Fintype.equivFin RawSourceRowCopyState
  { leftTape := left
    rightTape := right
    leftHead := leftHead
    rightHead := rightHead
    state := e state }

theorem rawSourceRowCopyUniversalStep
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourceRowCopyState) :
    universalTableStep
        (rawSourceRowCopyUniversalConfig left right leftHead rightHead state) =
      rawSourceRowCopyUniversalConfig
        (Function.update left leftHead
          (rawSourceRowCopyAction state (left leftHead) (right rightHead)).writeLeft)
        right
        (universalMove leftHead
          (rawSourceRowCopyAction state (left leftHead) (right rightHead)).moveLeft)
        (universalMove rightHead
          (rawSourceRowCopyAction state (left leftHead) (right rightHead)).moveRight)
        (rawSourceRowCopyAction state (left leftHead) (right rightHead)).nextState := by
  simp only [universalTableStep, rawSourceRowCopyUniversalConfig,
    rawSourceRowCopyUniversalTable, universalMove]
  simp only [Equiv.symm_apply_apply]
  have hwrite := rawSourceRowCopyAction_writeRight state (left leftHead) (right rightHead)
  rw [hwrite, Function.update_eq_self]

/-- The universal-table run of the row copier agrees with `rawSourceRowCopyRunState`. -/
theorem rawSourceRowCopyUniversalRun
    (steps : ℕ) (config : RawSourceRowCopyRunConfig) :
    universalTableRun rawSourceRowCopyUniversalTable steps
        (rawSourceRowCopyUniversalConfig config.leftTape config.rightTape
          config.leftHead config.rightHead config.state) =
      rawSourceRowCopyUniversalConfig
        (rawSourceRowCopyRunState steps config).leftTape
        (rawSourceRowCopyRunState steps config).rightTape
        (rawSourceRowCopyRunState steps config).leftHead
        (rawSourceRowCopyRunState steps config).rightHead
        (rawSourceRowCopyRunState steps config).state := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      let action := rawSourceRowCopyAction config.state
        (config.leftTape config.leftHead) (config.rightTape config.rightHead)
      let next : RawSourceRowCopyRunConfig :=
        { leftTape := Function.update config.leftTape config.leftHead action.writeLeft
          rightTape := config.rightTape
          leftHead := universalMove config.leftHead action.moveLeft
          rightHead := universalMove config.rightHead action.moveRight
          state := action.nextState }
      rw [universalTableRun]
      rw [show universalTableStep
          (rawSourceRowCopyUniversalConfig config.leftTape config.rightTape
            config.leftHead config.rightHead config.state) =
          rawSourceRowCopyUniversalConfig next.leftTape next.rightTape
            next.leftHead next.rightHead next.state by
        simpa [next, action] using
          (rawSourceRowCopyUniversalStep config.leftTape config.rightTape
            config.leftHead config.rightHead config.state)]
      rw [ih next]
      rfl

/-- The part of a row-copier configuration that changes: left tape, both heads and the state. -/
structure RawSourceRowCopyVisibleConfig where
  leftTape : ℕ → Bool
  leftHead : ℕ
  rightHead : ℕ
  state : RawSourceRowCopyState

/-- Forgets the right tape of a row-copier configuration. -/
def rawSourceRowCopyVisible (config : RawSourceRowCopyRunConfig) :
    RawSourceRowCopyVisibleConfig :=
  { leftTape := config.leftTape
    leftHead := config.leftHead
    rightHead := config.rightHead
    state := config.state }

/-- The visible part of the row-copier configuration after `steps` steps. -/
def rawSourceRowCopyRunVisible (steps : ℕ) (config : RawSourceRowCopyRunConfig) :
    RawSourceRowCopyVisibleConfig :=
  rawSourceRowCopyVisible (rawSourceRowCopyRunState steps config)

/-- Shifts the right head of a visible configuration by one cell (three bits). -/
def rawSourceRowCopyShiftRight (config : RawSourceRowCopyVisibleConfig) :
    RawSourceRowCopyVisibleConfig :=
  { leftTape := config.leftTape
    leftHead := config.leftHead
    rightHead := config.rightHead + 3
    state := config.state }

theorem rawSourceRowCopyAction_right_move_right_or_stay
    (state : RawSourceRowCopyState) (left right : Bool) :
    (rawSourceRowCopyAction state left right).moveRight = .right ∨
      (rawSourceRowCopyAction state left right).moveRight = .stay := by
  cases state with
  | seek => by_cases h : left <;> simp [rawSourceRowCopyAction, h]
  | first => simp [rawSourceRowCopyAction]
  | second firstBit => simp [rawSourceRowCopyAction]
  | third prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceRowCopyAction, hcell]
      | some cell => cases cell <;> simp [rawSourceRowCopyAction, hcell]
  | writeEndFirst => simp [rawSourceRowCopyAction]
  | writeEndSecond => simp [rawSourceRowCopyAction]
  | writeEndThird => simp [rawSourceRowCopyAction]
  | done => simp [rawSourceRowCopyAction]
  | reject => simp [rawSourceRowCopyAction]

theorem rawSourceRowCopyRunVisible_shift_right_cell
    (cell : RawSourceRowCell) (leftTape : ℕ → Bool) (right : List Bool)
    (steps leftHead rightHead : ℕ) (state : RawSourceRowCopyState) :
    rawSourceRowCopyRunVisible steps
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ right)
          leftHead := leftHead
          rightHead := rightHead + 3
          state := state } =
      rawSourceRowCopyShiftRight
        (rawSourceRowCopyRunVisible steps
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape right
            leftHead := leftHead
            rightHead := rightHead
            state := state }) := by
  induction steps generalizing leftTape leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowCopyRunVisible, rawSourceRowCopyRunState]
      have hright :
          rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ right)
              (rightHead + 3) = rawSourceRowBinaryTape right rightHead :=
        rawSourceRowBinaryTape_cellBits_shift cell right rightHead
      rw [hright]
      let action := rawSourceRowCopyAction state
        (leftTape leftHead) (rawSourceRowBinaryTape right rightHead)
      have hmove := rawSourceRowCopyAction_right_move_right_or_stay
        state (leftTape leftHead) (rawSourceRowBinaryTape right rightHead)
      rcases hmove with hmove | hmove
      · rw [show universalMove (rightHead + 3) action.moveRight =
          universalMove rightHead action.moveRight + 3 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceRowCopyRunVisible, rawSourceRowCopyShiftRight,
          rawSourceRowCopyVisible, action,
          hmove, Nat.add_assoc] using
          (ih
            (leftTape := Function.update leftTape leftHead action.writeLeft)
            (leftHead := universalMove leftHead action.moveLeft)
            (rightHead := universalMove rightHead action.moveRight)
            (state := action.nextState))
      · rw [show universalMove (rightHead + 3) action.moveRight =
          universalMove rightHead action.moveRight + 3 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceRowCopyRunVisible, rawSourceRowCopyShiftRight,
          rawSourceRowCopyVisible, action,
          hmove, Nat.add_assoc] using
          (ih
            (leftTape := Function.update leftTape leftHead action.writeLeft)
            (leftHead := universalMove leftHead action.moveLeft)
            (rightHead := universalMove rightHead action.moveRight)
            (state := action.nextState))

/-- Shifts the right head of a visible configuration by `cells`, three bits per cell. -/
def rawSourceRowCopyShiftRightCells (cells : List RawSourceRowCell)
    (config : RawSourceRowCopyVisibleConfig) : RawSourceRowCopyVisibleConfig :=
  { leftTape := config.leftTape
    leftHead := config.leftHead
    rightHead := config.rightHead + 3 * cells.length
    state := config.state }

theorem rawSourceRowCopyRunVisible_shift_right_cells
    (cells : List RawSourceRowCell) (leftTape : ℕ → Bool) (right : List Bool)
    (steps leftHead rightHead : ℕ) (state : RawSourceRowCopyState) :
    rawSourceRowCopyRunVisible steps
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord cells ++ right)
          leftHead := leftHead
          rightHead := rightHead + 3 * cells.length
          state := state } =
      rawSourceRowCopyShiftRightCells cells
        (rawSourceRowCopyRunVisible steps
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape right
            leftHead := leftHead
            rightHead := rightHead
            state := state }) := by
  induction cells generalizing leftTape leftHead rightHead state with
  | nil => simp [rawSourceRowBinaryWord, rawSourceRowCopyShiftRightCells]
  | cons cell cells ih =>
      have hword :
          rawSourceRowBinaryWord (cell :: cells) =
            rawSourceRowCellBits cell ++ rawSourceRowBinaryWord cells := by
        simp [rawSourceRowBinaryWord, List.flatMap_cons]
      rw [hword]
      simp only [List.length_cons]
      have hhead : rightHead + 3 * (cells.length + 1) =
          rightHead + 3 * cells.length + 3 := by omega
      rw [hhead]
      have hcell := rawSourceRowCopyRunVisible_shift_right_cell cell leftTape
        (rawSourceRowBinaryWord cells ++ right) steps leftHead
        (rightHead + 3 * cells.length) state
      simp only [List.append_assoc] at hcell ⊢
      rw [hcell]
      rw [ih]
      simp [rawSourceRowCopyShiftRightCells, rawSourceRowCopyShiftRight,
        Nat.add_comm] ;
        omega

theorem rawSourceRowCopyWriteBits_data
    (bit : Bool) (tape : ℕ → Bool) (head : ℕ) :
    rawSourceRowCopyWriteBits tape head (rawSourceRowCellBits (.data bit)) =
      Function.update (Function.update (Function.update tape head false)
        (head + 1) false) (head + 1 + 1) bit := by
  cases bit <;>
    funext index <;>
    by_cases h0 : index = head <;>
    by_cases h1 : index = head + 1 <;>
    by_cases h2 : index = head + 1 + 1 <;>
    simp [rawSourceRowCopyWriteBits, rawSourceRowCellBits, Function.update,
      h0, h1, h2]

theorem rawSourceRowCopyWriteBits_rhs
    (bit : Bool) (tape : ℕ → Bool) (head : ℕ) :
    rawSourceRowCopyWriteBits tape head (rawSourceRowCellBits (.rhs bit)) =
      Function.update (Function.update (Function.update tape head false)
        (head + 1) true) (head + 1 + 1) bit := by
  cases bit <;>
    funext index <;>
    by_cases h0 : index = head <;>
    by_cases h1 : index = head + 1 <;>
    by_cases h2 : index = head + 1 + 1 <;>
    simp [rawSourceRowCopyWriteBits, rawSourceRowCellBits, Function.update,
      h0, h1, h2]

theorem rawSourceRowCopyRunState_data
    (bit : Bool) (leftTape : ℕ → Bool) (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunState 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.data bit) ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowCellBits (.data bit))
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++ right)
        leftHead := leftHead + 3
        rightHead := 3
        state := .first } := by
  rw [rawSourceRowCopyWriteBits_data]
  cases bit <;>
    simp [rawSourceRowCopyRunState, rawSourceRowCopyAction,
      rawSourceRowCellBits, rawSourceRowBinaryTape,
      rawSourceRowBinaryPrefix, rawSourceRowBinaryCode, rawSourceRowCellOfCode,
      universalMove]

theorem rawSourceRowCopyRunState_rhs
    (bit : Bool) (leftTape : ℕ → Bool) (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunState 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.rhs bit) ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowCellBits (.rhs bit))
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.rhs bit) ++ right)
        leftHead := leftHead + 3
        rightHead := 3
        state := .writeEndFirst } := by
  rw [rawSourceRowCopyWriteBits_rhs]
  cases bit <;>
    simp [rawSourceRowCopyRunState, rawSourceRowCopyAction,
      rawSourceRowCellBits, rawSourceRowBinaryTape,
      rawSourceRowBinaryPrefix, rawSourceRowBinaryCode, rawSourceRowCellOfCode,
      universalMove]

theorem rawSourceRowCopyWriteBits_end
    (tape : ℕ → Bool) (head : ℕ) :
    rawSourceRowCopyWriteBits tape head (rawSourceRowCellBits .endMarker) =
      Function.update (Function.update (Function.update tape head true)
        (head + 1) false) (head + 1 + 1) true := by
  funext index
  by_cases h0 : index = head
  · simp [rawSourceRowCopyWriteBits, rawSourceRowCellBits, Function.update, h0]
  by_cases h1 : index = head + 1
  · simp [rawSourceRowCopyWriteBits, rawSourceRowCellBits, Function.update, h1]
  by_cases h2 : index = head + 1 + 1
  · simp [rawSourceRowCopyWriteBits, rawSourceRowCellBits, Function.update, h2]
  simp [rawSourceRowCopyWriteBits, rawSourceRowCellBits, Function.update, h0, h1, h2]

theorem rawSourceRowCopyRunState_writeEnd
    (leftTape rightTape : ℕ → Bool) (leftHead rightHead : ℕ) :
    rawSourceRowCopyRunState 3
        { leftTape := leftTape, rightTape := rightTape,
          leftHead := leftHead, rightHead := rightHead, state := .writeEndFirst } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowCellBits .endMarker)
        rightTape := rightTape
        leftHead := leftHead + 3
        rightHead := rightHead
        state := .done } := by
  rw [rawSourceRowCopyWriteBits_end]
  simp [rawSourceRowCopyRunState, rawSourceRowCopyAction, universalMove]

theorem rawSourceRowCopyWriteBits_append
    (tape : ℕ → Bool) (head : ℕ) (bits rest : List Bool) :
    rawSourceRowCopyWriteBits tape head (bits ++ rest) =
      rawSourceRowCopyWriteBits
        (rawSourceRowCopyWriteBits tape head bits) (head + bits.length) rest := by
  induction bits generalizing tape head with
  | nil => simp [rawSourceRowCopyWriteBits]
  | cons bit bits ih =>
      simpa [rawSourceRowCopyWriteBits, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using
        (ih (tape := Function.update tape head bit) (head := head + 1))

theorem rawSourceRowCopyRunState_add
    (a b : ℕ) (config : RawSourceRowCopyRunConfig) :
    rawSourceRowCopyRunState (a + b) config =
      rawSourceRowCopyRunState b (rawSourceRowCopyRunState a config) := by
  induction a generalizing b config with
  | zero => simp [rawSourceRowCopyRunState]
  | succ a ih =>
      simp only [Nat.succ_add, rawSourceRowCopyRunState]
      rw [ih]

theorem rawSourceRowCopyRunState_rightTape
    (steps : ℕ) (config : RawSourceRowCopyRunConfig) :
    (rawSourceRowCopyRunState steps config).rightTape = config.rightTape := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowCopyRunState]
      apply ih

theorem rawSourceRowCopyRunVisible_data_rhs
    (data : List Bool) (rhs : Bool) (leftTape : ℕ → Bool)
    (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunVisible (3 * (data.length + 1))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
              right)
          leftHead := leftHead
          rightHead := 0
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]))
        leftHead := leftHead + 3 * (data.length + 1)
        rightHead := 3 * (data.length + 1)
        state := .writeEndFirst } := by
  induction data generalizing leftTape leftHead with
  | nil =>
      have h := rawSourceRowCopyRunState_rhs rhs leftTape
        right leftHead
      simpa [rawSourceRowBinaryWord, rawSourceRowCopyRunVisible,
        rawSourceRowCopyVisible] using
        congrArg rawSourceRowCopyVisible h
  | cons bit data ih =>
      have hsteps :
          3 * ((bit :: data).length + 1) = 3 + 3 * (data.length + 1) := by
        simp
        omega
      have hconcat :
          rawSourceRowBinaryWord
              ((bit :: data).map RawSourceRowCell.data ++
                [RawSourceRowCell.rhs rhs]) =
            rawSourceRowCellBits (.data bit) ++
              rawSourceRowBinaryWord
                (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) := by
        simp [rawSourceRowBinaryWord, rawSourceRowCellBits, List.flatMap_append]
      rw [hsteps]
      simp only [rawSourceRowCopyRunVisible]
      rw [rawSourceRowCopyRunState_add]
      rw [hconcat, List.append_assoc]
      have hdata := rawSourceRowCopyRunState_data bit leftTape
        (rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
          right) leftHead
      have hdata' :
          rawSourceRowCopyRunState 3
              { leftTape := leftTape
                rightTape := rawSourceRowBinaryTape
                  (rawSourceRowCellBits (.data bit) ++
                    rawSourceRowBinaryWord
                      (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
                    right)
                leftHead := leftHead
                rightHead := 0
                state := .first } =
            { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
                (rawSourceRowCellBits (.data bit))
              rightTape := rawSourceRowBinaryTape
                (rawSourceRowCellBits (.data bit) ++
                  rawSourceRowBinaryWord
                    (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
                  right)
              leftHead := leftHead + 3
              rightHead := 3
              state := .first } := by
        convert hdata using 1 <;> simp [List.append_assoc]
      simp only [List.append_assoc] at hdata' ⊢
      rw [hdata']
      have hshift := rawSourceRowCopyRunVisible_shift_right_cell
        (.data bit)
        (rawSourceRowCopyWriteBits leftTape leftHead (rawSourceRowCellBits (.data bit)))
        (rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
          right)
          (3 * (data.length + 1)) (leftHead + 3) 0 .first
      simp only [rawSourceRowCopyRunVisible, Nat.zero_add] at hshift ⊢
      rw [hshift]
      simp only [rawSourceRowCopyRunVisible] at ih ⊢
      rw [ih]
      rw [rawSourceRowCopyWriteBits_append]
      cases bit <;> cases rhs <;>
        simp [rawSourceRowCopyShiftRight, rawSourceRowBinaryWord,
          rawSourceRowCellBits, rawSourceRowCopyWriteBits] <;>
        omega

theorem rawSourceRowCopyRunState_data_rhs
    (data : List Bool) (rhs : Bool) (leftTape : ℕ → Bool)
    (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunState (3 * (data.length + 1))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
              right)
          leftHead := leftHead
          rightHead := 0
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]))
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
            right)
        leftHead := leftHead + 3 * (data.length + 1)
        rightHead := 3 * (data.length + 1)
        state := .writeEndFirst } := by
  have hvisible := rawSourceRowCopyRunVisible_data_rhs
    data rhs leftTape right leftHead
  have hright := rawSourceRowCopyRunState_rightTape
    (3 * (data.length + 1))
    { leftTape := leftTape
      rightTape := rawSourceRowBinaryTape
        (rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
          right)
      leftHead := leftHead
      rightHead := 0
      state := .first }
  have hleft := congrArg RawSourceRowCopyVisibleConfig.leftTape hvisible
  have hleftHead := congrArg RawSourceRowCopyVisibleConfig.leftHead hvisible
  have hrightHead := congrArg RawSourceRowCopyVisibleConfig.rightHead hvisible
  have hstate := congrArg RawSourceRowCopyVisibleConfig.state hvisible
  simp only [rawSourceRowCopyRunVisible, rawSourceRowCopyVisible] at hleft hleftHead hrightHead hstate
  apply rawSourceRowCopyRunConfig_ext
  · exact hleft
  · exact hright
  · exact hleftHead
  · exact hrightHead
  · exact hstate

theorem rawSourceRowCopyRunState_data_rhs_end
    (data : List Bool) (rhs : Bool) (leftTape : ℕ → Bool)
    (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunState (3 * (data.length + 2))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
              right)
          leftHead := leftHead
          rightHead := 0
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs] ++
              [RawSourceRowCell.endMarker]))
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
            right)
        leftHead := leftHead + 3 * (data.length + 2)
        rightHead := 3 * (data.length + 1)
        state := .done } := by
  have hsteps : 3 * (data.length + 2) = 3 * (data.length + 1) + 3 := by
    omega
  rw [hsteps, rawSourceRowCopyRunState_add]
  rw [rawSourceRowCopyRunState_data_rhs]
  rw [rawSourceRowCopyRunState_writeEnd]
  have hbits :
      rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs] ++
            [RawSourceRowCell.endMarker]) =
        rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
          rawSourceRowCellBits .endMarker := by
    simp [rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
  have hlength :
      (rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs])).length =
        3 * (data.length + 1) := by
    rw [rawSourceRowBinaryWord_length]
    simp
  have happend :
      rawSourceRowCopyWriteBits
          (rawSourceRowCopyWriteBits leftTape leftHead
            (rawSourceRowBinaryWord
              (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs])))
          (leftHead + 3 * (data.length + 1))
          (rawSourceRowCellBits .endMarker) =
        rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowBinaryWord
              (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
            rawSourceRowCellBits .endMarker) := by
    rw [← hlength]
    rw [← rawSourceRowCopyWriteBits_append]
  rw [happend, hbits]
  simp [Nat.add_comm, Nat.add_left_comm]

theorem rawSourceRowCopyRunVisible_data_rhs_end
    (data : List Bool) (rhs : Bool) (leftTape : ℕ → Bool)
    (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunVisible (3 * (data.length + 2))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
          right)
          leftHead := leftHead
          rightHead := 0
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs] ++
              [RawSourceRowCell.endMarker]))
        leftHead := leftHead + 3 * (data.length + 2)
        rightHead := 3 * (data.length + 1)
        state := .done } := by
  simpa [rawSourceRowCopyRunVisible, rawSourceRowCopyVisible] using
    congrArg rawSourceRowCopyVisible
      (rawSourceRowCopyRunState_data_rhs_end data rhs leftTape right leftHead)

theorem rawSourceRowCopyRunVisible_data_rhs_end_prefixed
    (skipped : List RawSourceRowCell) (data : List Bool) (rhs : Bool)
    (leftTape : ℕ → Bool) (right : List Bool) (leftHead : ℕ) :
    rawSourceRowCopyRunVisible (3 * (data.length + 2))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord skipped ++
              rawSourceRowBinaryWord
                (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
              right)
          leftHead := leftHead
          rightHead := 3 * skipped.length
          state := .first } =
      { leftTape := rawSourceRowCopyWriteBits leftTape leftHead
          (rawSourceRowBinaryWord
            (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs] ++
              [RawSourceRowCell.endMarker]))
        leftHead := leftHead + 3 * (data.length + 2)
        rightHead := 3 * skipped.length + 3 * (data.length + 1)
        state := .done } := by
  have hshift := rawSourceRowCopyRunVisible_shift_right_cells skipped leftTape
    (rawSourceRowBinaryWord
      (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++
      right)
    (3 * (data.length + 2)) leftHead 0 .first
  have hbase := rawSourceRowCopyRunVisible_data_rhs_end
    data rhs leftTape right leftHead
  simp only [Nat.zero_add, List.append_assoc] at hshift hbase ⊢
  rw [hshift]
  rw [hbase]
  simp [rawSourceRowCopyShiftRightCells, Nat.add_comm]

theorem universalLoadTape_update_append (pre : List Bool) (bit : Bool) :
    Function.update (universalLoadTape pre) pre.length bit =
      universalLoadTape (pre ++ [bit]) := by
  funext index
  by_cases hlt : index < pre.length
  · have hne : index ≠ pre.length := by omega
    simp only [Function.update, hne, universalLoadTape]
    change pre.getD index false = (pre ++ [bit]).getD index false
    rw [list_getD_append_left pre [bit] index hlt false]
  · by_cases heq : index = pre.length
    · subst index
      simp [Function.update, universalLoadTape, List.getD_eq_getElem?_getD]
    · have hgt : pre.length < index := by omega
      simp [Function.update, universalLoadTape, List.getD_eq_getElem?_getD, hlt,
        hgt, heq]

theorem rawSourceRowCopyWriteBits_load_append (pre bits : List Bool) :
    rawSourceRowCopyWriteBits (universalLoadTape pre) pre.length bits =
      universalLoadTape (pre ++ bits) := by
  induction bits generalizing pre with
  | nil => simp [rawSourceRowCopyWriteBits]
  | cons bit bits ih =>
      simp only [rawSourceRowCopyWriteBits]
      rw [universalLoadTape_update_append]
      simpa [List.append_assoc] using (ih (pre := pre ++ [bit]))

theorem rawSourceRowCopyWriteBits_unaryNat
    (length : ℕ) (bits : List Bool) :
    rawSourceRowCopyWriteBits (universalLoadTape (universalUnaryNat length))
        (length + 1) bits =
      universalLoadTape (universalUnaryNat length ++ bits) := by
  have hlength : (universalUnaryNat length).length = length + 1 := by
    simp [universalUnaryNat]
  simpa [hlength] using
    (rawSourceRowCopyWriteBits_load_append (universalUnaryNat length) bits)

theorem rawSourceRowCopyRunState_seek
    (leftTape rightTape : ℕ → Bool) (leftHead rightHead : ℕ)
    (hleft : leftTape leftHead = false) :
    rawSourceRowCopyRunState 1
        { leftTape := leftTape, rightTape := rightTape,
          leftHead := leftHead, rightHead := rightHead, state := .seek } =
      { leftTape := leftTape, rightTape := rightTape,
        leftHead := leftHead + 1, rightHead := rightHead, state := .first } := by
  simp [rawSourceRowCopyRunState, rawSourceRowCopyAction, hleft, universalMove]

/-- The cells of the given source rows, each row followed by a separator: the part of the row tape
before a target row. -/
def rawSourceRowsSkippedCells {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    List (Fin m) → List RawSourceRowCell
  | [] => []
  | e :: rows =>
      rawSourceRowWord bits e ++ [RawSourceRowCell.separator] ++
        rawSourceRowsSkippedCells bits rows

theorem rawSourceRowsTapeWordFromRows_prefix {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) (target : Fin m) (tail : List (Fin m)) :
    rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail) =
      rawSourceRowsSkippedCells bits rows ++ rawSourceRowWord bits target ++
        rawSourceRowsContinuation bits tail := by
  induction rows with
  | nil => simp [rawSourceRowsTapeWordFromRows, rawSourceRowsSkippedCells]
  | cons e rows ih =>
      change rawSourceRowWord bits e ++
          rawSourceRowsContinuation bits (rows ++ target :: tail) =
        rawSourceRowWord bits e ++ [RawSourceRowCell.separator] ++
          rawSourceRowsSkippedCells bits rows ++ rawSourceRowWord bits target ++
            rawSourceRowsContinuation bits tail
      have hcontinuation :
          rawSourceRowsContinuation bits (rows ++ target :: tail) =
            [RawSourceRowCell.separator] ++
              rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail) := by
        cases rows <;>
          simp [rawSourceRowsContinuation, rawSourceRowsTapeWordFromRows]
      rw [hcontinuation, ih]
      simp [List.append_assoc]

theorem rawSourceRowsSkippedCells_length {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) :
    (rawSourceRowsSkippedCells bits rows).length = rows.length * (n + 2) := by
  induction rows with
  | nil => simp [rawSourceRowsSkippedCells]
  | cons e rows ih =>
      simp [rawSourceRowsSkippedCells, rawSourceRowWord_length, ih]
      ring

/-- Starting in state `seek` with the left head on the terminating `0` of the unary cursor for
`rows.length` and the right head at the start of row `target`, the row copier reaches `done` after
`1 + 3 * (n + 2)` steps, having appended the binary word of `target`'s row and an end marker to
the cursor on the left tape. -/
theorem rawSourceRowCopyRunVisible_target {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) (target : Fin m) (tail : List (Fin m)) :
    rawSourceRowCopyRunVisible (1 + 3 * (n + 2))
        { leftTape := universalLoadTape (universalUnaryNat rows.length)
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
          leftHead := rows.length
          rightHead := 3 * (rows.length * (n + 2))
          state := .seek } =
      { leftTape := universalLoadTape (universalUnaryNat rows.length ++
          rawSourceRowBinaryWord
            (rawSourceRowWord bits target ++ [RawSourceRowCell.endMarker]))
        leftHead := rows.length + 1 + 3 * (n + 2)
        rightHead := 3 * (rows.length * (n + 2)) + 3 * (n + 1)
        state := .done } := by
  have hfalse :
      universalLoadTape (universalUnaryNat rows.length) rows.length = false :=
    universalLoadTape_unaryNat_length rows.length
  have hprefix := rawSourceRowsTapeWordFromRows_prefix bits rows target tail
  have hlength := rawSourceRowsSkippedCells_length bits rows
  have hbinary :
      rawSourceRowBinaryWord
          (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)) =
        rawSourceRowBinaryWord (rawSourceRowsSkippedCells bits rows) ++
          rawSourceRowBinaryWord (rawSourceRowWord bits target) ++
          rawSourceRowBinaryWord (rawSourceRowsContinuation bits tail) := by
    rw [hprefix]
    simp [rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
  have hcopy := rawSourceRowCopyRunVisible_data_rhs_end_prefixed
    (skipped := rawSourceRowsSkippedCells bits rows)
    (data := (ExecutableSourceEncoding.Raw.finList n).map
      (ExecutableSourceEncoding.Raw.sourceVarBit bits target))
    (rhs := ExecutableSourceEncoding.Raw.sourceEquationRhs bits target)
    (leftTape := universalLoadTape (universalUnaryNat rows.length))
    (right := rawSourceRowBinaryWord (rawSourceRowsContinuation bits tail))
    (leftHead := rows.length + 1)
  simp only [rawSourceRowCopyRunVisible] at ⊢
  rw [rawSourceRowCopyRunState_add]
  rw [rawSourceRowCopyRunState_seek
    (universalLoadTape (universalUnaryNat rows.length))
    (rawSourceRowBinaryTape
      (rawSourceRowBinaryWord
        (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail))))
    rows.length (3 * (rows.length * (n + 2))) hfalse]
  rw [hbinary]
  rw [← hlength]
  have hrowword :
      rawSourceRowWord bits target =
        (ExecutableSourceEncoding.Raw.finList n).map (fun i =>
          RawSourceRowCell.data
            (ExecutableSourceEncoding.Raw.sourceVarBit bits target i)) ++
          [RawSourceRowCell.rhs
            (ExecutableSourceEncoding.Raw.sourceEquationRhs bits target)] := by
    rfl
  simp [rawFinList_length, Function.comp_def] at hcopy
  simp only [rawSourceRowCopyRunVisible] at hcopy
  rw [hrowword]
  simp only [List.append_assoc] at hcopy ⊢
  rw [hcopy]
  have hrow :
      rawSourceRowBinaryWord
          ((ExecutableSourceEncoding.Raw.finList n).map
              (fun i => RawSourceRowCell.data
                (ExecutableSourceEncoding.Raw.sourceVarBit bits target i)) ++
            [RawSourceRowCell.rhs
              (ExecutableSourceEncoding.Raw.sourceEquationRhs bits target)] ++
            [RawSourceRowCell.endMarker]) =
        rawSourceRowBinaryWord
          (rawSourceRowWord bits target ++ [RawSourceRowCell.endMarker]) := by
    rfl
  have hrow' :
      rawSourceRowBinaryWord
          ((ExecutableSourceEncoding.Raw.finList n).map (fun i =>
            RawSourceRowCell.data
              (ExecutableSourceEncoding.Raw.sourceVarBit bits target i)) ++
            [RawSourceRowCell.rhs
              (ExecutableSourceEncoding.Raw.sourceEquationRhs bits target),
              RawSourceRowCell.endMarker]) =
        rawSourceRowBinaryWord (rawSourceRowWord bits target ++
          [RawSourceRowCell.endMarker]) := by
    simpa [List.append_assoc] using hrow
  rw [hrow']
  rw [rawSourceRowCopyWriteBits_unaryNat]
  simp [rawSourceRowWord, 
    Nat.add_assoc, Nat.add_comm]

end
end ComputationalEncoding
end UniqueGames.KMS
