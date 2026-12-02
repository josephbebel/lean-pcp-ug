import UniqueGames.KMS.SourceCheck.Card.Universal
import UniqueGames.KMS.SourceCheck.Degree.Counter

/-!
# KMS: the binary degree machine for one variable

The source instance of the KMS reduction must have every variable in exactly five equations. This
file builds a two-tape binary machine table `rawSourceDegreeUniversalTable` that checks this for
one variable `i`. The left tape holds the unary index `k = n - 1 - i` (the position of `i` in
each row, whose cells are in `Raw.finList n` order); the right tape holds the binary row tape
`rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)`, three bits per cell. When `k > 0` the
machine overwrites the first left cell with `false` as a rewind marker. In every row it skips `k`
data cells, adds the selected incidence bit to a counter saturating above five, skips to the
separator, and rewinds the unary cursor to the marker. At the end marker it accepts iff the count
is five.

The main result `rawSourceDegreeVariableUniversalMachine_accept_iff` shows that the universal
machine running this table is in its accept state after `rawSourceDegreeVariableWork bits i`
steps iff `Raw.sourceVariableDegree bits i = 5`;
`rawSourceDegreeVariableUniversalMachine_all_accept_iff` quantifies over all variables.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- Whether the unary index on the left tape is zero (the selected cell is the first of each row)
or positive (cells must be skipped and the cursor rewound in each row). -/
inductive RawSourceDegreeIndexMode where
  | zero
  | positive
  deriving DecidableEq

instance : Fintype RawSourceDegreeIndexMode where
  elems := {RawSourceDegreeIndexMode.zero, RawSourceDegreeIndexMode.positive}
  complete := by
    intro mode
    cases mode <;> simp

/-- Control states of the degree machine. The `count` field is the saturating degree counter.
The `...SkipTwo`/`...SkipOne` states skip the remaining bits of a three-bit cell;
`selectedFirst/Second/Third` read the selected cell bit by bit and `skipFirst/Second/Third` read the
other cells of a row; `rewind` moves the unary cursor back to the marker; `accept` and `reject`
are absorbing. -/
inductive RawSourceDegreeBinaryState where
  | init
  | initialSkipTwo
  | initialSkipOne
  | positiveStart (count : RawSourceDegreeCount)
  | positiveStartSkipTwo (count : RawSourceDegreeCount)
  | positiveStartSkipOne (count : RawSourceDegreeCount)
  | seekPositive (count : RawSourceDegreeCount)
  | seekPositiveSkipTwo (count : RawSourceDegreeCount)
  | seekPositiveSkipOne (count : RawSourceDegreeCount)
  | selectedFirst (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
  | selectedSecond (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
      (firstBit : Bool)
  | selectedThird (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
      (prefixBits : Fin 4)
  | skipFirst (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
  | skipSecond (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
      (firstBit : Bool)
  | skipThird (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
      (prefixBits : Fin 4)
  | rewind (count : RawSourceDegreeCount)
  | accept
  | reject
  deriving DecidableEq, Fintype

/-- One transition of the degree machine: the next state, the bits written on the two tapes and
the two head moves. -/
structure RawSourceDegreeAction where
  nextState : RawSourceDegreeBinaryState
  writeLeft : Bool
  writeRight : Bool
  moveLeft : TMDir
  moveRight : TMDir

/-- The action that moves to `nextState` and rewrites the bits just read, changing neither tape. -/
def rawSourceDegreePreserve (nextState : RawSourceDegreeBinaryState)
    (left right : Bool) (moveLeft moveRight : TMDir) : RawSourceDegreeAction :=
  { nextState, writeLeft := left, writeRight := right, moveLeft, moveRight }

/-- Action after reading the three bits of the selected cell: on a data cell, add its bit to the
counter and go on to skip the rest of the row; on any other cell, reject. -/
def rawSourceDegreeSelectedAction (mode : RawSourceDegreeIndexMode)
    (count : RawSourceDegreeCount) (prefixBits : Fin 4) (lastBit left right : Bool) :
    RawSourceDegreeAction :=
  match rawSourceRowCellOfCode (rawSourceRowBinaryCode prefixBits lastBit) with
  | some (.data bit) =>
      rawSourceDegreePreserve
        (.skipFirst mode (if bit then rawSourceDegreeCountIncrement count else count))
        left right .stay .right
  | _ => rawSourceDegreePreserve .reject left right .stay .stay

/-- Action after reading the three bits of a non-selected cell: keep skipping on data and
right-hand-side cells; on a separator, select the first cell of the next row (index zero) or
rewind the cursor (positive index); on the end marker, accept iff the count is five; otherwise
reject. -/
def rawSourceDegreeSkippedAction (mode : RawSourceDegreeIndexMode)
    (count : RawSourceDegreeCount) (prefixBits : Fin 4) (lastBit left right : Bool) :
    RawSourceDegreeAction :=
  match rawSourceRowCellOfCode (rawSourceRowBinaryCode prefixBits lastBit) with
  | some (.data _) =>
      rawSourceDegreePreserve (.skipFirst mode count) left right .stay .right
  | some (.rhs _) =>
      rawSourceDegreePreserve (.skipFirst mode count) left right .stay .right
  | some .separator =>
      match mode with
      | .zero =>
          rawSourceDegreePreserve (.selectedFirst .zero count) left right .stay .right
      | .positive =>
          rawSourceDegreePreserve (.rewind count) left right .left .right
  | some .endMarker =>
      rawSourceDegreePreserve
        (if rawSourceDegreeCountAccept count then .accept else .reject)
        left right .stay .right
  | _ => rawSourceDegreePreserve .reject left right .stay .stay

/-- Transition function of the degree machine on the current state and the bits under the left
and right heads. The right tape is never changed (`rawSourceDegreeAction_writeRight`). -/
def rawSourceDegreeAction (state : RawSourceDegreeBinaryState)
    (left right : Bool) : RawSourceDegreeAction :=
  match state with
  | .init =>
      if left then
        { nextState := .initialSkipTwo, writeLeft := false, writeRight := right,
          moveLeft := .right, moveRight := .right }
      else
        rawSourceDegreePreserve (.selectedFirst .zero .zero) left right .stay .stay
  | .initialSkipTwo =>
      rawSourceDegreePreserve .initialSkipOne left right .stay .right
  | .initialSkipOne =>
      rawSourceDegreePreserve (.seekPositive .zero) left right .stay .right
  | .positiveStart count =>
      if left then
        rawSourceDegreePreserve .reject left right .stay .stay
      else
        rawSourceDegreePreserve (.positiveStartSkipTwo count) left right .right .right
  | .positiveStartSkipTwo count =>
      rawSourceDegreePreserve (.positiveStartSkipOne count) left right .stay .right
  | .positiveStartSkipOne count =>
      rawSourceDegreePreserve (.seekPositive count) left right .stay .right
  | .seekPositive count =>
      if left then
        rawSourceDegreePreserve (.seekPositiveSkipTwo count) left right .right .right
      else
        rawSourceDegreePreserve (.selectedFirst .positive count) left right .stay .stay
  | .seekPositiveSkipTwo count =>
      rawSourceDegreePreserve (.seekPositiveSkipOne count) left right .stay .right
  | .seekPositiveSkipOne count =>
      rawSourceDegreePreserve (.seekPositive count) left right .stay .right
  | .selectedFirst mode count =>
      rawSourceDegreePreserve (.selectedSecond mode count right) left right .stay .right
  | .selectedSecond mode count firstBit =>
      rawSourceDegreePreserve
        (.selectedThird mode count (rawSourceRowBinaryPrefix firstBit right))
        left right .stay .right
  | .selectedThird mode count prefixBits =>
      rawSourceDegreeSelectedAction mode count prefixBits right left right
  | .skipFirst mode count =>
      rawSourceDegreePreserve (.skipSecond mode count right) left right .stay .right
  | .skipSecond mode count firstBit =>
      rawSourceDegreePreserve
        (.skipThird mode count (rawSourceRowBinaryPrefix firstBit right))
        left right .stay .right
  | .skipThird mode count prefixBits =>
      rawSourceDegreeSkippedAction mode count prefixBits right left right
  | .rewind count =>
      if left then
        rawSourceDegreePreserve (.rewind count) left right .left .stay
      else
        rawSourceDegreePreserve (.positiveStart count) left right .stay .stay
  | .accept => rawSourceDegreePreserve .accept left right .stay .stay
  | .reject => rawSourceDegreePreserve .reject left right .stay .stay

/-- Write `value` at position `head` of a Boolean tape (leaving the tape unchanged when it is
already there). -/
def rawSourceDegreeUpdateTape (tape : ℕ → Bool) (head : ℕ) (value : Bool) : ℕ → Bool :=
  if tape head = value then tape else Function.update tape head value

theorem rawSourceDegreeUpdateTape_eq_update
    (tape : ℕ → Bool) (head : ℕ) (value : Bool) :
    rawSourceDegreeUpdateTape tape head value = Function.update tape head value := by
  by_cases h : tape head = value
  · simp [rawSourceDegreeUpdateTape, h]
  · simp [rawSourceDegreeUpdateTape, h]

@[simp] theorem rawSourceDegreeUpdateTape_same (tape : ℕ → Bool) (head : ℕ) :
    rawSourceDegreeUpdateTape tape head (tape head) = tape := by
  simp [rawSourceDegreeUpdateTape]

theorem rawSourceFinList_getD_wirePosition {n : ℕ} (i : Fin n) :
    (ExecutableSourceEncoding.Raw.finList n).getD (n - 1 - i.val) i = i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ExecutableSourceEncoding.Raw.finList]
        apply Fin.ext
        rfl
      · have hpos : (n + 1) - 1 - j.val = (n - 1 - j.val) + 1 := by
          omega
        change
          (ExecutableSourceEncoding.Raw.finList (n + 1)).getD
              ((n + 1) - 1 - j.val) j.castSucc = j.castSucc
        rw [hpos]
        simp only [ExecutableSourceEncoding.Raw.finList, List.getD_cons_succ]
        change
          ((ExecutableSourceEncoding.Raw.finList n).map (fun x => x.castSucc)).getD
              (n - 1 - j.val) j.castSucc = j.castSucc
        rw [List.getD_map]
        rw [ih (i := j)]

theorem rawSourceDegreeList_take_getD_drop_succ {α : Type*}
    (values : List α) (index : ℕ) (default : α)
    (hindex : index < values.length) :
    values.take index ++ [values.getD index default] ++ values.drop (index + 1) = values := by
  induction values generalizing index with
  | nil => simp at hindex
  | cons value values ih =>
      cases index with
      | zero => simp
      | succ index =>
          have hindex' : index < values.length := by simpa using hindex
          simpa [List.take_succ_cons, List.drop_succ_cons,
            List.getD_cons_succ, List.append_assoc] using ih index hindex'

/-- The incidence bits of source row `e`, in `Raw.finList n` order. -/
def rawSourceDegreeRowBits {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) : List Bool :=
  (ExecutableSourceEncoding.Raw.finList n).map
    (fun j => ExecutableSourceEncoding.Raw.sourceVarBit bits e j)

/-- The incidence bits of row `e` before the bit of variable `i`. -/
def rawSourceDegreeRowPrefix {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (i : Fin n) (e : Fin m) : List Bool :=
  (rawSourceDegreeRowBits bits e).take (n - 1 - i.val)

/-- The incidence bits of row `e` after the bit of variable `i`. -/
def rawSourceDegreeRowRest {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (i : Fin n) (e : Fin m) : List Bool :=
  (rawSourceDegreeRowBits bits e).drop ((n - 1 - i.val) + 1)

theorem rawSourceDegreeRowWord_split {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (i : Fin n) (e : Fin m) :
    rawSourceRowWord bits e =
      (rawSourceDegreeRowPrefix bits i e).map RawSourceRowCell.data ++
        [RawSourceRowCell.data (ExecutableSourceEncoding.Raw.sourceVarBit bits e i)] ++
        (rawSourceDegreeRowRest bits i e).map RawSourceRowCell.data ++
        [RawSourceRowCell.rhs (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e)] := by
  let values := rawSourceDegreeRowBits bits e
  let index := n - 1 - i.val
  have hindex : index < values.length := by
    simp [values, rawSourceDegreeRowBits, rawFinList_length]
    omega
  have hsplit := rawSourceDegreeList_take_getD_drop_succ values index
    (ExecutableSourceEncoding.Raw.sourceVarBit bits e i) hindex
  have hget : values.getD index (ExecutableSourceEncoding.Raw.sourceVarBit bits e i) =
      ExecutableSourceEncoding.Raw.sourceVarBit bits e i := by
    dsimp [values, index, rawSourceDegreeRowBits]
    rw [List.getD_map]
    rw [rawSourceFinList_getD_wirePosition]
  have hmapped := congrArg (List.map RawSourceRowCell.data) hsplit
  rw [hget] at hmapped
  have hmapped' := congrArg
    (fun xs => xs ++
      [RawSourceRowCell.rhs (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e)]) hmapped.symm
  simpa [rawSourceRowWord, rawSourceDegreeRowPrefix,
    rawSourceDegreeRowRest, rawSourceDegreeRowBits,
    values, index, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc] using hmapped'

theorem rawSourceDegreeRowPrefix_length {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (i : Fin n) (e : Fin m) :
    (rawSourceDegreeRowPrefix bits i e).length = n - 1 - i.val := by
  simp [rawSourceDegreeRowPrefix, rawSourceDegreeRowBits, rawFinList_length]
  omega

theorem rawSourceDegreeRowRest_length {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (i : Fin n) (e : Fin m) :
    (rawSourceDegreeRowRest bits i e).length = i.val := by
  simp [rawSourceDegreeRowRest, rawSourceDegreeRowBits, rawFinList_length]
  omega

/-- A configuration of the degree machine: the two Boolean tapes, the two head positions and the
control state. -/
structure RawSourceDegreeRunConfig where
  leftTape : ℕ → Bool
  rightTape : ℕ → Bool
  leftHead : ℕ
  rightHead : ℕ
  state : RawSourceDegreeBinaryState

theorem rawSourceDegreeRunConfig_ext
    {left right : RawSourceDegreeRunConfig}
    (hleft : left.leftTape = right.leftTape)
    (hright : left.rightTape = right.rightTape)
    (hleftHead : left.leftHead = right.leftHead)
    (hrightHead : left.rightHead = right.rightHead)
    (hstate : left.state = right.state) :
    left = right := by
  cases left
  cases right
  simp_all

/-- The degree machine run for a given number of steps from a configuration. The list arguments
`left` and `right` do not affect the result (`rawSourceDegreeRunState_params`). -/
def rawSourceDegreeRunState (left right : List Bool) :
    ℕ → RawSourceDegreeRunConfig → RawSourceDegreeRunConfig
  | 0, config => config
  | steps + 1, config =>
      let action := rawSourceDegreeAction config.state
        (config.leftTape config.leftHead) (config.rightTape config.rightHead)
      rawSourceDegreeRunState left right steps
        { leftTape := rawSourceDegreeUpdateTape config.leftTape config.leftHead action.writeLeft
          rightTape := config.rightTape
          leftHead := universalMove config.leftHead action.moveLeft
          rightHead := universalMove config.rightHead action.moveRight
          state := action.nextState }

theorem rawSourceDegreeAction_writeRight (state : RawSourceDegreeBinaryState)
    (left right : Bool) :
    (rawSourceDegreeAction state left right).writeRight = right := by
  cases state with
  | init => by_cases h : left <;> simp [rawSourceDegreeAction, h,
      rawSourceDegreePreserve]
  | initialSkipTwo => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | initialSkipOne => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | positiveStart count => by_cases h : left <;>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve, h]
  | positiveStartSkipTwo count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | positiveStartSkipOne count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | seekPositive count => by_cases h : left <;>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve, h]
  | seekPositiveSkipTwo count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | seekPositiveSkipOne count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | selectedFirst mode count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | selectedSecond mode count firstBit =>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | selectedThird mode count prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceDegreeAction, rawSourceDegreeSelectedAction,
          rawSourceDegreePreserve, hcell]
      | some cell => cases cell <;> cases mode <;> simp [rawSourceDegreeAction,
          rawSourceDegreeSelectedAction, rawSourceDegreePreserve, hcell]
  | skipFirst mode count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | skipSecond mode count firstBit =>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | skipThird mode count prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceDegreeAction, rawSourceDegreeSkippedAction,
          rawSourceDegreePreserve, hcell]
      | some cell => cases cell <;> cases mode <;> simp [rawSourceDegreeAction,
          rawSourceDegreeSkippedAction, rawSourceDegreePreserve, hcell]
  | rewind count => by_cases h : left <;>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve, h]
  | accept => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | reject => simp [rawSourceDegreeAction, rawSourceDegreePreserve]

theorem rawSourceDegreeRunState_step
    (steps : ℕ) (config : RawSourceDegreeRunConfig) :
    rawSourceDegreeRunState left right (steps + 1) config =
      rawSourceDegreeRunState left right steps
        (let action := rawSourceDegreeAction config.state
          (config.leftTape config.leftHead) (config.rightTape config.rightHead)
         { leftTape := rawSourceDegreeUpdateTape config.leftTape config.leftHead action.writeLeft
           rightTape := config.rightTape
           leftHead := universalMove config.leftHead action.moveLeft
           rightHead := universalMove config.rightHead action.moveRight
           state := action.nextState }) := by
  rfl

theorem rawSourceDegreeRunState_add
    (left right : List Bool) (a b : ℕ) (config : RawSourceDegreeRunConfig) :
    rawSourceDegreeRunState left right (a + b) config =
      rawSourceDegreeRunState left right b
        (rawSourceDegreeRunState left right a config) := by
  induction a generalizing b config with
  | zero => simp [rawSourceDegreeRunState]
  | succ a ih =>
      simp only [Nat.succ_add, rawSourceDegreeRunState]
      rw [ih]

/-- `config` with its right tape replaced by the encoding of `cell` followed by `right`, and the
right head shifted by three. -/
def rawSourceDegreeRunConfig_shift_right
    (cell : RawSourceRowCell) (right : List Bool)
    (config : RawSourceDegreeRunConfig) : RawSourceDegreeRunConfig :=
  { leftTape := config.leftTape
    rightTape := rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ right)
    leftHead := config.leftHead
    rightHead := config.rightHead + 3
    state := config.state }

theorem rawSourceDegreeAction_right_move_right_or_stay
    (state : RawSourceDegreeBinaryState) (left right : Bool) :
    (rawSourceDegreeAction state left right).moveRight = .right ∨
      (rawSourceDegreeAction state left right).moveRight = .stay := by
  cases state with
  | init => by_cases h : left <;> simp [rawSourceDegreeAction, h,
      rawSourceDegreePreserve]
  | initialSkipTwo => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | initialSkipOne => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | positiveStart count => by_cases h : left <;>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve, h]
  | positiveStartSkipTwo count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | positiveStartSkipOne count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | seekPositive count => by_cases h : left <;>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve, h]
  | seekPositiveSkipTwo count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | seekPositiveSkipOne count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | selectedFirst mode count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | selectedSecond mode count firstBit =>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | selectedThird mode count prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceDegreeAction, rawSourceDegreeSelectedAction,
          rawSourceDegreePreserve, hcell]
      | some cell => cases cell <;> simp [rawSourceDegreeAction,
          rawSourceDegreeSelectedAction, rawSourceDegreePreserve, hcell]
  | skipFirst mode count => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | skipSecond mode count firstBit =>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | skipThird mode count prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceDegreeAction, rawSourceDegreeSkippedAction,
          rawSourceDegreePreserve, hcell]
      | some cell => cases cell <;> cases mode <;> simp [rawSourceDegreeAction,
          rawSourceDegreeSkippedAction, rawSourceDegreePreserve, hcell]
  | rewind count => by_cases h : left <;>
      simp [rawSourceDegreeAction, rawSourceDegreePreserve, h]
  | accept => simp [rawSourceDegreeAction, rawSourceDegreePreserve]
  | reject => simp [rawSourceDegreeAction, rawSourceDegreePreserve]

theorem rawSourceDegreeRunState_shift_right_cell
    (cell : RawSourceRowCell) (right : List Bool) (steps : ℕ)
    (config : RawSourceDegreeRunConfig)
    (hright : config.rightTape = rawSourceRowBinaryTape right) :
    rawSourceDegreeRunState (rawSourceRowCellBits cell ++ right)
        (rawSourceRowCellBits cell ++ right) steps
        (rawSourceDegreeRunConfig_shift_right cell right config) =
      rawSourceDegreeRunConfig_shift_right cell right
        (rawSourceDegreeRunState right right steps config) := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceDegreeRunState, rawSourceDegreeRunConfig_shift_right]
      rw [hright]
      have hright' :
          rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ right)
              (config.rightHead + 3) =
            rawSourceRowBinaryTape right config.rightHead := by
        exact rawSourceRowBinaryTape_cellBits_shift cell right config.rightHead
      rw [hright']
      let action := rawSourceDegreeAction config.state
        (config.leftTape config.leftHead) (rawSourceRowBinaryTape right config.rightHead)
      have hmove := rawSourceDegreeAction_right_move_right_or_stay
        config.state (config.leftTape config.leftHead)
          (rawSourceRowBinaryTape right config.rightHead)
      rcases hmove with hmove | hmove
      · rw [show universalMove (config.rightHead + 3) action.moveRight =
          universalMove config.rightHead action.moveRight + 3 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceDegreeRunConfig_shift_right, action, hmove, Nat.add_assoc] using
          (ih
            (config :=
              { leftTape := rawSourceDegreeUpdateTape config.leftTape config.leftHead
                  action.writeLeft
                rightTape := rawSourceRowBinaryTape right
                leftHead := universalMove config.leftHead action.moveLeft
                rightHead := universalMove config.rightHead action.moveRight
                state := action.nextState })
            (by rfl))
      · rw [show universalMove (config.rightHead + 3) action.moveRight =
          universalMove config.rightHead action.moveRight + 3 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceDegreeRunConfig_shift_right, action, hmove, Nat.add_assoc] using
          (ih
            (config :=
              { leftTape := rawSourceDegreeUpdateTape config.leftTape config.leftHead
                  action.writeLeft
                rightTape := rawSourceRowBinaryTape right
                leftHead := universalMove config.leftHead action.moveLeft
                rightHead := universalMove config.rightHead action.moveRight
                state := action.nextState })
            (by rfl))

theorem rawSourceDegreeRunState_rightTape
    (left right : List Bool) (steps : ℕ) (config : RawSourceDegreeRunConfig) :
    (rawSourceDegreeRunState left right steps config).rightTape = config.rightTape := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      let action := rawSourceDegreeAction config.state
        (config.leftTape config.leftHead) (config.rightTape config.rightHead)
      simpa [rawSourceDegreeRunState, action] using
        (ih
          (config :=
            { leftTape := rawSourceDegreeUpdateTape config.leftTape config.leftHead
                action.writeLeft
              rightTape := config.rightTape
              leftHead := universalMove config.leftHead action.moveLeft
              rightHead := universalMove config.rightHead action.moveRight
              state := action.nextState }))

/-- `config` with its right tape replaced by the encoding of `cells` followed by `right`, and the
right head shifted by three per cell. -/
def rawSourceDegreeRunConfig_shift_right_cells
    (cells : List RawSourceRowCell) (right : List Bool)
    (config : RawSourceDegreeRunConfig) : RawSourceDegreeRunConfig :=
  { leftTape := config.leftTape
    rightTape := rawSourceRowBinaryTape (rawSourceRowBinaryWord cells ++ right)
    leftHead := config.leftHead
    rightHead := config.rightHead + 3 * cells.length
    state := config.state }

theorem rawSourceDegreeRunState_shift_right_cells
    (cells : List RawSourceRowCell) (right : List Bool) (steps : ℕ)
    (config : RawSourceDegreeRunConfig)
    (hright : config.rightTape = rawSourceRowBinaryTape right) :
    rawSourceDegreeRunState (rawSourceRowBinaryWord cells ++ right)
        (rawSourceRowBinaryWord cells ++ right) steps
        (rawSourceDegreeRunConfig_shift_right_cells cells right config) =
      rawSourceDegreeRunConfig_shift_right_cells cells right
        (rawSourceDegreeRunState right right steps config) := by
  induction cells generalizing config with
  | nil =>
      have hconfig :
          rawSourceDegreeRunConfig_shift_right_cells [] right config = config := by
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · change rawSourceRowBinaryTape (rawSourceRowBinaryWord [] ++ right) = config.rightTape
          simpa [rawSourceRowBinaryWord] using hright.symm
        · rfl
        · rfl
        · rfl
      rw [hconfig]
      have hrun := rawSourceDegreeRunState_rightTape right right steps config
      apply rawSourceDegreeRunConfig_ext
      · rfl
      · change (rawSourceDegreeRunState right right steps config).rightTape =
          rawSourceRowBinaryTape right
        exact hrun.trans hright
      · rfl
      · rfl
      · rfl
  | cons cell cells ih =>
      have hbinary :
          rawSourceRowBinaryWord (cell :: cells) ++ right =
            rawSourceRowCellBits cell ++ rawSourceRowBinaryWord cells ++ right := by
        simp [rawSourceRowBinaryWord, List.flatMap_cons, List.append_assoc]
      rw [hbinary]
      have hshift :
          rawSourceDegreeRunConfig_shift_right_cells (cell :: cells) right config =
            rawSourceDegreeRunConfig_shift_right cell
              (rawSourceRowBinaryWord cells ++ right)
              (rawSourceDegreeRunConfig_shift_right_cells cells right config) := by
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · change rawSourceRowBinaryTape (rawSourceRowBinaryWord (cell :: cells) ++ right) =
            rawSourceRowBinaryTape (rawSourceRowCellBits cell ++
              (rawSourceRowBinaryWord cells ++ right))
          rw [hbinary]
          simp [List.append_assoc]
        · rfl
        · change config.rightHead + 3 * (cells.length + 1) =
            (config.rightHead + 3 * cells.length) + 3
          omega
        · rfl
      rw [hshift]
      rw [List.append_assoc]
      rw [rawSourceDegreeRunState_shift_right_cell]
      · rw [ih (config := config) hright]
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · change rawSourceRowBinaryTape (rawSourceRowCellBits cell ++
              (rawSourceRowBinaryWord cells ++ right)) =
            rawSourceRowBinaryTape (rawSourceRowBinaryWord (cell :: cells) ++ right)
          rw [hbinary]
          simp [List.append_assoc]
        · rfl
        · change
            (rawSourceDegreeRunState right right steps config).rightHead +
                (3 * cells.length + 3) =
              (rawSourceDegreeRunState right right steps config).rightHead +
                3 * (cells.length + 1)
          omega
        · rfl
      · simp [rawSourceDegreeRunConfig_shift_right_cells]

theorem rawSourceDegreeRunState_selected_data
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount) (bit : Bool)
    (leftTape : ℕ → Bool) (leftHead : ℕ) (right : List Bool) :
    rawSourceDegreeRunState (rawSourceRowCellBits (.data bit) ++ right)
        (rawSourceRowCellBits (.data bit) ++ right) 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.data bit) ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .selectedFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++ right)
        leftHead := leftHead
        rightHead := 3
        state := .skipFirst mode
          (if bit then rawSourceDegreeCountIncrement count else count) } := by
  cases bit <;>
    simp [rawSourceDegreeRunState, rawSourceDegreeAction,
      rawSourceDegreeSelectedAction, rawSourceDegreePreserve,
      rawSourceRowCellBits, rawSourceRowBinaryPrefix, rawSourceRowBinaryCode,
      rawSourceRowCellOfCode, rawSourceRowBinaryTape, universalMove,
      List.getD_eq_getElem?_getD]

theorem rawSourceDegreeRunState_skipped_data
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount) (bit : Bool)
    (leftTape : ℕ → Bool) (leftHead : ℕ) (right : List Bool) :
    rawSourceDegreeRunState (rawSourceRowCellBits (.data bit) ++ right)
        (rawSourceRowCellBits (.data bit) ++ right) 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.data bit) ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++ right)
        leftHead := leftHead
        rightHead := 3
        state := .skipFirst mode count } := by
  cases bit <;>
    simp [rawSourceDegreeRunState, rawSourceDegreeAction,
      rawSourceDegreeSkippedAction, rawSourceDegreePreserve,
      rawSourceRowCellBits, rawSourceRowBinaryPrefix, rawSourceRowBinaryCode,
      rawSourceRowCellOfCode, rawSourceRowBinaryTape, universalMove,
      List.getD_eq_getElem?_getD]

theorem rawSourceDegreeRunState_skipped_rhs
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount) (bit : Bool)
    (leftTape : ℕ → Bool) (leftHead : ℕ) (right : List Bool) :
    rawSourceDegreeRunState (rawSourceRowCellBits (.rhs bit) ++ right)
        (rawSourceRowCellBits (.rhs bit) ++ right) 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.rhs bit) ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.rhs bit) ++ right)
        leftHead := leftHead
        rightHead := 3
        state := .skipFirst mode count } := by
  cases bit <;>
    simp [rawSourceDegreeRunState, rawSourceDegreeAction,
      rawSourceDegreeSkippedAction, rawSourceDegreePreserve,
      rawSourceRowCellBits, rawSourceRowBinaryPrefix, rawSourceRowBinaryCode,
      rawSourceRowCellOfCode, rawSourceRowBinaryTape, universalMove,
      List.getD_eq_getElem?_getD]

theorem rawSourceDegreeRunState_skipped_separator
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) (right : List Bool) :
    rawSourceDegreeRunState (rawSourceRowCellBits .separator ++ right)
        (rawSourceRowCellBits .separator ++ right) 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits .separator ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      match mode with
      | .zero =>
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits .separator ++ right)
            leftHead := leftHead
            rightHead := 3
            state := .selectedFirst .zero count }
      | .positive =>
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits .separator ++ right)
            leftHead := leftHead - 1
            rightHead := 3
            state := .rewind count } := by
  cases mode <;>
    simp [rawSourceDegreeRunState, rawSourceDegreeAction,
      rawSourceDegreeSkippedAction, rawSourceDegreePreserve,
      rawSourceRowCellBits, rawSourceRowBinaryPrefix, rawSourceRowBinaryCode,
      rawSourceRowCellOfCode, rawSourceRowBinaryTape, universalMove,
      List.getD_eq_getElem?_getD]

theorem rawSourceDegreeRunState_skipped_endMarker
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) (right : List Bool) :
    rawSourceDegreeRunState (rawSourceRowCellBits .endMarker ++ right)
        (rawSourceRowCellBits .endMarker ++ right) 3
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits .endMarker ++ right)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits .endMarker ++ right)
        leftHead := leftHead
        rightHead := 3
        state := if rawSourceDegreeCountAccept count then .accept else .reject } := by
  cases mode <;> simp [rawSourceDegreeRunState, rawSourceDegreeAction,
    rawSourceDegreeSkippedAction, rawSourceDegreePreserve,
    rawSourceRowCellBits, rawSourceRowBinaryPrefix, rawSourceRowBinaryCode,
    rawSourceRowCellOfCode, rawSourceRowBinaryTape, universalMove,
    List.getD_eq_getElem?_getD]

theorem rawSourceDegreeRunState_skipped_data_cells
    (data : List Bool) (tail : List Bool)
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
        (3 * data.length)
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
        leftHead := leftHead
        rightHead := 3 * data.length
        state := .skipFirst mode count } := by
  induction data with
  | nil => simp [rawSourceRowBinaryWord, rawSourceDegreeRunState]
  | cons bit data ih =>
      have hbinary :
          rawSourceRowBinaryWord ((bit :: data).map RawSourceRowCell.data) ++ tail =
            rawSourceRowCellBits (.data bit) ++
              rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail := by
        simp [rawSourceRowBinaryWord, List.flatMap_cons, List.append_assoc]
      rw [hbinary]
      change rawSourceDegreeRunState
          (rawSourceRowCellBits (.data bit) ++
            rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
          (rawSourceRowCellBits (.data bit) ++
            rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
          (3 * (data.length + 1)) _ = _
      have hsteps : 3 * (data.length + 1) = 3 + 3 * data.length := by omega
      rw [hsteps, rawSourceDegreeRunState_add]
      rw [List.append_assoc]
      rw [rawSourceDegreeRunState_skipped_data mode count bit leftTape leftHead
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)]
      have hconfig :
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail))
            leftHead := leftHead
            rightHead := 3
            state := .skipFirst mode count } =
          rawSourceDegreeRunConfig_shift_right (.data bit)
            (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
            { leftTape := leftTape
              rightTape := rawSourceRowBinaryTape
                (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)
              leftHead := leftHead
              rightHead := 0
              state := .skipFirst mode count } := by
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · change rawSourceRowBinaryTape (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail)) =
            rawSourceRowBinaryTape (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ tail))
          rfl
        · rfl
        · rfl
        · rfl
      rw [hconfig]
      rw [rawSourceDegreeRunState_shift_right_cell]
      · rw [ih]
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · rfl
        · rfl
        · change 3 * data.length + 3 = 3 * (data.length + 1)
          omega
        · simp [rawSourceDegreeRunConfig_shift_right]
      · rfl

theorem rawSourceDegreeRunState_skipped_data_rhs
    (data : List Bool) (rhs : Bool) (tail : List Bool)
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++ tail))
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++ tail))
        (3 * (data.length + 1))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++ tail))
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++ tail))
        leftHead := leftHead
        rightHead := 3 * (data.length + 1)
        state := .skipFirst mode count } := by
  have hsteps : 3 * (data.length + 1) = 3 * data.length + 3 := by omega
  rw [hsteps, rawSourceDegreeRunState_add]
  rw [rawSourceDegreeRunState_skipped_data_cells data
    (rawSourceRowCellBits (.rhs rhs) ++ tail) mode count leftTape leftHead]
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++ tail))
        leftHead := leftHead
        rightHead := 3 * data.length
        state := .skipFirst mode count } =
      rawSourceDegreeRunConfig_shift_right_cells (data.map RawSourceRowCell.data)
        (rawSourceRowCellBits (.rhs rhs) ++ tail)
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape (rawSourceRowCellBits (.rhs rhs) ++ tail)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } := by
    apply rawSourceDegreeRunConfig_ext
    · rfl
    · rfl
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells]
    · rfl
  rw [hconfig]
  rw [rawSourceDegreeRunState_shift_right_cells]
  · rw [rawSourceDegreeRunState_skipped_rhs mode count rhs leftTape leftHead tail]
    apply rawSourceDegreeRunConfig_ext
    · rfl
    · rfl
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells,
        Nat.add_comm]
    · rfl
  · rfl

theorem rawSourceDegreeRunState_skipped_row
    (data : List Bool) (rhs : Bool) (tail : List Bool)
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++
            (rawSourceRowCellBits .separator ++ tail)))
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++
            (rawSourceRowCellBits .separator ++ tail)))
        (3 * (data.length + 2))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail)))
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } =
      match mode with
      | .zero =>
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail)))
            leftHead := leftHead
            rightHead := 3 * (data.length + 2)
            state := .selectedFirst .zero count }
      | .positive =>
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail)))
            leftHead := leftHead - 1
            rightHead := 3 * (data.length + 2)
            state := .rewind count } := by
  have hsteps : 3 * (data.length + 2) = 3 * (data.length + 1) + 3 := by omega
  rw [hsteps, rawSourceDegreeRunState_add]
  rw [rawSourceDegreeRunState_skipped_data_rhs data rhs
    (rawSourceRowCellBits .separator ++ tail) mode count leftTape leftHead]
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .separator ++ tail)))
        leftHead := leftHead
        rightHead := 3 * (data.length + 1)
        state := .skipFirst mode count } =
      rawSourceDegreeRunConfig_shift_right_cells
        (data.map RawSourceRowCell.data ++ [.rhs rhs])
        (rawSourceRowCellBits .separator ++ tail)
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape (rawSourceRowCellBits .separator ++ tail)
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode count } := by
    apply rawSourceDegreeRunConfig_ext
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells, rawSourceRowBinaryWord,
        List.flatMap_append, List.append_assoc]
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells]
    · rfl
  rw [hconfig]
  have hstream :
      rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++
            (rawSourceRowCellBits .separator ++ tail)) =
        rawSourceRowBinaryWord (data.map RawSourceRowCell.data ++ [.rhs rhs]) ++
          (rawSourceRowCellBits .separator ++ tail) := by
    simp [rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
  rw [hstream]
  rw [rawSourceDegreeRunState_shift_right_cells]
  · rw [rawSourceDegreeRunState_skipped_separator]
    cases mode <;>
      apply rawSourceDegreeRunConfig_ext <;>
      simp [rawSourceDegreeRunConfig_shift_right_cells,
        Nat.add_comm]
  · rfl

theorem rawSourceDegreeRunState_selected_row_from_data
    (rest : List Bool) (bit rhs : Bool) (tail : List Bool)
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) :
    rawSourceDegreeRunState
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .separator ++ tail))))
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .separator ++ tail))))
        (3 + 3 * (rest.length + 2))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail))))
          leftHead := leftHead
          rightHead := 0
          state := .selectedFirst mode count } =
      match mode with
      | .zero =>
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail))))
            leftHead := leftHead
            rightHead := 3 * (rest.length + 3)
            state := .selectedFirst .zero
              (if bit then rawSourceDegreeCountIncrement count else count) }
      | .positive =>
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail))))
            leftHead := leftHead - 1
            rightHead := 3 * (rest.length + 3)
            state := .rewind
              (if bit then rawSourceDegreeCountIncrement count else count) } := by
  rw [rawSourceDegreeRunState_add]
  rw [rawSourceDegreeRunState_selected_data mode count bit leftTape leftHead
    (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
      (rawSourceRowCellBits (.rhs rhs) ++
        (rawSourceRowCellBits .separator ++ tail)))]
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail))))
        leftHead := leftHead
        rightHead := 3
        state := .skipFirst mode
          (if bit then rawSourceDegreeCountIncrement count else count) } =
      rawSourceDegreeRunConfig_shift_right (.data bit)
        (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++
            (rawSourceRowCellBits .separator ++ tail)))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail)))
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode
            (if bit then rawSourceDegreeCountIncrement count else count) } := by
    apply rawSourceDegreeRunConfig_ext <;> rfl
  rw [hconfig]
  rw [rawSourceDegreeRunState_shift_right_cell]
  · rw [rawSourceDegreeRunState_skipped_row rest rhs tail mode
        (if bit then rawSourceDegreeCountIncrement count else count) leftTape leftHead]
    cases mode <;> apply rawSourceDegreeRunConfig_ext <;>
      simp [rawSourceDegreeRunConfig_shift_right, Nat.add_comm] <;> omega
  · rfl

theorem rawSourceDegreeRunState_selected_row_end
    (rest : List Bool) (bit rhs : Bool) (tail : List Bool)
    (mode : RawSourceDegreeIndexMode) (count : RawSourceDegreeCount)
    (leftTape : ℕ → Bool) (leftHead : ℕ) :
    rawSourceDegreeRunState
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail))))
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail))))
        (3 + 3 * (rest.length + 1) + 3)
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .endMarker ++ tail))))
          leftHead := leftHead
          rightHead := 0
          state := .selectedFirst mode count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail))))
        leftHead := leftHead
        rightHead := 3 * (rest.length + 3)
        state := if rawSourceDegreeCountAccept
            (if bit then rawSourceDegreeCountIncrement count else count) then
          .accept else .reject } := by
  rw [show 3 + 3 * (rest.length + 1) + 3 =
      3 + (3 * (rest.length + 1) + 3) by omega, rawSourceDegreeRunState_add]
  rw [rawSourceDegreeRunState_selected_data mode count bit leftTape leftHead
    (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
      (rawSourceRowCellBits (.rhs rhs) ++
        (rawSourceRowCellBits .endMarker ++ tail)))]
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail))))
        leftHead := leftHead
        rightHead := 3
        state := .skipFirst mode
          (if bit then rawSourceDegreeCountIncrement count else count) } =
      rawSourceDegreeRunConfig_shift_right (.data bit)
        (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++
            (rawSourceRowCellBits .endMarker ++ tail)))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail)))
          leftHead := leftHead
          rightHead := 0
          state := .skipFirst mode
            (if bit then rawSourceDegreeCountIncrement count else count) } := by
    apply rawSourceDegreeRunConfig_ext <;> rfl
  rw [hconfig]
  rw [rawSourceDegreeRunState_shift_right_cell]
  · rw [rawSourceDegreeRunState_add]
    rw [rawSourceDegreeRunState_skipped_data_rhs rest rhs
      (rawSourceRowCellBits .endMarker ++ tail) mode
      (if bit then rawSourceDegreeCountIncrement count else count) leftTape leftHead]
    have hconfig' :
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail)))
          leftHead := leftHead
          rightHead := 3 * (rest.length + 1)
          state := .skipFirst mode
            (if bit then rawSourceDegreeCountIncrement count else count) } =
        rawSourceDegreeRunConfig_shift_right_cells
          (rest.map RawSourceRowCell.data ++ [.rhs rhs])
          (rawSourceRowCellBits .endMarker ++ tail)
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape (rawSourceRowCellBits .endMarker ++ tail)
            leftHead := leftHead
            rightHead := 0
            state := .skipFirst mode
              (if bit then rawSourceDegreeCountIncrement count else count) } := by
      apply rawSourceDegreeRunConfig_ext
      · rfl
      · simp [rawSourceDegreeRunConfig_shift_right_cells, rawSourceRowBinaryWord,
          List.flatMap_append, List.append_assoc]
      · rfl
      · simp [rawSourceDegreeRunConfig_shift_right_cells]
      · rfl
    rw [hconfig']
    have hstream :
        rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail)) =
          rawSourceRowBinaryWord (rest.map RawSourceRowCell.data ++ [.rhs rhs]) ++
            (rawSourceRowCellBits .endMarker ++ tail) := by
      simp [rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
    rw [hstream]
    rw [rawSourceDegreeRunState_shift_right_cells]
    · rw [rawSourceDegreeRunState_skipped_endMarker]
      apply rawSourceDegreeRunConfig_ext <;>
        simp [rawSourceDegreeRunConfig_shift_right_cells,
          rawSourceDegreeRunConfig_shift_right, Nat.add_comm] ; omega
    · rfl
  · rfl

theorem rawSourceDegreeRunState_selected_positive_row
    (pre rest : List Bool) (bit rhs : Bool) (tail : List Bool)
    (count : RawSourceDegreeCount) (leftTape : ℕ → Bool) (leftHead : ℕ)
    (hleft : ∀ j < pre.length, leftTape (leftHead + j) = true)
    (hmark : leftTape (leftHead + pre.length) = false) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail)))))
        (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail)))))
        (3 * pre.length + (1 + (3 + 3 * (rest.length + 2))))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail)))))
          leftHead := leftHead
          rightHead := 0
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail)))))
        leftHead := leftHead + pre.length - 1
        rightHead := 3 * (pre.length + rest.length + 3)
        state := .rewind
          (if bit then rawSourceDegreeCountIncrement count else count) } := by
  rw [rawSourceDegreeRunState_add]
  have hseek :
      ∀ (cells : List RawSourceRowCell) (left right : List Bool)
        (rightTape : ℕ → Bool) (lh rh : ℕ),
        (∀ j < cells.length, leftTape (lh + j) = true) →
        rawSourceDegreeRunState left right (3 * cells.length)
            { leftTape := leftTape
              rightTape := rightTape
              leftHead := lh
              rightHead := rh
              state := .seekPositive count } =
          { leftTape := leftTape
            rightTape := rightTape
            leftHead := lh + cells.length
            rightHead := rh + 3 * cells.length
            state := .seekPositive count } := by
    intro cells
    induction cells with
    | nil =>
        intro left right rightTape lh rh hleft'
        simp [rawSourceDegreeRunState]
    | cons cell cells ih =>
        intro left right rightTape lh rh hleft'
        change rawSourceDegreeRunState left right (3 * (cells.length + 1))
            { leftTape := leftTape
              rightTape := rightTape
              leftHead := lh
              rightHead := rh
              state := .seekPositive count } =
          { leftTape := leftTape
            rightTape := rightTape
            leftHead := lh + (cells.length + 1)
            rightHead := rh + 3 * (cells.length + 1)
            state := .seekPositive count }
        have htop : leftTape lh = true := by
          simpa using hleft' 0 (by simp)
        have hcell :
            rawSourceDegreeRunState left right 3
                { leftTape := leftTape
                  rightTape := rightTape
                  leftHead := lh
                  rightHead := rh
                  state := .seekPositive count } =
              { leftTape := leftTape
                rightTape := rightTape
                leftHead := lh + 1
                rightHead := rh + 3
                state := .seekPositive count } := by
          simp [rawSourceDegreeRunState, rawSourceDegreeAction,
            rawSourceDegreePreserve, rawSourceDegreeUpdateTape, universalMove,
            htop]
        have hsteps : 3 * (cells.length + 1) = 3 + 3 * cells.length := by
          omega
        rw [hsteps, rawSourceDegreeRunState_add, hcell]
        have htail : ∀ j < cells.length,
            leftTape (lh + 1 + j) = true := by
          intro j hj
          have hbound : j + 1 < (cell :: cells).length := by simp; omega
          have h := hleft' (j + 1) hbound
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (ih left right rightTape (lh + 1) (rh + 3) htail)
  let source : List Bool :=
    rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
      (rawSourceRowCellBits (.data bit) ++
        (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.rhs rhs) ++
            (rawSourceRowCellBits .separator ++ tail))))
  let tape : ℕ → Bool := rawSourceRowBinaryTape source
  have hpre := hseek (pre.map RawSourceRowCell.data) source source tape leftHead 0
    (by simpa using hleft)
  dsimp [source, tape] at hpre
  simp only [List.length_map, Nat.zero_add] at hpre
  rw [hpre]
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail)))))
        leftHead := leftHead + pre.length
        rightHead := 3 * pre.length
        state := .seekPositive count } =
      rawSourceDegreeRunConfig_shift_right_cells
        (pre.map RawSourceRowCell.data)
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .separator ++ tail))))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail))))
          leftHead := leftHead + pre.length
          rightHead := 0
          state := .seekPositive count } := by
    apply rawSourceDegreeRunConfig_ext
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells, rawSourceRowBinaryWord]
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells]
    · rfl
  rw [hconfig]
  rw [rawSourceDegreeRunState_shift_right_cells]
  · rw [rawSourceDegreeRunState_add]
    have hfalse :
        ∀ (left right : List Bool) (rightTape : ℕ → Bool) (lh rh : ℕ),
          leftTape lh = false →
          rawSourceDegreeRunState left right 1
              { leftTape := leftTape
                rightTape := rightTape
                leftHead := lh
                rightHead := rh
                state := .seekPositive count } =
            { leftTape := leftTape
              rightTape := rightTape
              leftHead := lh
              rightHead := rh
              state := .selectedFirst .positive count } := by
      intro left right rightTape lh rh hleft'
      simp [rawSourceDegreeRunState, rawSourceDegreeAction,
        rawSourceDegreePreserve, rawSourceDegreeUpdateTape, universalMove,
        hleft']
    rw [hfalse _ _ _ (leftHead + pre.length) 0 hmark]
    rw [rawSourceDegreeRunState_selected_row_from_data rest bit rhs tail
      .positive count leftTape (leftHead + pre.length)]
    apply rawSourceDegreeRunConfig_ext <;>
      simp [rawSourceDegreeRunConfig_shift_right_cells,
        Nat.add_assoc, Nat.add_comm] ; omega
  · rfl

theorem rawSourceDegreeRunState_rewind
    (left right : List Bool) (k base rightHead : ℕ) (leftTape rightTape : ℕ → Bool)
    (count : RawSourceDegreeCount)
    (hleft : ∀ j, 0 < j → j ≤ k → leftTape (base + j) = true) :
    rawSourceDegreeRunState left right k
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := base + k
          rightHead := rightHead
          state := .rewind count } =
      { leftTape := leftTape
        rightTape := rightTape
        leftHead := base
        rightHead := rightHead
        state := .rewind count } := by
  induction k generalizing base rightHead with
  | zero => simp [rawSourceDegreeRunState]
  | succ k ih =>
      have htop : leftTape (base + (k + 1)) = true :=
        hleft (k + 1) (by omega) (by omega)
      simp only [rawSourceDegreeRunState]
      have htail : ∀ j, 0 < j → j ≤ k → leftTape (base + j) = true := by
        intro j hj0 hjk
        exact hleft j hj0 (by omega)
      simp [rawSourceDegreeAction, rawSourceDegreePreserve,
        rawSourceDegreeUpdateTape, universalMove, htop]
      exact ih (base := base) (rightHead := rightHead) htail

theorem rawSourceDegreeRunState_positive_start
    (count : RawSourceDegreeCount) (leftTape rightTape : ℕ → Bool)
    (leftHead rightHead : ℕ) (hleft : leftTape leftHead = false) :
    rawSourceDegreeRunState [] [] 3
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := leftHead
          rightHead := rightHead
          state := .positiveStart count } =
      { leftTape := leftTape
        rightTape := rightTape
        leftHead := leftHead + 1
        rightHead := rightHead + 3
        state := .seekPositive count } := by
  simp [rawSourceDegreeRunState, rawSourceDegreeAction, rawSourceDegreePreserve,
    rawSourceDegreeUpdateTape, universalMove, hleft]

theorem rawSourceDegreeRunState_positive_restart
    (left right : List Bool) (k : ℕ) (count : RawSourceDegreeCount)
    (leftTape rightTape : ℕ → Bool) (rightHead : ℕ)
    (hleft : ∀ j, 0 < j → j ≤ k → leftTape j = true)
    (hmark : leftTape 0 = false) :
    rawSourceDegreeRunState left right (k + 4)
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := k
          rightHead := rightHead
          state := .rewind count } =
      { leftTape := leftTape
        rightTape := rightTape
        leftHead := 1
        rightHead := rightHead + 3
        state := .seekPositive count } := by
  have hsteps : k + 4 = k + (1 + 3) := by omega
  rw [hsteps, rawSourceDegreeRunState_add]
  have hleft' : ∀ j, 0 < j → j ≤ k → leftTape (0 + j) = true := by
    intro j hj0 hjk
    simpa using hleft j hj0 hjk
  have hrew := rawSourceDegreeRunState_rewind left right k 0 rightHead leftTape rightTape count hleft'
  have hrew' :
      rawSourceDegreeRunState left right k
          { leftTape := leftTape
            rightTape := rightTape
            leftHead := k
            rightHead := rightHead
            state := .rewind count } =
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := 0
          rightHead := rightHead
          state := .rewind count } := by
    simpa using hrew
  rw [hrew']
  rw [show 1 + 3 = 1 + 3 by rfl, rawSourceDegreeRunState_add]
  simp only [rawSourceDegreeRunState]
  simp [rawSourceDegreeAction, rawSourceDegreePreserve, rawSourceDegreeUpdateTape,
    universalMove, hmark]

theorem rawSourceDegreeMarkUnary (k : ℕ) :
    Function.update (universalLoadTape (universalUnaryNat (k + 1))) 0 false =
      universalLoadTape (false :: universalUnaryNat k) := by
  funext index
  cases index with
  | zero => simp [Function.update, universalLoadTape, universalUnaryNat]
  | succ index =>
      simp [Function.update, universalLoadTape, universalUnaryNat,
        List.replicate_succ, List.cons_append, List.getD_eq_getElem?_getD]

theorem rawSourceDegreeRunState_initial_zero
    (rightTape : ℕ → Bool) :
    rawSourceDegreeRunState [] [] 1
        { leftTape := universalLoadTape (universalUnaryNat 0)
          rightTape := rightTape
          leftHead := 0
          rightHead := 0
          state := .init } =
      { leftTape := universalLoadTape (universalUnaryNat 0)
        rightTape := rightTape
        leftHead := 0
        rightHead := 0
        state := .selectedFirst .zero .zero } := by
  simp [rawSourceDegreeRunState, rawSourceDegreeAction,
    rawSourceDegreePreserve, rawSourceDegreeUpdateTape, universalLoadTape,
    universalUnaryNat,
    List.getD_eq_getElem?_getD, universalMove]

theorem rawSourceDegreeRunState_initial_positive
    (k : ℕ) (rightTape : ℕ → Bool) :
    rawSourceDegreeRunState [] [] 3
        { leftTape := universalLoadTape (universalUnaryNat (k + 1))
          rightTape := rightTape
          leftHead := 0
          rightHead := 0
          state := .init } =
      { leftTape := universalLoadTape (false :: universalUnaryNat k)
        rightTape := rightTape
        leftHead := 1
        rightHead := 3
        state := .seekPositive .zero } := by
  have hmark := rawSourceDegreeMarkUnary k
  have hmark' :
      Function.update
          (universalLoadTape (List.replicate (k + 1) true ++ [false])) 0 false =
        universalLoadTape (false :: (List.replicate k true ++ [false])) := by
    simpa [universalUnaryNat] using hmark
  have hmark'' :
      rawSourceDegreeUpdateTape
          (universalLoadTape (List.replicate (k + 1) true ++ [false])) 0 false =
        universalLoadTape (false :: (List.replicate k true ++ [false])) := by
    rw [rawSourceDegreeUpdateTape_eq_update]
    exact hmark'
  simp [rawSourceDegreeRunState, rawSourceDegreeAction,
    rawSourceDegreePreserve, universalLoadTape, universalUnaryNat,
    List.getD_eq_getElem?_getD, universalMove]
  rw [hmark'']

theorem rawSourceDegreeRunState_seek_positive_true
    (count : RawSourceDegreeCount) (left right : List Bool)
    (leftTape rightTape : ℕ → Bool)
    (leftHead rightHead : ℕ)
    (hleft : leftTape leftHead = true) :
    rawSourceDegreeRunState left right 3
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := leftHead
          rightHead := rightHead
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rightTape
        leftHead := leftHead + 1
        rightHead := rightHead + 3
        state := .seekPositive count } := by
  simp [rawSourceDegreeRunState, rawSourceDegreeAction,
    rawSourceDegreePreserve, rawSourceDegreeUpdateTape, universalMove, hleft]

theorem rawSourceDegreeRunState_seek_positive_false
    (count : RawSourceDegreeCount) (left right : List Bool)
    (leftTape rightTape : ℕ → Bool)
    (leftHead rightHead : ℕ) (hleft : leftTape leftHead = false) :
    rawSourceDegreeRunState left right 1
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := leftHead
          rightHead := rightHead
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rightTape
        leftHead := leftHead
        rightHead := rightHead
        state := .selectedFirst .positive count } := by
  simp [rawSourceDegreeRunState, rawSourceDegreeAction, rawSourceDegreePreserve,
    rawSourceDegreeUpdateTape, universalMove, hleft]

theorem rawSourceDegreeRunState_seek_positive_cells
    (cells : List RawSourceRowCell) (left right : List Bool)
    (leftTape rightTape : ℕ → Bool)
    (leftHead rightHead : ℕ) (count : RawSourceDegreeCount)
    (hleft : ∀ j < cells.length, leftTape (leftHead + j) = true) :
    rawSourceDegreeRunState left right (3 * cells.length)
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := leftHead
          rightHead := rightHead
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rightTape
        leftHead := leftHead + cells.length
        rightHead := rightHead + 3 * cells.length
        state := .seekPositive count } := by
  induction cells generalizing leftHead rightHead with
  | nil => simp [rawSourceDegreeRunState]
  | cons cell cells ih =>
      change rawSourceDegreeRunState left right (3 * (cells.length + 1))
          { leftTape := leftTape
            rightTape := rightTape
            leftHead := leftHead
            rightHead := rightHead
            state := .seekPositive count } =
        { leftTape := leftTape
          rightTape := rightTape
          leftHead := leftHead + (cells.length + 1)
          rightHead := rightHead + 3 * (cells.length + 1)
          state := .seekPositive count }
      have hsteps : 3 * (cells.length + 1) = 3 + 3 * cells.length := by
        omega
      rw [hsteps, rawSourceDegreeRunState_add]
      have hcell : leftTape leftHead = true := hleft 0 (by simp)
      rw [rawSourceDegreeRunState_seek_positive_true
        count left right leftTape rightTape leftHead rightHead hcell]
      have htail : ∀ j < cells.length, leftTape (leftHead + 1 + j) = true := by
        intro j hj
        have hbound : j + 1 < cells.length + 1 := by omega
        have h := hleft (j + 1) (by simpa using hbound)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (leftHead := leftHead + 1) (rightHead := rightHead + 3) htail)

theorem rawSourceDegreeRunState_positive_row_after_prefix
    (consumed : List RawSourceRowCell) (pre rest : List Bool)
    (bit rhs : Bool) (tail : List Bool)
    (count : RawSourceDegreeCount) (leftTape : ℕ → Bool) (leftHead : ℕ)
    (hleft : ∀ j < pre.length, leftTape (leftHead + j) = true)
    (hmark : leftTape (leftHead + pre.length) = false) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord consumed ++
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail))))))
        (rawSourceRowBinaryWord consumed ++
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail))))))
        (3 * pre.length + (1 + (3 + 3 * (rest.length + 2))))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord consumed ++
              (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.data bit) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++ tail))))))
          leftHead := leftHead
          rightHead := 3 * consumed.length
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord consumed ++
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail))))))
        leftHead := leftHead + pre.length - 1
        rightHead := 3 * consumed.length + 3 * (pre.length + rest.length + 3)
        state := .rewind
          (if bit then rawSourceDegreeCountIncrement count else count) } := by
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord consumed ++
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail))))))
        leftHead := leftHead
        rightHead := 3 * consumed.length
        state := .seekPositive count } =
      rawSourceDegreeRunConfig_shift_right_cells consumed
        (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail)))))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail)))))
          leftHead := leftHead
          rightHead := 0
          state := .seekPositive count } := by
    apply rawSourceDegreeRunConfig_ext
    · rfl
    · rfl
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells]
    · rfl
  rw [hconfig]
  rw [rawSourceDegreeRunState_shift_right_cells]
  · rw [rawSourceDegreeRunState_selected_positive_row pre rest bit rhs tail
      count leftTape leftHead hleft hmark]
    apply rawSourceDegreeRunConfig_ext <;>
      simp [rawSourceDegreeRunConfig_shift_right_cells,
        Nat.add_assoc, Nat.add_comm]
  · rfl

theorem rawSourceDegreeRunState_positive_final_row_after_prefix
    (consumed : List RawSourceRowCell) (pre rest : List Bool)
    (bit rhs : Bool) (tail : List Bool)
    (count : RawSourceDegreeCount) (leftTape : ℕ → Bool)
    (hleft : ∀ j < pre.length, leftTape (1 + j) = true)
    (hmark : leftTape (1 + pre.length) = false) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord consumed ++
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .endMarker ++ tail))))))
        (rawSourceRowBinaryWord consumed ++
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .endMarker ++ tail))))))
        (3 * pre.length + (1 + (3 + 3 * (rest.length + 1) + 3)))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord consumed ++
              (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.data bit) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .endMarker ++ tail))))))
          leftHead := 1
          rightHead := 3 * consumed.length
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord consumed ++
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .endMarker ++ tail))))))
        leftHead := 1 + pre.length
        rightHead := 3 * consumed.length + 3 * pre.length + 3 * (rest.length + 3)
        state := if rawSourceDegreeCountAccept
            (if bit then rawSourceDegreeCountIncrement count else count) then
          .accept else .reject } := by
  have hconfig :
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord consumed ++
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .endMarker ++ tail))))))
        leftHead := 1
        rightHead := 3 * consumed.length
        state := .seekPositive count } =
      rawSourceDegreeRunConfig_shift_right_cells consumed
        (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail)))))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .endMarker ++ tail)))))
          leftHead := 1
          rightHead := 0
          state := .seekPositive count } := by
    apply rawSourceDegreeRunConfig_ext
    · rfl
    · rfl
    · rfl
    · simp [rawSourceDegreeRunConfig_shift_right_cells]
    · rfl
  rw [hconfig]
  rw [rawSourceDegreeRunState_shift_right_cells]
  · rw [rawSourceDegreeRunState_add]
    have hseek := rawSourceDegreeRunState_seek_positive_cells
      (pre.map RawSourceRowCell.data)
      (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail)))))
      (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail)))))
      leftTape
      (rawSourceRowBinaryTape
        (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail))))))
      1 0 count (by simpa using hleft)
    simp only [List.length_map, Nat.zero_add] at hseek
    rw [hseek]
    have hconfig' :
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .endMarker ++ tail)))))
          leftHead := 1 + pre.length
          rightHead := 3 * pre.length
          state := .seekPositive count } =
        rawSourceDegreeRunConfig_shift_right_cells
          (pre.map RawSourceRowCell.data)
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail))))
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .endMarker ++ tail))))
            leftHead := 1 + pre.length
            rightHead := 0
            state := .seekPositive count } := by
      apply rawSourceDegreeRunConfig_ext
      · rfl
      · simp [rawSourceDegreeRunConfig_shift_right_cells,
          rawSourceRowBinaryWord]
      · rfl
      · simp [rawSourceDegreeRunConfig_shift_right_cells,
          Nat.add_comm]
      · rfl
    rw [hconfig']
    rw [rawSourceDegreeRunState_shift_right_cells]
    · rw [rawSourceDegreeRunState_add]
      have hfalse := rawSourceDegreeRunState_seek_positive_false count
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail))))
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .endMarker ++ tail))))
        leftTape
        (rawSourceRowBinaryTape
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .endMarker ++ tail)))))
        (1 + pre.length) 0 hmark
      rw [hfalse]
      rw [rawSourceDegreeRunState_selected_row_end rest bit rhs tail .positive count
        leftTape (1 + pre.length)]
      apply rawSourceDegreeRunConfig_ext <;>
        simp [rawSourceDegreeRunConfig_shift_right_cells,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · rfl
  · rfl

theorem rawSourceDegreeRunState_positive_row_restart_after_prefix
    (consumed : List RawSourceRowCell) (pre rest : List Bool)
    (bit rhs : Bool) (tail : List Bool)
    (count : RawSourceDegreeCount) (leftTape : ℕ → Bool)
    (hbase : leftTape 0 = false)
    (hleft : ∀ j < pre.length, leftTape (1 + j) = true)
    (hmark : leftTape (1 + pre.length) = false) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord consumed ++
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail))))))
        (rawSourceRowBinaryWord consumed ++
          (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.data bit) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++ tail))))))
        (3 * pre.length + (1 + (3 + 3 * (rest.length + 2))) + (pre.length + 4))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord consumed ++
              (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.data bit) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++ tail))))))
          leftHead := 1
          rightHead := 3 * consumed.length
          state := .seekPositive count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord consumed ++
            (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.data bit) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++ tail))))))
        leftHead := 1
        rightHead := 3 * consumed.length + 3 * (pre.length + rest.length + 3) + 3
        state := .seekPositive
          (if bit then rawSourceDegreeCountIncrement count else count) } := by
  rw [rawSourceDegreeRunState_add]
  rw [rawSourceDegreeRunState_positive_row_after_prefix consumed pre rest bit rhs tail
    count leftTape 1 hleft hmark]
  have hleft' : ∀ j, 0 < j → j ≤ pre.length → leftTape j = true := by
    intro j hj0 hjk
    have h := hleft (j - 1) (by omega)
    rw [show 1 + (j - 1) = j by omega] at h
    exact h
  have hrestart := rawSourceDegreeRunState_positive_restart
    (rawSourceRowBinaryWord consumed ++
      (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .separator ++ tail))))))
    (rawSourceRowBinaryWord consumed ++
      (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
        (rawSourceRowCellBits (.data bit) ++
          (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
            (rawSourceRowCellBits (.rhs rhs) ++
              (rawSourceRowCellBits .separator ++ tail))))))
    pre.length
    (if bit then rawSourceDegreeCountIncrement count else count)
    leftTape
    (rawSourceRowBinaryTape
      (rawSourceRowBinaryWord consumed ++
        (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
          (rawSourceRowCellBits (.data bit) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++ tail)))))))
    (3 * consumed.length + 3 * (pre.length + rest.length + 3))
    hleft' hbase
  have hhead : 1 + pre.length - 1 = pre.length := by omega
  rw [hhead]
  rw [hrestart]

theorem rawSourceDegreeRowWord_zero_split
    {n m : ℕ} (bits : SourceBitString n m)
    (i : Fin n) (e : Fin m) (hzero : n - 1 - i.val = 0) :
    rawSourceRowWord bits e =
      [RawSourceRowCell.data (Raw.sourceVarBit bits e i)] ++
        (rawSourceDegreeRowRest bits i e).map RawSourceRowCell.data ++
        [RawSourceRowCell.rhs (Raw.sourceEquationRhs bits e)] := by
  have hsplit := rawSourceDegreeRowWord_split bits i e
  have hlength := rawSourceDegreeRowPrefix_length bits i e
  have hprefix : rawSourceDegreeRowPrefix bits i e = [] := by
    apply List.eq_nil_of_length_eq_zero
    omega
  simpa [hprefix, List.map, List.append_assoc] using hsplit

theorem rawSourceDegreeRunState_zero_rows_after_prefix
    {n m : ℕ} (bits : SourceBitString n m)
    (i : Fin n) (hzero : n - 1 - i.val = 0)
    (consumed : List RawSourceRowCell) (target : Fin m) (tail : List (Fin m))
    (count : RawSourceDegreeCount) (leftTape : ℕ → Bool) (leftHead : ℕ) :
    rawSourceDegreeRunState
        (rawSourceRowBinaryWord consumed ++
          rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (target :: tail)))
        (rawSourceRowBinaryWord consumed ++
          rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (target :: tail)))
        (3 * (rawSourceRowsTapeWordFromRows bits (target :: tail)).length)
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord consumed ++
              rawSourceRowBinaryWord
                (rawSourceRowsTapeWordFromRows bits (target :: tail)))
          leftHead := leftHead
          rightHead := 3 * consumed.length
          state := .selectedFirst .zero count } =
      { leftTape := leftTape
        rightTape := rawSourceRowBinaryTape
          (rawSourceRowBinaryWord consumed ++
            rawSourceRowBinaryWord
              (rawSourceRowsTapeWordFromRows bits (target :: tail)))
        leftHead := leftHead
        rightHead := 3 * consumed.length +
          3 * (rawSourceRowsTapeWordFromRows bits (target :: tail)).length
        state := if rawSourceDegreeCountAccept
            (rawSourceDegreeCountFold count
              ((target :: tail).map (Raw.sourceVarBit bits · i))) then
          .accept else .reject } := by
  induction tail generalizing consumed count target with
  | nil =>
      have hrow := rawSourceDegreeRowWord_zero_split bits i target hzero
      have hrest := rawSourceDegreeRowRest_length bits i target
      let selected := Raw.sourceVarBit bits target i
      let rest := rawSourceDegreeRowRest bits i target
      let rhs := Raw.sourceEquationRhs bits target
      have hbinary :
          rawSourceRowBinaryWord
              (rawSourceRowsTapeWordFromRows bits [target]) =
            rawSourceRowCellBits (.data selected) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  rawSourceRowCellBits .endMarker)) := by
        simp [selected, rest, rhs, rawSourceRowsTapeWordFromRows,
          rawSourceRowsContinuation, hrow, rawSourceRowBinaryWord,
          List.flatMap_append, List.append_assoc]
      have hsteps :
          3 * (rawSourceRowsTapeWordFromRows bits [target]).length =
            3 + 3 * (rest.length + 1) + 3 := by
        simp [rest, rawSourceRowsTapeWordFromRows, rawSourceRowsContinuation,
          rawSourceRowWord_length, hrest]
        omega
      have hconfig :
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowBinaryWord consumed ++
                rawSourceRowBinaryWord
                  (rawSourceRowsTapeWordFromRows bits [target]))
            leftHead := leftHead
            rightHead := 3 * consumed.length
            state := .selectedFirst .zero count } =
        rawSourceDegreeRunConfig_shift_right_cells consumed
          (rawSourceRowCellBits (.data selected) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                rawSourceRowCellBits .endMarker)))
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits (.data selected) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    rawSourceRowCellBits .endMarker)))
            leftHead := leftHead
            rightHead := 0
            state := .selectedFirst .zero count } := by
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · simp [hbinary, rawSourceDegreeRunConfig_shift_right_cells]
        · rfl
        · simp [rawSourceDegreeRunConfig_shift_right_cells]
        · rfl
      rw [hconfig]
      rw [hbinary]
      rw [rawSourceDegreeRunState_shift_right_cells]
      · rw [hsteps]
        have hselected := rawSourceDegreeRunState_selected_row_end rest selected rhs []
          .zero count leftTape leftHead
        simp only [List.append_nil] at hselected
        rw [hselected]
        apply rawSourceDegreeRunConfig_ext <;>
          simp [rawSourceDegreeRunConfig_shift_right_cells,
            rawSourceDegreeCountFold, selected, rest, rhs,
            Nat.add_comm, Nat.add_left_comm] ; omega
      · rfl
  | cons next tail ih =>
      have hrow := rawSourceDegreeRowWord_zero_split bits i target hzero
      have hrest := rawSourceDegreeRowRest_length bits i target
      let selected := Raw.sourceVarBit bits target i
      let rest := rawSourceDegreeRowRest bits i target
      let rhs := Raw.sourceEquationRhs bits target
      let nextSource := rawSourceRowsTapeWordFromRows bits (next :: tail)
      have hbinary :
          rawSourceRowBinaryWord
              (rawSourceRowsTapeWordFromRows bits (target :: next :: tail)) =
            rawSourceRowCellBits (.data selected) ++
              (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.rhs rhs) ++
                  (rawSourceRowCellBits .separator ++
                    rawSourceRowBinaryWord nextSource))) := by
        simp [selected, rest, rhs, nextSource,
          rawSourceRowsTapeWordFromRows, rawSourceRowsContinuation,
          hrow, rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
      have hsteps :
          3 * (rawSourceRowsTapeWordFromRows bits (target :: next :: tail)).length =
            (3 + 3 * (rest.length + 2)) + 3 * nextSource.length := by
        simp [rest, nextSource, rawSourceRowsTapeWordFromRows,
          rawSourceRowsContinuation, rawSourceRowWord_length, hrest]
        omega
      have hconfig :
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowBinaryWord consumed ++
                rawSourceRowBinaryWord
                  (rawSourceRowsTapeWordFromRows bits (target :: next :: tail)))
            leftHead := leftHead
            rightHead := 3 * consumed.length
            state := .selectedFirst .zero count } =
        rawSourceDegreeRunConfig_shift_right_cells consumed
          (rawSourceRowCellBits (.data selected) ++
            (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
              (rawSourceRowCellBits (.rhs rhs) ++
                (rawSourceRowCellBits .separator ++
                  rawSourceRowBinaryWord nextSource))))
          { leftTape := leftTape
            rightTape := rawSourceRowBinaryTape
              (rawSourceRowCellBits (.data selected) ++
                (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                  (rawSourceRowCellBits (.rhs rhs) ++
                    (rawSourceRowCellBits .separator ++
                      rawSourceRowBinaryWord nextSource))))
            leftHead := leftHead
            rightHead := 0
            state := .selectedFirst .zero count } := by
        apply rawSourceDegreeRunConfig_ext
        · rfl
        · simp [hbinary, rawSourceDegreeRunConfig_shift_right_cells]
        · rfl
        · simp [rawSourceDegreeRunConfig_shift_right_cells]
        · rfl
      rw [hconfig]
      rw [hbinary]
      rw [rawSourceDegreeRunState_shift_right_cells]
      · rw [hsteps, rawSourceDegreeRunState_add]
        have hrowrun := rawSourceDegreeRunState_selected_row_from_data rest selected rhs
          (rawSourceRowBinaryWord nextSource) .zero count leftTape leftHead
        have hrowrun' :
            rawSourceDegreeRunState
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++
                        rawSourceRowBinaryWord nextSource))))
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++
                        rawSourceRowBinaryWord nextSource))))
                (3 + 3 * (rest.length + 2))
                { leftTape := leftTape
                  rightTape := rawSourceRowBinaryTape
                    (rawSourceRowCellBits (.data selected) ++
                      (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                        (rawSourceRowCellBits (.rhs rhs) ++
                          (rawSourceRowCellBits .separator ++
                            rawSourceRowBinaryWord nextSource))))
                  leftHead := leftHead
                  rightHead := 0
                  state := .selectedFirst .zero count } =
              { leftTape := leftTape
                rightTape := rawSourceRowBinaryTape
                  (rawSourceRowCellBits (.data selected) ++
                    (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                      (rawSourceRowCellBits (.rhs rhs) ++
                        (rawSourceRowCellBits .separator ++
                          rawSourceRowBinaryWord nextSource))))
                leftHead := leftHead
                rightHead := 3 * (rest.length + 3)
                state := .selectedFirst .zero
                  (if selected then rawSourceDegreeCountIncrement count else count) } := by
          simpa using hrowrun
        rw [hrowrun']
        let consumed' : List RawSourceRowCell :=
          consumed ++ [RawSourceRowCell.data selected] ++
            rest.map RawSourceRowCell.data ++
            [RawSourceRowCell.rhs rhs, RawSourceRowCell.separator]
        have hconfig' :
            rawSourceDegreeRunConfig_shift_right_cells consumed
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++
                        rawSourceRowBinaryWord nextSource))))
                { leftTape := leftTape
                  rightTape := rawSourceRowBinaryTape
                    (rawSourceRowCellBits (.data selected) ++
                      (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                        (rawSourceRowCellBits (.rhs rhs) ++
                          (rawSourceRowCellBits .separator ++
                            rawSourceRowBinaryWord nextSource))))
                  leftHead := leftHead
                  rightHead := 3 * (rest.length + 3)
                  state := .selectedFirst .zero
                    (if selected then rawSourceDegreeCountIncrement count else count) } =
              rawSourceDegreeRunConfig_shift_right_cells consumed'
                (rawSourceRowBinaryWord nextSource)
                { leftTape := leftTape
                  rightTape := rawSourceRowBinaryTape
                    (rawSourceRowBinaryWord nextSource)
                  leftHead := leftHead
                  rightHead := 0
                  state := .selectedFirst .zero
                    (if selected then rawSourceDegreeCountIncrement count else count) } := by
          apply rawSourceDegreeRunConfig_ext
          · rfl
          · simp [consumed', rawSourceDegreeRunConfig_shift_right_cells,
              rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
          · rfl
          · simp [consumed', rawSourceDegreeRunConfig_shift_right_cells,
              Nat.add_comm] ; omega
          · rfl
        rw [← rawSourceDegreeRunState_shift_right_cells] <;> try rfl
        rw [hconfig']
        have hstream :
            rawSourceRowBinaryWord consumed ++
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++ rawSourceRowBinaryWord nextSource)))) =
              rawSourceRowBinaryWord consumed' ++ rawSourceRowBinaryWord nextSource := by
          simp [consumed', rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
        rw [hstream]
        rw [rawSourceDegreeRunState_shift_right_cells]
        · have hih := ih (target := next) (consumed := [])
            (count := if selected then rawSourceDegreeCountIncrement count else count)
          have hnext : rawSourceRowBinaryWord nextSource =
              rawSourceRowBinaryWord [] ++
                rawSourceRowBinaryWord
                  (rawSourceRowsTapeWordFromRows bits (next :: tail)) := by
            simp [nextSource, rawSourceRowBinaryWord]
          dsimp [nextSource] at hnext ⊢
          rw [hnext]
          simp only [List.length_nil, Nat.mul_zero] at hih ⊢
          rw [hih]
          apply rawSourceDegreeRunConfig_ext <;>
            simp [consumed', rawSourceDegreeRunConfig_shift_right_cells,
              rawSourceDegreeCountFold, selected, 
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] ;
            omega
        · rfl
      · simp

/-- The number of steps the degree machine takes over the given rows when the unary index is
positive, starting in state `seekPositive` with the left head on cell `1` and the right head on the
second cell of the first row (`rawSourceDegreeRunState_positive_rows_after_first`). -/
def rawSourceDegreePositiveRowsWork
    {n m : ℕ} (bits : SourceBitString n m) (i : Fin n) :
    List (Fin m) → ℕ
  | [] => 0
  | e :: [] =>
      3 * ((rawSourceDegreeRowPrefix bits i e).length - 1) +
        (1 + (3 + 3 * ((rawSourceDegreeRowRest bits i e).length + 1) + 3))
  | e :: next :: rows =>
      3 * ((rawSourceDegreeRowPrefix bits i e).length - 1) +
        (1 + (3 + 3 * ((rawSourceDegreeRowRest bits i e).length + 2))) +
        ((rawSourceDegreeRowPrefix bits i e).length - 1 + 4) +
        rawSourceDegreePositiveRowsWork bits i (next :: rows)

theorem rawSourceDegreeRunState_positive_rows_after_first
    {n m : ℕ} (bits : SourceBitString n m)
    (i : Fin n) (hpositive : 0 < n - 1 - i.val)
    (consumed : List RawSourceRowCell) (target : Fin m) (tail : List (Fin m))
    (count : RawSourceDegreeCount) (leftTape : ℕ → Bool)
    (hbase : leftTape 0 = false)
    (hleft : ∀ j < (rawSourceDegreeRowPrefix bits i target).length - 1,
      leftTape (1 + j) = true)
    (hmark : leftTape
      (1 + ((rawSourceDegreeRowPrefix bits i target).length - 1)) = false) :
    (rawSourceDegreeRunState
        (rawSourceRowBinaryWord consumed ++
          rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (target :: tail)))
        (rawSourceRowBinaryWord consumed ++
          rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (target :: tail)))
        (rawSourceDegreePositiveRowsWork bits i (target :: tail))
        { leftTape := leftTape
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord consumed ++
              rawSourceRowBinaryWord
                (rawSourceRowsTapeWordFromRows bits (target :: tail)))
          leftHead := 1
          rightHead := 3 * consumed.length + 3
          state := .seekPositive count }).state =
      if rawSourceDegreeCountAccept
          (rawSourceDegreeCountFold count
            ((target :: tail).map (Raw.sourceVarBit bits · i))) then
        .accept else .reject := by
  have hsplit (e : Fin m) :
      ∃ firstBit : Bool, ∃ pre : List Bool,
        rawSourceDegreeRowPrefix bits i e = firstBit :: pre := by
    have hlen := rawSourceDegreeRowPrefix_length bits i e
    have hne : rawSourceDegreeRowPrefix bits i e ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    cases hprefix : rawSourceDegreeRowPrefix bits i e with
    | nil => exact False.elim (hne hprefix)
    | cons firstBit pre => exact ⟨firstBit, pre, rfl⟩
  induction tail generalizing consumed count leftTape target with
  | nil =>
      obtain ⟨firstBit, pre, hprefix⟩ := hsplit target
      let selected := Raw.sourceVarBit bits target i
      let rest := rawSourceDegreeRowRest bits i target
      let rhs := Raw.sourceEquationRhs bits target
      have hrow := rawSourceDegreeRowWord_split bits i target
      have hrow' :
          rawSourceRowWord bits target =
            [RawSourceRowCell.data firstBit] ++
              (pre.map RawSourceRowCell.data ++
                ([RawSourceRowCell.data selected] ++
                  (rest.map RawSourceRowCell.data ++
                    [RawSourceRowCell.rhs rhs]))) := by
        simpa [hprefix, selected, rest, rhs, List.map, List.append_assoc] using hrow
      have hleft' : ∀ j < pre.length, leftTape (1 + j) = true := by
        simpa [hprefix] using hleft
      have hmark' : leftTape (1 + pre.length) = false := by
        simpa [hprefix] using hmark
      have hsource :
          rawSourceRowBinaryWord consumed ++
              rawSourceRowBinaryWord
                (rawSourceRowsTapeWordFromRows bits [target]) =
            rawSourceRowBinaryWord (consumed ++ [RawSourceRowCell.data firstBit]) ++
              (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++ rawSourceRowCellBits .endMarker)))) := by
        simp [hrow', rawSourceRowsTapeWordFromRows, rawSourceRowsContinuation,
          rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
      have hfinal := rawSourceDegreeRunState_positive_final_row_after_prefix
        (consumed ++ [RawSourceRowCell.data firstBit]) pre rest selected rhs []
        count leftTape hleft' hmark'
      have hwork :
          rawSourceDegreePositiveRowsWork bits i [target] =
            3 * pre.length + (1 + (3 + 3 * (rest.length + 1) + 3)) := by
        simp [rawSourceDegreePositiveRowsWork, hprefix, rest]
      have hfinalState := congrArg RawSourceDegreeRunConfig.state hfinal
      rw [hwork, hsource]
      simpa [hprefix, selected, rawSourceDegreeCountFold, Nat.mul_add,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinalState
  | cons next tail ih =>
      obtain ⟨firstBit, pre, hprefix⟩ := hsplit target
      obtain ⟨nextFirstBit, nextPre, hnextPrefix⟩ := hsplit next
      let selected := Raw.sourceVarBit bits target i
      let rest := rawSourceDegreeRowRest bits i target
      let rhs := Raw.sourceEquationRhs bits target
      let nextSelected := Raw.sourceVarBit bits next i
      let nextRest := rawSourceDegreeRowRest bits i next
      let nextRhs := Raw.sourceEquationRhs bits next
      let nextSource := rawSourceRowsTapeWordFromRows bits (next :: tail)
      let consumed' := consumed ++ [RawSourceRowCell.data firstBit]
      let consumedNext := consumed' ++ pre.map RawSourceRowCell.data ++
        [RawSourceRowCell.data selected] ++ rest.map RawSourceRowCell.data ++
        [RawSourceRowCell.rhs rhs, RawSourceRowCell.separator]
      have hrow := rawSourceDegreeRowWord_split bits i target
      have hrow' :
          rawSourceRowWord bits target =
            [RawSourceRowCell.data firstBit] ++
              (pre.map RawSourceRowCell.data ++
                ([RawSourceRowCell.data selected] ++
                  (rest.map RawSourceRowCell.data ++
                    [RawSourceRowCell.rhs rhs]))) := by
        simpa [hprefix, selected, rest, rhs, List.map, List.append_assoc] using hrow
      have hleft' : ∀ j < pre.length, leftTape (1 + j) = true := by
        simpa [hprefix] using hleft
      have hmark' : leftTape (1 + pre.length) = false := by
        simpa [hprefix] using hmark
      have htargetLen := rawSourceDegreeRowPrefix_length bits i target
      have hnextLen := rawSourceDegreeRowPrefix_length bits i next
      rw [hprefix] at htargetLen
      rw [hnextPrefix] at hnextLen
      simp at htargetLen hnextLen
      have hpreEq : nextPre.length = pre.length := by omega
      have hnextleft : ∀ j < nextPre.length, leftTape (1 + j) = true := by
        intro j hj
        apply hleft j
        simpa [hprefix, hpreEq] using hj
      have hnextmark : leftTape (1 + nextPre.length) = false := by
        simpa [hprefix, hpreEq] using hmark
      have hsource :
          rawSourceRowBinaryWord consumed ++
              rawSourceRowBinaryWord
                (rawSourceRowsTapeWordFromRows bits (target :: next :: tail)) =
            rawSourceRowBinaryWord consumed' ++
              (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++
                        rawSourceRowBinaryWord nextSource))))) := by
        simp [hrow', nextSource, rawSourceRowsTapeWordFromRows,
          rawSourceRowsContinuation, rawSourceRowBinaryWord,
          List.flatMap_append, List.append_assoc, consumed']
      have hwork :
          rawSourceDegreePositiveRowsWork bits i (target :: next :: tail) =
            (3 * pre.length + (1 + (3 + 3 * (rest.length + 2))) +
              (pre.length + 4)) +
              rawSourceDegreePositiveRowsWork bits i (next :: tail) := by
        simp [rawSourceDegreePositiveRowsWork, hprefix, rest]
      have hrestart := rawSourceDegreeRunState_positive_row_restart_after_prefix
        consumed' pre rest selected rhs (rawSourceRowBinaryWord nextSource)
        count leftTape hbase hleft' hmark'
      have hnextleft' :
          ∀ j < (rawSourceDegreeRowPrefix bits i next).length - 1,
            leftTape (1 + j) = true := by
        intro j hj
        apply hnextleft j
        simpa [hnextPrefix] using hj
      have hnextmark' :
          leftTape (1 + ((rawSourceDegreeRowPrefix bits i next).length - 1)) = false := by
        simpa [hnextPrefix] using hnextmark
      have hih := ih (target := next) (consumed := consumedNext)
        (count := if selected then rawSourceDegreeCountIncrement count else count)
        (leftTape := leftTape) hbase hnextleft' hnextmark'
      have hhead : 3 * consumed.length + 3 = 3 * consumed'.length := by
        simp [consumed', Nat.mul_add]
      rw [hwork, hsource, hhead, rawSourceDegreeRunState_add]
      rw [hrestart]
      have htarget :
          rawSourceRowBinaryWord consumed' ++
              (rawSourceRowBinaryWord (pre.map RawSourceRowCell.data) ++
                (rawSourceRowCellBits (.data selected) ++
                  (rawSourceRowBinaryWord (rest.map RawSourceRowCell.data) ++
                    (rawSourceRowCellBits (.rhs rhs) ++
                      (rawSourceRowCellBits .separator ++
                        rawSourceRowBinaryWord nextSource))))) =
            rawSourceRowBinaryWord consumedNext ++ rawSourceRowBinaryWord nextSource := by
        simp only [consumed', consumedNext, rawSourceRowBinaryWord,
          List.flatMap_append, List.append_assoc, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      rw [htarget]
      convert hih using 1 <;>
        simp [consumedNext, nextSource, rawSourceDegreeCountFold, selected,
          Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] ;
        ring_nf

/-- The step count at which acceptance of the degree machine for variable `i` on the row tape of
`bits` is evaluated. -/
def rawSourceDegreeVariableWork {n m : ℕ}
    (bits : SourceBitString n m) (i : Fin n) : ℕ :=
  if n - 1 - i.val = 0 then
    1 + 3 * (rawSourceRowsTapeWord bits).length
  else
    3 + rawSourceDegreePositiveRowsWork bits i (Raw.finList m)

theorem rawSourceDegreeRunState_params
    (left₁ right₁ left₂ right₂ : List Bool) (steps : ℕ)
    (config : RawSourceDegreeRunConfig) :
    rawSourceDegreeRunState left₁ right₁ steps config =
      rawSourceDegreeRunState left₂ right₂ steps config := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceDegreeRunState]
      rw [ih]

theorem rawSourceDegreeUnaryTape_cons_succ (bit : Bool) (bits : List Bool) (head : ℕ) :
    universalLoadTape (bit :: bits) (head + 1) = universalLoadTape bits head := by
  simp [universalLoadTape, List.getD_eq_getElem?_getD]

theorem rawSourceDegreeUnaryTape_true (k j : ℕ) (h : j < k) :
    universalLoadTape (false :: universalUnaryNat k) (1 + j) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      have hunary : universalUnaryNat (k + 1) = true :: universalUnaryNat k := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary]
      cases j with
      | zero => simp [universalLoadTape]
      | succ j =>
          calc
            universalLoadTape (false :: true :: universalUnaryNat k)
                (1 + (j + 1)) =
                universalLoadTape (true :: universalUnaryNat k) (1 + j) := by
                  rw [show 1 + (j + 1) = (1 + j) + 1 by omega]
                  rw [rawSourceDegreeUnaryTape_cons_succ]
            _ = universalLoadTape (universalUnaryNat k) j := by
              rw [show 1 + j = j + 1 by omega]
              rw [rawSourceDegreeUnaryTape_cons_succ]
            _ = universalLoadTape (false :: universalUnaryNat k) (1 + j) := by
              rw [show 1 + j = j + 1 by omega]
              rw [rawSourceDegreeUnaryTape_cons_succ]
            _ = true := ih j (by omega)

theorem rawSourceDegreeUnaryTape_term (k : ℕ) :
    universalLoadTape (universalUnaryNat k) k = false := by
  induction k with
  | zero => simp [universalLoadTape, universalUnaryNat]
  | succ k ih =>
      have hunary' : universalUnaryNat (k + 1) = true :: universalUnaryNat k := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary']
      rw [rawSourceDegreeUnaryTape_cons_succ]
      exact ih

theorem rawSourceDegreeUnaryTape_false (k : ℕ) :
    universalLoadTape (false :: universalUnaryNat k) (1 + k) = false := by
  rw [show 1 + k = k + 1 by omega]
  rw [rawSourceDegreeUnaryTape_cons_succ]
  exact rawSourceDegreeUnaryTape_term k

/-- The degree machine as a finite machine table for the binary universal machine, its states
numbered by `Fintype.equivFin`. -/
noncomputable def rawSourceDegreeUniversalTable : UniversalMachineTable :=
  let e := Fintype.equivFin RawSourceDegreeBinaryState
  { stateCount := Fintype.card RawSourceDegreeBinaryState
    startState := e .init
    acceptState := e .accept
    transition := fun state left right =>
      let action := rawSourceDegreeAction (e.symm state) left right
      { nextState := e action.nextState
        writeLeft := action.writeLeft
        writeRight := action.writeRight
        moveLeft := action.moveLeft
        moveRight := action.moveRight } }

/-- The universal-machine configuration corresponding to tapes, heads and a degree-machine state. -/
def rawSourceDegreeUniversalConfig
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourceDegreeBinaryState) :
    UniversalTableConfig rawSourceDegreeUniversalTable :=
  let e := Fintype.equivFin RawSourceDegreeBinaryState
  { leftTape := left
    rightTape := right
    leftHead := leftHead
    rightHead := rightHead
    state := e state }

theorem rawSourceDegreeUniversalStep
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourceDegreeBinaryState) :
    universalTableStep
        (rawSourceDegreeUniversalConfig left right leftHead rightHead state) =
      rawSourceDegreeUniversalConfig
        (rawSourceDegreeUpdateTape left leftHead
          (rawSourceDegreeAction state (left leftHead) (right rightHead)).writeLeft)
        right
        (universalMove leftHead
          (rawSourceDegreeAction state (left leftHead) (right rightHead)).moveLeft)
        (universalMove rightHead
          (rawSourceDegreeAction state (left leftHead) (right rightHead)).moveRight)
        (rawSourceDegreeAction state (left leftHead) (right rightHead)).nextState := by
  simp only [universalTableStep, rawSourceDegreeUniversalConfig,
    rawSourceDegreeUniversalTable, universalMove]
  simp only [Equiv.symm_apply_apply]
  rw [rawSourceDegreeAction_writeRight]
  rw [← rawSourceDegreeUpdateTape_eq_update]
  simp only [Function.update_eq_self]

theorem rawSourceDegreeUniversalRun
    (steps : ℕ) (left right : List Bool) (config : RawSourceDegreeRunConfig) :
    universalTableRun rawSourceDegreeUniversalTable steps
        (rawSourceDegreeUniversalConfig
          config.leftTape config.rightTape config.leftHead config.rightHead config.state) =
      rawSourceDegreeUniversalConfig
        (rawSourceDegreeRunState left right steps config).leftTape
        (rawSourceDegreeRunState left right steps config).rightTape
        (rawSourceDegreeRunState left right steps config).leftHead
        (rawSourceDegreeRunState left right steps config).rightHead
        (rawSourceDegreeRunState left right steps config).state := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      let action := rawSourceDegreeAction config.state
        (config.leftTape config.leftHead) (config.rightTape config.rightHead)
      let next : RawSourceDegreeRunConfig :=
        { leftTape := rawSourceDegreeUpdateTape config.leftTape config.leftHead action.writeLeft
          rightTape := config.rightTape
          leftHead := universalMove config.leftHead action.moveLeft
          rightHead := universalMove config.rightHead action.moveRight
          state := action.nextState }
      rw [universalTableRun]
      rw [show universalTableStep
          (rawSourceDegreeUniversalConfig
            config.leftTape config.rightTape config.leftHead config.rightHead config.state) =
          rawSourceDegreeUniversalConfig next.leftTape next.rightTape next.leftHead
            next.rightHead next.state by
        simpa [next, action] using
          (rawSourceDegreeUniversalStep config.leftTape config.rightTape
            config.leftHead config.rightHead config.state)]
      rw [ih next]
      rfl

/-- The initial configuration with `left` and `right` loaded on the tapes, both heads at `0`, in
state `init`. -/
def rawSourceDegreeRunConfig_load (left right : List Bool) : RawSourceDegreeRunConfig :=
  { leftTape := universalLoadTape left
    rightTape := rawSourceRowBinaryTape right
    leftHead := 0
    rightHead := 0
    state := .init }

theorem rawSourceDegreeUniversalConfig_load (left right : List Bool) :
    rawSourceDegreeUniversalConfig
        (universalLoadTape left) (rawSourceRowBinaryTape right) 0 0 .init =
      UniversalTableConfig.load rawSourceDegreeUniversalTable left right := by
  rfl

theorem rawSourceDegreeUniversalRun_loaded
    (left right : List Bool) (steps : ℕ) :
    universalTableRun rawSourceDegreeUniversalTable steps
        (UniversalTableConfig.load rawSourceDegreeUniversalTable left right) =
      rawSourceDegreeUniversalConfig
        (rawSourceDegreeRunState left right steps
          (rawSourceDegreeRunConfig_load left right)).leftTape
        (rawSourceDegreeRunState left right steps
          (rawSourceDegreeRunConfig_load left right)).rightTape
        (rawSourceDegreeRunState left right steps
          (rawSourceDegreeRunConfig_load left right)).leftHead
        (rawSourceDegreeRunState left right steps
          (rawSourceDegreeRunConfig_load left right)).rightHead
        (rawSourceDegreeRunState left right steps
          (rawSourceDegreeRunConfig_load left right)).state := by
  rw [← rawSourceDegreeUniversalConfig_load]
  simpa [rawSourceDegreeRunConfig_load] using
    (rawSourceDegreeUniversalRun steps left right (rawSourceDegreeRunConfig_load left right))

theorem rawSourceDegreeUniversal_accept_iff
    (left right : List Bool) (steps : ℕ) :
    (universalTableRun rawSourceDegreeUniversalTable steps
      (UniversalTableConfig.load rawSourceDegreeUniversalTable left right)).state =
        rawSourceDegreeUniversalTable.acceptState ↔
      (rawSourceDegreeRunState left right steps
        (rawSourceDegreeRunConfig_load left right)).state = .accept := by
  rw [rawSourceDegreeUniversalRun_loaded]
  simp only [rawSourceDegreeUniversalConfig, rawSourceDegreeUniversalTable]
  constructor
  · intro h
    exact (Fintype.equivFin RawSourceDegreeBinaryState).injective h
  · intro h
    exact congrArg (Fintype.equivFin RawSourceDegreeBinaryState) h

/-- The universal machine running `rawSourceDegreeUniversalTable` with unary index `n - 1 - i`
on the binary row tape of `bits` is in its accept state after `rawSourceDegreeVariableWork bits i`
steps iff variable `i` occurs in exactly five equations. -/
theorem rawSourceDegreeVariableUniversalMachine_accept_iff
    {n m : ℕ} (bits : SourceBitString n m) (i : Fin n) :
    universalMachine
        (universalEncodeProgram
          (universalTableProgram rawSourceDegreeUniversalTable) ++
          universalEncodeWord (universalUnaryNat (n - 1 - i.val)))
        (rawSourceDegreeVariableWork bits i)
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).length
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).get ↔
      Raw.sourceVariableDegree bits i = 5 := by
  rw [universalMachine_tableProgram]
  rw [rawSourceDegreeUniversal_accept_iff]
  simp only [List.ofFn_get]
  by_cases hp : n - 1 - i.val = 0
  · by_cases hm : m = 0
    · subst m
      have hrun :
          (rawSourceDegreeRunState
              [] []
              (1 + 3 * (rawSourceRowsTapeWord bits).length)
              (rawSourceDegreeRunConfig_load
                (universalUnaryNat 0)
                (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))).state = .reject := by
        rw [rawSourceDegreeRunState_add]
        simp only [rawSourceDegreeRunConfig_load]
        rw [rawSourceDegreeRunState_initial_zero]
        simp [rawSourceRowsTapeWord, rawSourceRowsTapeWordFromRows,
          rawSourceRowBinaryWord, 
          rawSourceDegreeRunState, rawSourceDegreeAction,
          rawSourceDegreeSelectedAction, rawSourceDegreePreserve,
          rawSourceDegreeUpdateTape, universalLoadTape, universalUnaryNat,
          rawSourceRowCellBits, rawSourceRowBinaryTape,
          rawSourceRowBinaryPrefix,
          rawSourceRowBinaryCode, rawSourceRowCellOfCode, universalMove,
          List.getD_eq_getElem?_getD, Raw.finList]
      have hparam := rawSourceDegreeRunState_params
        (universalUnaryNat 0)
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
        [] []
        (1 + 3 * (rawSourceRowsTapeWord bits).length)
        (rawSourceDegreeRunConfig_load
          (universalUnaryNat 0)
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
      have hstate :
          (rawSourceDegreeRunState
              (universalUnaryNat 0)
              (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
              (1 + 3 * (rawSourceRowsTapeWord bits).length)
              (rawSourceDegreeRunConfig_load
                (universalUnaryNat 0)
                (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))).state = .reject := by
        rw [hparam]
        exact hrun
      have hcount :
          (Raw.sourceVariableDegree bits i = 5) = False := by
        simp [Raw.sourceVariableDegree, Raw.finList]
      have hwork : rawSourceDegreeVariableWork bits i =
          1 + 3 * (rawSourceRowsTapeWord bits).length := by
        simp [rawSourceDegreeVariableWork, hp]
      have hinput : universalUnaryNat (n - 1 - i.val) = universalUnaryNat 0 := by
        rw [hp]
      rw [hwork, hinput, hstate, hcount]
      simp
    · cases m with
      | zero => contradiction
      | succ m =>
          let target : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          let tail : List (Fin (m + 1)) :=
            (Raw.finList m).map (fun e => ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩)
          have hrows : Raw.finList (m + 1) = target :: tail := by
            rfl
          have hzeroRows := rawSourceDegreeRunState_zero_rows_after_prefix
            bits i hp [] target tail .zero
              (universalLoadTape (universalUnaryNat 0)) 0
          have hrun :
              rawSourceDegreeRunState
                  [] []
                  (1 + 3 * (rawSourceRowsTapeWord bits).length)
                  (rawSourceDegreeRunConfig_load
                    (universalUnaryNat 0)
                    (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))) =
                { leftTape := universalLoadTape (universalUnaryNat 0)
                  rightTape := rawSourceRowBinaryTape
                    (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
                  leftHead := 0
                  rightHead := 3 * (rawSourceRowsTapeWord bits).length
                  state := if rawSourceDegreeCountAccept
                      (rawSourceDegreeCountFold .zero
                        ((Raw.finList (m + 1)).map
                          (Raw.sourceVarBit bits · i))) then
                    .accept else .reject } := by
            rw [rawSourceDegreeRunState_add]
            simp only [rawSourceDegreeRunConfig_load]
            rw [rawSourceDegreeRunState_initial_zero]
            simp only [List.length_nil, Nat.mul_zero] at hzeroRows
            have hparamRows := rawSourceDegreeRunState_params
              (rawSourceRowBinaryWord [] ++
                rawSourceRowBinaryWord (rawSourceRowsTapeWordFromRows bits (target :: tail)))
              (rawSourceRowBinaryWord [] ++
                rawSourceRowBinaryWord (rawSourceRowsTapeWordFromRows bits (target :: tail)))
              [] []
              (3 * (rawSourceRowsTapeWordFromRows bits (target :: tail)).length)
              { leftTape := universalLoadTape (universalUnaryNat 0)
                rightTape := rawSourceRowBinaryTape
                  (rawSourceRowBinaryWord [] ++
                    rawSourceRowBinaryWord
                      (rawSourceRowsTapeWordFromRows bits (target :: tail)))
                leftHead := 0
                rightHead := 0
                state := .selectedFirst .zero .zero }
            rw [hparamRows] at hzeroRows
            simpa [rawSourceRowsTapeWord, rawSourceDegreeRunConfig_load,
              hrows, rawSourceRowBinaryWord, rawSourceDegreeRunConfig_shift_right_cells,
              List.append_nil, Nat.mul_zero] using hzeroRows
          have hparam := rawSourceDegreeRunState_params
            (universalUnaryNat 0)
            (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
            [] []
            (1 + 3 * (rawSourceRowsTapeWord bits).length)
            (rawSourceDegreeRunConfig_load
              (universalUnaryNat 0)
              (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
          have hstate :
              (rawSourceDegreeRunState
                  (universalUnaryNat 0)
                  (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
                  (1 + 3 * (rawSourceRowsTapeWord bits).length)
                  (rawSourceDegreeRunConfig_load
                    (universalUnaryNat 0)
                    (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))).state =
                if rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) then
                  .accept else .reject := by
            rw [hparam]
            exact congrArg RawSourceDegreeRunConfig.state hrun
          have hcount := rawSourceDegreeVariableCounter_accept_iff bits i
          have hwork : rawSourceDegreeVariableWork bits i =
              1 + 3 * (rawSourceRowsTapeWord bits).length := by
            simp [rawSourceDegreeVariableWork, hp]
          have hinput : universalUnaryNat (n - 1 - i.val) = universalUnaryNat 0 := by
            rw [hp]
          rw [hwork, hinput, hstate]
          have hite :
              (if rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) then
                  RawSourceDegreeBinaryState.accept else .reject) = .accept ↔
                rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) = true := by
            cases h : rawSourceDegreeCountAccept
                (rawSourceDegreeCountFold .zero
                  ((Raw.finList (m + 1)).map
                    (Raw.sourceVarBit bits · i))) <;> simp
          rw [hite]
          exact hcount
  · have hpositive : 0 < n - 1 - i.val := by omega
    have hk : (n - 1 - i.val - 1) + 1 = n - 1 - i.val := by omega
    by_cases hm : m = 0
    · subst m
      have hinit := rawSourceDegreeRunState_initial_positive
        (n - 1 - i.val - 1)
        (rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
      rw [hk] at hinit
      have hrun :
          rawSourceDegreeRunState [] [] 3
              (rawSourceDegreeRunConfig_load
                (universalUnaryNat (n - 1 - i.val))
                (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))) =
            { leftTape := universalLoadTape
                (false :: universalUnaryNat (n - 1 - i.val - 1))
              rightTape := rawSourceRowBinaryTape
                (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
              leftHead := 1
              rightHead := 3
              state := .seekPositive .zero } := by
        simpa [rawSourceDegreeRunConfig_load] using hinit
      have hstate :
          (rawSourceDegreeRunState
              (universalUnaryNat (n - 1 - i.val))
              (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) 3
              (rawSourceDegreeRunConfig_load
                (universalUnaryNat (n - 1 - i.val))
                (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))).state =
            .seekPositive .zero := by
        have hparam := rawSourceDegreeRunState_params
          (universalUnaryNat (n - 1 - i.val))
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
          [] [] 3
          (rawSourceDegreeRunConfig_load
            (universalUnaryNat (n - 1 - i.val))
            (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        rw [hparam]
        exact congrArg RawSourceDegreeRunConfig.state hrun
      have hwork : rawSourceDegreeVariableWork bits i = 3 := by
        simp [rawSourceDegreeVariableWork, hp, Raw.finList,
          rawSourceDegreePositiveRowsWork]
      have hdegree : Raw.sourceVariableDegree bits i = 5 ↔ False := by
        simp [Raw.sourceVariableDegree, Raw.finList]
      rw [hwork, hstate]
      simp [hdegree]
    · cases m with
      | zero => contradiction
      | succ m =>
          let target : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          let tail : List (Fin (m + 1)) :=
            (Raw.finList m).map (fun e => ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩)
          have hrows : Raw.finList (m + 1) = target :: tail := by
            rfl
          have hbase :
              universalLoadTape (false ::
                universalUnaryNat (n - 1 - i.val - 1)) 0 = false := by
            simp [universalLoadTape]
          have hleft :
              ∀ j < (rawSourceDegreeRowPrefix bits i target).length - 1,
                universalLoadTape (false ::
                  universalUnaryNat (n - 1 - i.val - 1)) (1 + j) = true := by
            intro j hj
            have hprefix := rawSourceDegreeRowPrefix_length bits i target
            have hj' : j < n - 1 - i.val - 1 := by
              rw [hprefix] at hj
              omega
            exact rawSourceDegreeUnaryTape_true
              (n - 1 - i.val - 1) j hj'
          have hmark :
              universalLoadTape (false ::
                universalUnaryNat (n - 1 - i.val - 1))
                  (1 + ((rawSourceDegreeRowPrefix bits i target).length - 1)) = false := by
            have hprefix := rawSourceDegreeRowPrefix_length bits i target
            rw [hprefix]
            exact rawSourceDegreeUnaryTape_false (n - 1 - i.val - 1)
          have hpositiveRows := rawSourceDegreeRunState_positive_rows_after_first
            bits i hpositive [] target tail .zero
              (universalLoadTape (false ::
                universalUnaryNat (n - 1 - i.val - 1))) hbase hleft hmark
          have hpositiveRowsState := hpositiveRows
          have hparamRows := rawSourceDegreeRunState_params
            (rawSourceRowBinaryWord [] ++
              rawSourceRowBinaryWord (rawSourceRowsTapeWordFromRows bits (target :: tail)))
            (rawSourceRowBinaryWord [] ++
              rawSourceRowBinaryWord (rawSourceRowsTapeWordFromRows bits (target :: tail)))
            [] []
            (rawSourceDegreePositiveRowsWork bits i (target :: tail))
            { leftTape := universalLoadTape (false ::
                universalUnaryNat (n - 1 - i.val - 1))
              rightTape := rawSourceRowBinaryTape
                (rawSourceRowBinaryWord [] ++
                  rawSourceRowBinaryWord
                    (rawSourceRowsTapeWordFromRows bits (target :: tail)))
              leftHead := 1
              rightHead := 3
              state := .seekPositive .zero }
          simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hpositiveRowsState
          rw [hparamRows] at hpositiveRowsState
          have hpositiveRowsState' :
              (rawSourceDegreeRunState [] []
                (rawSourceDegreePositiveRowsWork bits i (target :: tail))
                { leftTape := universalLoadTape (false ::
                    universalUnaryNat (n - 1 - i.val - 1))
                  rightTape := rawSourceRowBinaryTape
                    (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
                  leftHead := 1
                  rightHead := 3
                  state := .seekPositive .zero }).state =
                if rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) then
                  .accept else .reject := by
            simpa [rawSourceRowsTapeWord, hrows, rawSourceRowBinaryWord,
              List.append_nil, List.flatMap_append, List.append_assoc] using
              hpositiveRowsState
          have hinit := rawSourceDegreeRunState_initial_positive
            (n - 1 - i.val - 1)
            (rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
          rw [hk] at hinit
          have hrun :
              (rawSourceDegreeRunState [] []
                (3 + rawSourceDegreePositiveRowsWork bits i (Raw.finList (m + 1)))
                (rawSourceDegreeRunConfig_load
                  (universalUnaryNat (n - 1 - i.val))
                  (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))).state =
                if rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) then
                  .accept else .reject := by
            rw [rawSourceDegreeRunState_add]
            simp only [rawSourceDegreeRunConfig_load]
            rw [hinit]
            have hworkRows :
                rawSourceDegreePositiveRowsWork bits i (Raw.finList (m + 1)) =
                  rawSourceDegreePositiveRowsWork bits i (target :: tail) := by
              rw [hrows]
            rw [hworkRows]
            exact hpositiveRowsState'
          have hwork : rawSourceDegreeVariableWork bits i =
              3 + rawSourceDegreePositiveRowsWork bits i (Raw.finList (m + 1)) := by
            simp [rawSourceDegreeVariableWork, hp]
          have hparam := rawSourceDegreeRunState_params
            (universalUnaryNat (n - 1 - i.val))
            (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
            [] []
            (3 + rawSourceDegreePositiveRowsWork bits i (Raw.finList (m + 1)))
            (rawSourceDegreeRunConfig_load
              (universalUnaryNat (n - 1 - i.val))
              (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
          have hcount := rawSourceDegreeVariableCounter_accept_iff bits i
          rw [hwork, hparam, hrun]
          have hite :
              (if rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) then
                  RawSourceDegreeBinaryState.accept else .reject) = .accept ↔
                rawSourceDegreeCountAccept
                    (rawSourceDegreeCountFold .zero
                      ((Raw.finList (m + 1)).map
                        (Raw.sourceVarBit bits · i))) = true := by
            cases h : rawSourceDegreeCountAccept
                (rawSourceDegreeCountFold .zero
                  ((Raw.finList (m + 1)).map
                    (Raw.sourceVarBit bits · i))) <;> simp
          rw [hite]
          exact hcount

/-- The universal degree machine accepts for every variable iff the source table satisfies the
degree-five promise `Raw.sourceDegreeFive?`. -/
theorem rawSourceDegreeVariableUniversalMachine_all_accept_iff
    {n m : ℕ} (bits : SourceBitString n m) :
    (∀ i : Fin n, universalMachine
        (universalEncodeProgram
          (universalTableProgram rawSourceDegreeUniversalTable) ++
          universalEncodeWord (universalUnaryNat (n - 1 - i.val)))
        (rawSourceDegreeVariableWork bits i)
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).length
        (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).get) ↔
      Raw.sourceDegreeFive? bits = true := by
  refine (forall_congr' fun i =>
    rawSourceDegreeVariableUniversalMachine_accept_iff bits i).trans ?_
  constructor
  · intro hall
    apply List.all_eq_true.mpr
    intro i _
    simpa using hall i
  · intro hdegree i
    have hvalue := (List.all_eq_true.mp hdegree) i (Raw.finList_mem n i)
    simpa using hvalue

end
end ComputationalEncoding
end UniqueGames.KMS
