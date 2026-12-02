import UniqueGames.KMS.SourceCheck.Thinness.Wire

/-!
# KMS: source-row pair thinness scanner

Thinness of a KMS source instance requires that any two distinct source rows share at most one
variable coordinate. This file builds a finite-control universal-machine table,
`rawSourcePairBinaryUniversalTable`, that compares two binary-encoded tagged source rows. It
decodes the rows in lockstep, three bits per cell, keeps a saturating counter (`zero`, `one`,
`many`) of the coordinates where both rows have a `1`, and on reaching a common end marker (or
separator) accepts exactly when the counter is not `many`. The main result,
`rawSourcePairBinaryUniversalMachine_accept_iff`, states that the universal machine running this
table on rows `e` and `e'` accepts iff `sourceRowsShareCount bits e e' ≤ 1`. Locating the two rows
inside the full source encoding is done separately (`UniqueGames.KMS.SourceCheck.Thinness.Cursor`).
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- A counter saturating at two: no, one, or more than one common incidence seen so far. -/
inductive RawSourcePairCount where
  | zero
  | one
  | many
  deriving DecidableEq

instance : Fintype RawSourcePairCount where
  elems := {RawSourcePairCount.zero, RawSourcePairCount.one, RawSourcePairCount.many}
  complete := by
    intro count
    cases count <;> simp

/-- Increment of the saturating counter `RawSourcePairCount` (`many` stays `many`). -/
def rawSourcePairCountIncrement : RawSourcePairCount → RawSourcePairCount
  | .zero => .one
  | .one => .many
  | .many => .many

/-- Runs the saturating counter over two bit lists in parallel, incrementing at each position where
both bits are `true`, and stopping at the end of the shorter list or once `many` is reached. -/
def rawSourcePairBitCountFold : RawSourcePairCount →
    List Bool → List Bool → RawSourcePairCount
  | .many, _, _ => .many
  | count, [], _ => count
  | count, _, [] => count
  | count, leftBit :: leftBits, rightBit :: rightBits =>
      rawSourcePairBitCountFold
        (if leftBit && rightBit then rawSourcePairCountIncrement count else count)
        leftBits rightBits

theorem rawSourcePairBitCountFold_many (left right : List Bool) :
    rawSourcePairBitCountFold .many left right = .many := by
  induction left generalizing right with
  | nil => rfl
  | cons left leftTail ih =>
      cases right with
      | nil => rfl
      | cons right rightTail =>
          simp [rawSourcePairBitCountFold]

theorem rawSourcePairBitCountFold_one_map_map_iff
    {α : Type*} (values : List α) (left right : α → Bool) :
    rawSourcePairBitCountFold .one (values.map left) (values.map right) = .many ↔
      0 < (values.filter (fun value => left value && right value)).length := by
  induction values with
  | nil => simp [rawSourcePairBitCountFold]
  | cons value values ih =>
      simp only [List.map_cons, rawSourcePairBitCountFold]
      by_cases h : left value && right value
      · simp [h, rawSourcePairCountIncrement, rawSourcePairBitCountFold]
      · simp [h, ih]

/-- Starting from `zero`, the counter reaches `many` exactly when more than one position has both
bits `true`. -/
theorem rawSourcePairBitCountFold_zero_map_map_iff
    {α : Type*} (values : List α) (left right : α → Bool) :
    rawSourcePairBitCountFold .zero (values.map left) (values.map right) = .many ↔
      1 < (values.filter (fun value => left value && right value)).length := by
  induction values with
  | nil => simp [rawSourcePairBitCountFold]
  | cons value values ih =>
      simp only [List.map_cons, rawSourcePairBitCountFold]
      by_cases h : left value && right value
      · simp [h, rawSourcePairCountIncrement, 
          rawSourcePairBitCountFold_one_map_map_iff]
      · simp [h, ih]

/-- Whether the counter value is acceptable, i.e. at most one common incidence. -/
def rawSourcePairBinaryStateCount : RawSourcePairCount → Bool
  | .zero => true
  | .one => true
  | .many => false

/-- Control states of the pair scanner. `first`, `second` and `third` carry the counter and the bits
read so far of the current pair of three-bit cells; `accept` and `reject` are absorbing. -/
inductive RawSourcePairBinaryState where
  | first (count : RawSourcePairCount)
  | second (count : RawSourcePairCount) (leftFirst rightFirst : Bool)
  | third (count : RawSourcePairCount) (leftPrefix rightPrefix : Fin 4)
  | accept
  | reject
  deriving DecidableEq

/-- An injective code of `RawSourcePairBinaryState` into a finite sum type, used for `Fintype`. -/
def rawSourcePairBinaryStateCode : RawSourcePairBinaryState →
    RawSourcePairCount ⊕
      (RawSourcePairCount × Bool × Bool) ⊕
        (RawSourcePairCount × Fin 4 × Fin 4) ⊕ Unit ⊕ Unit
  | .first count => Sum.inl count
  | .second count leftFirst rightFirst => Sum.inr (Sum.inl (count, leftFirst, rightFirst))
  | .third count leftPrefix rightPrefix =>
      Sum.inr (Sum.inr (Sum.inl (count, leftPrefix, rightPrefix)))
  | .accept => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
  | .reject => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))

instance : Fintype RawSourcePairBinaryState :=
  Fintype.ofInjective rawSourcePairBinaryStateCode (by
    intro left right h
    cases left <;> cases right <;> simp_all [rawSourcePairBinaryStateCode])

/-- The scanner's action on a pair of decoded cells: two terminators (end marker or separator)
accept iff the counter is acceptable; a terminator against a non-terminator rejects; two data cells
increment the counter when both bits are `1`; any other pair leaves the counter unchanged. -/
def rawSourcePairBinaryCellNext (count : RawSourcePairCount) :
    RawSourceRowCell → RawSourceRowCell → RawSourcePairBinaryState
  | .endMarker, .endMarker =>
      if rawSourcePairBinaryStateCount count then .accept else .reject
  | .endMarker, .separator =>
      if rawSourcePairBinaryStateCount count then .accept else .reject
  | .separator, .endMarker =>
      if rawSourcePairBinaryStateCount count then .accept else .reject
  | .separator, .separator =>
      if rawSourcePairBinaryStateCount count then .accept else .reject
  | .endMarker, _ => .reject
  | _, .endMarker => .reject
  | .separator, _ => .reject
  | _, .separator => .reject
  | .data leftBit, .data rightBit =>
      .first (if leftBit && rightBit then rawSourcePairCountIncrement count else count)
  | _, _ => .first count

theorem rawSourcePairBinaryCellBits_code (cell : RawSourceRowCell) :
      rawSourceRowBinaryCode
        (rawSourceRowBinaryPrefix
          (rawSourceRowCellBits cell |>.getD 0 false)
          (rawSourceRowCellBits cell |>.getD 1 false))
        (rawSourceRowCellBits cell |>.getD 2 false) =
      rawSourceRowCellCode cell := by
  cases cell with
  | data bit => cases bit <;> simp [rawSourceRowCellBits, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellCode, List.getD_eq_getElem?_getD]
  | rhs bit => cases bit <;> simp [rawSourceRowCellBits, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellCode, List.getD_eq_getElem?_getD]
  | separator => simp [rawSourceRowCellBits, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellCode, List.getD_eq_getElem?_getD]
  | endMarker => simp [rawSourceRowCellBits, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellCode, List.getD_eq_getElem?_getD]
  | blank => simp [rawSourceRowCellBits, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, rawSourceRowCellCode, List.getD_eq_getElem?_getD]

theorem list_getD_append_left
    {α : Type*} (left right : List α) (index : ℕ)
    (hindex : index < left.length) (default : α) :
    (left ++ right).getD index default = left.getD index default := by
  induction left generalizing index with
  | nil => simp at hindex
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index =>
          simp only [List.length_cons] at hindex
          simpa using ih (index := index) (by omega)

theorem rawSourcePairBinaryCellBits_length (cell : RawSourceRowCell) :
    (rawSourceRowCellBits cell).length = 3 := by
  cases cell with
  | data bit => cases bit <;> rfl
  | rhs bit => cases bit <;> rfl
  | separator => rfl
  | endMarker => rfl
  | blank => rfl

/-- One step of the pair scanner on a pair of tape bits: the first two bits of each cell are
remembered, and the third completes the cell, which is decoded and passed to
`rawSourcePairBinaryCellNext` (an undecodable cell rejects). -/
def rawSourcePairBinaryNext : RawSourcePairBinaryState → Bool → Bool →
    RawSourcePairBinaryState
  | .first count, leftBit, rightBit => .second count leftBit rightBit
  | .second count leftFirst rightFirst, leftSecond, rightSecond =>
      .third count (rawSourceRowBinaryPrefix leftFirst leftSecond)
        (rawSourceRowBinaryPrefix rightFirst rightSecond)
  | .third count leftPrefix rightPrefix, leftLast, rightLast =>
      match rawSourceRowCellOfCode (rawSourceRowBinaryCode leftPrefix leftLast),
        rawSourceRowCellOfCode (rawSourceRowBinaryCode rightPrefix rightLast) with
      | some leftCell, some rightCell => rawSourcePairBinaryCellNext count leftCell rightCell
      | _, _ => .reject
  | .accept, _, _ => .accept
  | .reject, _, _ => .reject

/-- The scanner state after `steps` steps, with both heads moving right one cell per step, started
at the given heads and state on the binary tapes of `left` and `right`. -/
def rawSourcePairBinaryRunState (left right : List Bool) :
    ℕ → ℕ → ℕ → RawSourcePairBinaryState → RawSourcePairBinaryState
  | 0, _, _, state => state
  | steps + 1, leftHead, rightHead, state =>
      rawSourcePairBinaryRunState left right steps (leftHead + 1) (rightHead + 1)
        (rawSourcePairBinaryNext state
          (rawSourceRowBinaryTape left leftHead) (rawSourceRowBinaryTape right rightHead))

theorem rawSourcePairBinaryRunState_add
    (left right : List Bool) (a b leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState) :
    rawSourcePairBinaryRunState left right (a + b) leftHead rightHead state =
      rawSourcePairBinaryRunState left right b (leftHead + a) (rightHead + a)
        (rawSourcePairBinaryRunState left right a leftHead rightHead state) := by
  induction a generalizing b leftHead rightHead state with
  | zero => simp [rawSourcePairBinaryRunState]
  | succ a ih =>
      simp only [Nat.succ_add, rawSourcePairBinaryRunState]
      rw [ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
        (state := rawSourcePairBinaryNext state
          (rawSourceRowBinaryTape left leftHead) (rawSourceRowBinaryTape right rightHead))]
      simp [Nat.add_comm, Nat.add_left_comm]

theorem rawSourcePairBinaryTape_cellBits_shift
    (cell : RawSourceRowCell) (bits : List Bool) (head : ℕ) :
    rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ bits) (head + 3) =
      rawSourceRowBinaryTape bits head := by
  exact rawSourceRowBinaryTape_cellBits_shift cell bits head

theorem rawSourcePairBinaryRunState_three
    (left right : List Bool) (state : RawSourcePairBinaryState) :
    rawSourcePairBinaryRunState left right 3 0 0 state =
      rawSourcePairBinaryNext
        (rawSourcePairBinaryNext
          (rawSourcePairBinaryNext state
            (rawSourceRowBinaryTape left 0) (rawSourceRowBinaryTape right 0))
          (rawSourceRowBinaryTape left 1) (rawSourceRowBinaryTape right 1))
        (rawSourceRowBinaryTape left 2) (rawSourceRowBinaryTape right 2) := by
  rfl

theorem rawSourcePairBinaryRunState_shift_cells
    (leftCell rightCell : RawSourceRowCell) (leftBits rightBits : List Bool)
    (steps leftHead rightHead : ℕ) (state : RawSourcePairBinaryState) :
    rawSourcePairBinaryRunState
        (rawSourceRowCellBits leftCell ++ leftBits)
        (rawSourceRowCellBits rightCell ++ rightBits)
        steps (leftHead + 3) (rightHead + 3) state =
      rawSourcePairBinaryRunState leftBits rightBits steps leftHead rightHead state := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourcePairBinaryRunState]
      have hleft : leftHead + 3 + 1 = (leftHead + 1) + 3 := by omega
      have hright : rightHead + 3 + 1 = (rightHead + 1) + 3 := by omega
      rw [hleft, hright, rawSourcePairBinaryTape_cellBits_shift,
        rawSourcePairBinaryTape_cellBits_shift]
      simpa using
        (ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
          (state := rawSourcePairBinaryNext state
            (rawSourceRowBinaryTape leftBits leftHead) (rawSourceRowBinaryTape rightBits rightHead)))

theorem rawSourcePairBinaryRunState_encodeCell_pair
    (leftCell rightCell : RawSourceRowCell) (leftBits rightBits : List Bool)
    (count : RawSourcePairCount) :
    rawSourcePairBinaryRunState
        (rawSourceRowCellBits leftCell ++ leftBits)
        (rawSourceRowCellBits rightCell ++ rightBits)
        3 0 0 (.first count) =
      rawSourcePairBinaryCellNext count leftCell rightCell := by
  rw [rawSourcePairBinaryRunState_three]
  have hleft0 :
      rawSourceRowBinaryTape (rawSourceRowCellBits leftCell ++ leftBits) 0 =
        (rawSourceRowCellBits leftCell).getD 0 false := by
    exact list_getD_append_left _ _ 0
      (by rw [rawSourcePairBinaryCellBits_length]; omega) false
  have hleft1 :
      rawSourceRowBinaryTape (rawSourceRowCellBits leftCell ++ leftBits) 1 =
        (rawSourceRowCellBits leftCell).getD 1 false := by
    exact list_getD_append_left _ _ 1
      (by rw [rawSourcePairBinaryCellBits_length]; omega) false
  have hleft2 :
      rawSourceRowBinaryTape (rawSourceRowCellBits leftCell ++ leftBits) 2 =
        (rawSourceRowCellBits leftCell).getD 2 false := by
    exact list_getD_append_left _ _ 2
      (by rw [rawSourcePairBinaryCellBits_length]; omega) false
  have hright0 :
      rawSourceRowBinaryTape (rawSourceRowCellBits rightCell ++ rightBits) 0 =
        (rawSourceRowCellBits rightCell).getD 0 false := by
    exact list_getD_append_left _ _ 0
      (by rw [rawSourcePairBinaryCellBits_length]; omega) false
  have hright1 :
      rawSourceRowBinaryTape (rawSourceRowCellBits rightCell ++ rightBits) 1 =
        (rawSourceRowCellBits rightCell).getD 1 false := by
    exact list_getD_append_left _ _ 1
      (by rw [rawSourcePairBinaryCellBits_length]; omega) false
  have hright2 :
      rawSourceRowBinaryTape (rawSourceRowCellBits rightCell ++ rightBits) 2 =
        (rawSourceRowCellBits rightCell).getD 2 false := by
    exact list_getD_append_left _ _ 2
      (by rw [rawSourcePairBinaryCellBits_length]; omega) false
  simp only [rawSourcePairBinaryNext]
  rw [hleft0, hleft1, hleft2, hright0, hright1, hright2,
    rawSourcePairBinaryCellBits_code leftCell,
    rawSourcePairBinaryCellBits_code rightCell]
  rw [rawSourceRowCellOfCode_cellCode leftCell,
    rawSourceRowCellOfCode_cellCode rightCell]

/-- The scanner run expressed on decoded cells: folds `rawSourcePairBinaryCellNext` over two cell
lists, stopping at the first non-`first` state; lists of different lengths reject. -/
def rawSourcePairBinaryCellFold (count : RawSourcePairCount) :
    List RawSourceRowCell → List RawSourceRowCell → RawSourcePairBinaryState
  | [], [] => .first count
  | leftCell :: leftCells, rightCell :: rightCells =>
      match rawSourcePairBinaryCellNext count leftCell rightCell with
      | .first count' => rawSourcePairBinaryCellFold count' leftCells rightCells
      | state => state
  | _, _ => .reject

theorem rawSourcePairBinaryRunState_halted
    (left right : List Bool) (steps leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState) (hstate : state = .accept ∨ state = .reject) :
    rawSourcePairBinaryRunState left right steps leftHead rightHead state = state := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      cases hstate with
      | inl h =>
          subst state
          simpa [rawSourcePairBinaryRunState, rawSourcePairBinaryNext] using
            ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
              (state := .accept) (Or.inl rfl)
      | inr h =>
          subst state
          simpa [rawSourcePairBinaryRunState, rawSourcePairBinaryNext] using
            ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
              (state := .reject) (Or.inr rfl)

theorem rawSourcePairBinaryRunState_word
    (leftCells rightCells : List RawSourceRowCell)
    (hlength : leftCells.length = rightCells.length) (count : RawSourcePairCount) :
    rawSourcePairBinaryRunState
        (rawSourceRowBinaryWord leftCells)
        (rawSourceRowBinaryWord rightCells)
        (3 * leftCells.length) 0 0 (.first count) =
      rawSourcePairBinaryCellFold count leftCells rightCells := by
  induction leftCells generalizing rightCells count with
  | nil =>
      cases rightCells with
      | nil => simp [rawSourcePairBinaryRunState, rawSourcePairBinaryCellFold]
      | cons rightCell rightCells => simp at hlength
  | cons leftCell leftCells ih =>
      cases rightCells with
      | nil => simp at hlength
      | cons rightCell rightCells =>
          have htail : leftCells.length = rightCells.length := by simpa using hlength
          have hsteps : 3 * (leftCells.length + 1) = 3 + 3 * leftCells.length := by omega
          change rawSourcePairBinaryRunState
            (rawSourceRowCellBits leftCell ++ rawSourceRowBinaryWord leftCells)
            (rawSourceRowCellBits rightCell ++ rawSourceRowBinaryWord rightCells)
            (3 * (leftCells.length + 1)) 0 0 (.first count) = _
          rw [hsteps, rawSourcePairBinaryRunState_add,
            rawSourcePairBinaryRunState_encodeCell_pair]
          cases hnext : rawSourcePairBinaryCellNext count leftCell rightCell with
          | first count' =>
              rw [rawSourcePairBinaryRunState_shift_cells]
              simpa [rawSourcePairBinaryCellFold, hnext] using
                ih (rightCells := rightCells) htail count'
          | accept =>
              rw [rawSourcePairBinaryRunState_shift_cells]
              rw [rawSourcePairBinaryRunState_halted
                (left := rawSourceRowBinaryWord leftCells)
                (right := rawSourceRowBinaryWord rightCells)
                (steps := 3 * leftCells.length) (leftHead := 0) (rightHead := 0)
                (state := RawSourcePairBinaryState.accept) (hstate := Or.inl rfl)]
              simp [rawSourcePairBinaryCellFold, hnext]
          | reject =>
              rw [rawSourcePairBinaryRunState_shift_cells]
              rw [rawSourcePairBinaryRunState_halted
                (left := rawSourceRowBinaryWord leftCells)
                (right := rawSourceRowBinaryWord rightCells)
                (steps := 3 * leftCells.length) (leftHead := 0) (rightHead := 0)
                (state := RawSourcePairBinaryState.reject) (hstate := Or.inr rfl)]
              simp [rawSourcePairBinaryCellFold, hnext]
          | second count' leftFirst rightFirst =>
              cases leftCell <;> cases rightCell <;>
                cases count <;> simp [rawSourcePairBinaryCellNext,
                  rawSourcePairBinaryStateCount] at hnext
          | third count' leftPrefix rightPrefix =>
              cases leftCell <;> cases rightCell <;>
                cases count <;> simp [rawSourcePairBinaryCellNext,
                  rawSourcePairBinaryStateCount] at hnext

theorem rawSourcePairBinaryCellFold_data
    (left right : List Bool) (leftRhs rightRhs : Bool) (count : RawSourcePairCount)
    (hvalues : left.length = right.length) :
    rawSourcePairBinaryCellFold count
        (left.map .data ++ [.rhs leftRhs, RawSourceRowCell.endMarker])
        (right.map .data ++ [.rhs rightRhs, RawSourceRowCell.endMarker]) =
      if rawSourcePairBinaryStateCount
          (rawSourcePairBitCountFold count left right) then .accept else .reject := by
  induction left generalizing right count with
  | nil =>
      cases right with
      | nil => cases count <;> simp [rawSourcePairBinaryCellFold,
          rawSourcePairBitCountFold, rawSourcePairBinaryCellNext,
          rawSourcePairBinaryStateCount]
      | cons right rightTail => simp at hvalues
  | cons left leftTail ih =>
      cases right with
      | nil => simp at hvalues
      | cons right rightTail =>
          have htail : leftTail.length = rightTail.length := by simpa using hvalues
          by_cases hpair : left && right
          · have hcount :
                rawSourcePairBitCountFold count (left :: leftTail) (right :: rightTail) =
                  rawSourcePairBitCountFold (rawSourcePairCountIncrement count)
                    leftTail rightTail := by
                cases count with
                | zero => simp [rawSourcePairBitCountFold, hpair,
                    rawSourcePairCountIncrement]
                | one => simp [rawSourcePairBitCountFold, hpair,
                    rawSourcePairCountIncrement]
                | many =>
                    simp [rawSourcePairCountIncrement, rawSourcePairBitCountFold_many]
            rw [hcount]
            simpa [rawSourcePairBinaryCellFold, rawSourcePairBinaryCellNext, hpair,
              rawSourcePairCountIncrement] using
              ih (right := rightTail) (count := rawSourcePairCountIncrement count) htail
          · have hcount :
                rawSourcePairBitCountFold count (left :: leftTail) (right :: rightTail) =
                  rawSourcePairBitCountFold count leftTail rightTail := by
                cases count with
                | zero => simp [rawSourcePairBitCountFold, hpair]
                | one => simp [rawSourcePairBitCountFold, hpair]
                | many =>
                    simp [rawSourcePairBitCountFold_many]
            rw [hcount]
            simpa [rawSourcePairBinaryCellFold, rawSourcePairBinaryCellNext, hpair] using
              ih (right := rightTail) (count := count) htail

theorem rawSourcePairBinaryCellFold_sourceRows
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) (count : RawSourcePairCount) :
    rawSourcePairBinaryCellFold count
        (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])
        (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]) =
          if rawSourcePairBinaryStateCount
          (rawSourcePairBitCountFold count
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
      ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))) then .accept else .reject := by
  simpa [rawSourceRowWord, Function.comp_def] using
    (rawSourcePairBinaryCellFold_data
      ((ExecutableSourceEncoding.Raw.finList n).map
        (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
      ((ExecutableSourceEncoding.Raw.finList n).map
        (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e)
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e') count (by simp))

theorem rawSourcePairBinaryCellFold_data_separator
    (left right : List Bool) (leftRhs rightRhs : Bool) (count : RawSourcePairCount)
    (hvalues : left.length = right.length) :
    rawSourcePairBinaryCellFold count
        (left.map .data ++ [.rhs leftRhs, RawSourceRowCell.endMarker])
        (right.map .data ++ [.rhs rightRhs, RawSourceRowCell.separator]) =
      if rawSourcePairBinaryStateCount
          (rawSourcePairBitCountFold count left right) then .accept else .reject := by
  induction left generalizing right count with
  | nil =>
      cases right with
      | nil => cases count <;> simp [rawSourcePairBinaryCellFold,
          rawSourcePairBitCountFold, rawSourcePairBinaryCellNext,
          rawSourcePairBinaryStateCount]
      | cons right rightTail => simp at hvalues
  | cons left leftTail ih =>
      cases right with
      | nil => simp at hvalues
      | cons right rightTail =>
          have htail : leftTail.length = rightTail.length := by simpa using hvalues
          by_cases hpair : left && right
          · have hcount :
                rawSourcePairBitCountFold count (left :: leftTail) (right :: rightTail) =
                  rawSourcePairBitCountFold (rawSourcePairCountIncrement count)
                    leftTail rightTail := by
                cases count with
                | zero => simp [rawSourcePairBitCountFold, hpair,
                    rawSourcePairCountIncrement]
                | one => simp [rawSourcePairBitCountFold, hpair,
                    rawSourcePairCountIncrement]
                | many =>
                    simp [rawSourcePairCountIncrement, rawSourcePairBitCountFold_many]
            rw [hcount]
            simpa [rawSourcePairBinaryCellFold, rawSourcePairBinaryCellNext, hpair,
              rawSourcePairCountIncrement] using
              ih (right := rightTail) (count := rawSourcePairCountIncrement count) htail
          · have hcount :
                rawSourcePairBitCountFold count (left :: leftTail) (right :: rightTail) =
                  rawSourcePairBitCountFold count leftTail rightTail := by
                cases count with
                | zero => simp [rawSourcePairBitCountFold, hpair]
                | one => simp [rawSourcePairBitCountFold, hpair]
                | many =>
                    simp [rawSourcePairBitCountFold_many]
            rw [hcount]
            simpa [rawSourcePairBinaryCellFold, rawSourcePairBinaryCellNext, hpair] using
              ih (right := rightTail) (count := count) htail

theorem rawSourcePairBinaryCellFold_sourceRows_separator
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) (count : RawSourcePairCount) :
    rawSourcePairBinaryCellFold count
        (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])
        (rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]) =
          if rawSourcePairBinaryStateCount
          (rawSourcePairBitCountFold count
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))) then .accept else .reject := by
  simpa [rawSourceRowWord, Function.comp_def] using
    (rawSourcePairBinaryCellFold_data_separator
      ((ExecutableSourceEncoding.Raw.finList n).map
        (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
      ((ExecutableSourceEncoding.Raw.finList n).map
        (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e)
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e') count (by simp))

theorem rawSourcePairBinaryRunState_sourceRows
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) (count : RawSourcePairCount) :
    rawSourcePairBinaryRunState
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]))
        (3 * (n + 2)) 0 0 (.first count) =
      if rawSourcePairBinaryStateCount
          (rawSourcePairBitCountFold count
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))) then .accept else .reject := by
  have hleft :
      (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]).length = n + 2 := by
    simp [rawSourceRowWord, rawFinList_length]
  have hright :
      (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]).length = n + 2 := by
    simp [rawSourceRowWord, rawFinList_length]
  rw [show 3 * (n + 2) =
      3 * (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]).length by rw [hleft]]
  rw [rawSourcePairBinaryRunState_word _ _ (by rw [hleft, hright])]
  exact rawSourcePairBinaryCellFold_sourceRows bits e e' count

theorem rawSourcePairBinaryRunState_sourceRows_separator
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) (count : RawSourcePairCount) :
    rawSourcePairBinaryRunState
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]))
        (3 * (n + 2)) 0 0 (.first count) =
      if rawSourcePairBinaryStateCount
          (rawSourcePairBitCountFold count
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
            ((ExecutableSourceEncoding.Raw.finList n).map
              (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))) then .accept else .reject := by
  have hleft :
      (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]).length = n + 2 := by
    simp [rawSourceRowWord, rawFinList_length]
  have hright :
      (rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]).length = n + 2 := by
    simp [rawSourceRowWord, rawFinList_length]
  rw [show 3 * (n + 2) =
      3 * (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]).length by rw [hleft]]
  rw [rawSourcePairBinaryRunState_word _ _ (by rw [hleft, hright])]
  exact rawSourcePairBinaryCellFold_sourceRows_separator bits e e' count

/-- The pair scanner, run for `3 * (n + 2)` steps on the binary words of rows `e` and `e'` (each
followed by an end marker), accepts iff the two rows share at most one variable coordinate. -/
theorem rawSourcePairBinaryRunState_sourceRows_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) :
    rawSourcePairBinaryRunState
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]))
        (3 * (n + 2)) 0 0 (.first .zero) = .accept ↔
      ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  rw [rawSourcePairBinaryRunState_sourceRows]
  have hstate (count : RawSourcePairCount) :
      rawSourcePairBinaryStateCount count = true ↔ count ≠ .many := by
    cases count <;> simp [rawSourcePairBinaryStateCount]
  have hmany := rawSourcePairBitCountFold_zero_map_map_iff
    (ExecutableSourceEncoding.Raw.finList n)
    (ExecutableSourceEncoding.Raw.sourceVarBit bits e)
    (ExecutableSourceEncoding.Raw.sourceVarBit bits e')
  have hshare :
      (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') =
        ((ExecutableSourceEncoding.Raw.finList n).filter
          (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i &&
            ExecutableSourceEncoding.Raw.sourceVarBit bits e' i)).length := by
    rfl
  have hnot :
      rawSourcePairBitCountFold .zero
          ((ExecutableSourceEncoding.Raw.finList n).map
            (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
          ((ExecutableSourceEncoding.Raw.finList n).map
            (ExecutableSourceEncoding.Raw.sourceVarBit bits e')) ≠ .many ↔
        ¬ 1 < (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') := by
    constructor
    · intro h hlt
      apply h
      apply hmany.mpr
      simpa [hshare] using hlt
    · intro h hmany'
      apply h
      have hlt := hmany.mp hmany'
      simpa [hshare] using hlt
  let count := rawSourcePairBitCountFold .zero
    ((ExecutableSourceEncoding.Raw.finList n).map
      (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
    ((ExecutableSourceEncoding.Raw.finList n).map
      (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))
  change (if rawSourcePairBinaryStateCount count then
      RawSourcePairBinaryState.accept else RawSourcePairBinaryState.reject) =
        RawSourcePairBinaryState.accept ↔
    ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1
  have haccept (value : RawSourcePairCount) :
      (if rawSourcePairBinaryStateCount value then
        RawSourcePairBinaryState.accept else RawSourcePairBinaryState.reject) =
          RawSourcePairBinaryState.accept ↔
        rawSourcePairBinaryStateCount value = true := by
    cases value <;> simp [rawSourcePairBinaryStateCount]
  rw [haccept, hstate, hnot]
  omega

/-- Variant of `rawSourcePairBinaryRunState_sourceRows_accept_iff` with row `e'` followed by a
separator instead of an end marker. -/
theorem rawSourcePairBinaryRunState_sourceRows_separator_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) :
    rawSourcePairBinaryRunState
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]))
        (3 * (n + 2)) 0 0 (.first .zero) = .accept ↔
      ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  rw [rawSourcePairBinaryRunState_sourceRows_separator]
  have hstate (count : RawSourcePairCount) :
      rawSourcePairBinaryStateCount count = true ↔ count ≠ .many := by
    cases count <;> simp [rawSourcePairBinaryStateCount]
  have hmany := rawSourcePairBitCountFold_zero_map_map_iff
    (ExecutableSourceEncoding.Raw.finList n)
    (ExecutableSourceEncoding.Raw.sourceVarBit bits e)
    (ExecutableSourceEncoding.Raw.sourceVarBit bits e')
  have hshare :
      (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') =
        ((ExecutableSourceEncoding.Raw.finList n).filter
          (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i &&
            ExecutableSourceEncoding.Raw.sourceVarBit bits e' i)).length := by
    rfl
  have hnot :
      rawSourcePairBitCountFold .zero
          ((ExecutableSourceEncoding.Raw.finList n).map
            (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
          ((ExecutableSourceEncoding.Raw.finList n).map
            (ExecutableSourceEncoding.Raw.sourceVarBit bits e')) ≠ .many ↔
        ¬ 1 < (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') := by
    constructor
    · intro h hlt
      apply h
      apply hmany.mpr
      simpa [hshare] using hlt
    · intro h hmany'
      apply h
      have hlt := hmany.mp hmany'
      simpa [hshare] using hlt
  let count := rawSourcePairBitCountFold .zero
    ((ExecutableSourceEncoding.Raw.finList n).map
      (ExecutableSourceEncoding.Raw.sourceVarBit bits e))
    ((ExecutableSourceEncoding.Raw.finList n).map
      (ExecutableSourceEncoding.Raw.sourceVarBit bits e'))
  change (if rawSourcePairBinaryStateCount count then
      RawSourcePairBinaryState.accept else RawSourcePairBinaryState.reject) =
        RawSourcePairBinaryState.accept ↔
    ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1
  have haccept (value : RawSourcePairCount) :
      (if rawSourcePairBinaryStateCount value then
        RawSourcePairBinaryState.accept else RawSourcePairBinaryState.reject) =
          RawSourcePairBinaryState.accept ↔
        rawSourcePairBinaryStateCount value = true := by
    cases value <;> simp [rawSourcePairBinaryStateCount]
  rw [haccept, hstate, hnot]
  omega

/-- The pair scanner as a universal-machine table: states are `RawSourcePairBinaryState`
enumerated by `Fintype.equivFin`, both heads move right every step, and tapes are not modified. -/
noncomputable def rawSourcePairBinaryUniversalTable : UniversalMachineTable :=
  let e := Fintype.equivFin RawSourcePairBinaryState
  { stateCount := Fintype.card RawSourcePairBinaryState
    startState := e (.first .zero)
    acceptState := e .accept
    transition := fun state left right =>
      { nextState := e (rawSourcePairBinaryNext (e.symm state) left right)
        writeLeft := left
        writeRight := right
        moveLeft := .right
        moveRight := .right } }

/-- The configuration of `rawSourcePairBinaryUniversalTable` with given tapes, heads and state. -/
noncomputable def rawSourcePairBinaryUniversalConfig
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState) :
    UniversalTableConfig rawSourcePairBinaryUniversalTable :=
  let e := Fintype.equivFin RawSourcePairBinaryState
  { leftTape := left
    rightTape := right
    leftHead := leftHead
    rightHead := rightHead
    state := e state }

theorem rawSourcePairBinaryUniversalConfig_load
    (left right : List Bool) :
    rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape left) (rawSourceRowBinaryTape right) 0 0
        (.first .zero) =
      UniversalTableConfig.load rawSourcePairBinaryUniversalTable left right := by
  rfl

theorem rawSourcePairBinaryUniversalStep
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState) :
    universalTableStep
        (rawSourcePairBinaryUniversalConfig left right leftHead rightHead state) =
      rawSourcePairBinaryUniversalConfig left right (leftHead + 1) (rightHead + 1)
        (rawSourcePairBinaryNext state (left leftHead) (right rightHead)) := by
  simp only [universalTableStep, rawSourcePairBinaryUniversalConfig,
    rawSourcePairBinaryUniversalTable, 
    universalMove]
  simp only [Equiv.symm_apply_apply, Function.update_eq_self]

theorem rawSourcePairBinaryUniversalRun
    (steps : ℕ) (left right : List Bool) (leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState) :
    universalTableRun rawSourcePairBinaryUniversalTable steps
        (rawSourcePairBinaryUniversalConfig
          (rawSourceRowBinaryTape left) (rawSourceRowBinaryTape right)
          leftHead rightHead state) =
      rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape left) (rawSourceRowBinaryTape right)
        (leftHead + steps) (rightHead + steps)
        (rawSourcePairBinaryRunState left right steps leftHead rightHead state) := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      rw [universalTableRun, rawSourcePairBinaryUniversalStep, ih]
      simp [rawSourcePairBinaryRunState, Nat.add_comm, Nat.add_left_comm]

theorem rawSourcePairBinaryUniversalRun_loaded
    (left right : List Bool) (steps : ℕ) :
    universalTableRun rawSourcePairBinaryUniversalTable steps
        (UniversalTableConfig.load rawSourcePairBinaryUniversalTable left right) =
      rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape left) (rawSourceRowBinaryTape right)
        steps steps
        (rawSourcePairBinaryRunState left right steps 0 0 (.first .zero)) := by
  rw [← rawSourcePairBinaryUniversalConfig_load]
  simpa using rawSourcePairBinaryUniversalRun steps left right 0 0 (.first .zero)

theorem rawSourcePairBinaryUniversal_accept_iff
    (left right : List Bool) (steps : ℕ) :
    (universalTableRun rawSourcePairBinaryUniversalTable steps
      (UniversalTableConfig.load rawSourcePairBinaryUniversalTable left right)).state =
        rawSourcePairBinaryUniversalTable.acceptState ↔
      rawSourcePairBinaryRunState left right steps 0 0 (.first .zero) = .accept := by
  rw [rawSourcePairBinaryUniversalRun_loaded]
  simp only [rawSourcePairBinaryUniversalConfig, rawSourcePairBinaryUniversalTable]
  constructor
  · intro h
    exact (Fintype.equivFin RawSourcePairBinaryState).injective h
  · intro h
    exact congrArg (Fintype.equivFin RawSourcePairBinaryState) h

/-- The universal machine running `rawSourcePairBinaryUniversalTable` with row `e` on the left and
row `e'` on the right accepts within `3 * (n + 2)` steps iff the rows share at most one variable
coordinate. -/
theorem rawSourcePairBinaryUniversalMachine_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (e e' : Fin m) :
    universalMachine
        (universalEncodeProgram
          (universalTableProgram rawSourcePairBinaryUniversalTable) ++
          universalEncodeWord
            (rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])))
        (3 * (n + 2))
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker])).length
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker])).get ↔
      ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  rw [universalMachine_tableProgram]
  rw [rawSourcePairBinaryUniversal_accept_iff]
  simpa only [List.ofFn_get] using
    (rawSourcePairBinaryRunState_sourceRows_accept_iff bits e e')

end

end ComputationalEncoding
end UniqueGames.KMS
