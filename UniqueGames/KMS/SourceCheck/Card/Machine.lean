import UniqueGames.KMS.Encoding.Source
import PCP.BGHSV05.Spec.Operational

/-!
# KMS: finite-control source-row cardinality machine

Section 4 first validates that every source equation contains exactly three variable incidences.
This file gives that check as a fixed finite-control tape machine, `rawSourceRowMachine`. The tape
alphabet `RawSourceRowCell` marks the `n` variable cells of a row separately from the final
right-hand-side cell, so the control (a counter of ones up to `3`) does not depend on either
source dimension.

## Main results

* `rawSourceRowMachine_run_config`: a run of the machine on a word, in closed form.
* `rawSourceRowMachine_run_tapeWord_accept_iff`: run on the encoding `rawSourceRowsTapeWord` of
  all rows, the machine accepts iff `ExecutableSourceEncoding.Raw.sourceCardValid?` holds, i.e.
  every row has exactly three variables.
* `rawSourceRowsTapeWord_length_le`: that encoding has length at most `m * (n + 2) + 1`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

/-! ## Fixed finite control and row tape alphabet -/

/-- Tape alphabet of the row-cardinality machine: a variable-incidence bit, a right-hand-side bit,
a separator between rows, the end marker after the last row, and the blank. -/
inductive RawSourceRowCell where
  | data (bit : Bool)
  | rhs (bit : Bool)
  | separator
  | endMarker
  | blank
  deriving DecidableEq

/-- Control states of the row-cardinality machine: `start`, `scan ones` while reading a row with
`ones ∈ {0,…,3}` incidences seen so far, `accept` (every row read so far has exactly three
incidences) and the absorbing `reject`. -/
inductive RawSourceRowState where
  | start
  | scan (ones : Fin 4)
  | accept
  | reject
  deriving DecidableEq, Fintype

/-- The counter increment `ones ↦ ones + 1`, or `none` when a fourth incidence would overflow. -/
def rawSourceRowIncrement (ones : Fin 4) : Option (Fin 4) :=
  if h : ones.val < 3 then some ⟨ones.val + 1, by omega⟩ else none

/-- Transition of the row-cardinality machine on one cell. A row scan counts the `true` data
cells (rejecting at a fourth) and, at the right-hand-side cell, accepts iff exactly three were
seen. From `accept`, a separator starts the next row and the end marker keeps `accept`; from
`start`, the end marker accepts (no rows) and a data cell starts the first row. Every other cell
rejects, and `reject` is absorbing. -/
def rawSourceRowNext : RawSourceRowState → RawSourceRowCell → RawSourceRowState
  | .start, .data false => .scan 0
  | .start, .data true => .scan 1
  | .start, .endMarker => .accept
  | .start, _ => .reject
  | .accept, .separator => .scan 0
  | .accept, .endMarker => .accept
  | .accept, _ => .reject
  | .reject, _ => .reject
  | .scan ones, .data false => .scan ones
  | .scan ones, .data true =>
      match rawSourceRowIncrement ones with
      | some ones' => .scan ones'
      | none => .reject
  | .scan ones, .rhs _ => if ones.val = 3 then .accept else .reject
  | .scan _, .separator => .reject
  | .scan _, .endMarker => .reject
  | .scan _, .blank => .reject

/-- The head always moves right. -/
def rawSourceRowMove : RawSourceRowState → TMDir :=
  Function.const RawSourceRowState TMDir.right

/-- The row-cardinality machine: it rewrites each cell unchanged, moves right, and updates its
state by `rawSourceRowNext`. -/
def rawSourceRowMachine : TuringMachine RawSourceRowCell RawSourceRowState :=
  { δ := fun state cell => (rawSourceRowNext state cell, cell, rawSourceRowMove state) }

/-- The tape holding the word `cells` from position `0`, blank afterwards. -/
def rawSourceRowTape (cells : List RawSourceRowCell) : ℕ → RawSourceRowCell :=
  fun i => cells.getD i .blank

theorem rawSourceRowTape_cons_succ
    (cell : RawSourceRowCell) (cells : List RawSourceRowCell) (head : ℕ) :
    rawSourceRowTape (cell :: cells) (head + 1) = rawSourceRowTape cells head := by
  simp [rawSourceRowTape, List.getD_eq_getElem?_getD]

/-- The configuration with tape `rawSourceRowTape cells`, the given head position and state. -/
def rawSourceRowConfig (cells : List RawSourceRowCell) (head : ℕ)
    (state : RawSourceRowState) : TapeConfig RawSourceRowCell RawSourceRowState :=
  { tape := rawSourceRowTape cells
    head := head
    state := state }

theorem rawSourceRowMachine_step_config
    (cells : List RawSourceRowCell) (head : ℕ) (state : RawSourceRowState) :
    TapeConfig.step rawSourceRowMachine (rawSourceRowConfig cells head state) =
      rawSourceRowConfig cells
        (TapeConfig.move head (rawSourceRowMove state))
        (rawSourceRowNext state (rawSourceRowTape cells head)) := by
  cases state <;> cases hcell : rawSourceRowTape cells head <;>
    simp [rawSourceRowConfig, rawSourceRowMachine,
      TapeConfig.step, rawSourceRowMove, rawSourceRowNext, hcell]

/-! ## Closed form of finite runs -/

/-- The state reached after `steps` steps of `rawSourceRowMachine` on the tape `cells`, starting
at `head` in `state`, computed directly by recursion on `steps`. -/
def rawSourceRowRunState (cells : List RawSourceRowCell) :
    ℕ → ℕ → RawSourceRowState → RawSourceRowState
  | 0, _, state => state
  | steps + 1, head, state =>
      rawSourceRowRunState cells steps
        (TapeConfig.move head (rawSourceRowMove state))
        (rawSourceRowNext state (rawSourceRowTape cells head))

theorem rawSourceRowMachine_run_state
    (cells : List RawSourceRowCell) (steps head : ℕ) (state : RawSourceRowState) :
    (TapeConfig.run rawSourceRowMachine steps (rawSourceRowConfig cells head state)).state =
      rawSourceRowRunState cells steps head state := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ, rawSourceRowMachine_step_config]
      simpa [rawSourceRowRunState] using
        (ih (head := TapeConfig.move head (rawSourceRowMove state))
          (state := rawSourceRowNext state (rawSourceRowTape cells head)))

theorem rawSourceRowMachine_run_config
    (cells : List RawSourceRowCell) (steps head : ℕ) (state : RawSourceRowState) :
    TapeConfig.run rawSourceRowMachine steps (rawSourceRowConfig cells head state) =
      { tape := rawSourceRowTape cells
        head := head + steps
        state := rawSourceRowRunState cells steps head state } := by
  induction steps generalizing head state with
  | zero =>
      rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ, rawSourceRowMachine_step_config]
      simpa [rawSourceRowMove, TapeConfig.move, rawSourceRowRunState,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (head := head + 1)
          (state := rawSourceRowNext state (rawSourceRowTape cells head)))

theorem rawSourceRowRunState_shift
    (cell : RawSourceRowCell) (cells : List RawSourceRowCell)
    (steps head : ℕ) (state : RawSourceRowState) :
    rawSourceRowRunState (cell :: cells) steps (head + 1) state =
      rawSourceRowRunState cells steps head state := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowRunState, rawSourceRowTape_cons_succ]
      simpa [rawSourceRowMove, TapeConfig.move] using
        (ih (head := head + 1)
          (state := rawSourceRowNext state (rawSourceRowTape cells head)))

/-- The state reached by reading `cells` left to right from `state`: a left fold of
`rawSourceRowNext`. -/
def rawSourceRowFold (state : RawSourceRowState) (cells : List RawSourceRowCell) :
    RawSourceRowState :=
  cells.foldl rawSourceRowNext state

/-- The number of `true` entries in a bit list. -/
def rawSourceRowOnes (bits : List Bool) : ℕ :=
  (bits.filter id).length

theorem rawSourceRowFold_reject (bits : List Bool) :
    rawSourceRowFold .reject (bits.map .data) = .reject := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      change rawSourceRowFold (rawSourceRowNext .reject (.data bit))
        (bits.map .data) = .reject
      rw [show rawSourceRowNext .reject (.data bit) = .reject by
        simp [rawSourceRowNext]]
      exact ih

theorem rawSourceRowFold_data
    (ones : Fin 4) (bits : List Bool) :
    rawSourceRowFold (.scan ones) (bits.map .data) =
      if h : ones.val + rawSourceRowOnes bits ≤ 3 then
        .scan ⟨ones.val + rawSourceRowOnes bits, by omega⟩
      else .reject := by
  induction bits generalizing ones with
  | nil =>
      have hone : ones.val ≤ 3 := by omega
      simp [rawSourceRowFold, rawSourceRowOnes, hone]
  | cons bit bits ih =>
      cases bit with
      | false =>
          change
            rawSourceRowFold (rawSourceRowNext (.scan ones) (.data false))
              (bits.map .data) =
              if h : ones.val + rawSourceRowOnes (false :: bits) ≤ 3 then
                .scan ⟨ones.val + rawSourceRowOnes (false :: bits), by omega⟩
              else .reject
          rw [show rawSourceRowNext (.scan ones) (.data false) = .scan ones by
            simp [rawSourceRowNext]]
          by_cases hsum : ones.val + rawSourceRowOnes bits ≤ 3
          · have htarget : ones.val + rawSourceRowOnes (false :: bits) ≤ 3 := by
              simpa [rawSourceRowOnes] using hsum
            rw [dite_eq_left htarget]
            have hi := ih (ones := ones)
            rw [dite_eq_left hsum] at hi
            exact hi.trans (by
              simp [rawSourceRowOnes])
          · have htarget : ¬ ones.val + rawSourceRowOnes (false :: bits) ≤ 3 := by
              simpa [rawSourceRowOnes] using hsum
            rw [dite_eq_right htarget]
            have hi := ih (ones := ones)
            rw [dite_eq_right hsum] at hi
            exact hi
      | true =>
          by_cases hlt : ones.val < 3
          · let next : Fin 4 := ⟨ones.val + 1, by omega⟩
            have hinc : rawSourceRowIncrement ones = some next := by
              simp [rawSourceRowIncrement, hlt, next]
            change
              rawSourceRowFold (rawSourceRowNext (.scan ones) (.data true))
                (bits.map .data) =
                if h : ones.val + rawSourceRowOnes (true :: bits) ≤ 3 then
                  .scan ⟨ones.val + rawSourceRowOnes (true :: bits), by omega⟩
                else .reject
            rw [show rawSourceRowNext (.scan ones) (.data true) = .scan next by
              simp [rawSourceRowNext, hinc]]
            have hcount : rawSourceRowOnes (true :: bits) = rawSourceRowOnes bits + 1 := by
              simp [rawSourceRowOnes]
            by_cases hsum : ones.val + (rawSourceRowOnes bits + 1) ≤ 3
            · have htarget : ones.val + rawSourceRowOnes (true :: bits) ≤ 3 := by
                rw [hcount]
                exact hsum
              rw [dite_eq_left htarget]
              have hnextsum : next.val + rawSourceRowOnes bits ≤ 3 := by
                dsimp [next]
                omega
              have hi := ih (ones := next)
              rw [dite_eq_left hnextsum] at hi
              exact hi.trans (by
                simp [rawSourceRowOnes, next]
                omega)
            · have htarget : ¬ ones.val + rawSourceRowOnes (true :: bits) ≤ 3 := by
                rw [hcount]
                exact hsum
              rw [dite_eq_right htarget]
              have hnextsum : ¬ next.val + rawSourceRowOnes bits ≤ 3 := by
                dsimp [next]
                omega
              have hi := ih (ones := next)
              rw [dite_eq_right hnextsum] at hi
              exact hi
          · have hinc : rawSourceRowIncrement ones = none := by
              simp [rawSourceRowIncrement, hlt]
            change
              rawSourceRowFold (rawSourceRowNext (.scan ones) (.data true))
                (bits.map .data) =
                if h : ones.val + rawSourceRowOnes (true :: bits) ≤ 3 then
                  .scan ⟨ones.val + rawSourceRowOnes (true :: bits), by omega⟩
                else .reject
            rw [show rawSourceRowNext (.scan ones) (.data true) = .reject by
              simp [rawSourceRowNext, hinc]]
            rw [rawSourceRowFold_reject]
            have hcount : rawSourceRowOnes (true :: bits) = rawSourceRowOnes bits + 1 := by
              simp [rawSourceRowOnes]
            have htarget : ¬ ones.val + rawSourceRowOnes (true :: bits) ≤ 3 := by
              rw [hcount]
              omega
            rw [dite_eq_right htarget]

theorem rawSourceRowFold_data_rhs_accept_iff
    (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold (.scan 0) (bits.map .data ++ [.rhs rhs]) = .accept ↔
      rawSourceRowOnes bits = 3 := by
  rw [rawSourceRowFold, List.foldl_append]
  change rawSourceRowNext
      (rawSourceRowFold (.scan 0) (bits.map .data)) (.rhs rhs) = .accept ↔
    rawSourceRowOnes bits = 3
  rw [rawSourceRowFold_data]
  by_cases hcount : rawSourceRowOnes bits ≤ 3
  · have hcount' : (0 : Fin 4).val + rawSourceRowOnes bits ≤ 3 := by
      simpa using hcount
    rw [dite_eq_left hcount']
    simp [rawSourceRowNext]
  · have hcount' : ¬ (0 : Fin 4).val + rawSourceRowOnes bits ≤ 3 := by
      simpa using hcount
    rw [dite_eq_right hcount']
    constructor
    · intro h
      cases h
    · intro h
      omega

theorem rawSourceRowOnes_map_filter {α : Type*} (values : List α) (p : α → Bool) :
    rawSourceRowOnes (values.map p) = (values.filter p).length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      have ih' :
          (List.filter id (List.map p values)).length =
            (List.filter p values).length := by
        simpa [rawSourceRowOnes] using ih
      change
        (List.filter id (p value :: List.map p values)).length =
          (List.filter p (value :: values)).length
      cases hp : p value with
      | false => simp [hp, ih']
      | true => simp [hp, ih']

theorem rawSourceRowRunState_length_eq_fold
    (cells : List RawSourceRowCell) (state : RawSourceRowState) :
    rawSourceRowRunState cells cells.length 0 state = rawSourceRowFold state cells := by
  induction cells generalizing state with
  | nil => rfl
  | cons cell cells ih =>
      simp only [List.length_cons, rawSourceRowRunState, rawSourceRowFold, List.foldl]
      have hcell : rawSourceRowTape (cell :: cells) 0 = cell := by
        simp [rawSourceRowTape]
      rw [hcell]
      simpa [rawSourceRowMove, TapeConfig.move, rawSourceRowFold] using
        (rawSourceRowRunState_shift cell cells cells.length 0
            (rawSourceRowNext state cell)).trans
          (ih (state := rawSourceRowNext state cell))

/-! ## The row-major source input segment for this machine -/

/-- The tape word of source row `e`: its `n` incidence bits as data cells, followed by its
right-hand-side bit. -/
def rawSourceRowWord {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    List RawSourceRowCell :=
    (ExecutableSourceEncoding.Raw.finList n).map
      (fun i => .data (ExecutableSourceEncoding.Raw.sourceVarBit bits e i)) ++
    [.rhs (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e)]

/-- Reading the word of row `e` from `scan 0` accepts iff the row has exactly three variables. -/
theorem rawSourceRowWord_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowFold (.scan 0) (rawSourceRowWord bits e) = .accept ↔
      ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3 := by
  simpa [rawSourceRowWord, Function.comp_def, rawSourceRowOnes_map_filter,
    ExecutableSourceEncoding.Raw.sourceRowVarCount] using
    (rawSourceRowFold_data_rhs_accept_iff
      ((ExecutableSourceEncoding.Raw.finList n).map
        (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e))

theorem rawSourceRowFold_reject_all (cells : List RawSourceRowCell) :
    rawSourceRowFold .reject cells = .reject := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
      change rawSourceRowFold (rawSourceRowNext .reject cell) cells = .reject
      rw [show rawSourceRowNext .reject cell = .reject by
        simp [rawSourceRowNext]]
      exact ih

theorem rawSourceRowFold_data_rhs_exact
    (initial : Fin 4) (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold (.scan initial)
        (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) =
      if initial.val + rawSourceRowOnes bits ≤ 3 then
        if initial.val + rawSourceRowOnes bits = 3 then .accept else .reject
      else .reject := by
  change (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]).foldl
      rawSourceRowNext (.scan initial) =
    if initial.val + rawSourceRowOnes bits ≤ 3 then
      if initial.val + rawSourceRowOnes bits = 3 then .accept else .reject
    else .reject
  rw [List.foldl_append]
  change rawSourceRowNext
      (rawSourceRowFold (.scan initial) (bits.map RawSourceRowCell.data))
      (.rhs rhs) =
    if initial.val + rawSourceRowOnes bits ≤ 3 then
      if initial.val + rawSourceRowOnes bits = 3 then .accept else .reject
    else .reject
  rw [rawSourceRowFold_data]
  split <;> simp_all [rawSourceRowNext]

theorem rawSourceRowFold_data_rhs_accept_iff_of_scan
    (initial : Fin 4) (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold (.scan initial)
        (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) = .accept ↔
      initial.val + rawSourceRowOnes bits = 3 := by
  rw [rawSourceRowFold_data_rhs_exact]
  split <;> simp_all ; omega

theorem rawSourceRowFold_data_rhs_accept_or_reject
    (initial : Fin 4) (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold (.scan initial)
        (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) = .accept ∨
      rawSourceRowFold (.scan initial)
          (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) = .reject := by
  rw [rawSourceRowFold_data_rhs_exact]
  split <;> simp_all ; omega

theorem rawSourceRowFold_start_data_rhs_accept_iff
    (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold .start
        (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) = .accept ↔
      rawSourceRowOnes bits = 3 := by
  induction bits with
  | nil =>
      simp [rawSourceRowFold, rawSourceRowNext, rawSourceRowOnes]
  | cons bit bits _ =>
      cases bit with
      | false =>
          change rawSourceRowFold (rawSourceRowNext .start (.data false))
              (bits.map RawSourceRowCell.data ++ [.rhs rhs]) = .accept ↔
            rawSourceRowOnes (false :: bits) = 3
          rw [show rawSourceRowNext .start (.data false) = .scan 0 by
            simp [rawSourceRowNext]]
          simpa [rawSourceRowOnes] using
            (rawSourceRowFold_data_rhs_accept_iff (bits := bits) (rhs := rhs))
      | true =>
          change rawSourceRowFold (rawSourceRowNext .start (.data true))
              (bits.map RawSourceRowCell.data ++ [.rhs rhs]) = .accept ↔
            rawSourceRowOnes (true :: bits) = 3
          rw [show rawSourceRowNext .start (.data true) = .scan 1 by
            simp [rawSourceRowNext]]
          have hones : rawSourceRowOnes (true :: bits) =
              rawSourceRowOnes bits + 1 := by
            simp [rawSourceRowOnes]
          constructor
          · intro h
            have hcount :=
              (rawSourceRowFold_data_rhs_accept_iff_of_scan
                (1 : Fin 4) bits rhs).1 h
            exact calc
              rawSourceRowOnes (true :: bits) = rawSourceRowOnes bits + 1 := hones
              _ = 1 + rawSourceRowOnes bits := by omega
              _ = 3 := hcount
          · intro h
            apply (rawSourceRowFold_data_rhs_accept_iff_of_scan
              (1 : Fin 4) bits rhs).2
            exact calc
              1 + rawSourceRowOnes bits = rawSourceRowOnes bits + 1 := by omega
              _ = rawSourceRowOnes (true :: bits) := hones.symm
              _ = 3 := h

theorem rawSourceRowFold_start_data_rhs_exact
    (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold .start
        (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) =
      if rawSourceRowOnes bits ≤ 3 then
        if rawSourceRowOnes bits = 3 then .accept else .reject
      else .reject := by
  induction bits with
  | nil =>
      simp [rawSourceRowFold, rawSourceRowNext, rawSourceRowOnes]
  | cons bit bits _ =>
      cases bit with
      | false =>
          change rawSourceRowFold (rawSourceRowNext .start (.data false))
              (bits.map RawSourceRowCell.data ++ [.rhs rhs]) =
            if rawSourceRowOnes (false :: bits) ≤ 3 then
              if rawSourceRowOnes (false :: bits) = 3 then .accept else .reject
            else .reject
          rw [show rawSourceRowNext .start (.data false) = .scan 0 by
            simp [rawSourceRowNext]]
          rw [rawSourceRowFold_data_rhs_exact]
          simp [rawSourceRowOnes]
      | true =>
          change rawSourceRowFold (rawSourceRowNext .start (.data true))
              (bits.map RawSourceRowCell.data ++ [.rhs rhs]) =
            if rawSourceRowOnes (true :: bits) ≤ 3 then
              if rawSourceRowOnes (true :: bits) = 3 then .accept else .reject
            else .reject
          rw [show rawSourceRowNext .start (.data true) = .scan 1 by
            simp [rawSourceRowNext]]
          rw [rawSourceRowFold_data_rhs_exact]
          simp [rawSourceRowOnes, Nat.add_comm]

theorem rawSourceRowFold_start_data_rhs_accept_or_reject
    (bits : List Bool) (rhs : Bool) :
    rawSourceRowFold .start
        (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) = .accept ∨
      rawSourceRowFold .start
          (bits.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) = .reject := by
  rw [rawSourceRowFold_start_data_rhs_exact]
  split <;> simp_all ; omega

/-! ## One-tape layout of all rows -/

/-- The tape word of the rows `rows` that follow an earlier row: each is preceded by a separator,
and the end marker closes the word. -/
def rawSourceRowsContinuation {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    List (Fin m) → List RawSourceRowCell
  | [] => [.endMarker]
  | e :: rows =>
      .separator :: rawSourceRowWord bits e ++ rawSourceRowsContinuation bits rows

/-- The tape word of the rows `rows`: row words separated by separators, closed by the end marker
(just the end marker for no rows). -/
def rawSourceRowsTapeWordFromRows {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    List (Fin m) → List RawSourceRowCell
  | [] => [.endMarker]
  | e :: rows => rawSourceRowWord bits e ++ rawSourceRowsContinuation bits rows

/-- The tape word of the whole source table: all `m` rows in order. -/
def rawSourceRowsTapeWord {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    List RawSourceRowCell :=
  rawSourceRowsTapeWordFromRows bits (ExecutableSourceEncoding.Raw.finList m)

theorem rawSourceRowFold_word_accept_or_reject {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowFold (.scan 0) (rawSourceRowWord bits e) = .accept ∨
      rawSourceRowFold (.scan 0) (rawSourceRowWord bits e) = .reject := by
  simpa [rawSourceRowWord, Function.comp_def] using
    (rawSourceRowFold_data_rhs_accept_or_reject
      (0 : Fin 4)
      ((ExecutableSourceEncoding.Raw.finList n).map
        (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e))

theorem rawSourceRowFold_start_word_accept_or_reject {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowFold .start (rawSourceRowWord bits e) = .accept ∨
      rawSourceRowFold .start (rawSourceRowWord bits e) = .reject := by
  simpa [rawSourceRowWord, Function.comp_def] using
    (rawSourceRowFold_start_data_rhs_accept_or_reject
      ((ExecutableSourceEncoding.Raw.finList n).map
        (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e))

theorem rawSourceRowFold_start_word_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowFold .start (rawSourceRowWord bits e) = .accept ↔
      ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3 := by
  simpa [rawSourceRowWord, Function.comp_def, rawSourceRowOnes_map_filter,
    ExecutableSourceEncoding.Raw.sourceRowVarCount] using
    (rawSourceRowFold_start_data_rhs_accept_iff
      ((ExecutableSourceEncoding.Raw.finList n).map
        (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e))

theorem rawSourceRowsFold_continuation_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) :
    rawSourceRowFold .accept (rawSourceRowsContinuation bits rows) = .accept ↔
      ∀ e, e ∈ rows →
        ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3 := by
  induction rows with
  | nil =>
      constructor
      · intro _ e he
        cases he
      · intro _
        simp [rawSourceRowsContinuation, rawSourceRowFold, rawSourceRowNext]
  | cons e rows ih =>
      let row := rawSourceRowWord bits e
      have hrowcases :
          rawSourceRowFold (.scan 0) row = .accept ∨
            rawSourceRowFold (.scan 0) row = .reject := by
        dsimp [row]
        exact rawSourceRowFold_word_accept_or_reject bits e
      by_cases hcount : ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3
      · have hrow : rawSourceRowFold (.scan 0) row = .accept := by
          dsimp [row]
          exact (rawSourceRowWord_accept_iff bits e).2 hcount
        simp only [rawSourceRowsContinuation]
        simp only [List.mem_cons]
        change
          rawSourceRowFold .accept
              (.separator :: row ++ rawSourceRowsContinuation bits rows) = .accept ↔
            ∀ e', e' = e ∨ e' ∈ rows →
              ExecutableSourceEncoding.Raw.sourceRowVarCount bits e' = 3
        have hstep :
            rawSourceRowFold .accept
                (.separator :: row ++ rawSourceRowsContinuation bits rows) =
              rawSourceRowFold (rawSourceRowFold (.scan 0) row)
                (rawSourceRowsContinuation bits rows) := by
          simp [rawSourceRowFold, rawSourceRowNext, List.foldl_append]
        rw [hstep, hrow, ih]
        simp [hcount]
      · have hrow : rawSourceRowFold (.scan 0) row = .reject := by
          rcases hrowcases with h | h
          · exact False.elim (hcount ((rawSourceRowWord_accept_iff bits e).1
              (by simpa [row] using h)))
          · exact h
        simp only [rawSourceRowsContinuation]
        simp only [List.mem_cons]
        change
          rawSourceRowFold .accept
              (.separator :: row ++ rawSourceRowsContinuation bits rows) = .accept ↔
            ∀ e', e' = e ∨ e' ∈ rows →
              ExecutableSourceEncoding.Raw.sourceRowVarCount bits e' = 3
        have hstep :
            rawSourceRowFold .accept
                (.separator :: row ++ rawSourceRowsContinuation bits rows) =
              rawSourceRowFold (rawSourceRowFold (.scan 0) row)
                (rawSourceRowsContinuation bits rows) := by
          simp [rawSourceRowFold, rawSourceRowNext, List.foldl_append]
        rw [hstep, hrow, rawSourceRowFold_reject_all]
        constructor
        · intro h
          cases h
        · intro h
          exfalso
          apply hcount
          apply h e
          exact Or.inl rfl

theorem rawSourceRowsFold_tapeWordFromRows_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) :
    rawSourceRowFold .start (rawSourceRowsTapeWordFromRows bits rows) = .accept ↔
      ∀ e, e ∈ rows →
        ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3 := by
  induction rows with
  | nil =>
      constructor
      · intro _ e he
        cases he
      · intro _
        simp [rawSourceRowsTapeWordFromRows, rawSourceRowFold, rawSourceRowNext]
  | cons e rows ih =>
      let row := rawSourceRowWord bits e
      have hrowcases :
          rawSourceRowFold .start row = .accept ∨
            rawSourceRowFold .start row = .reject := by
        dsimp [row]
        exact rawSourceRowFold_start_word_accept_or_reject bits e
      by_cases hcount : ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3
      · have hrow : rawSourceRowFold .start row = .accept := by
          dsimp [row]
          exact (rawSourceRowFold_start_word_accept_iff bits e).2 hcount
        simp only [rawSourceRowsTapeWordFromRows]
        simp only [List.mem_cons]
        change
          rawSourceRowFold .start
              (row ++ rawSourceRowsContinuation bits rows) = .accept ↔
            ∀ e', e' = e ∨ e' ∈ rows →
              ExecutableSourceEncoding.Raw.sourceRowVarCount bits e' = 3
        have hstep :
            rawSourceRowFold .start (row ++ rawSourceRowsContinuation bits rows) =
              rawSourceRowFold (rawSourceRowFold .start row)
                (rawSourceRowsContinuation bits rows) := by
          simp [rawSourceRowFold, List.foldl_append]
        rw [hstep, hrow, rawSourceRowsFold_continuation_iff]
        simp [hcount]
      · have hrow : rawSourceRowFold .start row = .reject := by
          rcases hrowcases with h | h
          · exact False.elim (hcount ((rawSourceRowFold_start_word_accept_iff bits e).1
              (by simpa [row] using h)))
          · exact h
        simp only [rawSourceRowsTapeWordFromRows]
        simp only [List.mem_cons]
        change
          rawSourceRowFold .start
              (row ++ rawSourceRowsContinuation bits rows) = .accept ↔
            ∀ e', e' = e ∨ e' ∈ rows →
              ExecutableSourceEncoding.Raw.sourceRowVarCount bits e' = 3
        have hstep :
            rawSourceRowFold .start (row ++ rawSourceRowsContinuation bits rows) =
              rawSourceRowFold (rawSourceRowFold .start row)
                (rawSourceRowsContinuation bits rows) := by
          simp [rawSourceRowFold, List.foldl_append]
        rw [hstep, hrow, rawSourceRowFold_reject_all]
        constructor
        · intro h
          cases h
        · intro h
          exfalso
          apply hcount
          apply h e
          exact Or.inl rfl

/-- Reading the whole-table word from `start` accepts iff every row has exactly three variables. -/
theorem rawSourceRowsFold_tapeWord_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceRowFold .start (rawSourceRowsTapeWord bits) = .accept ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  change rawSourceRowFold .start
      (rawSourceRowsTapeWordFromRows bits
        (ExecutableSourceEncoding.Raw.finList m)) = .accept ↔ _
  rw [rawSourceRowsFold_tapeWordFromRows_iff]
  unfold ExecutableSourceEncoding.Raw.sourceCardValid?
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    have hcount := h e (ExecutableSourceEncoding.Raw.finList_mem m e)
    simpa using hcount
  · intro h e he
    have hcount := (List.all_eq_true.mp h) e he
    simpa using hcount

/-- Run for as many steps as the whole-table word is long, starting at position `0` in state
`start`, `rawSourceRowMachine` ends in `accept` iff `sourceCardValid?` holds. -/
theorem rawSourceRowMachine_run_tapeWord_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (TapeConfig.run rawSourceRowMachine (rawSourceRowsTapeWord bits).length
      (rawSourceRowConfig (rawSourceRowsTapeWord bits) 0 (.start))).state = .accept ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [rawSourceRowMachine_run_config, rawSourceRowRunState_length_eq_fold,
    rawSourceRowsFold_tapeWord_iff]

/-- Whether `rawSourceRowMachine`, run on the whole-table word as in
`rawSourceRowMachine_run_tapeWord_accept_iff`, ends in `accept`. -/
def rawSourceRowsCardMachineValid? {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) : Bool :=
  decide ((TapeConfig.run rawSourceRowMachine (rawSourceRowsTapeWord bits).length
    (rawSourceRowConfig (rawSourceRowsTapeWord bits) 0 (.start))).state = .accept)

/-- The one-tape machine check agrees with the row-cardinality check `sourceCardValid?`. -/
theorem rawSourceRowsCardMachineValid?_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceRowsCardMachineValid? bits = true ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [show rawSourceRowsCardMachineValid? bits = true ↔
      (TapeConfig.run rawSourceRowMachine (rawSourceRowsTapeWord bits).length
        (rawSourceRowConfig (rawSourceRowsTapeWord bits) 0 (.start))).state = .accept by
    simp [rawSourceRowsCardMachineValid?]]
  exact rawSourceRowMachine_run_tapeWord_accept_iff bits

theorem rawSourceRowMachine_run_word_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    (TapeConfig.run rawSourceRowMachine (rawSourceRowWord bits e).length
      (rawSourceRowConfig (rawSourceRowWord bits e) 0 (.scan 0))).state = .accept ↔
      ExecutableSourceEncoding.Raw.sourceRowVarCount bits e = 3 := by
  rw [rawSourceRowMachine_run_state, rawSourceRowRunState_length_eq_fold]
  exact rawSourceRowWord_accept_iff bits e

theorem rawSourceRowMachine_all_rows_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (∀ e : Fin m,
      (TapeConfig.run rawSourceRowMachine (rawSourceRowWord bits e).length
        (rawSourceRowConfig (rawSourceRowWord bits e) 0 (.scan 0))).state = .accept) ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  unfold ExecutableSourceEncoding.Raw.sourceCardValid?
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    have hcount := (rawSourceRowMachine_run_word_accept_iff bits e).1 (h e)
    simpa using hcount
  · intro h e
    apply (rawSourceRowMachine_run_word_accept_iff bits e).2
    have hcount := (List.all_eq_true.mp h) e
      (ExecutableSourceEncoding.Raw.finList_mem m e)
    simpa using hcount

/-- Whether `rawSourceRowMachine`, run separately on the word of each row from `scan 0`, accepts
every row. -/
def rawSourceCardMachineValid? {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) : Bool :=
  decide (∀ e : Fin m,
    (TapeConfig.run rawSourceRowMachine (rawSourceRowWord bits e).length
      (rawSourceRowConfig (rawSourceRowWord bits e) 0 (.scan 0))).state = .accept)

/-- The row-by-row machine check agrees with the row-cardinality check `sourceCardValid?`. -/
theorem rawSourceCardMachineValid?_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceCardMachineValid? bits = true ↔
      ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
  rw [show rawSourceCardMachineValid? bits = true ↔
      (∀ e : Fin m,
        (TapeConfig.run rawSourceRowMachine (rawSourceRowWord bits e).length
          (rawSourceRowConfig (rawSourceRowWord bits e) 0 (.scan 0))).state = .accept) by
    simp [rawSourceCardMachineValid?]]
  exact rawSourceRowMachine_all_rows_accept_iff bits

theorem rawFinList_length (n : ℕ) :
    (ExecutableSourceEncoding.Raw.finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ExecutableSourceEncoding.Raw.finList, List.length_cons,
        List.length_map, ih]

theorem rawSourceRowWord_length {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    (rawSourceRowWord bits e).length = n + 1 := by
  simp [rawSourceRowWord, rawFinList_length]

theorem rawSourceRowsContinuation_length_le {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) :
    (rawSourceRowsContinuation bits rows).length ≤ rows.length * (n + 2) + 1 := by
  induction rows with
  | nil => simp [rawSourceRowsContinuation]
  | cons e rows ih =>
      calc
        (rawSourceRowsContinuation bits (e :: rows)).length =
            1 + (rawSourceRowWord bits e).length +
              (rawSourceRowsContinuation bits rows).length := by
          simp [rawSourceRowsContinuation, List.length_append, Nat.add_assoc,
            Nat.add_comm]
        _ = 1 + (n + 1) + (rawSourceRowsContinuation bits rows).length := by
          rw [rawSourceRowWord_length]
        _ ≤ 1 + (n + 1) + (rows.length * (n + 2) + 1) := by
          exact Nat.add_le_add_left ih _
        _ = (rows.length + 1) * (n + 2) + 1 := by ring

theorem rawSourceRowsTapeWordFromRows_length_le {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) :
    (rawSourceRowsTapeWordFromRows bits rows).length ≤ rows.length * (n + 2) + 1 := by
  induction rows with
  | nil => simp [rawSourceRowsTapeWordFromRows]
  | cons e rows ih =>
      have hcontinuation := rawSourceRowsContinuation_length_le bits rows
      calc
        (rawSourceRowsTapeWordFromRows bits (e :: rows)).length =
            (rawSourceRowWord bits e).length +
              (rawSourceRowsContinuation bits rows).length := by
          simp [rawSourceRowsTapeWordFromRows, List.length_append]
        _ = (n + 1) + (rawSourceRowsContinuation bits rows).length := by
          rw [rawSourceRowWord_length]
        _ ≤ (n + 1) + (rows.length * (n + 2) + 1) := by
          exact Nat.add_le_add_left hcontinuation _
        _ ≤ (rows.length + 1) * (n + 2) + 1 := by
          rw [show (n + 1) + (rows.length * (n + 2) + 1) =
            (rows.length + 1) * (n + 2) by ring]
          omega

/-- The whole-table word has length at most `m * (n + 2) + 1`. -/
theorem rawSourceRowsTapeWord_length_le {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (rawSourceRowsTapeWord bits).length ≤ m * (n + 2) + 1 := by
  change (rawSourceRowsTapeWordFromRows bits
      (ExecutableSourceEncoding.Raw.finList m)).length ≤ m * (n + 2) + 1
  simpa [rawFinList_length] using
    (rawSourceRowsTapeWordFromRows_length_le bits
      (ExecutableSourceEncoding.Raw.finList m))

end ComputationalEncoding
end UniqueGames.KMS
