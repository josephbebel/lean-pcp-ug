import UniqueGames.KMS.SourceCheck.Thinness.Machine

/-!
# Row lookup machine for the thinness check

A finite-control two-head machine (`RawSourceRowLookupState`, `rawSourceRowLookupAction`) that
reads a unary row index on its left tape and the binary-coded rows of a raw source tape on its
right tape, skipping one row per unary mark and then accepting at the addressed row.  The file
gives its universal-table form (`rawSourceRowLookupUniversalTable`), the run-state calculus
(`rawSourceRowLookupRunState_add`, `_shift_right_cells`, `_data`), the row-skipping step count
`3 * (rows.length * (n + 2)) + 1`, and the resulting run theorem
`rawSourceRowLookupUniversalRun_target`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- Control states of the row lookup: `check` reads the left tape and starts a cell, `second` and
`third` carry the bits read so far of the current three-bit cell; `accept` and `reject` are
absorbing. -/
inductive RawSourceRowLookupState where
  | check
  | second (firstBit : Bool)
  | third (prefixBits : Fin 4)
  | accept
  | reject
  deriving DecidableEq

/-- An injective code of `RawSourceRowLookupState` into a finite sum type, used for `Fintype`. -/
def rawSourceRowLookupStateCode : RawSourceRowLookupState →
    Unit ⊕ (Bool ⊕ (Fin 4 ⊕ (Unit ⊕ Unit)))
  | .check => Sum.inl ()
  | .second bit => Sum.inr (Sum.inl bit)
  | .third prefixBits => Sum.inr (Sum.inr (Sum.inl prefixBits))
  | .accept => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
  | .reject => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))

instance : Fintype RawSourceRowLookupState :=
  Fintype.ofInjective rawSourceRowLookupStateCode (by
    intro left right h
    cases left <;> cases right <;> simp_all [rawSourceRowLookupStateCode])

/-- The transition function of the row lookup, giving the next state and the two head moves. In
`check`, a `0` on the left tape accepts and a `1` starts reading a cell on the right tape. A
completed data or right-hand-side cell returns to `check`; a separator also advances the left head
by one unary mark; any other cell rejects. Neither tape is written. -/
def rawSourceRowLookupAction (state : RawSourceRowLookupState) (left right : Bool) :
    RawSourceRowLookupState × (TMDir × TMDir) :=
  match state with
  | .check =>
      if left then (.second right, (.stay, .right))
      else (.accept, (.stay, .stay))
  | .second firstBit =>
      (.third (rawSourceRowBinaryPrefix firstBit right), (.stay, .right))
  | .third prefixBits =>
      match rawSourceRowCellOfCode (rawSourceRowBinaryCode prefixBits right) with
      | some (.data _) => (.check, (.stay, .right))
      | some (.rhs _) => (.check, (.stay, .right))
      | some .separator => (.check, (.right, .right))
      | _ => (.reject, (.stay, .stay))
  | .accept => (.accept, (.stay, .stay))
  | .reject => (.reject, (.stay, .stay))

/-- A configuration of the row lookup: the two head positions and the control state. -/
structure RawSourceRowLookupRunConfig where
  leftHead : ℕ
  rightHead : ℕ
  state : RawSourceRowLookupState

/-- The row-lookup configuration after `steps` steps, with `left` loaded on the left tape and
`right` on the binary right tape. -/
def rawSourceRowLookupRunState (left right : List Bool) :
    ℕ → RawSourceRowLookupRunConfig → RawSourceRowLookupRunConfig
  | 0, config => config
  | steps + 1, config =>
      let action := rawSourceRowLookupAction config.state
        (universalLoadTape left config.leftHead)
        (rawSourceRowBinaryTape right config.rightHead)
      rawSourceRowLookupRunState left right steps
        { leftHead := universalMove config.leftHead action.2.1
          rightHead := universalMove config.rightHead action.2.2
          state := action.1 }

theorem universalLoadTape_cons_succ
    (bit : Bool) (bits : List Bool) (head : ℕ) :
    universalLoadTape (bit :: bits) (head + 1) = universalLoadTape bits head := by
  simp [universalLoadTape, List.getD_eq_getElem?_getD]

theorem rawSourceRowLookupAction_left_move_right_or_stay
    (state : RawSourceRowLookupState) (left right : Bool) :
    (rawSourceRowLookupAction state left right).2.1 = .right ∨
      (rawSourceRowLookupAction state left right).2.1 = .stay := by
  cases state with
  | check => by_cases h : left <;> simp [rawSourceRowLookupAction, h]
  | second firstBit => simp [rawSourceRowLookupAction]
  | third prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceRowLookupAction, hcell]
      | some cell => cases cell <;> simp [rawSourceRowLookupAction, hcell]
  | accept => simp [rawSourceRowLookupAction]
  | reject => simp [rawSourceRowLookupAction]

theorem rawSourceRowLookupAction_right_move_right_or_stay
    (state : RawSourceRowLookupState) (left right : Bool) :
    (rawSourceRowLookupAction state left right).2.2 = .right ∨
      (rawSourceRowLookupAction state left right).2.2 = .stay := by
  cases state with
  | check => by_cases h : left <;> simp [rawSourceRowLookupAction, h]
  | second firstBit => simp [rawSourceRowLookupAction]
  | third prefixBits =>
      cases hcell : rawSourceRowCellOfCode
          (rawSourceRowBinaryCode prefixBits right) with
      | none => simp [rawSourceRowLookupAction, hcell]
      | some cell => cases cell <;> simp [rawSourceRowLookupAction, hcell]
  | accept => simp [rawSourceRowLookupAction]
  | reject => simp [rawSourceRowLookupAction]

/-- Shifts the left head of a row-lookup configuration by one cell. -/
def rawSourceRowLookupShiftLeft (config : RawSourceRowLookupRunConfig) :
    RawSourceRowLookupRunConfig :=
  { leftHead := config.leftHead + 1
    rightHead := config.rightHead
    state := config.state }

/-- Shifts the right head of a row-lookup configuration by one cell (three bits). -/
def rawSourceRowLookupShiftRight (config : RawSourceRowLookupRunConfig) :
    RawSourceRowLookupRunConfig :=
  { leftHead := config.leftHead
    rightHead := config.rightHead + 3
    state := config.state }

/-- Shifts the right head of a row-lookup configuration by `cells`, three bits per cell. -/
def rawSourceRowLookupShiftRightCells (cells : List RawSourceRowCell)
    (config : RawSourceRowLookupRunConfig) : RawSourceRowLookupRunConfig :=
  { leftHead := config.leftHead
    rightHead := config.rightHead + 3 * cells.length
    state := config.state }

theorem rawSourceRowLookupRunState_shift_left
    (bit : Bool) (left right : List Bool) (steps leftHead rightHead : ℕ)
    (state : RawSourceRowLookupState) :
    rawSourceRowLookupRunState (bit :: left) right steps
        { leftHead := leftHead + 1, rightHead := rightHead, state := state } =
      rawSourceRowLookupShiftLeft
        (rawSourceRowLookupRunState left right steps
          { leftHead := leftHead, rightHead := rightHead, state := state }) := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowLookupRunState]
      have hleft :
          universalLoadTape (bit :: left) (leftHead + 1) =
            universalLoadTape left leftHead :=
        universalLoadTape_cons_succ bit left leftHead
      rw [hleft]
      let action := rawSourceRowLookupAction state
        (universalLoadTape left leftHead)
        (rawSourceRowBinaryTape right rightHead)
      have hmove := rawSourceRowLookupAction_left_move_right_or_stay
        state (universalLoadTape left leftHead) (rawSourceRowBinaryTape right rightHead)
      rcases hmove with hmove | hmove
      · rw [show universalMove (leftHead + 1) action.2.1 =
          universalMove leftHead action.2.1 + 1 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceRowLookupShiftLeft, action, hmove, Nat.add_assoc] using
          (ih (leftHead := universalMove leftHead action.2.1)
            (rightHead := universalMove rightHead action.2.2) (state := action.1))
      · rw [show universalMove (leftHead + 1) action.2.1 =
          universalMove leftHead action.2.1 + 1 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceRowLookupShiftLeft, action, hmove, Nat.add_assoc] using
          (ih (leftHead := universalMove leftHead action.2.1)
            (rightHead := universalMove rightHead action.2.2) (state := action.1))

theorem rawSourceRowLookupRunState_shift_right_cell
    (cell : RawSourceRowCell) (left right : List Bool) (steps leftHead rightHead : ℕ)
    (state : RawSourceRowLookupState) :
    rawSourceRowLookupRunState left (rawSourceRowCellBits cell ++ right) steps
        { leftHead := leftHead, rightHead := rightHead + 3, state := state } =
      rawSourceRowLookupShiftRight
        (rawSourceRowLookupRunState left right steps
          { leftHead := leftHead, rightHead := rightHead, state := state }) := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowLookupRunState]
      have hright :
          rawSourceRowBinaryTape (rawSourceRowCellBits cell ++ right) (rightHead + 3) =
            rawSourceRowBinaryTape right rightHead :=
        rawSourceRowBinaryTape_cellBits_shift cell right rightHead
      rw [hright]
      let action := rawSourceRowLookupAction state
        (universalLoadTape left leftHead)
        (rawSourceRowBinaryTape right rightHead)
      have hmove := rawSourceRowLookupAction_right_move_right_or_stay
        state (universalLoadTape left leftHead) (rawSourceRowBinaryTape right rightHead)
      rcases hmove with hmove | hmove
      · rw [show universalMove (rightHead + 3) action.2.2 =
          universalMove rightHead action.2.2 + 3 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceRowLookupShiftRight, action, hmove, Nat.add_assoc] using
          (ih (leftHead := universalMove leftHead action.2.1)
            (rightHead := universalMove rightHead action.2.2) (state := action.1))
      · rw [show universalMove (rightHead + 3) action.2.2 =
          universalMove rightHead action.2.2 + 3 by
            simp [action, hmove, universalMove]]
        simpa [rawSourceRowLookupShiftRight, action, hmove, Nat.add_assoc] using
          (ih (leftHead := universalMove leftHead action.2.1)
            (rightHead := universalMove rightHead action.2.2) (state := action.1))

/-- The row lookup as a universal-machine table, with states `RawSourceRowLookupState` enumerated
by `Fintype.equivFin`, start state `check` and accepting state `accept`. -/
noncomputable def rawSourceRowLookupUniversalTable : UniversalMachineTable :=
  let e := Fintype.equivFin RawSourceRowLookupState
  { stateCount := Fintype.card RawSourceRowLookupState
    startState := e .check
    acceptState := e .accept
    transition := fun state left right =>
      let action := rawSourceRowLookupAction (e.symm state) left right
      { nextState := e action.1
        writeLeft := left
        writeRight := right
        moveLeft := action.2.1
        moveRight := action.2.2 } }

/-- The configuration of `rawSourceRowLookupUniversalTable` with given tapes, heads and state. -/
noncomputable def rawSourceRowLookupUniversalConfig
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourceRowLookupState) :
    UniversalTableConfig rawSourceRowLookupUniversalTable :=
  let e := Fintype.equivFin RawSourceRowLookupState
  { leftTape := left
    rightTape := right
    leftHead := leftHead
    rightHead := rightHead
    state := e state }

theorem rawSourceRowLookupUniversalStep
    (left right : ℕ → Bool) (leftHead rightHead : ℕ)
    (state : RawSourceRowLookupState) :
    universalTableStep
        (rawSourceRowLookupUniversalConfig left right leftHead rightHead state) =
      rawSourceRowLookupUniversalConfig left right
        (universalMove leftHead
          (rawSourceRowLookupAction state (left leftHead) (right rightHead)).2.1)
        (universalMove rightHead
          (rawSourceRowLookupAction state (left leftHead) (right rightHead)).2.2)
        (rawSourceRowLookupAction state (left leftHead) (right rightHead)).1 := by
  simp only [universalTableStep, rawSourceRowLookupUniversalConfig,
    rawSourceRowLookupUniversalTable, 
    universalMove]
  simp only [Equiv.symm_apply_apply, Function.update_eq_self]

theorem rawSourceRowLookupUniversalRun
    (steps : ℕ) (left right : List Bool) (config : RawSourceRowLookupRunConfig) :
    universalTableRun rawSourceRowLookupUniversalTable steps
        (rawSourceRowLookupUniversalConfig
          (universalLoadTape left) (rawSourceRowBinaryTape right)
          config.leftHead config.rightHead config.state) =
      rawSourceRowLookupUniversalConfig
        (universalLoadTape left) (rawSourceRowBinaryTape right)
        (rawSourceRowLookupRunState left right steps config).leftHead
        (rawSourceRowLookupRunState left right steps config).rightHead
        (rawSourceRowLookupRunState left right steps config).state := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      let action := rawSourceRowLookupAction config.state
        (universalLoadTape left config.leftHead)
        (rawSourceRowBinaryTape right config.rightHead)
      let next : RawSourceRowLookupRunConfig :=
        { leftHead := universalMove config.leftHead action.2.1
          rightHead := universalMove config.rightHead action.2.2
          state := action.1 }
      rw [universalTableRun]
      rw [show universalTableStep
          (rawSourceRowLookupUniversalConfig
            (universalLoadTape left) (rawSourceRowBinaryTape right)
            config.leftHead config.rightHead config.state) =
          rawSourceRowLookupUniversalConfig
            (universalLoadTape left) (rawSourceRowBinaryTape right)
            next.leftHead next.rightHead next.state by
        simpa [next, action] using
          (rawSourceRowLookupUniversalStep
            (universalLoadTape left) (rawSourceRowBinaryTape right)
            config.leftHead config.rightHead config.state)]
      rw [ih next]
      rfl

theorem rawSourceRowLookupUniversalConfig_load
    (left right : List Bool) :
    rawSourceRowLookupUniversalConfig
        (universalLoadTape left) (rawSourceRowBinaryTape right) 0 0 .check =
      UniversalTableConfig.load rawSourceRowLookupUniversalTable left right := by
  rfl

theorem rawSourceRowLookupUniversalRun_loaded
    (steps : ℕ) (left right : List Bool) :
    universalTableRun rawSourceRowLookupUniversalTable steps
        (UniversalTableConfig.load rawSourceRowLookupUniversalTable left right) =
      rawSourceRowLookupUniversalConfig
        (universalLoadTape left) (rawSourceRowBinaryTape right)
        (rawSourceRowLookupRunState left right steps
          { leftHead := 0, rightHead := 0, state := .check }).leftHead
        (rawSourceRowLookupRunState left right steps
          { leftHead := 0, rightHead := 0, state := .check }).rightHead
        (rawSourceRowLookupRunState left right steps
          { leftHead := 0, rightHead := 0, state := .check }).state := by
  rw [← rawSourceRowLookupUniversalConfig_load]
  simpa using
    (rawSourceRowLookupUniversalRun steps left right
      { leftHead := 0, rightHead := 0, state := .check })

theorem rawSourceRowLookupRunState_add
    (left right : List Bool) (a b : ℕ) (config : RawSourceRowLookupRunConfig) :
    rawSourceRowLookupRunState left right (a + b) config =
      rawSourceRowLookupRunState left right b
        (rawSourceRowLookupRunState left right a config) := by
  induction a generalizing b config with
  | zero => simp [rawSourceRowLookupRunState]
  | succ a ih =>
      simp only [Nat.succ_add, rawSourceRowLookupRunState]
      rw [ih]

theorem rawSourceRowLookupRunState_shift_right_cells
    (cells : List RawSourceRowCell) (left right : List Bool)
    (steps leftHead rightHead : ℕ) (state : RawSourceRowLookupState) :
    rawSourceRowLookupRunState left
        (rawSourceRowBinaryWord cells ++ right) steps
        { leftHead := leftHead
          rightHead := rightHead + 3 * cells.length
          state := state } =
      rawSourceRowLookupShiftRightCells cells
        (rawSourceRowLookupRunState left right steps
          { leftHead := leftHead, rightHead := rightHead, state := state }) := by
  induction cells with
  | nil => simp [rawSourceRowBinaryWord, rawSourceRowLookupShiftRightCells]
  | cons cell cells ih =>
      have hsteps : 3 * (cells.length + 1) = 3 * cells.length + 3 := by omega
      change rawSourceRowLookupRunState left
          (rawSourceRowCellBits cell ++ rawSourceRowBinaryWord cells ++ right) steps
          { leftHead := leftHead
            rightHead := rightHead + 3 * (cells.length + 1)
            state := state } = _
      rw [hsteps]
      rw [show rightHead + (3 * cells.length + 3) =
          (rightHead + 3 * cells.length) + 3 by omega]
      rw [List.append_assoc]
      rw [rawSourceRowLookupRunState_shift_right_cell cell left
        (rawSourceRowBinaryWord cells ++ right) steps leftHead
        (rightHead + 3 * cells.length) state]
      have h := congrArg (rawSourceRowLookupShiftRightCells [cell]) ih
      simp [rawSourceRowLookupShiftRight, rawSourceRowLookupShiftRightCells] at h ⊢
      convert h using 1 ;
        simp [Nat.add_mul, Nat.mul_comm] ; omega

theorem rawSourceRowLookupRunState_validCell
    (cell : RawSourceRowCell) (left right : List Bool)
    (leftHead : ℕ)
    (hleft : universalLoadTape left leftHead = true)
    (hcell : (∃ bit, cell = .data bit) ∨
      (∃ bit, cell = .rhs bit) ∨ cell = .separator) :
    rawSourceRowLookupRunState left (rawSourceRowCellBits cell ++ right) 3
        { leftHead := leftHead, rightHead := 0, state := .check } =
      { leftHead := leftHead + (if cell = .separator then 1 else 0)
        rightHead := 3
        state := .check } := by
  rcases hcell with ⟨bit, rfl⟩ | ⟨bit, rfl⟩ | rfl
  · cases bit <;>
      simp [rawSourceRowLookupRunState, rawSourceRowLookupAction, hleft,
        rawSourceRowBinaryTape, rawSourceRowCellBits, rawSourceRowBinaryPrefix,
        rawSourceRowBinaryCode, List.getD_eq_getElem?_getD,
        rawSourceRowCellOfCode, universalMove]
  · cases bit <;>
      simp [rawSourceRowLookupRunState, rawSourceRowLookupAction, hleft,
        rawSourceRowBinaryTape, rawSourceRowCellBits, rawSourceRowBinaryPrefix,
        rawSourceRowBinaryCode, List.getD_eq_getElem?_getD,
        rawSourceRowCellOfCode, universalMove]
  · simp [rawSourceRowLookupRunState, rawSourceRowLookupAction, hleft,
      rawSourceRowBinaryTape, rawSourceRowCellBits, rawSourceRowBinaryPrefix,
      rawSourceRowBinaryCode, List.getD_eq_getElem?_getD,
      rawSourceRowCellOfCode, universalMove]

theorem rawSourceRowLookupRunState_data
    (data : List Bool) (left right : List Bool) (leftHead : ℕ)
    (hleft : universalLoadTape left leftHead = true) :
    rawSourceRowLookupRunState left
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ right)
        (3 * data.length)
        { leftHead := leftHead, rightHead := 0, state := .check } =
      { leftHead := leftHead, rightHead := 3 * data.length, state := .check } := by
  induction data with
  | nil => simp [rawSourceRowBinaryWord, rawSourceRowLookupRunState]
  | cons bit data ih =>
      have hsteps : 3 * (data.length + 1) = 3 + 3 * data.length := by omega
      change rawSourceRowLookupRunState left
          (rawSourceRowCellBits (.data bit) ++
            rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ right)
          (3 * (data.length + 1))
          { leftHead := leftHead, rightHead := 0, state := .check } = _
      rw [hsteps, rawSourceRowLookupRunState_add]
      rw [List.append_assoc]
      rw [rawSourceRowLookupRunState_validCell (.data bit) left
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ right)
        leftHead hleft (Or.inl ⟨bit, rfl⟩)]
      have hne : RawSourceRowCell.data bit ≠ RawSourceRowCell.separator := by simp
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hshift := rawSourceRowLookupRunState_shift_right_cell (.data bit) left
        (rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++ right)
        (3 * data.length) leftHead 0 .check
      simp only [Nat.zero_add] at hshift
      rw [hshift]
      have h := congrArg rawSourceRowLookupShiftRight ih
      simp [rawSourceRowLookupShiftRight] at h ⊢
      convert h using 1 ;
        simp [Nat.add_mul, Nat.mul_comm]

theorem rawSourceRowLookupRunState_data_rhs
    (data : List Bool) (rhs : Bool) (left right : List Bool) (leftHead : ℕ)
    (hleft : universalLoadTape left leftHead = true) :
    rawSourceRowLookupRunState left
        (rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) ++ right)
        (3 * (data.length + 1))
        { leftHead := leftHead, rightHead := 0, state := .check } =
      { leftHead := leftHead, rightHead := 3 * (data.length + 1), state := .check } := by
  have hsteps : 3 * (data.length + 1) = 3 * data.length + 3 := by omega
  have hconcat :
      rawSourceRowBinaryWord
          (data.map RawSourceRowCell.data ++ [RawSourceRowCell.rhs rhs]) =
        rawSourceRowBinaryWord (data.map RawSourceRowCell.data) ++
          rawSourceRowBinaryWord [RawSourceRowCell.rhs rhs] := by
    simp [rawSourceRowBinaryWord, List.flatMap_append]
  rw [hconcat]
  rw [hsteps, rawSourceRowLookupRunState_add]
  rw [List.append_assoc]
  rw [rawSourceRowLookupRunState_data data left
    (rawSourceRowBinaryWord [RawSourceRowCell.rhs rhs] ++ right)
    leftHead hleft]
  have hshift := rawSourceRowLookupRunState_shift_right_cells
    (data.map RawSourceRowCell.data) left
    (rawSourceRowBinaryWord [RawSourceRowCell.rhs rhs] ++ right)
    3 leftHead 0 .check
  simp only [List.length_map, Nat.zero_add] at hshift
  rw [hshift]
  have hcell := rawSourceRowLookupRunState_validCell (.rhs rhs) left right
    leftHead hleft (Or.inr (Or.inl ⟨rhs, rfl⟩))
  have hcell' :
      rawSourceRowLookupRunState left
          (rawSourceRowBinaryWord [RawSourceRowCell.rhs rhs] ++ right)
          3
          { leftHead := leftHead, rightHead := 0, state := .check } =
        { leftHead := leftHead +
            if RawSourceRowCell.rhs rhs = RawSourceRowCell.separator then 1 else 0,
          rightHead := 3, state := .check } := by
    simpa [rawSourceRowBinaryWord] using hcell
  have hne : RawSourceRowCell.rhs rhs ≠ RawSourceRowCell.separator := by
    simp
  simp only [hne, ↓reduceIte, Nat.add_zero] at hcell' ⊢
  rw [hcell']
  simp [rawSourceRowLookupShiftRightCells, 
    Nat.mul_comm]
  omega

theorem rawSourceRowLookupRunState_sourceRow {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m)
    (left right : List Bool) (leftHead : ℕ)
    (hleft : universalLoadTape left leftHead = true) :
    rawSourceRowLookupRunState left
        (rawSourceRowBinaryWord (rawSourceRowWord bits e) ++ right)
        (3 * (n + 1))
        { leftHead := leftHead, rightHead := 0, state := .check } =
      { leftHead := leftHead, rightHead := 3 * (n + 1), state := .check } := by
  simpa [rawSourceRowWord, rawFinList_length, Function.comp_def] using
    (rawSourceRowLookupRunState_data_rhs
      ((ExecutableSourceEncoding.Raw.finList n).map
        (fun i => ExecutableSourceEncoding.Raw.sourceVarBit bits e i))
      (ExecutableSourceEncoding.Raw.sourceEquationRhs bits e)
      left right leftHead hleft)

theorem rawSourceRowLookupRunState_sourceRow_separator {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m)
    (left right : List Bool) (leftHead : ℕ)
    (hleft : universalLoadTape left leftHead = true) :
    rawSourceRowLookupRunState left
        (rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.separator]) ++ right)
        (3 * (n + 2))
        { leftHead := leftHead, rightHead := 0, state := .check } =
      { leftHead := leftHead + 1, rightHead := 3 * (n + 2), state := .check } := by
  have hsteps : 3 * (n + 2) = 3 * (n + 1) + 3 := by omega
  have hconcat :
      rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.separator]) =
        rawSourceRowBinaryWord (rawSourceRowWord bits e) ++
          rawSourceRowBinaryWord [RawSourceRowCell.separator] := by
    simp [rawSourceRowBinaryWord, List.flatMap_append]
  rw [hconcat, hsteps, rawSourceRowLookupRunState_add]
  rw [List.append_assoc]
  rw [rawSourceRowLookupRunState_sourceRow bits e left
    (rawSourceRowBinaryWord [RawSourceRowCell.separator] ++ right)
    leftHead hleft]
  have hshift := rawSourceRowLookupRunState_shift_right_cells
    (rawSourceRowWord bits e) left
    (rawSourceRowBinaryWord [RawSourceRowCell.separator] ++ right)
    3 leftHead 0 .check
  have hshift' :
      rawSourceRowLookupRunState left
          (rawSourceRowBinaryWord (rawSourceRowWord bits e) ++
            (rawSourceRowBinaryWord [RawSourceRowCell.separator] ++ right))
          3
          { leftHead := leftHead, rightHead := 3 * (n + 1), state := .check } =
        rawSourceRowLookupShiftRightCells (rawSourceRowWord bits e)
          (rawSourceRowLookupRunState left
            (rawSourceRowBinaryWord [RawSourceRowCell.separator] ++ right)
            3 { leftHead := leftHead, rightHead := 0, state := .check }) := by
    simpa [rawSourceRowWord, rawFinList_length] using hshift
  rw [hshift']
  have hcell := rawSourceRowLookupRunState_validCell
    (.separator) left right leftHead hleft (Or.inr (Or.inr rfl))
  have hcell' :
      rawSourceRowLookupRunState left
          (rawSourceRowBinaryWord [RawSourceRowCell.separator] ++ right)
          3
          { leftHead := leftHead, rightHead := 0, state := .check } =
        { leftHead := leftHead + 1, rightHead := 3, state := .check } := by
    simpa [rawSourceRowBinaryWord] using hcell
  rw [hcell']
  simp [rawSourceRowLookupShiftRightCells, rawSourceRowWord, rawFinList_length,
    Nat.add_mul, Nat.mul_comm]
  omega

theorem rawSourceRowLookupRunState_skip_rows {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) (target : Fin m) (tail : List (Fin m)) :
    rawSourceRowLookupRunState (universalUnaryNat rows.length)
        (rawSourceRowBinaryWord
          (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
        (3 * (rows.length * (n + 2)))
        { leftHead := 0, rightHead := 0, state := .check } =
      { leftHead := rows.length, rightHead := 3 * (rows.length * (n + 2)),
        state := .check } := by
  induction rows with
  | nil =>
      simp [rawSourceRowsTapeWordFromRows, rawSourceRowLookupRunState]
  | cons e rows ih =>
      have hword :
          rawSourceRowsTapeWordFromRows bits
              ((e :: rows) ++ target :: tail) =
            rawSourceRowWord bits e ++ [RawSourceRowCell.separator] ++
              rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail) := by
        cases rows <;>
          simp [rawSourceRowsTapeWordFromRows, rawSourceRowsContinuation,
            List.append_assoc]
      rw [hword]
      have hbinary :
          rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.separator] ++
                rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)) =
            rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.separator]) ++
              rawSourceRowBinaryWord
                (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)) := by
        simp [rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
      rw [hbinary]
      have hsteps :
          3 * ((rows.length + 1) * (n + 2)) =
            3 * (n + 2) + 3 * (rows.length * (n + 2)) := by ring
      rw [show (e :: rows).length = rows.length + 1 by rfl, hsteps,
        rawSourceRowLookupRunState_add]
      have hleft :
          universalLoadTape (true :: universalUnaryNat rows.length) 0 = true := by
        simp [universalLoadTape]
      have hfirst := rawSourceRowLookupRunState_sourceRow_separator bits e
        (true :: universalUnaryNat rows.length)
        (rawSourceRowBinaryWord
          (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
        0 hleft
      have hunary : universalUnaryNat (rows.length + 1) =
          true :: universalUnaryNat rows.length := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary]
      rw [hfirst]
      have htransport :
          rawSourceRowLookupRunState (true :: universalUnaryNat rows.length)
              (rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.separator]) ++
                rawSourceRowBinaryWord
                  (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
              (3 * (rows.length * (n + 2)))
              { leftHead := 1, rightHead := 3 * (n + 2), state := .check } =
            { leftHead := rows.length + 1,
              rightHead := 3 * ((rows.length + 1) * (n + 2)), state := .check } := by
        rw [rawSourceRowLookupRunState_shift_left true
          (universalUnaryNat rows.length)
          (rawSourceRowBinaryWord
            (rawSourceRowWord bits e ++ [RawSourceRowCell.separator]) ++
            rawSourceRowBinaryWord
              (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
          (3 * (rows.length * (n + 2))) 0 (3 * (n + 2)) .check]
        have hshift := rawSourceRowLookupRunState_shift_right_cells
          (rawSourceRowWord bits e ++ [RawSourceRowCell.separator])
          (universalUnaryNat rows.length)
          (rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
          (3 * (rows.length * (n + 2))) 0 0 .check
        have hshift' :
            rawSourceRowLookupRunState (universalUnaryNat rows.length)
                (rawSourceRowBinaryWord
                  (rawSourceRowWord bits e ++ [RawSourceRowCell.separator]) ++
                  rawSourceRowBinaryWord
                    (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
                (3 * (rows.length * (n + 2)))
                { leftHead := 0, rightHead := 3 * (n + 2), state := .check } =
              rawSourceRowLookupShiftRightCells
                (rawSourceRowWord bits e ++ [RawSourceRowCell.separator])
                (rawSourceRowLookupRunState (universalUnaryNat rows.length)
                  (rawSourceRowBinaryWord
                    (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
                  (3 * (rows.length * (n + 2)))
                  { leftHead := 0, rightHead := 0, state := .check }) := by
          simpa [rawSourceRowWord, rawFinList_length] using hshift
        rw [hshift', ih]
        simp [rawSourceRowLookupShiftLeft, rawSourceRowLookupShiftRightCells,
          rawSourceRowWord, rawFinList_length]
        ring
      rw [htransport]
      congr 1

theorem universalLoadTape_unaryNat_length (length : ℕ) :
    universalLoadTape (universalUnaryNat length) length = false := by
  induction length with
  | zero => simp [universalLoadTape, universalUnaryNat]
  | succ length ih =>
      have hunary : universalUnaryNat (length + 1) =
          true :: universalUnaryNat length := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary]
      rw [show length + 1 = length + 1 by rfl]
      rw [universalLoadTape_cons_succ]
      exact ih

theorem rawSourceRowLookupRunState_skip_rows_accept {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) (target : Fin m) (tail : List (Fin m)) :
    rawSourceRowLookupRunState (universalUnaryNat rows.length)
        (rawSourceRowBinaryWord
          (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))
        (3 * (rows.length * (n + 2)) + 1)
        { leftHead := 0, rightHead := 0, state := .check } =
      { leftHead := rows.length, rightHead := 3 * (rows.length * (n + 2)),
        state := .accept } := by
  rw [rawSourceRowLookupRunState_add]
  rw [rawSourceRowLookupRunState_skip_rows]
  have hfalse :
      universalLoadTape (universalUnaryNat rows.length) rows.length = false :=
    universalLoadTape_unaryNat_length rows.length
  simp [rawSourceRowLookupRunState, rawSourceRowLookupAction, hfalse,
    universalMove]

/-- Loaded with the unary cursor for `rows.length` and the binary row tape of
`rows ++ target :: tail`, the row lookup accepts after `3 * (rows.length * (n + 2)) + 1` steps,
with the left head on the cursor's terminating `0` and the right head at the start of `target`. -/
theorem rawSourceRowLookupUniversalRun_target {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (rows : List (Fin m)) (target : Fin m) (tail : List (Fin m)) :
    universalTableRun rawSourceRowLookupUniversalTable
        (3 * (rows.length * (n + 2)) + 1)
        (UniversalTableConfig.load rawSourceRowLookupUniversalTable
          (universalUnaryNat rows.length)
          (rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail)))) =
      rawSourceRowLookupUniversalConfig
        (universalLoadTape (universalUnaryNat rows.length))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits (rows ++ target :: tail))))
        rows.length (3 * (rows.length * (n + 2))) .accept := by
  rw [rawSourceRowLookupUniversalRun_loaded]
  rw [rawSourceRowLookupRunState_skip_rows_accept]

end
end ComputationalEncoding
end UniqueGames.KMS
