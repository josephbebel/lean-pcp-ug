import PCP.BGHSV05.Spec.Operational
import PCP.BGHSV05.Machine.Universal.Wire

/-!
# A concrete binary two-tape machine

Section 7 of [BGHSV05] (Ben-Sasson, Goldreich, Harsha, Sudan, Vadhan, *Short PCPs Verifiable in
Polylogarithmic Time*) describes its universal two-tape machine only in prose. This file gives a
concrete version: a finite transition-table program has a self-delimiting binary encoding, and the
two-tape interpreter `universalMachine` decodes such a program and runs it. The main results are
the decoding identities (`universalDecodeProgram_encode`, `universalDecodeInput_encode`) and the
simulation laws `universalAccepts_tableProgram` and `universalMachine_tableProgram`.

Because the machine language is a concrete finite table, a fixed verifier machine can be compiled
into it and its transition cost accounted for (`PCP.BGHSV05.Machine.Universal.Compiler`).
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ### Finite two-tape transition programs -/

/-- One entry of a two-tape transition program: the next control state, the bits written on the
left and right tapes, and the head moves on each tape. -/
structure UniversalTransition where
  nextState : ℕ
  writeLeft : Bool
  writeRight : Bool
  moveLeft : TMDir
  moveRight : TMDir
  deriving DecidableEq

/-- The numeric code of a head move: `left ↦ 0`, `stay ↦ 1`, `right ↦ 2`. -/
def universalDirCode : TMDir → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

/-- Inverse of `universalDirCode`; `none` on codes above `2`. -/
def universalDirDecode : ℕ → Option TMDir
  | 0 => some .left
  | 1 => some .stay
  | 2 => some .right
  | _ => none

theorem universalDirDecode_code (d : TMDir) :
    universalDirDecode (universalDirCode d) = some d := by
  cases d <;> rfl

/-- The numeric code of a bit: `true ↦ 1`, `false ↦ 0`. -/
def universalBitCode (b : Bool) : ℕ :=
  if b then 1 else 0

/-- Inverse of `universalBitCode`; `none` on codes above `1`. -/
def universalBitDecode : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

theorem universalBitDecode_code (b : Bool) :
    universalBitDecode (universalBitCode b) = some b := by
  cases b <;> rfl

/-- The binary encoding of one transition: its five fields, each as a unary number. -/
def universalEncodeTransition (τ : UniversalTransition) : List Bool :=
  universalUnaryNat τ.nextState ++
    universalUnaryNat (universalBitCode τ.writeLeft) ++
    universalUnaryNat (universalBitCode τ.writeRight) ++
    universalUnaryNat (universalDirCode τ.moveLeft) ++
    universalUnaryNat (universalDirCode τ.moveRight)

/-- Decodes one transition written by `universalEncodeTransition`, returning it with the remaining
bits; `none` if a field is malformed or out of range. -/
def universalDecodeTransition : List Bool → Option (UniversalTransition × List Bool)
  | bits =>
      match universalDecodeUnary bits with
      | none => none
      | some (nextState, rest₁) =>
          match universalDecodeUnary rest₁ with
          | none => none
          | some (writeLeft, rest₂) =>
              match universalDecodeUnary rest₂ with
              | none => none
              | some (writeRight, rest₃) =>
                  match universalDecodeUnary rest₃ with
                  | none => none
                  | some (moveLeft, rest₄) =>
                      match universalDecodeUnary rest₄ with
                      | none => none
                      | some (moveRight, rest₅) =>
                          match universalBitDecode writeLeft,
                            universalBitDecode writeRight,
                            universalDirDecode moveLeft,
                            universalDirDecode moveRight with
                          | some writeLeft, some writeRight, some moveLeft, some moveRight =>
                              some ({ nextState, writeLeft, writeRight, moveLeft, moveRight }, rest₅)
                          | _, _, _, _ => none

theorem universalDecodeTransition_encode (τ : UniversalTransition) (rest : List Bool) :
    universalDecodeTransition (universalEncodeTransition τ ++ rest) = some (τ, rest) := by
  simp [universalDecodeTransition, universalEncodeTransition, universalDecodeUnary_unaryNat,
    universalBitDecode_code, universalDirDecode_code, List.append_assoc]

/-- The concatenated encodings of a list of transitions (no length prefix). -/
def universalEncodeTransitions : List UniversalTransition → List Bool
  | [] => []
  | τ :: rest => universalEncodeTransition τ ++ universalEncodeTransitions rest

/-- Decodes exactly `n` consecutive transitions, returning them with the remaining bits. -/
def universalDecodeTransitions : ℕ → List Bool → Option (List UniversalTransition × List Bool)
  | 0, bits => some ([], bits)
  | n + 1, bits =>
      match universalDecodeTransition bits with
      | none => none
      | some (τ, rest) =>
          match universalDecodeTransitions n rest with
          | none => none
          | some (τs, tail) => some (τ :: τs, tail)

theorem universalDecodeTransitions_encode (τs : List UniversalTransition) (rest : List Bool) :
    universalDecodeTransitions τs.length (universalEncodeTransitions τs ++ rest) =
      some (τs, rest) := by
  induction τs generalizing rest with
  | nil => simp [universalDecodeTransitions, universalEncodeTransitions]
  | cons τ τs ih =>
      simp [universalEncodeTransitions, universalDecodeTransitions,
        universalDecodeTransition_encode, ih, List.append_assoc]

/-- A two-tape transition program over the binary alphabet. Control states are natural numbers;
the transition for state `q` reading bits `(a, b)` is entry `4 q + 2 a + b` of `transitions`
(see `UniversalProgram.transition`). -/
structure UniversalProgram where
  stateCount : ℕ
  startState : ℕ
  acceptState : ℕ
  transitions : List UniversalTransition
  deriving DecidableEq

/-- The self-delimiting binary encoding of a program: state count, start state, accept state and
number of transitions in unary, followed by the encoded transitions. -/
def universalEncodeProgram (P : UniversalProgram) : List Bool :=
  universalUnaryNat P.stateCount ++
    universalUnaryNat P.startState ++
    universalUnaryNat P.acceptState ++
    universalUnaryNat P.transitions.length ++
    universalEncodeTransitions P.transitions

/-- Decodes a program written by `universalEncodeProgram`, returning it with the remaining bits. -/
def universalDecodeProgram : List Bool → Option (UniversalProgram × List Bool)
  | bits =>
      match universalDecodeUnary bits with
      | none => none
      | some (stateCount, rest₁) =>
          match universalDecodeUnary rest₁ with
          | none => none
          | some (startState, rest₂) =>
              match universalDecodeUnary rest₂ with
              | none => none
              | some (acceptState, rest₃) =>
                  match universalDecodeUnary rest₃ with
                  | none => none
                  | some (transitionCount, rest₄) =>
                      match universalDecodeTransitions transitionCount rest₄ with
                      | none => none
                      | some (transitions, tail) =>
                          some ({ stateCount, startState, acceptState, transitions }, tail)

theorem universalDecodeProgram_encode (P : UniversalProgram) (rest : List Bool) :
    universalDecodeProgram (universalEncodeProgram P ++ rest) = some (P, rest) := by
  simp [universalDecodeProgram, universalEncodeProgram, universalDecodeUnary_unaryNat,
    universalDecodeTransitions_encode, List.append_assoc]

/-! ### A deterministic two-tape interpreter -/

/-- A configuration of the two-tape interpreter: both tape contents (indexed by `ℕ`), both head
positions and the control state. -/
structure UniversalTwoTapeConfig where
  leftTape : ℕ → Bool
  rightTape : ℕ → Bool
  leftHead : ℕ
  rightHead : ℕ
  state : ℕ

/-- Moves a head position one step; moving left from cell `0` stays at `0`. -/
def universalMove (p : ℕ) : TMDir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- The tape holding the word `w` in its first cells and `false` everywhere else. -/
def universalLoadTape (w : List Bool) : ℕ → Bool := fun i => w.getD i false

/-- The initial configuration of `P` on inputs `left` and `right`: both heads on cell `0`, control
in the start state. -/
def universalLoadConfig (P : UniversalProgram) (left right : List Bool) :
    UniversalTwoTapeConfig :=
  { leftTape := universalLoadTape left
    rightTape := universalLoadTape right
    leftHead := 0
    rightHead := 0
    state := P.startState }

/-- The transition `P` takes in control state `state` when reading `left` and `right`: entry
`4 * state + 2 * left + right` of the transition list. A missing entry moves to the accept state
without changing the tapes or heads. -/
def UniversalProgram.transition (P : UniversalProgram) (state : ℕ) (left right : Bool) :
    UniversalTransition :=
  let index := state * 4 + (if left then 2 else 0) + (if right then 1 else 0)
  P.transitions.getD index
    { nextState := P.acceptState
      writeLeft := left
      writeRight := right
      moveLeft := .stay
      moveRight := .stay }

/-- One step of the interpreter: write both tapes, move both heads and change state according to
`UniversalProgram.transition`. -/
def universalStep (P : UniversalProgram) (c : UniversalTwoTapeConfig) :
    UniversalTwoTapeConfig :=
  let τ := P.transition c.state (c.leftTape c.leftHead) (c.rightTape c.rightHead)
  { leftTape := Function.update c.leftTape c.leftHead τ.writeLeft
    rightTape := Function.update c.rightTape c.rightHead τ.writeRight
    leftHead := universalMove c.leftHead τ.moveLeft
    rightHead := universalMove c.rightHead τ.moveRight
    state := τ.nextState }

/-- `n` steps of the interpreter. -/
def universalRun (P : UniversalProgram) : ℕ → UniversalTwoTapeConfig → UniversalTwoTapeConfig
  | 0, c => c
  | n + 1, c => universalRun P n (universalStep P c)

/-- `P` accepts `(left, right)` at time `steps`: after exactly `steps` steps from the initial
configuration the control is in the accept state. -/
def universalAccepts (P : UniversalProgram) (left right : List Bool) (steps : ℕ) : Prop :=
  (universalRun P steps (universalLoadConfig P left right)).state = P.acceptState

/-! ### Compilation of a finite two-tape transition table -/

/-- A transition of a finite two-tape machine with `stateCount` control states, with the next state
in `Fin stateCount`. -/
structure UniversalTableTransition (stateCount : ℕ) where
  nextState : Fin stateCount
  writeLeft : Bool
  writeRight : Bool
  moveLeft : TMDir
  moveRight : TMDir

/-- Forgets the bound on the next state, giving a program transition. -/
def UniversalTableTransition.toUniversal
    {stateCount : ℕ} (τ : UniversalTableTransition stateCount) : UniversalTransition :=
  { nextState := τ.nextState.val
    writeLeft := τ.writeLeft
    writeRight := τ.writeRight
    moveLeft := τ.moveLeft
    moveRight := τ.moveRight }

/-- A finite deterministic two-tape machine with designated start and accept states. -/
structure UniversalMachineTable where
  stateCount : ℕ
  startState : Fin stateCount
  acceptState : Fin stateCount
  transition : Fin stateCount → Bool → Bool → UniversalTableTransition stateCount

/-- The program of a finite machine table: for each state `q` and bits `(a, b)`, entry
`4 q + 2 a + b` is the table's transition on `(q, a, b)`. -/
def universalTableProgram (A : UniversalMachineTable) : UniversalProgram :=
  { stateCount := A.stateCount
    startState := A.startState.val
    acceptState := A.acceptState.val
    transitions := List.ofFn (fun i : Fin (A.stateCount * 4) =>
      (A.transition i.divNat
        (decide (2 ≤ (i.modNat).val))
        (decide ((i.modNat).val % 2 = 1))).toUniversal) }

lemma list_getD_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : ℕ) (hi : i < n) (d : α) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  exact List.getElem_ofFn (by simpa using hi)

theorem universalTableProgram_transition (A : UniversalMachineTable)
    (s : Fin A.stateCount) (left right : Bool) :
    (universalTableProgram A).transition s.val left right =
      (A.transition s left right).toUniversal := by
  simp only [UniversalProgram.transition, universalTableProgram]
  let code := (if left then 2 else 0) + (if right then 1 else 0)
  have hindex :
      (s.val * 4 + (if left then 2 else 0) + (if right then 1 else 0)) =
        s.val * 4 + code := by
    dsimp [code]
    omega
  have hcode : code < 4 := by
    dsimp [code]
    cases left <;> cases right <;> decide
  have hi : s.val * 4 + code < A.stateCount * 4 := by
    dsimp [code]
    omega
  rw [hindex]
  have hdiv :
      (⟨s.val * 4 + code, hi⟩ : Fin (A.stateCount * 4)).divNat = s := by
    apply Fin.ext
    simp [Fin.divNat]
    omega
  have hmod :
      (⟨s.val * 4 + code, hi⟩ : Fin (A.stateCount * 4)).modNat =
        ⟨code, hcode⟩ := by
    apply Fin.ext
    simp [Fin.modNat]
    omega
  rw [list_getD_ofFn _ _ hi]
  rw [hdiv, hmod]
  dsimp [code]
  cases left <;> cases right <;> simp

/-- A configuration of a finite machine table `A`: tapes, heads, and a control state in
`Fin A.stateCount`. -/
structure UniversalTableConfig (A : UniversalMachineTable) where
  leftTape : ℕ → Bool
  rightTape : ℕ → Bool
  leftHead : ℕ
  rightHead : ℕ
  state : Fin A.stateCount

/-- The interpreter configuration underlying a table configuration. -/
def UniversalTableConfig.embed {A : UniversalMachineTable} (c : UniversalTableConfig A) :
    UniversalTwoTapeConfig :=
  { leftTape := c.leftTape
    rightTape := c.rightTape
    leftHead := c.leftHead
    rightHead := c.rightHead
    state := c.state.val }

/-- The initial configuration of `A` on inputs `left` and `right`. -/
def UniversalTableConfig.load (A : UniversalMachineTable)
    (left right : List Bool) : UniversalTableConfig A :=
  { leftTape := universalLoadTape left
    rightTape := universalLoadTape right
    leftHead := 0
    rightHead := 0
    state := A.startState }

@[simp] theorem universalTableConfig_load_embed (A : UniversalMachineTable)
    (left right : List Bool) :
    (UniversalTableConfig.load A left right).embed =
      universalLoadConfig (universalTableProgram A) left right := by
  rfl

/-- One step of the finite machine table `A`. -/
def universalTableStep {A : UniversalMachineTable} (c : UniversalTableConfig A) :
    UniversalTableConfig A :=
  let τ := A.transition c.state (c.leftTape c.leftHead) (c.rightTape c.rightHead)
  { leftTape := Function.update c.leftTape c.leftHead τ.writeLeft
    rightTape := Function.update c.rightTape c.rightHead τ.writeRight
    leftHead := universalMove c.leftHead τ.moveLeft
    rightHead := universalMove c.rightHead τ.moveRight
    state := τ.nextState }

/-- `n` steps of the finite machine table `A`. -/
def universalTableRun (A : UniversalMachineTable) : ℕ → UniversalTableConfig A →
    UniversalTableConfig A
  | 0, c => c
  | n + 1, c => universalTableRun A n (universalTableStep c)

theorem universalStep_table_embed {A : UniversalMachineTable} (c : UniversalTableConfig A) :
    universalStep (universalTableProgram A) c.embed = (universalTableStep c).embed := by
  unfold universalStep UniversalTableConfig.embed universalTableStep
  rw [universalTableProgram_transition]
  rfl

theorem universalRun_table_embed {A : UniversalMachineTable}
    (n : ℕ) (c : UniversalTableConfig A) :
    universalRun (universalTableProgram A) n c.embed =
      (universalTableRun A n c).embed := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [universalRun, universalStep_table_embed, ih]
      simp only [universalTableRun]

/-- Running the compiled program `universalTableProgram A` accepts exactly when the machine table
`A` reaches its accept state after the same number of steps. -/
theorem universalAccepts_tableProgram
    (A : UniversalMachineTable) (left right : List Bool) (steps : ℕ) :
    universalAccepts (universalTableProgram A) left right steps ↔
      (universalTableRun A steps (UniversalTableConfig.load A left right)).state =
        A.acceptState := by
  rw [universalAccepts, ← universalTableConfig_load_embed, universalRun_table_embed]
  simp only [UniversalTableConfig.embed, universalTableProgram]
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    exact congrArg Fin.val h

/-! ### The encoded universal input and its execution law -/

/-- An input of the interpreter: a program together with its left-tape and right-tape inputs. -/
structure UniversalInput where
  program : UniversalProgram
  leftInput : List Bool
  rightInput : List Bool
  deriving DecidableEq

/-- The binary encoding of an interpreter input: program, left input and right input, each
self-delimiting. -/
def universalEncodeInput (I : UniversalInput) : List Bool :=
  universalEncodeProgram I.program ++
    universalEncodeWord I.leftInput ++
    universalEncodeWord I.rightInput

/-- Decodes an input written by `universalEncodeInput`; `none` unless the bits are exactly one
encoded program followed by two encoded words. -/
def universalDecodeInput : List Bool → Option UniversalInput
  | bits =>
      match universalDecodeProgram bits with
      | none => none
      | some (program, rest₁) =>
          match universalDecodeWord rest₁ with
          | none => none
          | some (leftInput, rest₂) =>
              match universalDecodeWord rest₂ with
              | some (rightInput, []) => some { program, leftInput, rightInput }
              | _ => none

theorem universalDecodeInput_encode (I : UniversalInput) :
    universalDecodeInput (universalEncodeInput I) = some I := by
  simp only [universalDecodeInput, universalEncodeInput]
  have hassoc : universalEncodeProgram I.program ++ universalEncodeWord I.leftInput ++
      universalEncodeWord I.rightInput =
      universalEncodeProgram I.program ++
        (universalEncodeWord I.leftInput ++ universalEncodeWord I.rightInput) := by
    simp [List.append_assoc]
  rw [hassoc]
  rw [universalDecodeProgram_encode]
  simp only
  rw [universalDecodeWord_encode]
  simp only
  have hright := universalDecodeWord_encode I.rightInput []
  have hright' : universalDecodeWord (universalEncodeWord I.rightInput) =
      some (I.rightInput, []) := by
    simpa using hright
  rw [hright']

/-- The bits encode an interpreter input whose program accepts its two tape inputs at time
`steps`; false on bits that do not decode. -/
def universalEncodedAccepts (bits : List Bool) (steps : ℕ) : Prop :=
  match universalDecodeInput bits with
  | none => False
  | some I => universalAccepts I.program I.leftInput I.rightInput steps

theorem universalEncodedAccepts_encode (I : UniversalInput) (steps : ℕ) :
    universalEncodedAccepts (universalEncodeInput I) steps =
      universalAccepts I.program I.leftInput I.rightInput steps := by
  simp [universalEncodedAccepts, universalDecodeInput_encode]

/-! ### The universal machine in the form of Definition 7.1 -/

/-- The deterministic universal machine, as a machine in the extensional sense of Definition 7.1
(`MachineSpecMachine`).

The explicit input is a self-delimiting encoding of a finite transition program followed by its
encoded left-tape input. The implicit word `y` is the right-tape input. This is the two-tape
arrangement used by the paper, with the program and the explicitly supplied input kept off the
oracle. The machine accepts at time `T` exactly when the decoded program does. Inputs that do not
decode are rejected by definition; the predicate carries no computability or running-time
hypothesis. -/
def universalMachine : MachineSpecMachine Bool :=
  fun x T _K y =>
    match universalDecodeProgram x with
    | none => False
    | some (P, rest) =>
        match universalDecodeWord rest with
        | some (left, []) => universalAccepts P left (List.ofFn y) T
        | _ => False

theorem universalMachine_encode_program_left
    (P : UniversalProgram) (left : List Bool) (T K : ℕ)
  (y : Fin K → Bool) :
    universalMachine (universalEncodeProgram P ++ universalEncodeWord left) T K y =
      universalAccepts P left (List.ofFn y) T := by
  simp only [universalMachine, universalDecodeProgram_encode]
  have hdecode : universalDecodeWord (universalEncodeWord left) =
      some (left, []) := by
    simpa using (universalDecodeWord_encode left [])
  rw [hdecode]

/-- A finite machine table, compiled and encoded as the explicit input, is simulated exactly by
`universalMachine`: it accepts at time `T` iff the table reaches its accept state after `T`
steps. -/
theorem universalMachine_tableProgram
    (A : UniversalMachineTable) (left : List Bool) (T K : ℕ)
    (y : Fin K → Bool) :
    universalMachine
        (universalEncodeProgram (universalTableProgram A) ++ universalEncodeWord left)
        T K y =
      ((universalTableRun A T
        (UniversalTableConfig.load A left (List.ofFn y))).state = A.acceptState) := by
  rw [universalMachine_encode_program_left]
  exact propext (universalAccepts_tableProgram A left (List.ofFn y) T)

theorem universalEncodedAccepts_eq_universalMachine
    (I : UniversalInput) (T : ℕ) :
    universalEncodedAccepts (universalEncodeInput I) T =
      universalMachine
        (universalEncodeProgram I.program ++ universalEncodeWord I.leftInput)
        T I.rightInput.length I.rightInput.get := by
  rw [universalEncodedAccepts_encode]
  simpa using (universalMachine_encode_program_left I.program I.leftInput T
    I.rightInput.length I.rightInput.get).symm

end
end
end PCP.BGHSV05
