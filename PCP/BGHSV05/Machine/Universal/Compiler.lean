import PCP.BGHSV05.Spec.OutputRecord

/-!
# Compiling a one-tape machine into a two-tape universal table

The operational machines of `PCP.BGHSV05.Spec.Operational` have a total one-tape transition
function on `TapeConfig`, while the universal machine of `PCP.BGHSV05.Machine.Universal.TwoTape`
runs a finite two-tape table. Every one-tape machine with a finite state set is such a table: the
right tape is kept blank, and the states are reindexed by the canonical equivalence with `Fin`.
This file defines the compiled table, proves that it simulates the one-tape machine step by step
and over whole runs, and then compiles the output-record verifiers of
`PCP.BGHSV05.Spec.OutputRecord` into table-based verifiers with the same outputs and runtime
bounds. This is independent of the compiler for Complexitylib TMs.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ### Compiling the operational one-tape machine into the universal table -/

/-- The two-tape table of a one-tape machine `M` with finite state set: states are numbered by
`Fintype.equivFin Q`, the left tape runs `M`, and the right tape is never written or moved. The
accept state is set to the start state; no result in this file uses it, since output-record
verifiers read their result from the tape. -/
def universalTableOfTuringMachine {Q : Type*} [DecidableEq Q] [Fintype Q]
    (M : TuringMachine Bool Q) (qStart : Q) : UniversalMachineTable :=
  let e := Fintype.equivFin Q
  { stateCount := Fintype.card Q
    startState := e qStart
    acceptState := e qStart
    transition := fun s left right =>
      let a := M.δ (e.symm s) left
      { nextState := e a.1
        writeLeft := a.2.1
        writeRight := right
        moveLeft := a.2.2
        moveRight := .stay } }

/-- The table configuration corresponding to a one-tape configuration `c`: the left tape and head
are those of `c`, the right tape is blank with its head at `0`. -/
def universalTableConfigOfTape {Q : Type*} [DecidableEq Q] [Fintype Q]
    (M : TuringMachine Bool Q) (qStart : Q) (c : TapeConfig Bool Q) :
    UniversalTableConfig (universalTableOfTuringMachine M qStart) :=
  let e := Fintype.equivFin Q
  { leftTape := c.tape
    rightTape := universalLoadTape []
    leftHead := c.head
    rightHead := 0
    state := e c.state }

theorem universalTableConfigOfTape_load {Q : Type*} [DecidableEq Q] [Fintype Q]
    (M : TuringMachine Bool Q) (qStart : Q) (w : List Bool) :
    universalTableConfigOfTape M qStart (TapeConfig.loadWord false qStart w) =
      UniversalTableConfig.load (universalTableOfTuringMachine M qStart) w [] := by
  rfl

theorem universalTableStep_of_tape {Q : Type*} [DecidableEq Q] [Fintype Q]
    (M : TuringMachine Bool Q) (qStart : Q) (c : TapeConfig Bool Q) :
    universalTableStep
        (universalTableConfigOfTape M qStart c) =
      universalTableConfigOfTape M qStart (TapeConfig.step M c) := by
  simp only [universalTableStep, universalTableConfigOfTape,
    universalTableOfTuringMachine, TapeConfig.step, universalMove, TapeConfig.move]
  simp only [Equiv.symm_apply_apply, Function.update_eq_self]
  rfl

/-- Running the compiled table for `n` steps simulates `n` steps of the one-tape machine. -/
theorem universalTableRun_of_tape {Q : Type*} [DecidableEq Q] [Fintype Q]
    (M : TuringMachine Bool Q) (qStart : Q) (n : ℕ) (c : TapeConfig Bool Q) :
    universalTableRun (universalTableOfTuringMachine M qStart) n
        (universalTableConfigOfTape M qStart c) =
      universalTableConfigOfTape M qStart (TapeConfig.run M n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [universalTableRun, universalTableStep_of_tape, ih]
      rfl

theorem universalTableRun_loaded_of_tape {Q : Type*} [DecidableEq Q] [Fintype Q]
    (M : TuringMachine Bool Q) (qStart : Q) (w : List Bool) (n : ℕ) :
    universalTableRun (universalTableOfTuringMachine M qStart) n
        (UniversalTableConfig.load (universalTableOfTuringMachine M qStart) w []) =
      universalTableConfigOfTape M qStart
        (TapeConfig.run M n (TapeConfig.loadWord false qStart w)) := by
  rw [← universalTableConfigOfTape_load M qStart w]
  exact universalTableRun_of_tape M qStart n _

/-! ### Compiling output-record verifiers -/

/-- The table-based output-record verifier obtained by compiling the machine of an operational
output-record verifier with `universalTableOfTuringMachine`; all other data are kept. -/
def OutputRecordOperationalMachineVerifierSpecification.toUniversalTable
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    [DecidableEq P.Q] [Fintype P.Q] :
    UniversalTableOutputRecordVerifierSpecification M M' r ℓ width :=
  { table := universalTableOfTuringMachine P.machine P.qStart
    inputWord := P.inputWord
    steps := P.steps
    outputStart := P.outputStart
    outputLength := P.outputLength
    defaultOutput := P.defaultOutput }

theorem OutputRecordOperationalMachineVerifierSpecification.toUniversalTable_outputSegment_eq
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    [DecidableEq P.Q] [Fintype P.Q] (hblank : P.blank = false)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    List.ofFn (fun i : Fin (P.outputLength x T K hT R) =>
      (universalTableRun (P.toUniversalTable).table
        (P.steps x T K hT R)
        (UniversalTableConfig.load (P.toUniversalTable).table
          (P.inputWord x T K hT R) [])).leftTape
        (P.outputStart x T K hT R + i.val)) =
      List.ofFn (TapeConfig.readSegment
        (TapeConfig.run P.machine (P.steps x T K hT R)
          (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
        (P.outputStart x T K hT R) (P.outputLength x T K hT R)) := by
  apply congrArg List.ofFn
  funext i
  have hrun := universalTableRun_loaded_of_tape P.machine P.qStart
    (P.inputWord x T K hT R) (P.steps x T K hT R)
  simp only [OutputRecordOperationalMachineVerifierSpecification.toUniversalTable]
  rw [hrun]
  simp [universalTableConfigOfTape, TapeConfig.readSegment, hblank]

theorem OutputRecordOperationalMachineVerifierSpecification.toUniversalTable_binaryRun_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    [DecidableEq P.Q] [Fintype P.Q] (hblank : P.blank = false)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (TapeConfig.readSegment
        (TapeConfig.run P.machine (P.steps x T K hT R)
          (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
        (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
        universalEncodeOutputRecord out) :
    (P.toUniversalTable).binaryRun x T K hT R = out := by
  apply UniversalTableOutputRecordVerifierSpecification.binaryRun_of_encoded
  have hcompiled := P.toUniversalTable_outputSegment_eq hblank x T K hT R
  simpa only [OutputRecordOperationalMachineVerifierSpecification.toUniversalTable] using
    hcompiled.trans hsegment

/-- If the operational verifier's output segment is a valid encoded record, the compiled
verifier's semantic run agrees with the operational verifier's run. Assumes the blank symbol is
`false`. -/
theorem OutputRecordOperationalMachineVerifierSpecification.toUniversalTable_toSemantic_run_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    [DecidableEq P.Q] [Fintype P.Q] (hblank : P.blank = false)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (TapeConfig.readSegment
        (TapeConfig.run P.machine (P.steps x T K hT R)
          (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
        (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
        universalEncodeOutputRecord out) :
    (P.toUniversalTable).toSemantic.run x T K hT R =
      (P.toOperational).run x T K hT R := by
  have htable := P.toUniversalTable_binaryRun_of_encoded hblank x T K hT R out hsegment
  have hop := P.toOperational_run_of_encoded x T K hT R out hsegment
  change ((P.toUniversalTable).binaryRun x T K hT R).toMachine = _
  rw [htable, hop]

/-- Runtime bound for the compiled verifier (blank symbol `false`): if for every input the output
segment of the operational run encodes a record `out`, the step count of the run, the length of
the encoded record and its description size are at most `τ T n`, the query count `out.Q.1` is at
most `q T`, and the time parameter `out.T'` is at most `d T`, then the compiled verifier
satisfies `RuntimeBound` with `τ T n + τ T n + q T * τ T n + d T`. -/
theorem OutputRecordOperationalMachineVerifierSpecification.toUniversalTable_runtimeBound_of_encoded_records
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    [DecidableEq P.Q] [Fintype P.Q] (hblank : P.blank = false)
    (τ : ℕ → ℕ → ℕ) (q d : ℕ → ℕ)
    (hcomponents : ∀ (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K)
      (R : Fin (2 ^ r T)),
      ∃ out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T),
        List.ofFn (TapeConfig.readSegment
          (TapeConfig.run P.machine (P.steps x T K hT R)
            (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
          (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
            universalEncodeOutputRecord out ∧
        P.steps x T K hT R ≤ τ T x.length ∧
        (universalEncodeOutputRecord out).length ≤ τ T x.length ∧
        out.Q.2.toMachine.descriptionSize ≤ τ T x.length ∧
        out.Q.1 ≤ q T ∧
        out.T' ≤ d T) :
    (P.toUniversalTable).RuntimeBound
      (fun T n => τ T n + τ T n + q T * τ T n + d T) := by
  apply (P.toUniversalTable).runtimeBound_of_encoded_records τ q d
  intro x T K hT R
  obtain ⟨out, hsegment, hsteps, houtput, hdescription, hqueries, hdecision⟩ :=
    hcomponents x T K hT R
  have hcompiled := P.toUniversalTable_outputSegment_eq hblank x T K hT R
  refine ⟨out, ?_, hsteps, houtput, hdescription, hqueries, hdecision⟩
  simpa only [OutputRecordOperationalMachineVerifierSpecification.toUniversalTable] using
    hcompiled.trans hsegment

end
end
end PCP.BGHSV05
