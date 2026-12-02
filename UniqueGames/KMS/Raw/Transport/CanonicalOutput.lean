import UniqueGames.KMS.Raw.Physical.CanonicalEndpoint

/-!
# UniqueGames.KMS: universal consumer for the canonical raw source-to-output runtime

The finite-control source/output phase is compiled into the existing universal-machine table.
The universal endpoint keeps the exact branch-specific terminal result from the source runtime;
it does not add a proof-carrying state or replace the fixed-width output wire by a cardinality
majorant.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

noncomputable section

def rawCanonicalSourceRelationTableOutputMachine
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    TuringMachine Bool (RawCanonicalSourceRelationTableOutputState n m ell k) :=
  { δ := fun state cell =>
      (rawCanonicalSourceRelationTableOutputStep state, cell, .stay) }

theorem rawCanonicalSourceRelationTableOutputRun_step_commute
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (state : RawCanonicalSourceRelationTableOutputState n m ell k) :
    rawCanonicalSourceRelationTableOutputRun hell steps
        (rawCanonicalSourceRelationTableOutputStep state) =
      rawCanonicalSourceRelationTableOutputStep
        (rawCanonicalSourceRelationTableOutputRun hell steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawCanonicalSourceRelationTableOutputRun]
      exact ih (state := rawCanonicalSourceRelationTableOutputStep state)

theorem rawCanonicalSourceRelationTableOutputMachine_run
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (config : TapeConfig Bool (RawCanonicalSourceRelationTableOutputState n m ell k)) :
    TapeConfig.run (rawCanonicalSourceRelationTableOutputMachine hell) steps config =
      { tape := config.tape
        head := config.head
        state := rawCanonicalSourceRelationTableOutputRun hell steps config.state } := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run, ih]
      simp [rawCanonicalSourceRelationTableOutputMachine, TapeConfig.step,
        TapeConfig.move, rawCanonicalSourceRelationTableOutputRun,
        Function.update_eq_self]

noncomputable def rawCanonicalSourceRelationTableOutputUniversalTable
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) : UniversalMachineTable :=
  universalTableOfTuringMachine
    (rawCanonicalSourceRelationTableOutputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell)
    (rawCanonicalSourceRelationTableOutputInitial
      (n := n) (m := m) (ell := ell) (k := k) source)

theorem rawCanonicalSourceRelationTableOutputUniversalRun_initial_eq_run
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    universalTableRun
        (rawCanonicalSourceRelationTableOutputUniversalTable
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawCanonicalSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) source)
        (UniversalTableConfig.load
          (rawCanonicalSourceRelationTableOutputUniversalTable
            (n := n) (m := m) (ell := ell) (k := k) hell source) [] []) =
      universalTableConfigOfTape
        (rawCanonicalSourceRelationTableOutputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell)
        (rawCanonicalSourceRelationTableOutputInitial
          (n := n) (m := m) (ell := ell) (k := k) source)
        { tape := (TapeConfig.loadWord false
            (rawCanonicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) source) []).tape
          head := 0
          state := rawCanonicalSourceRelationTableOutputRun hell
            (rawCanonicalSourceRelationTableOutputTransitionCount
              (ell := ell) (k := k) source)
            (rawCanonicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) source) } := by
  unfold rawCanonicalSourceRelationTableOutputUniversalTable
  rw [universalTableRun_loaded_of_tape
    (rawCanonicalSourceRelationTableOutputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell)
    (rawCanonicalSourceRelationTableOutputInitial
      (n := n) (m := m) (ell := ell) (k := k) source) []
    (rawCanonicalSourceRelationTableOutputTransitionCount
      (ell := ell) (k := k) source)]
  have hrun := rawCanonicalSourceRelationTableOutputMachine_run
    (n := n) (m := m) (ell := ell) (k := k) hell
    (rawCanonicalSourceRelationTableOutputTransitionCount
      (ell := ell) (k := k) source)
    (TapeConfig.loadWord false
      (rawCanonicalSourceRelationTableOutputInitial
        (n := n) (m := m) (ell := ell) (k := k) source) [])
  simp only [TapeConfig.loadWord] at hrun ⊢
  rw [hrun]

theorem rawCanonicalSourceRelationTableOutputUniversalRun_initial_eq_terminal
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    universalTableRun
        (rawCanonicalSourceRelationTableOutputUniversalTable
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawCanonicalSourceRelationTableOutputTransitionCount
          (ell := ell) (k := k) source)
        (UniversalTableConfig.load
          (rawCanonicalSourceRelationTableOutputUniversalTable
            (n := n) (m := m) (ell := ell) (k := k) hell source) [] []) =
      universalTableConfigOfTape
        (rawCanonicalSourceRelationTableOutputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell)
        (rawCanonicalSourceRelationTableOutputInitial
          (n := n) (m := m) (ell := ell) (k := k) source)
        { tape := (TapeConfig.loadWord false
            (rawCanonicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) source) []).tape
          head := 0
          state := if hcard : rawSourceRowsCardMachineValid? source = true then
            if hthin : rawSourceThinPhysical? source = true then
              if hdegree : rawSourceDegreePhysical? source = true then
                .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                    (ell := ell) (k := k) source,
                  fixedWidthRelationTableWire
                    (rawCanonicalSourceRelationTableOutputTable
                      (ell := ell) (k := k) source)⟩)
              else .halted none
            else .halted none
          else .halted none } := by
  rw [rawCanonicalSourceRelationTableOutputUniversalRun_initial_eq_run]
  rw [rawCanonicalSourceRelationTableOutputRun_initial_eq_wire]

end
end ComputationalEncoding
end UniqueGames.KMS
