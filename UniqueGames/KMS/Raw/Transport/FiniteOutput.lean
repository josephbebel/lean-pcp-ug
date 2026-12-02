import UniqueGames.KMS.Raw.Physical.Finite

/-!
# UniqueGames.KMS: universal-table compilation of the finite physical source/output runtime

This leaf compiles the validated finite cursor transition system into the existing one-tape
Turing-machine and universal-table interfaces.  The source remains the explicit machine parameter
at this boundary. `ExecutableRawFinitePhysicalSourceOutputUniversalInput.lean` supplies
the self-delimiting input integration.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration

noncomputable section

def rawFinitePhysicalSourceRelationTableOutputMachine
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    TuringMachine Bool (RawFinitePhysicalSourceRelationTableOutputState n m ell k source) :=
  { δ := fun state cell =>
      (rawFinitePhysicalSourceRelationTableOutputStep source state, cell, .stay) }

theorem rawFinitePhysicalSourceRelationTableOutputMachine_run
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (steps : ℕ)
    (config : TapeConfig Bool (RawFinitePhysicalSourceRelationTableOutputState n m ell k source)) :
    TapeConfig.run (rawFinitePhysicalSourceRelationTableOutputMachine hell source) steps config =
      { tape := config.tape
        head := config.head
        state := rawFinitePhysicalSourceRelationTableOutputRun hell source steps config.state } := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run, ih]
      simp [rawFinitePhysicalSourceRelationTableOutputMachine, TapeConfig.step,
        TapeConfig.move, rawFinitePhysicalSourceRelationTableOutputRun,
        Function.update_eq_self]

noncomputable def rawFinitePhysicalSourceRelationTableOutputUniversalTable
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    UniversalMachineTable :=
  universalTableOfTuringMachine
    (rawFinitePhysicalSourceRelationTableOutputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell source)
    (rawFinitePhysicalSourceRelationTableOutputInitial
      (n := n) (m := m) (ell := ell) (k := k) hell source)

theorem rawFinitePhysicalSourceRelationTableOutputUniversalRun_initial_eq_run
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    universalTableRun
        (rawFinitePhysicalSourceRelationTableOutputUniversalTable
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source)
        (UniversalTableConfig.load
          (rawFinitePhysicalSourceRelationTableOutputUniversalTable
            (n := n) (m := m) (ell := ell) (k := k) hell source) [] []) =
      universalTableConfigOfTape
        (rawFinitePhysicalSourceRelationTableOutputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawFinitePhysicalSourceRelationTableOutputInitial
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        { tape := (TapeConfig.loadWord false
            (rawFinitePhysicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) hell source) []).tape
          head := 0
          state := rawFinitePhysicalSourceRelationTableOutputRun hell source
            (rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source)
            (rawFinitePhysicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) hell source) } := by
  unfold rawFinitePhysicalSourceRelationTableOutputUniversalTable
  rw [universalTableRun_loaded_of_tape
    (rawFinitePhysicalSourceRelationTableOutputMachine
      (n := n) (m := m) (ell := ell) (k := k) hell source)
    (rawFinitePhysicalSourceRelationTableOutputInitial
      (n := n) (m := m) (ell := ell) (k := k) hell source) []
    (rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source)]
  have hrun := rawFinitePhysicalSourceRelationTableOutputMachine_run
    (n := n) (m := m) (ell := ell) (k := k) hell source
    (rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source)
    (TapeConfig.loadWord false
      (rawFinitePhysicalSourceRelationTableOutputInitial
        (n := n) (m := m) (ell := ell) (k := k) hell source) [])
  simp only [TapeConfig.loadWord] at hrun ⊢
  rw [hrun]

theorem rawFinitePhysicalSourceRelationTableOutputUniversalRun_initial_eq_terminal
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    universalTableRun
        (rawFinitePhysicalSourceRelationTableOutputUniversalTable
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source)
        (UniversalTableConfig.load
          (rawFinitePhysicalSourceRelationTableOutputUniversalTable
            (n := n) (m := m) (ell := ell) (k := k) hell source) [] []) =
      universalTableConfigOfTape
        (rawFinitePhysicalSourceRelationTableOutputMachine
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        (rawFinitePhysicalSourceRelationTableOutputInitial
          (n := n) (m := m) (ell := ell) (k := k) hell source)
        { tape := (TapeConfig.loadWord false
            (rawFinitePhysicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) hell source) []).tape
          head := 0
          state := if _hcard : rawSourceRowsCardMachineValid? source = true then
            if _hthin : rawSourceThinPhysical? source = true then
              if _hdegree : rawSourceDegreePhysical? source = true then
                .halted (some ⟨rawCanonicalSourceRelationTableOutputTable
                    (ell := ell) (k := k) source,
                  fixedWidthRelationTableWire
                    (rawCanonicalSourceRelationTableOutputTable
                      (ell := ell) (k := k) source)⟩)
              else .halted none
            else .halted none
          else .halted none } := by
  rw [rawFinitePhysicalSourceRelationTableOutputUniversalRun_initial_eq_run]
  rw [rawFinitePhysicalSourceRelationTableOutputRun_initial_eq_wire]

end
end ComputationalEncoding
end UniqueGames.KMS
