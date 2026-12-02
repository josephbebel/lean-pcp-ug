import UniqueGames.KMS.SourceCheck.Materialization
import UniqueGames.KMS.SourceCheck.Thinness.RowLookup
import UniqueGames.KMS.SourceCheck.Thinness.RowCopy
import UniqueGames.KMS.SourceCheck.Thinness.Handoff
import UniqueGames.KMS.SourceCheck.Degree.Machine

/-!
# KMS: thinness pair cursor on the materialized source rows

Part of the machine checking that a KMS source instance is thin, i.e. that two distinct source
rows share at most one variable coordinate
(`ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1`).
The universal row lookup scans the tagged source rows in the order of `Raw.finList`, which is
descending, so a row index `e` is found at position `m - 1 - e.val`. This file proves that
positional decomposition of the row list, the lookup and copy of the first row `e`, the lookup of
the second row `e'` with the copy of `e` as workspace, a rewind of the left head, and the final
pair scanner. The main result, `rawSourceThinPairCursor_materialized_accept_iff`, states that the
composed run accepts exactly when rows `e` and `e'` share at most one coordinate.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- The rows listed before `e` in `Raw.finList m`, i.e. the first `m - 1 - e.val` entries. -/
def rawSourceThinRowsBefore (m : ℕ) (e : Fin m) : List (Fin m) :=
  (ExecutableSourceEncoding.Raw.finList m).take (m - 1 - e.val)

/-- The rows listed after `e` in `Raw.finList m`. -/
def rawSourceThinRowsAfter (m : ℕ) (e : Fin m) : List (Fin m) :=
  (ExecutableSourceEncoding.Raw.finList m).drop (m - 1 - e.val + 1)

theorem rawSourceThinRowsBefore_length (m : ℕ) (e : Fin m) :
    (rawSourceThinRowsBefore m e).length = m - 1 - e.val := by
  simp [rawSourceThinRowsBefore, rawFinList_length]
  omega

/-- `Raw.finList m` splits as the rows before `e`, then `e`, then the rows after `e`. -/
theorem rawSourceThinRows_decomposition (m : ℕ) (e : Fin m) :
    rawSourceThinRowsBefore m e ++ [e] ++ rawSourceThinRowsAfter m e =
      ExecutableSourceEncoding.Raw.finList m := by
  have hindex : m - 1 - e.val <
      (ExecutableSourceEncoding.Raw.finList m).length := by
    simp [rawFinList_length]
    omega
  have h := rawSourceDegreeList_take_getD_drop_succ
    (ExecutableSourceEncoding.Raw.finList m) (m - 1 - e.val) e hindex
  rw [rawSourceFinList_getD_wirePosition e] at h
  simpa [rawSourceThinRowsBefore, rawSourceThinRowsAfter] using h

theorem rawSourceThinRows_tape_decomposition {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowsTapeWord bits =
      rawSourceRowsTapeWordFromRows bits
        (rawSourceThinRowsBefore m e ++ [e] ++ rawSourceThinRowsAfter m e) := by
  rw [rawSourceThinRows_decomposition]
  rfl

theorem rawSourceThinRowLookupUniversalRun_materialized {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    universalTableRun rawSourceRowLookupUniversalTable
        (3 * ((m - 1 - e.val) * (n + 2)) + 1)
        (UniversalTableConfig.load rawSourceRowLookupUniversalTable
          (universalUnaryNat (m - 1 - e.val))
          (rawSourceRowBinaryWord
            (rawSourceRowsMaterializeFromList n m (List.ofFn bits)))) =
      rawSourceRowLookupUniversalConfig
        (universalLoadTape (universalUnaryNat (m - 1 - e.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        (m - 1 - e.val)
        (3 * ((m - 1 - e.val) * (n + 2))) .accept := by
  rw [rawSourceRowsMaterializeFromList_ofFn]
  rw [rawSourceThinRows_tape_decomposition bits e]
  have hrun := rawSourceRowLookupUniversalRun_target bits
    (rawSourceThinRowsBefore m e) e (rawSourceThinRowsAfter m e)
  simpa [rawSourceThinRowsBefore_length, List.append_assoc] using hrun

theorem rawSourceThinRowCopyRunVisible_materialized {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowCopyRunVisible (1 + 3 * (n + 2))
        { leftTape := universalLoadTape
            (universalUnaryNat (m - 1 - e.val))
          rightTape := rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (rawSourceRowsMaterializeFromList n m (List.ofFn bits)))
          leftHead := m - 1 - e.val
          rightHead := 3 * ((m - 1 - e.val) * (n + 2))
          state := .seek } =
      { leftTape := universalLoadTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        leftHead := m - 1 - e.val + 1 + 3 * (n + 2)
        rightHead := 3 * ((m - 1 - e.val) * (n + 2)) + 3 * (n + 1)
        state := .done } := by
  rw [rawSourceRowsMaterializeFromList_ofFn]
  rw [rawSourceThinRows_tape_decomposition bits e]
  simpa [rawSourceThinRowsBefore_length, List.append_assoc] using
    (rawSourceRowCopyRunVisible_target bits
    (rawSourceThinRowsBefore m e) e (rawSourceThinRowsAfter m e))

theorem rawSourceRowLookupRunState_shift_left_prefix
    (pre left right : List Bool) (steps leftHead rightHead : ℕ)
    (state : RawSourceRowLookupState) :
    rawSourceRowLookupRunState (pre ++ left) right steps
        { leftHead := pre.length + leftHead, rightHead := rightHead, state := state } =
      { leftHead :=
          (rawSourceRowLookupRunState left right steps
            { leftHead := leftHead, rightHead := rightHead, state := state }).leftHead +
            pre.length
        rightHead :=
          (rawSourceRowLookupRunState left right steps
            { leftHead := leftHead, rightHead := rightHead, state := state }).rightHead
        state :=
          (rawSourceRowLookupRunState left right steps
            { leftHead := leftHead, rightHead := rightHead, state := state }).state } := by
  induction steps generalizing leftHead rightHead state with
  | zero => simp [rawSourceRowLookupRunState, Nat.add_comm]
  | succ steps ih =>
      simp only [rawSourceRowLookupRunState]
      have hleft :
          universalLoadTape (pre ++ left) (pre.length + leftHead) =
            universalLoadTape left leftHead := by
        simp only [universalLoadTape]
        exact list_getD_append_right pre left leftHead false
      rw [hleft]
      let action := rawSourceRowLookupAction state
        (universalLoadTape left leftHead)
        (rawSourceRowBinaryTape right rightHead)
      have hmove := rawSourceRowLookupAction_left_move_right_or_stay
        state (universalLoadTape left leftHead) (rawSourceRowBinaryTape right rightHead)
      rcases hmove with hmove | hmove
      · rw [show universalMove (pre.length + leftHead) action.2.1 =
            universalMove leftHead action.2.1 + pre.length by
            simp [action, hmove, universalMove, Nat.add_comm, Nat.add_left_comm,
              Nat.add_assoc]]
        convert ih (leftHead := universalMove leftHead action.2.1)
          (rightHead := universalMove rightHead action.2.2) (state := action.1) using 1 ;
          simp [action, hmove, universalMove, Nat.add_comm, Nat.add_left_comm]
      · rw [show universalMove (pre.length + leftHead) action.2.1 =
            universalMove leftHead action.2.1 + pre.length by
            simp [action, hmove, universalMove, Nat.add_comm]]
        convert ih (leftHead := universalMove leftHead action.2.1)
          (rightHead := universalMove rightHead action.2.2) (state := action.1) using 1 ;
          simp [action, hmove, universalMove, Nat.add_comm]

theorem rawSourceThinSecondRowLookupWithFirstWorkspace_materialized {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e e' : Fin m) :
    universalTableRun rawSourceRowLookupUniversalTable
        (3 * ((m - 1 - e'.val) * (n + 2)) + 1)
        (rawSourceRowLookupUniversalConfig
          (universalLoadTape
            (universalUnaryNat (m - 1 - e.val) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
              universalUnaryNat (m - 1 - e'.val)))
          (rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
          ((universalUnaryNat (m - 1 - e.val) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length)
          0 .check) =
      rawSourceRowLookupUniversalConfig
        (universalLoadTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - e'.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
        ((universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length +
          (m - 1 - e'.val))
        (3 * ((m - 1 - e'.val) * (n + 2))) .accept := by
  rw [rawSourceRowsMaterializeFromList_ofFn]
  rw [rawSourceRowLookupUniversalRun
    (steps := 3 * ((m - 1 - e'.val) * (n + 2)) + 1)
    (left := universalUnaryNat (m - 1 - e.val) ++
      rawSourceRowBinaryWord (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
      universalUnaryNat (m - 1 - e'.val))
    (right := rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
    (config :=
      { leftHead :=
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length
        rightHead := 0
        state := .check })]
  have hshift := rawSourceRowLookupRunState_shift_left_prefix
    (pre :=
      universalUnaryNat (m - 1 - e.val) ++
        rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
    (left := universalUnaryNat (m - 1 - e'.val))
    (right := rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
    (steps := 3 * ((m - 1 - e'.val) * (n + 2)) + 1)
    (leftHead := 0) (rightHead := 0) (state := .check)
  simp only [Nat.add_zero] at hshift
  rw [hshift]
  have hrun := rawSourceRowLookupRunState_skip_rows_accept bits
    (rawSourceThinRowsBefore m e') e' (rawSourceThinRowsAfter m e')
  have hrun_norm :
      rawSourceRowLookupRunState (universalUnaryNat (rawSourceThinRowsBefore m e').length)
          (rawSourceRowBinaryWord
            (rawSourceRowsTapeWordFromRows bits
              (rawSourceThinRowsBefore m e' ++ [e'] ++ rawSourceThinRowsAfter m e')))
          (3 * ((rawSourceThinRowsBefore m e').length * (n + 2)) + 1)
          { leftHead := 0, rightHead := 0, state := .check } =
        { leftHead := (rawSourceThinRowsBefore m e').length
          rightHead := 3 * ((rawSourceThinRowsBefore m e').length * (n + 2))
          state := .accept } := by
    simpa [List.append_assoc] using hrun
  rw [← rawSourceThinRows_tape_decomposition bits e'] at hrun_norm
  have hrun' :
      rawSourceRowLookupRunState (universalUnaryNat (m - 1 - e'.val))
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits))
          (3 * ((m - 1 - e'.val) * (n + 2)) + 1)
          { leftHead := 0, rightHead := 0, state := .check } =
        { leftHead := m - 1 - e'.val
          rightHead := 3 * ((m - 1 - e'.val) * (n + 2))
          state := .accept } := by
    simpa [rawSourceThinRowsBefore_length, List.append_assoc] using hrun_norm
  rw [hrun']
  simp [List.append_assoc, Nat.add_comm]

/-- A one-state universal-machine table that leaves both tapes unchanged and moves the left head
one cell left per step (the right head stays). -/
def rawSourceThinLeftRewindUniversalTable : UniversalMachineTable :=
  { stateCount := 1
    startState := ⟨0, by decide⟩
    acceptState := ⟨0, by decide⟩
    transition := fun _ left right =>
      { nextState := ⟨0, by decide⟩
        writeLeft := left
        writeRight := right
        moveLeft := .left
        moveRight := .stay } }

/-- The configuration of `rawSourceThinLeftRewindUniversalTable` with the given tapes and heads. -/
def rawSourceThinLeftRewindUniversalConfig
    (left right : ℕ → Bool) (leftHead rightHead : ℕ) :
    UniversalTableConfig rawSourceThinLeftRewindUniversalTable :=
  { leftTape := left
    rightTape := right
    leftHead := leftHead
    rightHead := rightHead
    state := ⟨0, by decide⟩ }

theorem rawSourceThinLeftRewindUniversalStep
    (left right : ℕ → Bool) (leftHead rightHead : ℕ) :
    universalTableStep
        (rawSourceThinLeftRewindUniversalConfig left right leftHead rightHead) =
      rawSourceThinLeftRewindUniversalConfig left right (leftHead - 1) rightHead := by
  simp [universalTableStep, rawSourceThinLeftRewindUniversalConfig,
    rawSourceThinLeftRewindUniversalTable, universalMove]

theorem rawSourceThinLeftRewindUniversalRun
    (left right : ℕ → Bool) (steps leftHead rightHead : ℕ) :
    universalTableRun rawSourceThinLeftRewindUniversalTable steps
        (rawSourceThinLeftRewindUniversalConfig left right leftHead rightHead) =
      rawSourceThinLeftRewindUniversalConfig left right (leftHead - steps) rightHead := by
  induction steps generalizing leftHead rightHead with
  | zero => rfl
  | succ steps ih =>
      rw [universalTableRun, rawSourceThinLeftRewindUniversalStep, ih]
      congr 1
      omega

theorem rawSourceThinPairFirstWorkspaceRewind_materialized {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e e' : Fin m) :
    universalTableRun rawSourceThinLeftRewindUniversalTable
        ((m - 1 - e'.val) + 3 * (n + 2))
        (rawSourceThinLeftRewindUniversalConfig
          (universalLoadTape
            (universalUnaryNat (m - 1 - e.val) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
              universalUnaryNat (m - 1 - e'.val)))
          (rawSourceRowBinaryTape
            (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
          ((universalUnaryNat (m - 1 - e.val) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length +
            (m - 1 - e'.val))
          (3 * ((m - 1 - e'.val) * (n + 2)))) =
      rawSourceThinLeftRewindUniversalConfig
        (universalLoadTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - e'.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        (m - 1 - e.val + 1)
        (3 * ((m - 1 - e'.val) * (n + 2))) := by
  rw [rawSourceThinLeftRewindUniversalRun]
  simp only [List.length_append]
  rw [rawSourceRowBinaryWord_length]
  simp only [List.length_append]
  rw [rawSourceRowWord_length]
  simp [universalUnaryNat, Nat.mul_add]
  congr 1
  omega

theorem rawSourceThinPairLookupRewind_materialized {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e e' : Fin m) :
    let lookup := universalTableRun rawSourceRowLookupUniversalTable
      (3 * ((m - 1 - e'.val) * (n + 2)) + 1)
      (rawSourceRowLookupUniversalConfig
        (universalLoadTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - e'.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
        ((universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length)
        0 .check)
    universalTableRun rawSourceThinLeftRewindUniversalTable
        ((m - 1 - e'.val) + 3 * (n + 2))
        (rawSourceThinLeftRewindUniversalConfig
          lookup.leftTape lookup.rightTape lookup.leftHead lookup.rightHead) =
      rawSourceThinLeftRewindUniversalConfig
        (universalLoadTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - e'.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        (m - 1 - e.val + 1)
        (3 * ((m - 1 - e'.val) * (n + 2))) := by
  dsimp
  rw [rawSourceThinSecondRowLookupWithFirstWorkspace_materialized]
  simp only [rawSourceRowLookupUniversalConfig]
  rw [rawSourceThinLeftRewindUniversalRun]
  simp only [List.length_append]
  rw [rawSourceRowBinaryWord_length]
  simp only [List.length_append]
  rw [rawSourceRowWord_length]
  simp [universalUnaryNat, Nat.mul_add]
  congr 1
  · rw [rawSourceRowsMaterializeFromList_ofFn]
  · omega

theorem rawSourcePairBinaryRunState_right_append
    (left right tail : List Bool) (steps leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState)
    (hbound : rightHead + steps ≤ right.length) :
    rawSourcePairBinaryRunState left (right ++ tail) steps leftHead rightHead state =
      rawSourcePairBinaryRunState left right steps leftHead rightHead state := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourcePairBinaryRunState]
      have hcell :
          rawSourceRowBinaryTape (right ++ tail) rightHead =
            rawSourceRowBinaryTape right rightHead := by
        exact list_getD_append_left right tail rightHead (by omega) false
      rw [hcell]
      rw [ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
        (state := rawSourcePairBinaryNext state
          (rawSourceRowBinaryTape left leftHead)
          (rawSourceRowBinaryTape right rightHead)) (by omega)]

theorem rawSourcePairBinaryRunState_left_append
    (left tail right : List Bool) (steps leftHead rightHead : ℕ)
    (state : RawSourcePairBinaryState)
    (hbound : leftHead + steps ≤ left.length) :
    rawSourcePairBinaryRunState (left ++ tail) right steps leftHead rightHead state =
      rawSourcePairBinaryRunState left right steps leftHead rightHead state := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourcePairBinaryRunState]
      have hcell :
          rawSourceRowBinaryTape (left ++ tail) leftHead =
            rawSourceRowBinaryTape left leftHead := by
        exact list_getD_append_left left tail leftHead (by omega) false
      rw [hcell]
      rw [ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
        (state := rawSourcePairBinaryNext state
          (rawSourceRowBinaryTape left leftHead)
          (rawSourceRowBinaryTape right rightHead)) (by omega)]

/-- The pair scanner, started on the copy of row `e` and at row `e'` of the materialized row tape,
accepts exactly when `e` and `e'` share at most one variable coordinate. -/
theorem rawSourceThinPairMixedScanner_materialized_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e e' : Fin m) :
    (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
      (rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])))
        (rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        (m - 1 - e.val + 1)
        (3 * ((m - 1 - e'.val) * (n + 2))) (.first .zero))).state =
        rawSourcePairBinaryUniversalTable.acceptState ↔
      ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  have hrows := rawSourceThinRows_tape_decomposition bits e'
  have hprefix := rawSourceRowsTapeWordFromRows_prefix bits
    (rawSourceThinRowsBefore m e') e' (rawSourceThinRowsAfter m e')
  have hprefix' :
      rawSourceRowsTapeWordFromRows bits
          (rawSourceThinRowsBefore m e' ++ [e'] ++ rawSourceThinRowsAfter m e') =
        rawSourceRowsSkippedCells bits (rawSourceThinRowsBefore m e') ++
          rawSourceRowWord bits e' ++
          rawSourceRowsContinuation bits (rawSourceThinRowsAfter m e') := by
    simpa [List.append_assoc] using hprefix
  have hright :
      rawSourceRowBinaryWord (rawSourceRowsTapeWord bits) =
        rawSourceRowBinaryWord (rawSourceRowsSkippedCells bits
          (rawSourceThinRowsBefore m e')) ++
          rawSourceRowBinaryWord (rawSourceRowWord bits e' ++
            rawSourceRowsContinuation bits (rawSourceThinRowsAfter m e')) := by
    rw [hrows, hprefix']
    simp [rawSourceRowBinaryWord, List.flatMap_append, List.append_assoc]
  have hskip :
      (rawSourceRowBinaryWord (rawSourceRowsSkippedCells bits
        (rawSourceThinRowsBefore m e'))).length =
        3 * ((m - 1 - e'.val) * (n + 2)) := by
    rw [rawSourceRowBinaryWord_length, rawSourceRowsSkippedCells_length,
      rawSourceThinRowsBefore_length]
  rw [hright, rawSourcePairBinaryUniversalRun]
  simp only [rawSourcePairBinaryUniversalConfig, rawSourcePairBinaryUniversalTable]
  have hleft :
      (universalUnaryNat (m - 1 - e.val)).length = m - 1 - e.val + 1 := by
    simp [universalUnaryNat]
  have hshift := rawSourcePairBinaryRunState_shift_prefixes
    (leftPrefix := universalUnaryNat (m - 1 - e.val))
    (rightPrefix := rawSourceRowBinaryWord (rawSourceRowsSkippedCells bits
      (rawSourceThinRowsBefore m e')))
    (left := rawSourceRowBinaryWord
      (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
    (right := rawSourceRowBinaryWord (rawSourceRowWord bits e' ++
      rawSourceRowsContinuation bits (rawSourceThinRowsAfter m e')))
    (steps := 3 * (n + 2)) (leftHead := 0) (rightHead := 0)
    (state := .first .zero)
  rw [hleft, hskip, Nat.add_zero, Nat.add_zero] at hshift
  simp only [Nat.add_zero] at hshift
  rw [hshift]
  cases htail : rawSourceThinRowsAfter m e' with
  | nil =>
      have hbin :
          rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ rawSourceRowsContinuation bits []) =
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]) := by
        simp [rawSourceRowsContinuation]
      rw [hbin]
      have hrun := rawSourcePairBinaryRunState_sourceRows_accept_iff bits e e'
      constructor
      · intro h
        apply hrun.mp
        exact (Fintype.equivFin RawSourcePairBinaryState).injective h
      · intro h
        exact congrArg (Fintype.equivFin RawSourcePairBinaryState) (hrun.mpr h)
  | cons head tail =>
      have happend := rawSourcePairBinaryRunState_right_append
        (left := rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        (right := rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]))
        (tail := rawSourceRowBinaryWord
          (rawSourceRowWord bits head ++
            rawSourceRowsContinuation bits tail))
        (steps := 3 * (n + 2)) (leftHead := 0) (rightHead := 0)
        (state := .first .zero) (by
          rw [rawSourceRowBinaryWord_length]
          simp [rawSourceRowWord, rawFinList_length])
      have hbin :
          rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ rawSourceRowsContinuation bits (head :: tail)) =
            rawSourceRowBinaryWord
              ((rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]) ++
                (rawSourceRowWord bits head ++ rawSourceRowsContinuation bits tail)) := by
        simp only [rawSourceRowsContinuation]
        congr 1
        simp [List.append_assoc]
      rw [hbin]
      have hsplit :
          rawSourceRowBinaryWord
              ((rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]) ++
                (rawSourceRowWord bits head ++ rawSourceRowsContinuation bits tail)) =
            rawSourceRowBinaryWord
                (rawSourceRowWord bits e' ++ [RawSourceRowCell.separator]) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits head ++ rawSourceRowsContinuation bits tail) := by
        simp [rawSourceRowBinaryWord, List.flatMap_append]
      rw [hsplit, happend]
      have hrun := rawSourcePairBinaryRunState_sourceRows_separator_accept_iff bits e e'
      constructor
      · intro h
        apply hrun.mp
        exact (Fintype.equivFin RawSourcePairBinaryState).injective h
      · intro h
        exact congrArg (Fintype.equivFin RawSourcePairBinaryState) (hrun.mpr h)

/-- Lookup of row `e'`, rewind of the left head, then the pair scanner: starting from the copy of
row `e`, this composed run accepts exactly when rows `e` and `e'` share at most one variable
coordinate. -/
theorem rawSourceThinPairCursor_materialized_accept_iff {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e e' : Fin m) :
    let lookup := universalTableRun rawSourceRowLookupUniversalTable
      (3 * ((m - 1 - e'.val) * (n + 2)) + 1)
      (rawSourceRowLookupUniversalConfig
        (universalLoadTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - e'.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
        ((universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length)
        0 .check)
    let rewind := universalTableRun rawSourceThinLeftRewindUniversalTable
      ((m - 1 - e'.val) + 3 * (n + 2))
      (rawSourceThinLeftRewindUniversalConfig
        lookup.leftTape lookup.rightTape lookup.leftHead lookup.rightHead)
    (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
      (rawSourcePairBinaryUniversalConfig
        rewind.leftTape rewind.rightTape rewind.leftHead rewind.rightHead (.first .zero))).state =
      rawSourcePairBinaryUniversalTable.acceptState ↔
      ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  dsimp
  rw [rawSourceThinPairLookupRewind_materialized]
  simp only [rawSourceThinLeftRewindUniversalConfig]
  change (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
      (rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape
          (universalUnaryNat (m - 1 - e.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - e'.val)))
        (rawSourceRowBinaryTape (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)))
        (m - 1 - e.val + 1)
        (3 * ((m - 1 - e'.val) * (n + 2))) (.first .zero))).state =
      rawSourcePairBinaryUniversalTable.acceptState ↔ _
  rw [rawSourcePairBinaryUniversalRun]
  simp only [rawSourcePairBinaryUniversalConfig]
  rw [rawSourcePairBinaryRunState_left_append]
  · have hscan := rawSourceThinPairMixedScanner_materialized_accept_iff bits e e'
    rw [rawSourcePairBinaryUniversalRun] at hscan
    simp only [rawSourcePairBinaryUniversalConfig] at hscan
    exact hscan
  · simp only [List.length_append]
    rw [rawSourceRowBinaryWord_length]
    simp [universalUnaryNat, rawSourceRowWord_length]

end
end ComputationalEncoding
end UniqueGames.KMS
