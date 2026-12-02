import UniqueGames.KMS.SourceCheck.Thinness.RowCopy

/-!
# Khot–Minzer–Safra (KMS): the pair scanner on copied rows

The thinness check of the source instance asks that any two distinct equations share at most one
variable. Copying an equation's row onto a work tape leaves a unary prefix in front of it. This
file shows that the two-tape pair scanner `rawSourcePairBinaryUniversalTable` gives the same
result when both tapes carry such prefixes and its heads start just past them
(`rawSourcePairBinaryRunState_shift_prefixes`), and concludes that on two copied rows it accepts
exactly when the two equations share at most one variable
(`rawSourcePairBinaryUniversalRun_twoCopiedRows_accept_iff`). No running-time bound is stated
here.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- Reading an appended list at offset `left.length + index` reads `right` at `index`. -/
theorem list_getD_append_right
    {α : Type*} (left right : List α) (index : ℕ) (default : α) :
    (left ++ right).getD (left.length + index) default = right.getD index default := by
  induction left generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.length_cons, List.cons_append, Nat.succ_add]
      simpa using ih (index := index)

/-- Prepending prefixes to both tapes and shifting both heads by the prefix lengths does not change
the state reached by the pair scanner. -/
theorem rawSourcePairBinaryRunState_shift_prefixes
    (leftPrefix rightPrefix left right : List Bool)
    (steps leftHead rightHead : ℕ) (state : RawSourcePairBinaryState) :
    rawSourcePairBinaryRunState
      (leftPrefix ++ left) (rightPrefix ++ right) steps
      (leftPrefix.length + leftHead) (rightPrefix.length + rightHead) state =
      rawSourcePairBinaryRunState left right steps leftHead rightHead state := by
  induction steps generalizing leftHead rightHead state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourcePairBinaryRunState]
      have hleft :
          rawSourceRowBinaryTape (leftPrefix ++ left)
              (leftPrefix.length + leftHead) =
            rawSourceRowBinaryTape left leftHead := by
        exact list_getD_append_right leftPrefix left leftHead false
      have hright :
          rawSourceRowBinaryTape (rightPrefix ++ right)
              (rightPrefix.length + rightHead) =
            rawSourceRowBinaryTape right rightHead := by
        exact list_getD_append_right rightPrefix right rightHead false
      rw [hleft, hright]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (ih (leftHead := leftHead + 1) (rightHead := rightHead + 1)
          (state := rawSourcePairBinaryNext state
            (rawSourceRowBinaryTape left leftHead)
            (rawSourceRowBinaryTape right rightHead)))

/-- On two copied rows `e`, `e'` (each preceded by a unary prefix, heads just past it), the pair
scanner accepts after `3 * (n + 2)` steps if and only if the equations `e` and `e'` share at most
one variable. -/
theorem rawSourcePairBinaryRunState_twoCopiedRows_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (leftRows rightRows : List (Fin m)) (e e' : Fin m) :
    rawSourcePairBinaryRunState
        (universalUnaryNat leftRows.length ++
          rawSourceRowBinaryWord
            (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
        (universalUnaryNat rightRows.length ++
          rawSourceRowBinaryWord
            (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]))
        (3 * (n + 2)) (leftRows.length + 1) (rightRows.length + 1) (.first .zero) =
      .accept ↔
        ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  have hleft : (universalUnaryNat leftRows.length).length = leftRows.length + 1 := by
    simp [universalUnaryNat]
  have hright : (universalUnaryNat rightRows.length).length = rightRows.length + 1 := by
    simp [universalUnaryNat]
  rw [← hleft, ← hright]
  change (rawSourcePairBinaryRunState
      (universalUnaryNat leftRows.length ++
        rawSourceRowBinaryWord
          (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
      (universalUnaryNat rightRows.length ++
        rawSourceRowBinaryWord
          (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]))
      (3 * (n + 2))
      ((universalUnaryNat leftRows.length).length + 0)
      ((universalUnaryNat rightRows.length).length + 0) (.first .zero) = .accept) ↔ _
  rw [rawSourcePairBinaryRunState_shift_prefixes]
  exact rawSourcePairBinaryRunState_sourceRows_accept_iff bits e e'

/-- The universal-table run of the pair scanner on two copied rows: its configuration after
`3 * (n + 2)` steps, with both heads advanced by that many cells. -/
theorem rawSourcePairBinaryUniversalRun_twoCopiedRows
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (leftRows rightRows : List (Fin m)) (e e' : Fin m) :
    universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
        (rawSourcePairBinaryUniversalConfig
          (rawSourceRowBinaryTape
            (universalUnaryNat leftRows.length ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])))
          (rawSourceRowBinaryTape
            (universalUnaryNat rightRows.length ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker])))
          (leftRows.length + 1) (rightRows.length + 1) (.first .zero)) =
      rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape
          (universalUnaryNat leftRows.length ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])))
        (rawSourceRowBinaryTape
          (universalUnaryNat rightRows.length ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker])))
        (leftRows.length + 1 + 3 * (n + 2))
        (rightRows.length + 1 + 3 * (n + 2))
        (rawSourcePairBinaryRunState
          (universalUnaryNat leftRows.length ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]))
          (universalUnaryNat rightRows.length ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker]))
          (3 * (n + 2)) (leftRows.length + 1) (rightRows.length + 1) (.first .zero)) := by
  exact rawSourcePairBinaryUniversalRun _ _ _ _ _ _

/-- The universal-table form of `rawSourcePairBinaryRunState_twoCopiedRows_accept_iff`: the pair
scanner reaches its accepting state on two copied rows if and only if the equations share at most
one variable. -/
theorem rawSourcePairBinaryUniversalRun_twoCopiedRows_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (leftRows rightRows : List (Fin m)) (e e' : Fin m) :
    (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
      (rawSourcePairBinaryUniversalConfig
        (rawSourceRowBinaryTape
          (universalUnaryNat leftRows.length ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])))
        (rawSourceRowBinaryTape
          (universalUnaryNat rightRows.length ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker])))
        (leftRows.length + 1) (rightRows.length + 1) (.first .zero))).state =
        rawSourcePairBinaryUniversalTable.acceptState ↔
      ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e' ≤ 1 := by
  rw [rawSourcePairBinaryUniversalRun_twoCopiedRows]
  simp only [rawSourcePairBinaryUniversalConfig, rawSourcePairBinaryUniversalTable]
  have hrun := rawSourcePairBinaryRunState_twoCopiedRows_accept_iff
    bits leftRows rightRows e e'
  constructor
  · intro h
    apply hrun.mp
    have h' := (Fintype.equivFin RawSourcePairBinaryState).injective h
    simpa using h'
  · intro h
    exact congrArg (Fintype.equivFin RawSourcePairBinaryState) (hrun.mpr h)

end
end ComputationalEncoding
end UniqueGames.KMS
