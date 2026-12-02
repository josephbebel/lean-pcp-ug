import Grassmann.BilinearForms.Fano.ColumnBranch.TriplePaste

/-!
# Priority pasting of the column functions of several mixed crosses

A list of mixed crosses with one common column direction `v` is recorded as a list of
`MixedColumnCell`s (row direction, branch bit, row function, column function). Their priority
paste `mixedColumnCellPriorityPaste` is the column function that, at a column readout `c`, uses the
column function of the first listed cell whose active half `u ⬝ c ≠ σ` contains `c`, and a fallback
where there is none. Installing the paste in a cell costs at most the sum of that cell's
active-intersection disagreements with the cells before it, and hence at most
`(number of earlier cells + 1)` times the total distance of the family to a common sign function
`g`; for at most seven cells (one per Fano plane) this is at most `7` times the total. The file
ends with the simpler case of a column sketch whose column function is installed in every mixed
cell.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- The data of a mixed cross other than its column direction: a nonzero row direction `u`, a
branch bit `σ`, a row function and a column function. -/
structure MixedColumnCell (p q : ℕ) where
  rowDirection : NonzeroVector p
  branchBit : F2
  rowBranch : (Fin q → F2) → Sign
  columnBranch : (Fin p → F2) → Sign

namespace MixedColumnCell

/-- The mixed cross with the cell's data and column direction `v`. -/
def toCross {p q : ℕ} (cell : MixedColumnCell p q)
    (v : NonzeroVector q) : Cross p q :=
  Cross.mixedCross cell.rowDirection.1 v.1
    cell.rowDirection.2 v.2 cell.branchBit cell.rowBranch cell.columnBranch

/-- The sign function on matrices computed by the mixed cross `cell.toCross v`. -/
def eval {p q : ℕ} (cell : MixedColumnCell p q) (v : NonzeroVector q) :
    MatrixSpace p q → Sign :=
  fun T ↦ cell.toCross v T

/-- The sign function computed by the mixed cross `cell.toCross v` with its column function
replaced by `kappa`. -/
def evalWithColumnBranch
    {p q : ℕ} (cell : MixedColumnCell p q) (v : NonzeroVector q)
    (kappa : (Fin p → F2) → Sign) : MatrixSpace p q → Sign :=
  fun T ↦ Cross.mixedCross cell.rowDirection.1 v.1
    cell.rowDirection.2 v.2 cell.branchBit cell.rowBranch kappa T

end MixedColumnCell

/-- The sum over a list of cells of the Hamming distances from their mixed crosses to `g`. -/
def mixedColumnCellTotalAmbientError
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (v : NonzeroVector q) (g : MatrixSpace p q → Sign) : ℝ :=
  (cells.map (fun cell ↦ hammingDistance (cell.eval v) g)).sum

/-- The total distance of a list of cells to `g` is nonnegative. -/
theorem mixedColumnCellTotalAmbientError_nonneg
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (v : NonzeroVector q) (g : MatrixSpace p q → Sign) :
    0 ≤ mixedColumnCellTotalAmbientError cells v g := by
  induction cells with
  | nil => simp [mixedColumnCellTotalAmbientError]
  | cons cell cells ih =>
      simp only [mixedColumnCellTotalAmbientError, List.map_cons, List.sum_cons]
      exact add_nonneg (hammingDistance_nonneg _ _) ih

/-- The priority paste of a list of cells: at a column readout `c`, the column function of the
first cell whose active half `u ⬝ c ≠ σ` contains `c`, or `fallback c` if there is none. -/
def mixedColumnCellPriorityPaste
    {p q : ℕ} :
    List (MixedColumnCell p q) →
      ((Fin p → F2) → Sign) → (Fin p → F2) → Sign
  | [], fallback => fallback
  | cell :: cells, fallback => fun c ↦
      if dotProduct cell.rowDirection.1 c = cell.branchBit then
        mixedColumnCellPriorityPaste cells fallback c
      else cell.columnBranch c

/-- Putting one more cell `cell` in front of a priority paste increases the target cell's
active-half disagreement with the paste by at most the disagreement of `cell` and `target` on the
intersection of their active halves. Here the fallback is the target's own column function. -/
theorem mixedColumnBranchHalfDisagreement_priorityPaste_cons_le
    {p q : ℕ} (cell : MixedColumnCell p q)
    (cells : List (MixedColumnCell p q)) (target : MixedColumnCell p q) :
    mixedColumnBranchHalfDisagreement target.rowDirection target.branchBit
        target.columnBranch
        (mixedColumnCellPriorityPaste (cell :: cells) target.columnBranch) ≤
      mixedColumnBranchIntersectionDisagreement
          cell.rowDirection target.rowDirection cell.branchBit target.branchBit
          cell.columnBranch target.columnBranch +
        mixedColumnBranchHalfDisagreement target.rowDirection target.branchBit
          target.columnBranch
          (mixedColumnCellPriorityPaste cells target.columnBranch) := by
  unfold mixedColumnBranchHalfDisagreement
    mixedColumnBranchIntersectionDisagreement
  rw [← Probability.avg_add]
  apply Probability.avg_le_avg
  intro c
  simp only [mixedColumnCellPriorityPaste]
  split_ifs <;> simp_all [eq_comm]

/-- The active-half disagreement of a target cell with the priority paste of `cells` (with the
target's own column function as fallback) is at most the sum of its active-intersection
disagreements with the cells of the list. -/
theorem mixedColumnBranchHalfDisagreement_priorityPaste_le_sum
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) :
    mixedColumnBranchHalfDisagreement target.rowDirection target.branchBit
        target.columnBranch
        (mixedColumnCellPriorityPaste cells target.columnBranch) ≤
      (cells.map (fun cell ↦
        mixedColumnBranchIntersectionDisagreement
          cell.rowDirection target.rowDirection cell.branchBit target.branchBit
          cell.columnBranch target.columnBranch)).sum := by
  induction cells with
  | nil =>
      simp [mixedColumnCellPriorityPaste, mixedColumnBranchHalfDisagreement,
        Probability.avg]
  | cons cell cells ih =>
      have hstep := mixedColumnBranchHalfDisagreement_priorityPaste_cons_le
        cell cells target
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Pointwise form of `mixedColumnBranchHalfDisagreement_fullPriorityPaste_eq_prefix`: on the
target's active half, the paste of `before ++ target :: after` with any fallback agrees with the
paste of `before` with fallback `target.columnBranch`. -/
theorem mixedColumnCellPriorityPaste_append_target_indicator
    {p q : ℕ} (before after : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (fallback : (Fin p → F2) → Sign)
    (c : Fin p → F2) :
    (if dotProduct target.rowDirection.1 c = target.branchBit then 0
      else if target.columnBranch c =
          mixedColumnCellPriorityPaste
            (before ++ target :: after) fallback c
        then 0 else (1 : ℝ)) =
      if dotProduct target.rowDirection.1 c = target.branchBit then 0
      else if target.columnBranch c =
          mixedColumnCellPriorityPaste before target.columnBranch c
        then 0 else 1 := by
  induction before with
  | nil =>
      by_cases htarget :
          dotProduct target.rowDirection.1 c = target.branchBit
      · simp [htarget]
      · simp [mixedColumnCellPriorityPaste, htarget]
  | cons cell before ih =>
      by_cases hcell : dotProduct cell.rowDirection.1 c = cell.branchBit
      · simp [mixedColumnCellPriorityPaste, hcell, ih]
      · simp [mixedColumnCellPriorityPaste, hcell]

/-- For a target cell in the list `before ++ target :: after`, its active-half disagreement with
the priority paste of the whole list equals its disagreement with the paste of `before` alone,
whatever the fallback. -/
theorem mixedColumnBranchHalfDisagreement_fullPriorityPaste_eq_prefix
    {p q : ℕ} (before after : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (fallback : (Fin p → F2) → Sign) :
    mixedColumnBranchHalfDisagreement target.rowDirection target.branchBit
        target.columnBranch
        (mixedColumnCellPriorityPaste
          (before ++ target :: after) fallback) =
      mixedColumnBranchHalfDisagreement target.rowDirection target.branchBit
        target.columnBranch
        (mixedColumnCellPriorityPaste before target.columnBranch) := by
  unfold mixedColumnBranchHalfDisagreement
  apply congrArg Probability.avg
  funext c
  exact mixedColumnCellPriorityPaste_append_target_indicator
    before after target fallback c

/-- The sum of the target's active-intersection disagreements with the cells of a list is at most
the sum over the list of `hammingDistance cell g + hammingDistance target g`. -/
theorem sum_mixedColumnBranchIntersectionDisagreement_le_commonAmbient
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (v : NonzeroVector q)
    (g : MatrixSpace p q → Sign) :
    (cells.map (fun cell ↦
        mixedColumnBranchIntersectionDisagreement
          cell.rowDirection target.rowDirection cell.branchBit target.branchBit
          cell.columnBranch target.columnBranch)).sum ≤
      (cells.map (fun cell ↦
        hammingDistance (cell.eval v) g +
          hammingDistance (target.eval v) g)).sum := by
  induction cells with
  | nil => simp
  | cons cell cells ih =>
      have hpair := mixedColumnBranchIntersectionDisagreement_le_commonAmbient
        cell.rowDirection target.rowDirection v cell.branchBit target.branchBit
          cell.rowBranch target.rowBranch cell.columnBranch target.columnBranch g
      change mixedColumnBranchIntersectionDisagreement
            cell.rowDirection target.rowDirection cell.branchBit target.branchBit
            cell.columnBranch target.columnBranch ≤
          hammingDistance (cell.eval v) g +
            hammingDistance (target.eval v) g at hpair
      simp only [List.map_cons, List.sum_cons]
      change mixedColumnBranchIntersectionDisagreement
            cell.rowDirection target.rowDirection cell.branchBit target.branchBit
            cell.columnBranch target.columnBranch +
          (cells.map (fun prior ↦
            mixedColumnBranchIntersectionDisagreement
              prior.rowDirection target.rowDirection
              prior.branchBit target.branchBit
              prior.columnBranch target.columnBranch)).sum ≤
        (hammingDistance (cell.eval v) g +
            hammingDistance (target.eval v) g) +
          (cells.map (fun prior ↦
            hammingDistance (prior.eval v) g +
              hammingDistance (target.eval v) g)).sum
      linarith

/-- The sum over a list of `hammingDistance cell g + hammingDistance target g` equals the list's
total distance to `g` plus its length times the target's distance to `g`. -/
theorem sum_mixedColumnCell_pairAmbientErrors_eq
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (v : NonzeroVector q)
    (g : MatrixSpace p q → Sign) :
    (cells.map (fun cell ↦
        hammingDistance (cell.eval v) g +
          hammingDistance (target.eval v) g)).sum =
      mixedColumnCellTotalAmbientError cells v g +
        (cells.length : ℝ) * hammingDistance (target.eval v) g := by
  induction cells with
  | nil => simp [mixedColumnCellTotalAmbientError]
  | cons cell cells ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      rw [ih]
      simp only [mixedColumnCellTotalAmbientError, List.map_cons, List.sum_cons]
      ring

/-- Installing the priority paste of `cells` (with the target's column function as fallback) in
the target's mixed cross moves it by at most the sum over `cells` of
`hammingDistance cell g + hammingDistance target g`. -/
theorem hammingDistance_mixedColumnCell_priorityPasteReplacement_le
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (v : NonzeroVector q)
    (g : MatrixSpace p q → Sign) :
    hammingDistance (target.eval v)
        (target.evalWithColumnBranch v
          (mixedColumnCellPriorityPaste cells target.columnBranch)) ≤
      (cells.map (fun cell ↦
        hammingDistance (cell.eval v) g +
          hammingDistance (target.eval v) g)).sum := by
  unfold MixedColumnCell.eval MixedColumnCell.evalWithColumnBranch
    MixedColumnCell.toCross
  rw [hammingDistance_mixedCross_columnBranchReplacement]
  exact (mixedColumnBranchHalfDisagreement_priorityPaste_le_sum cells target).trans
    (sum_mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      cells target v g)

/-- For a target cell in the list `before ++ target :: after`, installing the priority paste of the
whole list (with any fallback) moves its mixed cross by at most the sum over `before` of
`hammingDistance cell g + hammingDistance target g`. -/
theorem hammingDistance_mixedColumnCell_fullPriorityPasteReplacement_le
    {p q : ℕ} (before after : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (v : NonzeroVector q)
    (fallback : (Fin p → F2) → Sign) (g : MatrixSpace p q → Sign) :
    hammingDistance (target.eval v)
        (target.evalWithColumnBranch v
          (mixedColumnCellPriorityPaste
            (before ++ target :: after) fallback)) ≤
      (before.map (fun cell ↦
        hammingDistance (cell.eval v) g +
          hammingDistance (target.eval v) g)).sum := by
  unfold MixedColumnCell.eval MixedColumnCell.evalWithColumnBranch
    MixedColumnCell.toCross
  rw [hammingDistance_mixedCross_columnBranchReplacement]
  rw [mixedColumnBranchHalfDisagreement_fullPriorityPaste_eq_prefix]
  exact (mixedColumnBranchHalfDisagreement_priorityPaste_le_sum
      before target).trans
    (sum_mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      before target v g)

/-- For a target cell in the list `before ++ target :: after`, installing the priority paste of the
whole list moves its mixed cross by at most `(before.length + 1)` times the total distance of the
list to `g`. -/
theorem hammingDistance_fullPriorityPasteReplacement_le_length_mul_totalError
    {p q : ℕ} (before after : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (v : NonzeroVector q)
    (fallback : (Fin p → F2) → Sign) (g : MatrixSpace p q → Sign) :
    hammingDistance (target.eval v)
        (target.evalWithColumnBranch v
          (mixedColumnCellPriorityPaste
            (before ++ target :: after) fallback)) ≤
      ((before.length + 1 : ℕ) : ℝ) *
        mixedColumnCellTotalAmbientError
          (before ++ target :: after) v g := by
  have hreplace :=
    hammingDistance_mixedColumnCell_fullPriorityPasteReplacement_le
      before after target v fallback g
  rw [sum_mixedColumnCell_pairAmbientErrors_eq] at hreplace
  have htotal :
      mixedColumnCellTotalAmbientError (before ++ target :: after) v g =
        mixedColumnCellTotalAmbientError before v g +
          hammingDistance (target.eval v) g +
            mixedColumnCellTotalAmbientError after v g := by
    simp [mixedColumnCellTotalAmbientError, add_assoc]
  have hbeforeNonneg := mixedColumnCellTotalAmbientError_nonneg before v g
  have hafterNonneg := mixedColumnCellTotalAmbientError_nonneg after v g
  have htargetNonneg := hammingDistance_nonneg (target.eval v) g
  have hbeforeLe :
      mixedColumnCellTotalAmbientError before v g ≤
        mixedColumnCellTotalAmbientError (before ++ target :: after) v g := by
    rw [htotal]
    linarith
  have htargetLe :
      hammingDistance (target.eval v) g ≤
        mixedColumnCellTotalAmbientError (before ++ target :: after) v g := by
    rw [htotal]
    linarith
  calc
    hammingDistance (target.eval v)
        (target.evalWithColumnBranch v
          (mixedColumnCellPriorityPaste
            (before ++ target :: after) fallback)) ≤
        mixedColumnCellTotalAmbientError before v g +
          (before.length : ℝ) * hammingDistance (target.eval v) g := hreplace
    _ ≤ mixedColumnCellTotalAmbientError (before ++ target :: after) v g +
        (before.length : ℝ) *
          mixedColumnCellTotalAmbientError
            (before ++ target :: after) v g := by
      exact add_le_add hbeforeLe
        (mul_le_mul_of_nonneg_left htargetLe (Nat.cast_nonneg before.length))
    _ = ((before.length + 1 : ℕ) : ℝ) *
        mixedColumnCellTotalAmbientError
          (before ++ target :: after) v g := by
      push_cast
      ring

/-- For a list of at most seven cells (one per Fano plane), installing the priority paste of the
whole list in any of its cells moves that cell's mixed cross by at most `7` times the total distance
of the list to `g`. -/
theorem hammingDistance_fullPriorityPasteReplacement_le_seven_mul_totalError
    {p q : ℕ} (before after : List (MixedColumnCell p q))
    (target : MixedColumnCell p q) (v : NonzeroVector q)
    (fallback : (Fin p → F2) → Sign) (g : MatrixSpace p q → Sign)
    (hcard : (before ++ target :: after).length ≤ 7) :
    hammingDistance (target.eval v)
        (target.evalWithColumnBranch v
          (mixedColumnCellPriorityPaste
            (before ++ target :: after) fallback)) ≤
      7 * mixedColumnCellTotalAmbientError
        (before ++ target :: after) v g := by
  have hreplace :=
    hammingDistance_fullPriorityPasteReplacement_le_length_mul_totalError
      before after target v fallback g
  have hcard' : before.length + (target :: after).length ≤ 7 := by
    simpa using hcard
  have htail : 1 ≤ (target :: after).length := by
    simp
  have hlength : before.length + 1 ≤ 7 := by
    omega
  have hlengthReal : (((before.length + 1 : ℕ) : ℝ)) ≤ 7 := by
    exact_mod_cast hlength
  exact hreplace.trans (mul_le_mul_of_nonneg_right hlengthReal
    (mixedColumnCellTotalAmbientError_nonneg
      (before ++ target :: after) v g))

/-- Installing the column function `omega` of a column sketch with the same direction `v` in a
mixed cell moves its cross by at most the sum of the two crosses' distances to `g`. -/
theorem hammingDistance_mixedColumnCell_pureBranchReplacement_le_commonAmbient
    {p q : ℕ} (cell : MixedColumnCell p q) (v : NonzeroVector q)
    (omega : (Fin p → F2) → Sign) (g : MatrixSpace p q → Sign) :
    hammingDistance (cell.eval v) (cell.evalWithColumnBranch v omega) ≤
      hammingDistance (cell.eval v) g +
        hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  unfold MixedColumnCell.eval MixedColumnCell.evalWithColumnBranch
    MixedColumnCell.toCross
  rw [hammingDistance_mixedCross_columnBranchReplacement]
  exact mixedColumnBranchHalfDisagreement_le_commonAmbient
    cell.rowDirection v cell.branchBit cell.rowBranch cell.columnBranch omega g

/-- Installing the column function `omega` of a column sketch in every cell of a list costs in
total at most the list's total distance to `g` plus its length times the sketch's distance to `g`.
-/
theorem sum_hammingDistance_mixedColumnCell_pureBranchReplacement_le
    {p q : ℕ} (cells : List (MixedColumnCell p q)) (v : NonzeroVector q)
    (omega : (Fin p → F2) → Sign) (g : MatrixSpace p q → Sign) :
    (cells.map (fun cell ↦
        hammingDistance (cell.eval v)
          (cell.evalWithColumnBranch v omega))).sum ≤
      mixedColumnCellTotalAmbientError cells v g +
        (cells.length : ℝ) *
          hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  induction cells with
  | nil => simp [mixedColumnCellTotalAmbientError]
  | cons cell cells ih =>
      have hcell :=
        hammingDistance_mixedColumnCell_pureBranchReplacement_le_commonAmbient
          cell v omega g
      simp only [List.map_cons, List.sum_cons]
      calc
        hammingDistance (cell.eval v) (cell.evalWithColumnBranch v omega) +
            (cells.map (fun prior ↦
              hammingDistance (prior.eval v)
                (prior.evalWithColumnBranch v omega))).sum ≤
          (hammingDistance (cell.eval v) g +
              hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g) +
            (mixedColumnCellTotalAmbientError cells v g +
              (cells.length : ℝ) *
                hammingDistance
                  (fun T ↦ Cross.columnSketch v.1 omega T) g) := by
            exact add_le_add hcell ih
        _ = mixedColumnCellTotalAmbientError (cell :: cells) v g +
            ((cell :: cells).length : ℝ) *
              hammingDistance
                (fun T ↦ Cross.columnSketch v.1 omega T) g := by
          simp only [mixedColumnCellTotalAmbientError, List.map_cons,
            List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

end Cross

end
end Grassmann.BilinearForms
