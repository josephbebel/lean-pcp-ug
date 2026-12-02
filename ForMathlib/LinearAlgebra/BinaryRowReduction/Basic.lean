import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Executable binary row operations

Gaussian elimination on Boolean rows of a fixed width. The pivot list is
built in input order. Each nonzero remainder is inserted at its largest
nonzero coordinate, and that coordinate is cleared from each old row.
-/

namespace ForMathlib.BinaryRowReduction

/-- A Boolean row of length `n`. -/
abbrev BoolVector (n : ℕ) := Fin n → Bool

/-- A row of the reduced basis together with its pivot coordinate. -/
abbrev PivotRow (n : ℕ) := Fin n × BoolVector n

/-- Identify Boolean bits with the two elements of `ZMod 2`. -/
def bitEquiv : Bool ≃ ZMod 2 :=
  finTwoEquiv.symm.trans (ZMod.finEquiv 2).toEquiv

/-- Interpret a Boolean row as an `F₂` vector. -/
def toF2 {n : ℕ} (v : BoolVector n) : Fin n → (ZMod 2) :=
  fun i => bitEquiv (v i)

/-- Pointwise Boolean row addition. -/
def xorVector {n : ℕ} (v w : BoolVector n) : BoolVector n :=
  fun i => Bool.xor (v i) (w i)

@[simp] theorem bitEquiv_xor (a b : Bool) :
    bitEquiv (Bool.xor a b) = bitEquiv a + bitEquiv b := by
  cases a <;> cases b <;> decide

theorem toF2_xorVector {n : ℕ} (v w : BoolVector n) :
    toF2 (xorVector v w) = toF2 v + toF2 w := by
  funext i
  exact bitEquiv_xor (v i) (w i)

theorem f2_add_self (x : (ZMod 2)) : x + x = 0 := by
  have htwo : (2 : (ZMod 2)) = 0 := CharP.cast_eq_zero (ZMod 2) 2
  calc
    x + x = 2 • x := (two_smul (ZMod 2) x).symm
    _ = 0 := by rw [htwo, zero_smul]

theorem toF2_add_self {n : ℕ} (v : BoolVector n) :
    toF2 v + toF2 v = 0 := by
  funext i
  exact f2_add_self (toF2 v i)

/-- Clear one pivot coordinate from a row by adding the pivot row when necessary. -/
def eliminateAt {n : ℕ} (p : Fin n) (pivot row : BoolVector n) : BoolVector n :=
  if row p then xorVector row pivot else row

theorem eliminateAt_toF2 {n : ℕ} (p : Fin n) (pivot row : BoolVector n) :
    toF2 (eliminateAt p pivot row) =
      if row p then toF2 row + toF2 pivot else toF2 row := by
  by_cases hrow : row p
  · simp [eliminateAt, hrow, toF2_xorVector]
  · simp [eliminateAt, hrow]

theorem eliminateAt_at_of_true {n : ℕ} (p : Fin n) (pivot row : BoolVector n)
    (hpivot : pivot p = true) (hrow : row p = true) :
    eliminateAt p pivot row p = false := by
  simp [eliminateAt, hrow, xorVector, hpivot]

/-! ## The executable reducer -/

/-- The largest coordinate at which a Boolean row is nonzero. -/
def firstTrue? {n : ℕ} (row : BoolVector n) : Option (Fin n) :=
  ((List.finRange n).reverse).find? row

theorem firstTrue?_some {n : ℕ} (row : BoolVector n) {p : Fin n}
    (h : firstTrue? row = some p) : row p = true := by
  exact List.find?_some h

theorem firstTrue?_none_eq_false {n : ℕ} (row : BoolVector n)
    (h : firstTrue? row = none) (p : Fin n) : row p = false := by
  have hnot : ¬row p = true :=
    (List.find?_eq_none.mp h) p
      (by simp)
  cases hrow : row p with
  | false => rfl
  | true => exact False.elim (hnot hrow)

theorem toF2_eq_zero_of_firstTrue?_eq_none {n : ℕ} (row : BoolVector n)
    (h : firstTrue? row = none) : toF2 row = 0 := by
  funext p
  change bitEquiv (row p) = 0
  rw [firstTrue?_none_eq_false row h p]
  norm_num [toF2, bitEquiv, finTwoEquiv]

/-- Eliminate one pivot from every retained row. -/
def clearPivot {n : ℕ} (p : Fin n) (pivot : BoolVector n)
    (basis : List (PivotRow n)) : List (PivotRow n) :=
  basis.map (fun b => (b.1, eliminateAt p pivot b.2))

/-- Reduce a row against an ordered list of pivot rows. -/
def reduceAgainst {n : ℕ} : List (PivotRow n) → BoolVector n → BoolVector n
  | [], row => row
  | (p, pivot) :: basis, row =>
      reduceAgainst basis (eliminateAt p pivot row)

/-- Insert one row into the reduced basis, discarding it exactly when it is zero. -/
def insertPivotRow {n : ℕ} (basis : List (PivotRow n)) (row : BoolVector n) :
    List (PivotRow n) :=
  let reduced := reduceAgainst basis row
  match firstTrue? reduced with
  | none => basis
  | some p => (p, reduced) :: clearPivot p reduced basis

/-- Process the source rows in their given finite order. -/
def reduceRows {n : ℕ} (rows : List (BoolVector n)) : List (PivotRow n) :=
  rows.foldl (fun basis row => insertPivotRow basis row) []

/-- The number of retained pivots. -/
def pivotRank {n : ℕ} (rows : List (BoolVector n)) : ℕ :=
  (reduceRows rows).length

/-! ## Explicit row-cell work -/

/-- The cost of inserting one row into the reduced basis `basis`.  One full-coordinate row pass
costs `n + 1` (`n` cell visits and one control step), and an insertion performs one
`reduceAgainst` pass per basis row, one `firstTrue?` scan and, in the worst case, one
`clearPivot` pass over the basis. -/
def rowReductionInsertWork {n : ℕ} (basis : List (PivotRow n)) : ℕ :=
  (2 * basis.length + 1) * (n + 1)

/-- The total insertion cost of processing `rows` in order, starting from the basis `basis`. -/
def rowReductionWorkAux {n : ℕ} :
    List (BoolVector n) → List (PivotRow n) → ℕ
  | [], _ => 0
  | row :: rows, basis =>
      rowReductionInsertWork basis +
        rowReductionWorkAux rows (insertPivotRow basis row)

/-- The total cost of `reduceRows rows`. -/
def rowReductionWork {n : ℕ} (rows : List (BoolVector n)) : ℕ :=
  rowReductionWorkAux rows []

@[simp] theorem clearPivot_length {n : ℕ} (p : Fin n) (pivot : BoolVector n)
    (basis : List (PivotRow n)) :
    (clearPivot p pivot basis).length = basis.length := by
  simp [clearPivot]

theorem insertPivotRow_length_le {n : ℕ} (basis : List (PivotRow n))
    (row : BoolVector n) :
    (insertPivotRow basis row).length ≤ basis.length + 1 := by
  simp only [insertPivotRow]
  split <;> simp [clearPivot]

theorem rowReductionWorkAux_le {n : ℕ}
    (rows : List (BoolVector n)) (basis : List (PivotRow n)) :
    rowReductionWorkAux rows basis ≤
      rows.length * (2 * (basis.length + rows.length) + 1) * (n + 1) := by
  induction rows generalizing basis with
  | nil => simp [rowReductionWorkAux]
  | cons row rows ih =>
      have hlen : (insertPivotRow basis row).length ≤ basis.length + 1 :=
        insertPivotRow_length_le basis row
      have hcoeff :
          2 * ((insertPivotRow basis row).length + rows.length) + 1 ≤
            2 * (basis.length + 1 + rows.length) + 1 := by
        omega
      have htail :
          rowReductionWorkAux rows (insertPivotRow basis row) ≤
            rows.length * (2 * (basis.length + 1 + rows.length) + 1) * (n + 1) := by
        calc
          rowReductionWorkAux rows (insertPivotRow basis row) ≤
              rows.length *
                  (2 * ((insertPivotRow basis row).length + rows.length) + 1) *
                (n + 1) := ih (basis := insertPivotRow basis row)
          _ ≤ rows.length * (2 * (basis.length + 1 + rows.length) + 1) *
                (n + 1) := by
            exact Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ hcoeff)
      calc
        rowReductionWorkAux (row :: rows) basis =
            rowReductionInsertWork basis +
              rowReductionWorkAux rows (insertPivotRow basis row) := rfl
        _ ≤ (2 * basis.length + 1) * (n + 1) +
              rows.length * (2 * (basis.length + 1 + rows.length) + 1) *
                (n + 1) := by
            exact Nat.add_le_add_left htail _
        _ = ((2 * basis.length + 1) +
              rows.length * (2 * (basis.length + 1 + rows.length) + 1)) *
                (n + 1) := by ring
        _ ≤ (((2 * basis.length + 1) +
              rows.length * (2 * (basis.length + 1 + rows.length) + 1)) +
              2 * (rows.length + 1)) * (n + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ = (rows.length + 1) *
              (2 * (basis.length + (rows.length + 1)) + 1) * (n + 1) := by
            ring

theorem rowReductionWork_le_at {n : ℕ} (rows : List (BoolVector n)) :
    rowReductionWork rows ≤
      rows.length * (2 * rows.length + 1) * (n + 1) := by
  simpa [rowReductionWork] using rowReductionWorkAux_le rows []

/-- Relate the typed pivot search to the offset in the reversed list of row bits. -/
theorem firstTrue?_val_eq_reverse_idxOf {n : ℕ} (row : BoolVector n) :
    let i := (List.ofFn row).reverse.idxOf true
    (firstTrue? row).map Fin.val =
      if i < n then some (n - 1 - i) else none := by
  let coords := (List.finRange n).reverse
  have hcols : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  have hval : coords.map Fin.val = (List.range n).reverse := by
    simp [coords, hcols]
  have hrow : coords.map row = (List.ofFn row).reverse := by
    simp [coords, List.ofFn_eq_map]
  have hoff : (List.ofFn row).reverse.idxOf true = coords.findIdx row := by
    rw [← hrow]
    simp [List.idxOf, List.findIdx_map, Function.comp_def]
  change (coords.find? row).map Fin.val = _
  rw [hoff]
  simp only [List.find?_eq_getElem?_findIdx, ← List.getElem?_map, hval]
  split
  · rename_i h
    have hb : coords.findIdx row < (List.range n).reverse.length := by simpa using h
    rw [List.getElem?_eq_getElem hb, List.getElem_reverse, List.getElem_range]
    simp
  · rename_i h
    exact List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)

end ForMathlib.BinaryRowReduction
