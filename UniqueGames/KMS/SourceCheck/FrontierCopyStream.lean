import ForMathlib.Complexity.FixedWidthStream
import UniqueGames.KMS.SourceCheck.FrontierMaterialization
import UniqueGames.KMS.Encoding.FrontierVariableCopy
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# A fixed copy of the KMS source row stream

For a chosen copy, the writer expands every incidence cell into one
cell per copy coordinate in descending order. It preserves right-hand
sides and row delimiters. The input encoding is the existing tagged
three-bit word.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding (encodeBundledThreeLinBits)
open ExecutableSourceEncoding.Raw UniqueGames.DKKMS
open Turing.MultiTapeTM

/-- Expand the data cell across all copy coordinates, keeping its bit
at the selected coordinate and writing zero elsewhere. -/
def rawSourceCopyCell {r : ℕ} (a : Fin r) : RawSourceRowCell → List RawSourceRowCell
  | .data b => (finList r).map (fun q => .data (if q = a then b else false))
  | .rhs b => [.rhs b]
  | .separator => [.separator]
  | .endMarker => [.endMarker]
  | .blank => []

/-- The original three-bit code of a tagged cell is injective. -/
def rawSourceRowCellEmbedding : RawSourceRowCell ↪ List Bool where
  toFun := rawSourceRowCellBits
  inj' := by
    intro x y h
    cases x <;> cases y
    all_goals try cases ‹Bool›
    all_goals try cases ‹Bool›
    all_goals simp_all [rawSourceRowCellBits]

@[simp] theorem rawSourceRowCellEmbedding_length (cell : RawSourceRowCell) :
    (rawSourceRowCellEmbedding cell).length = 3 := by
  cases cell
  all_goals try cases ‹Bool›
  all_goals rfl

/-- The typed stream encoding is exactly the binary row tape. -/
def rawSourceRowStreamEncoding : List RawSourceRowCell ↪ List Bool :=
  ForMathlib.fixedWidthStreamEncoding rawSourceRowCellEmbedding (by decide)
    rawSourceRowCellEmbedding_length

@[simp] theorem rawSourceRowStreamEncoding_apply (cells : List RawSourceRowCell) :
    rawSourceRowStreamEncoding cells = rawSourceRowBinaryWord cells := rfl

/-- Copy the next three bits and stop at the next cell boundary. -/
def rawSourceRowCellReader : InputReader Bool (Fin 3) where
  q₀ := 0
  step q b := (if q = 0 then some 1 else if q = 1 then some 2 else none, some b)

theorem rawSourceRowCellReader_read (cell : RawSourceRowCell) (rest : List Bool) :
    rawSourceRowCellReader.read rawSourceRowCellReader.q₀ (rawSourceRowCellBits cell ++ rest) =
      (rawSourceRowCellBits cell, 3) := by
  cases cell
  all_goals try cases ‹Bool›
  all_goals rfl

/-- Write one fixed copy in linear time with constant work space. State
and output size per cell may depend on the fixed number of copies. -/
theorem rawSourceCopyStream_linearTime_constantSpace {r : ℕ} (a : Fin r) :
    ∃ c : ℕ, ComputableTidilyInTimeAndSpace
      (fun cells : List RawSourceRowCell => rawSourceRowBinaryWord (cells.flatMap (rawSourceCopyCell a)))
      rawSourceRowStreamEncoding encBits (fun cells => c * (cells.length + 1)) (fun _ => c) := by
  have : Finite RawSourceRowCell :=
    Finite.of_injective rawSourceRowCellCode fun x y h => by
      have h' := congrArg rawSourceRowCellOfCode h
      simpa only [rawSourceRowCellOfCode_cellCode, Option.some.injEq] using h'
  have hemit (cells : List RawSourceRowCell) :
      cells.flatMap (fun x => rawSourceRowBinaryWord (rawSourceCopyCell a x)) =
        rawSourceRowBinaryWord (cells.flatMap (rawSourceCopyCell a)) := by
    simp only [rawSourceRowBinaryWord, List.flatMap_assoc]
  obtain ⟨c, h⟩ := ForMathlib.exists_computableTidily_fixedWidthSubstitution rawSourceRowCellEmbedding
    (by decide) rawSourceRowCellEmbedding_length rawSourceRowCellReader rawSourceRowCellReader_read
    (fun cell => rawSourceRowBinaryWord (rawSourceCopyCell a cell))
  rw [funext hemit] at h
  exact ⟨c, h⟩

theorem sourceFinList_eq_reverse_finRange (n : ℕ) :
    finList n = (List.finRange n).reverse := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [sourceFinList_map_val, List.map_reverse]
  simp

/-- Descending order on a product index is descending order on each
coordinate, with the first coordinate outermost. -/
theorem sourceFinList_prod (n m : ℕ) :
    finList (n * m) =
      (finList n).flatMap fun i => (finList m).map fun j => finProdFinEquiv (i, j) := by
  have h := congrArg List.reverse
    (List.flatMap_ofFn_prod (fun i : Fin n => fun j : Fin m => finProdFinEquiv (i, j)))
  rw [show (fun j : Fin (n * m) => finProdFinEquiv
      ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2)) = id from
        funext finProdFinEquiv.apply_symm_apply,
    List.ofFn_eq_map, List.map_id] at h
  simpa only [sourceFinList_eq_reverse_finRange, List.ofFn_eq_map, List.flatMap_def,
    List.reverse_flatten, ← List.map_reverse, List.map_map, Function.comp_def] using h.symm

/-- The canonical encoder and the raw row-major encoder emit the same
payload, including the right-hand side at the last column of each row. -/
theorem encodeBundledThreeLinBits_eq_encodeSourceTable (I : BundledThreeLin) :
    encodeBundledThreeLinBits I = encodeSourceTable (sourceTableEncode I) := by
  funext j
  obtain ⟨⟨e, i⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hindex : finProdFinEquiv (e, i) = sourceBitIndex e i := by
    apply Fin.ext
    simp [finProdFinEquiv, sourceBitIndex, Nat.add_comm, Nat.mul_comm]
  simp only [encodeBundledThreeLinBits, Equiv.symm_apply_apply]
  conv_rhs => rw [hindex]
  by_cases hi : i.val < I.n
  · simp [encodeSourceTable, hi, e.isLt, sourceTableEncode]
  · have hi' : i = Fin.last I.n := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega
    subst i
    simp only [Fin.val_last, lt_self_iff_false, dite_false, encodeSourceTable_sourceBitIndex_rhs,
      sourceTableEncode]

theorem rawSourceRowWord_encodeSourceTable {n m : ℕ}
    (T : SourceTable n m) (e : Fin m) :
    rawSourceRowWord (encodeSourceTable T) e =
      (finList n).map (fun i => RawSourceRowCell.data (T.vars e i)) ++ [.rhs (T.rhs e)] := by
  simp [rawSourceRowWord, sourceVarBit, sourceEquationRhs, encodeSourceTable_sourceBitIndex_var,
    encodeSourceTable_sourceBitIndex_rhs]

/-- On a canonical source row, the emitted cells are the row of the
variable-major copied table at equation index `(a, e)`. -/
theorem rawSourceCopyCell_flatMap_row_eq_variableMajor {r : ℕ} (I : BundledThreeLin)
    (a : Fin r) (e : Fin I.m) :
    (rawSourceRowWord (encodeBundledThreeLinBits I) e).flatMap (rawSourceCopyCell a) =
      rawSourceRowWord (encodeSourceTable (disjointCopySourceTableVariableMajor r I))
        (finProdFinEquiv (a, e)) := by
  rw [encodeBundledThreeLinBits_eq_encodeSourceTable]
  simp only [rawSourceRowWord_encodeSourceTable, List.flatMap_append, List.flatMap_singleton,
    rawSourceCopyCell, List.flatMap_map]
  rw [sourceFinList_prod, List.map_flatMap]
  congr 1
  · apply List.flatMap_congr
    intro i _
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    by_cases h : q = a <;>
      simp [disjointCopySourceTableVariableMajor, sourceTableEncode,
        SourceEncoding.finsetBits, eq_comm, h]
  · simp [disjointCopySourceTableVariableMajor, sourceTableEncode]

/-- The transducer preserves the separator and end-marker structure of
any source row stream while selecting the corresponding copy block. -/
theorem rawSourceCopyCell_flatMap_tape_eq_variableMajor {r : ℕ} (I : BundledThreeLin)
    (a : Fin r) (rows : List (Fin I.m)) :
    (rawSourceRowsTapeWordFromRows (encodeBundledThreeLinBits I) rows).flatMap
        (rawSourceCopyCell a) =
      rawSourceRowsTapeWordFromRows (encodeSourceTable (disjointCopySourceTableVariableMajor r I))
        (rows.map fun e => finProdFinEquiv (a, e)) := by
  have hcont (rows : List (Fin I.m)) :
      (rawSourceRowsContinuation (encodeBundledThreeLinBits I) rows).flatMap
          (rawSourceCopyCell a) =
        rawSourceRowsContinuation (encodeSourceTable (disjointCopySourceTableVariableMajor r I))
          (rows.map fun e => finProdFinEquiv (a, e)) := by
    induction rows with
    | nil => rfl
    | cons e rows ih =>
        simp only [rawSourceRowsContinuation, List.map_cons, List.flatMap_cons,
          List.flatMap_append, rawSourceCopyCell, List.singleton_append,
          rawSourceCopyCell_flatMap_row_eq_variableMajor, ih]
  cases rows with
  | nil => rfl
  | cons e rows =>
      simp only [rawSourceRowsTapeWordFromRows, List.map_cons, List.flatMap_append,
        rawSourceCopyCell_flatMap_row_eq_variableMajor, hcont]

theorem rawSourceRowsTapeWordFromRows_eq_intersperse {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (rows : List (Fin m)) :
    rawSourceRowsTapeWordFromRows bits rows =
      (((rows.map (rawSourceRowWord bits)).intersperse [.separator]).flatten) ++ [.endMarker] := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
      cases rows with
      | nil => simp [rawSourceRowsTapeWordFromRows, rawSourceRowsContinuation]
      | cons f rows =>
          simp only [rawSourceRowsTapeWordFromRows, rawSourceRowsContinuation] at ih ⊢
          rw [List.map_cons, List.map_cons, List.intersperse_cons_cons]
          simp only [List.flatten_cons, List.singleton_append, List.append_assoc]
          exact congrArg (fun tail => rawSourceRowWord bits e ++ .separator :: tail) ih

/-- The complete Frontier materializer emits the fixed-copy rows in
descending copy and equation order, with one separator between rows
and an end marker even when there are no rows. -/
theorem frontierVariableMajorSourceRowsWord_eq_copyBlocks (r : ℕ) (I : BundledThreeLin) :
    frontierSourceRowsWord (I.n * r, r * I.m,
      frontierVariableMajorSource r (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I))) =
    rawSourceRowBinaryWord
      ((List.intersperse [.separator] ((finList r).flatMap fun a => (finList I.m).map fun e =>
          (rawSourceRowWord (encodeBundledThreeLinBits I) e).flatMap (rawSourceCopyCell a))).flatten ++
        [.endMarker]) := by
  rw [frontierVariableMajorSource_eq_encode, frontierSourceRowsWord_eq,
    rawSourceRowsMaterializeFromList_ofFn, rawSourceRowsTapeWord,
    rawSourceRowsTapeWordFromRows_eq_intersperse, sourceFinList_prod]
  simp only [List.map_flatMap, List.map_map, Function.comp_def,
    rawSourceCopyCell_flatMap_row_eq_variableMajor]

end UniqueGames.KMS.ComputationalEncoding
