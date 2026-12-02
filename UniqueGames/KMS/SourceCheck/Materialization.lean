import UniqueGames.KMS.SourceCheck.Thinness.Wire

/-!
# KMS: materializing the source row tape from the input wire

The source table of the KMS reduction arrives as a self-delimiting binary word (the dimensions
`n`, `m` in unary, then the row-major source wire), while the row-checking machines read a tape of
`RawSourceRowCell`s: each row's incidence and right-hand-side cells, rows separated by
separators and closed by an end marker. This file defines that conversion directly on the decoded
list (rows and variables in `Raw.finList` order) and proves that on a well-formed input word
`rawSourceThinInputWord bits` it produces exactly `rawSourceRowsTapeWord bits` and its binary
encoding `rawSourceRowBinaryWord`. No source promise (cardinality, thinness, degree) is assumed.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- The cells of source row `e` read from a decoded bit list: the `n` incidence bits as `data`
cells followed by the right-hand-side bit as an `rhs` cell (missing positions read `false`). -/
def rawSourceRowWordFromList (n m : ℕ) (source : List Bool) (e : Fin m) :
    List RawSourceRowCell :=
  (ExecutableSourceEncoding.Raw.finList n).map (fun i =>
      .data (source.getD
        (ExecutableSourceEncoding.Raw.sourceBitIndex e
          ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val false)) ++
    [.rhs (source.getD
      (ExecutableSourceEncoding.Raw.sourceBitIndex e (Fin.last n)).val false)]

/-- The tape word after the first row: each remaining row preceded by a separator, then the end
marker. -/
def rawSourceRowsContinuationFromList (n m : ℕ) (source : List Bool) :
    List (Fin m) → List RawSourceRowCell
  | [] => [.endMarker]
  | e :: rows =>
      .separator :: rawSourceRowWordFromList n m source e ++
        rawSourceRowsContinuationFromList n m source rows

/-- The tape word of the rows `rows` read from a decoded bit list: row words separated by
separators and closed by the end marker. List analogue of `rawSourceRowsTapeWordFromRows`. -/
def rawSourceRowsTapeWordFromList (n m : ℕ) (source : List Bool) :
    List (Fin m) → List RawSourceRowCell
  | [] => [.endMarker]
  | e :: rows =>
      rawSourceRowWordFromList n m source e ++
        rawSourceRowsContinuationFromList n m source rows

/-- The tape word of all `m` source rows, in `Raw.finList m` order, read from a decoded bit
list. -/
def rawSourceRowsMaterializeFromList (n m : ℕ) (source : List Bool) :
    List RawSourceRowCell :=
  rawSourceRowsTapeWordFromList n m source (ExecutableSourceEncoding.Raw.finList m)

/-- Decode an input word into dimensions and source list and materialize its row tape; `none`
if the input word is malformed. -/
def rawSourceRowsMaterializeInput (input : List Bool) :
    Option (List RawSourceRowCell) :=
  match rawSourceThinDecodeInput input with
  | none => none
  | some (n, m, source) => some (rawSourceRowsMaterializeFromList n m source)

/-- The binary encoding (three bits per cell) of the materialized row tape of an input word. -/
def rawSourceRowsBinaryMaterializeInput (input : List Bool) : Option (List Bool) :=
  (rawSourceRowsMaterializeInput input).map rawSourceRowBinaryWord

theorem rawSourceMaterialization_list_getD_ofFn {α : Type*} {n : ℕ}
    (values : Fin n → α) (i : Fin n) (default : α) :
    (List.ofFn values).getD i.val default = values i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  exact List.getElem_ofFn (by simp)

theorem rawSourceRowWordFromList_ofFn {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) (e : Fin m) :
    rawSourceRowWordFromList n m (List.ofFn bits) e = rawSourceRowWord bits e := by
  simp only [rawSourceRowWordFromList, rawSourceRowWord]
  simp_rw [rawSourceMaterialization_list_getD_ofFn]
  simp [ExecutableSourceEncoding.Raw.sourceVarBit,
    ExecutableSourceEncoding.Raw.sourceEquationRhs]

theorem rawSourceRowsContinuationFromList_ofFn {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (sourceRows : List (Fin m)) :
    rawSourceRowsContinuationFromList n m (List.ofFn bits) sourceRows =
      rawSourceRowsContinuation bits sourceRows := by
  induction sourceRows with
  | nil => rfl
  | cons e sourceRows ih =>
      simp only [rawSourceRowsContinuationFromList, rawSourceRowsContinuation]
      rw [rawSourceRowWordFromList_ofFn, ih]

theorem rawSourceRowsTapeWordFromList_ofFn {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m)
    (sourceRows : List (Fin m)) :
    rawSourceRowsTapeWordFromList n m (List.ofFn bits) sourceRows =
      rawSourceRowsTapeWordFromRows bits sourceRows := by
  induction sourceRows with
  | nil => rfl
  | cons e sourceRows ih =>
      simp only [rawSourceRowsTapeWordFromList, rawSourceRowsTapeWordFromRows]
      rw [rawSourceRowWordFromList_ofFn, rawSourceRowsContinuationFromList_ofFn]

theorem rawSourceRowsMaterializeFromList_ofFn {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceRowsMaterializeFromList n m (List.ofFn bits) =
      rawSourceRowsTapeWord bits := by
  unfold rawSourceRowsMaterializeFromList rawSourceRowsTapeWord
  exact rawSourceRowsTapeWordFromList_ofFn bits _

theorem rawSourceRowsMaterializeInput_rawSourceThinInputWord {n m : ℕ}
    (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceRowsMaterializeInput (rawSourceThinInputWord bits) =
      some (rawSourceRowsTapeWord bits) := by
  simp only [rawSourceRowsMaterializeInput]
  rw [rawSourceThinInputWord_decodeInput]
  simp only [Option.some.injEq]
  exact rawSourceRowsMaterializeFromList_ofFn bits

/-- On the input word of a source table `bits`, the binary materialization is the binary encoding
of `rawSourceRowsTapeWord bits`. -/
theorem rawSourceRowsBinaryMaterializeInput_rawSourceThinInputWord
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceRowsBinaryMaterializeInput (rawSourceThinInputWord bits) =
      some (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) := by
  simp only [rawSourceRowsBinaryMaterializeInput,
    rawSourceRowsMaterializeInput_rawSourceThinInputWord, Option.map_some]

end
end ComputationalEncoding
end UniqueGames.KMS
