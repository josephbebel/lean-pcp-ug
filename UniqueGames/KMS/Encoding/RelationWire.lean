import UniqueGames.KMS.Encoding.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# KMS: fixed-width relation-table output wire

The encoded reduction outputs a finite set of ordered relation words, all of one common width.
This file writes such a set as a row-major Boolean string (one word per row, in the order of
`Finset.toList`) and proves that decoding the rows and removing duplicates recovers the set.
Only the output representation and its length are treated here; the cost of computing the table
is not.
-/

noncomputable section

namespace UniqueGames.KMS
namespace ComputationalEncoding

open scoped BigOperators
open DKKMS
open Classical

/-! ## A row-major block wire for a list of fixed-width words -/

/-- The all-`false` word of width `w`, used to pad out-of-range row reads. -/
def fixedWidthWordDefault (w : ℕ) : Fin w → Bool :=
  fun _ => false

/-- Concatenate a list of width-`w` words into one row-major Boolean string of length
`words.length * w`. -/
def fixedWidthWordsEncode {w : ℕ} (words : List (Fin w → Bool)) :
    Fin (words.length * w) → Bool :=
  fun q =>
    let p := finProdFinEquiv.symm q
    (words.getD p.1 (fixedWidthWordDefault w)) p.2

/-- Split a Boolean string of length `r * w` into its `r` rows of width `w`. -/
def fixedWidthWordsDecode (r w : ℕ) (bits : Fin (r * w) → Bool) :
    List (Fin w → Bool) :=
  List.ofFn (fun j : Fin r => fun i : Fin w => bits (finProdFinEquiv (j, i)))

theorem fixedWidthWordsEncode_at_wordIndex {w : ℕ}
    (words : List (Fin w → Bool)) (j : Fin words.length) (i : Fin w) :
    fixedWidthWordsEncode words (finProdFinEquiv (j, i)) = words.get j i := by
  simp only [fixedWidthWordsEncode, Equiv.symm_apply_apply]
  rw [List.getD_eq_get]

/-- Decoding the row-major string of a word list recovers the list. -/
theorem fixedWidthWordsDecode_encode {w : ℕ}
    (words : List (Fin w → Bool)) :
    fixedWidthWordsDecode words.length w (fixedWidthWordsEncode words) = words := by
  calc
    fixedWidthWordsDecode words.length w (fixedWidthWordsEncode words) =
        List.ofFn (List.get words) := by
      change List.ofFn (fun j : Fin words.length => fun i : Fin w =>
        fixedWidthWordsEncode words (finProdFinEquiv (j, i))) =
        List.ofFn (List.get words)
      exact congrArg List.ofFn (by
        funext j i
        exact fixedWidthWordsEncode_at_wordIndex words j i)
    _ = words := List.ofFn_get words

/-! ## The relation-table wire and its output-size bound -/

/-- The row-major wire of a finite set of width-`w` words, listed by `Finset.toList`. -/
def fixedWidthRelationTableWire {w : ℕ}
    (table : Finset (Fin w → Bool)) : Fin (table.toList.length * w) → Bool :=
  fixedWidthWordsEncode table.toList

/-- Decoding the relation-table wire and removing duplicates recovers the table. -/
theorem fixedWidthRelationTableWire_decode {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    (fixedWidthWordsDecode table.toList.length w (fixedWidthRelationTableWire table)).toFinset = table := by
  rw [fixedWidthRelationTableWire, fixedWidthWordsDecode_encode]
  exact Finset.toList_toFinset table

theorem fixedWidthRelationTableWire_length {w : ℕ}
    (table : Finset (Fin w → Bool)) :
    table.card * w = table.toList.length * w := by
  rw [Finset.length_toList]

theorem fixedWidthRelationTableWire_length_le
    {w bound : ℕ} (table : Finset (Fin w → Bool))
    (htable : table.card ≤ bound) :
    table.card * w ≤ bound * w :=
  Nat.mul_le_mul_right w htable

end ComputationalEncoding
end UniqueGames.KMS
