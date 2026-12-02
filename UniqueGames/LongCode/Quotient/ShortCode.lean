import UniqueGames.LongCode.Quotient.CanonicalSlice
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Short-code coordinates for the canonical slice

Compressed coordinate model for the canonical long-code slice.

The canonical slice fixes coordinate `0` to be `0`, so the remaining information is exactly the
tail tuple indexed by `Fin n`. This file states that compression as an explicit equivalence and
transports the quotient and folded long-code labelings across it.
-/

namespace UniqueGames
section

noncomputable section

/-- Compressed coordinate model for the canonical slice: the tail coordinates after fixing the
first coordinate to `0`. -/
abbrev LongCodeShortCode (q n : ℕ) [NeZero q] := LongCodePoint q n

/-- Labels on the compressed shortcode model. -/
abbrev LongCodeShortCodeLabel (q n : ℕ) [NeZero q] :=
  LongCodeShortCode q n → LongCodeValue q

/-- Drop the fixed `0`-th coordinate from a canonical-slice point. -/
def longCodeCanonicalSliceToShortCode
    {q n : ℕ} [NeZero q] :
    LongCodeCanonicalSlice q (n + 1) → LongCodeShortCode q n :=
  fun x => Fin.tail x.1

/-- Reconstruct a canonical-slice point from its compressed tail coordinates. -/
def longCodeShortCodeToCanonicalSlice
    {q n : ℕ} [NeZero q] :
    LongCodeShortCode q n → LongCodeCanonicalSlice q (n + 1) :=
  fun x => ⟨Fin.cons 0 x, by simp⟩

@[simp]
theorem longCodeCanonicalSliceToShortCode_apply
    {q n : ℕ} [NeZero q]
    (x : LongCodeCanonicalSlice q (n + 1)) (i : Fin n) :
    longCodeCanonicalSliceToShortCode (q := q) x i = x.1 i.succ := by
  rfl

@[simp]
theorem longCodeShortCodeToCanonicalSlice_zero
    {q n : ℕ} [NeZero q]
    (x : LongCodeShortCode q n) :
    (longCodeShortCodeToCanonicalSlice (q := q) x).1 0 = 0 := by
  simp [longCodeShortCodeToCanonicalSlice]

@[simp]
theorem longCodeShortCodeToCanonicalSlice_succ
    {q n : ℕ} [NeZero q]
    (x : LongCodeShortCode q n) (i : Fin n) :
    (longCodeShortCodeToCanonicalSlice (q := q) x).1 i.succ = x i := by
  simp [longCodeShortCodeToCanonicalSlice]

@[simp]
theorem longCodeCanonicalSliceToShortCode_toCanonicalSlice
    {q n : ℕ} [NeZero q]
    (x : LongCodeShortCode q n) :
    longCodeCanonicalSliceToShortCode
        (q := q) (longCodeShortCodeToCanonicalSlice (q := q) x)
      =
    x := by
  funext i
  simp [longCodeCanonicalSliceToShortCode, longCodeShortCodeToCanonicalSlice]

@[simp]
theorem longCodeShortCodeToCanonicalSlice_toShortCode
    {q n : ℕ} [NeZero q]
    (x : LongCodeCanonicalSlice q (n + 1)) :
    longCodeShortCodeToCanonicalSlice
        (q := q) (longCodeCanonicalSliceToShortCode (q := q) x)
      =
    x := by
  ext i
  cases i using Fin.cases with
  | zero =>
      simp [longCodeShortCodeToCanonicalSlice, x.property]
  | succ i =>
      rfl

/-- The canonical slice is equivalent to its compressed shortcode model. -/
def longCodeCanonicalSliceEquivShortCode
    {q n : ℕ} [NeZero q] :
    LongCodeCanonicalSlice q (n + 1) ≃ LongCodeShortCode q n where
  toFun := longCodeCanonicalSliceToShortCode (q := q)
  invFun := longCodeShortCodeToCanonicalSlice (q := q)
  left_inv := longCodeShortCodeToCanonicalSlice_toShortCode (q := q)
  right_inv := longCodeCanonicalSliceToShortCode_toCanonicalSlice (q := q)

/-- Canonical-slice labels and shortcode labels are the same data. -/
def longCodeCanonicalSliceLabelEquivShortCodeLabel
    {q n : ℕ} [NeZero q] :
    LongCodeCanonicalSliceLabel q (n + 1) ≃ LongCodeShortCodeLabel q n where
  toFun f := fun x => f (longCodeShortCodeToCanonicalSlice (q := q) x)
  invFun f := fun x => f (longCodeCanonicalSliceToShortCode (q := q) x)
  left_inv f := by
    funext x
    simp
  right_inv f := by
    funext x
    simp

/-- Quotient labels in arity `n + 1` are the same as shortcode labels of length `n`. -/
def longCodeQuotientLabelEquivShortCodeLabel
    {q n : ℕ} [NeZero q] :
    LongCodeQuotientLabel q (n + 1) ≃ LongCodeShortCodeLabel q n :=
  (longCodeQuotientLabelEquivCanonicalSliceLabel (q := q) (R := n + 1)).trans
    (longCodeCanonicalSliceLabelEquivShortCodeLabel (q := q) (n := n))

/-- Folded long-code proofs in arity `n + 1` are equivalent to shortcode labels of length `n`. -/
def longCodeFoldedEquivShortCodeLabel
    {q n : ℕ} [NeZero q] :
    {F : LongCodeFunc q (n + 1) // LongCodeFolded (q := q) (R := n + 1) F}
      ≃
    LongCodeShortCodeLabel q n :=
  (longCodeFoldedEquivCanonicalSliceLabel (q := q) (R := n + 1)).trans
    (longCodeCanonicalSliceLabelEquivShortCodeLabel (q := q) (n := n))

end

end
end UniqueGames
