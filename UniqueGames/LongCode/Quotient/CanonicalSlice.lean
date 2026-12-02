import UniqueGames.LongCode.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Folded long-code proofs as labelings of the shift quotient

This file describes folded `q`-ary long-code proofs through the quotient of the cube by
constant shifts:

* the shift quotient of `(Fin R → ZMod q)` by constant points;
* a canonical slice obtained by fixing coordinate `0` to be `0`;
* equivalences between quotient labelings, canonical-slice labelings, and folded proofs;
* the pointwise equality test for folded proofs becomes a literal `q`-ary unique constraint with
  an explicit additive offset.
-/

namespace UniqueGames
section

noncomputable section

/-- Two long-code points differ by a constant shift when one is obtained from the other by adding
the same `c : ZMod q` in every coordinate. -/
def longCodeConstShiftSetoid
    (q R : ℕ) [NeZero q] : Setoid (LongCodePoint q R) where
  r x y := ∃ c : LongCodeValue q, y = x + longCodeConstPoint (q := q) (R := R) c
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨0, ?_⟩
      ext i
      simp [longCodeConstPoint]
    · intro x y hxy
      rcases hxy with ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      ext i
      simp [longCodeConstPoint]
    · intro x y z hxy hyz
      rcases hxy with ⟨c₁, rfl⟩
      rcases hyz with ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩
      ext i
      simp [longCodeConstPoint]
      abel

/-- Quotient of long-code points by constant shifts. -/
abbrev LongCodeShiftQuotient
    (q R : ℕ) [NeZero q] :=
  Quotient (longCodeConstShiftSetoid q R)

/-- Canonical slice for the shift quotient, obtained by fixing coordinate `0` to `0`. -/
abbrev LongCodeCanonicalSlice
    (q R : ℕ) [NeZero q] [NeZero R] :=
  {x : LongCodePoint q R // x 0 = 0}

/-- Normalize a point by subtracting its `0`-th coordinate in every position. -/
def longCodeNormalizePoint
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodePoint q R) : LongCodeCanonicalSlice q R :=
  ⟨fun i => x i - x 0, by simp⟩

theorem longCodeNormalizePoint_eq_of_mem_slice
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodeCanonicalSlice q R) :
    longCodeNormalizePoint x.1 = x := by
  ext i
  simp [longCodeNormalizePoint, x.property]

theorem longCodeNormalizePoint_add_const
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodePoint q R) (c : LongCodeValue q) :
    longCodeNormalizePoint
        (x + longCodeConstPoint (q := q) (R := R) c)
      =
    longCodeNormalizePoint x := by
  ext i
  simp [longCodeNormalizePoint, longCodeConstPoint]

theorem longCodePoint_eq_normalize_add_const
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodePoint q R) :
    ((longCodeNormalizePoint x : LongCodeCanonicalSlice q R) : LongCodePoint q R)
        + longCodeConstPoint (q := q) (R := R) (x 0)
      =
    x := by
  ext i
  simp [longCodeNormalizePoint, longCodeConstPoint]

/-- Canonical-slice representative of a shift quotient class. -/
def longCodeShiftQuotientToCanonicalSlice
    {q R : ℕ} [NeZero q] [NeZero R] :
    LongCodeShiftQuotient q R → LongCodeCanonicalSlice q R :=
  Quotient.lift
    (fun x : LongCodePoint q R => longCodeNormalizePoint x)
    (by
      intro x y hxy
      rcases hxy with ⟨c, rfl⟩
      exact (longCodeNormalizePoint_add_const (q := q) (R := R) x c).symm)

/-- Quotient class of a canonical-slice point. -/
def longCodeCanonicalSliceToShiftQuotient
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodeCanonicalSlice q R) :
    LongCodeShiftQuotient q R :=
  Quotient.mk (longCodeConstShiftSetoid q R) x.1

theorem longCodeShiftQuotientToCanonicalSlice_toShiftQuotient
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodeCanonicalSlice q R) :
    longCodeShiftQuotientToCanonicalSlice
        (longCodeCanonicalSliceToShiftQuotient x)
      =
    x := by
  exact longCodeNormalizePoint_eq_of_mem_slice (q := q) (R := R) x

theorem longCodeCanonicalSliceToShiftQuotient_toCanonicalSlice
    {q R : ℕ} [NeZero q] [NeZero R]
    (x : LongCodeShiftQuotient q R) :
    longCodeCanonicalSliceToShiftQuotient
        (longCodeShiftQuotientToCanonicalSlice x)
      =
    x := by
  refine Quotient.inductionOn x ?_
  intro y
  apply Quotient.sound
  refine ⟨y 0, ?_⟩
  symm
  exact longCodePoint_eq_normalize_add_const (q := q) (R := R) y

/-- The shift quotient is concretely represented by the canonical slice. -/
def longCodeShiftQuotientEquivCanonicalSlice
    {q R : ℕ} [NeZero q] [NeZero R] :
    LongCodeShiftQuotient q R ≃ LongCodeCanonicalSlice q R where
  toFun := longCodeShiftQuotientToCanonicalSlice
  invFun := longCodeCanonicalSliceToShiftQuotient
  left_inv := longCodeCanonicalSliceToShiftQuotient_toCanonicalSlice
  right_inv := longCodeShiftQuotientToCanonicalSlice_toShiftQuotient

/-- Labelings of the shift quotient. -/
abbrev LongCodeQuotientLabel
    (q R : ℕ) [NeZero q] :=
  LongCodeShiftQuotient q R → LongCodeValue q

/-- Labelings of the canonical slice. -/
abbrev LongCodeCanonicalSliceLabel
    (q R : ℕ) [NeZero q] [NeZero R] :=
  LongCodeCanonicalSlice q R → LongCodeValue q

/-- A folded proof descends to a well-defined quotient labeling by subtracting the base coordinate.
-/
def longCodeFoldedToQuotientLabel
    {q R : ℕ} [NeZero q] [NeZero R] (F : LongCodeFunc q R)
    (hF : LongCodeFolded (q := q) (R := R) F) :
    LongCodeQuotientLabel q R :=
  Quotient.lift
    (fun x : LongCodePoint q R => F x - x 0)
    (by
      intro x y hxy
      rcases hxy with ⟨c, rfl⟩
      have hFx := hF x c
      simp [longCodeConstPoint] at hFx ⊢
      rw [hFx]
      abel)

/-- A quotient labeling lifts to the corresponding folded proof by restoring the base coordinate.
-/
def longCodeQuotientLabelToFolded
    {q R : ℕ} [NeZero q] [NeZero R]
    (f : LongCodeQuotientLabel q R) :
    LongCodeFunc q R :=
  fun x => f (Quotient.mk (longCodeConstShiftSetoid q R) x) + x 0

theorem longCodeQuotientLabelToFolded_folded
    {q R : ℕ} [NeZero q] [NeZero R]
    (f : LongCodeQuotientLabel q R) :
    LongCodeFolded (q := q) (R := R) (longCodeQuotientLabelToFolded (q := q) (R := R) f) := by
  intro x c
  unfold longCodeQuotientLabelToFolded
  have hclass :
      (Quotient.mk (longCodeConstShiftSetoid q R)
          (x + longCodeConstPoint (q := q) (R := R) c) :
        LongCodeShiftQuotient q R)
        =
      Quotient.mk (longCodeConstShiftSetoid q R) x := by
    apply (Quotient.sound ?_).symm
    exact ⟨c, rfl⟩
  rw [hclass]
  simp [longCodeConstPoint, add_assoc]

theorem longCodeQuotientLabel_leftInverse
    {q R : ℕ} [NeZero q] [NeZero R]
    (F : LongCodeFunc q R)
    (hF : LongCodeFolded (q := q) (R := R) F) :
    longCodeQuotientLabelToFolded (q := q) (R := R)
        (longCodeFoldedToQuotientLabel (q := q) (R := R) F hF)
      =
    F := by
  funext x
  unfold longCodeQuotientLabelToFolded longCodeFoldedToQuotientLabel
  simp

theorem longCodeQuotientLabel_rightInverse
    {q R : ℕ} [NeZero q] [NeZero R]
    (f : LongCodeQuotientLabel q R) :
    longCodeFoldedToQuotientLabel
        (q := q) (R := R)
        (longCodeQuotientLabelToFolded (q := q) (R := R) f)
        (longCodeQuotientLabelToFolded_folded (q := q) (R := R) f)
      =
    f := by
  funext x
  refine Quotient.inductionOn x ?_
  intro y
  unfold longCodeFoldedToQuotientLabel longCodeQuotientLabelToFolded
  simp

/-- Folded long-code proofs are equivalent to labelings of the shift quotient. -/
def longCodeFoldedEquivQuotientLabel
    {q R : ℕ} [NeZero q] [NeZero R] :
    {F : LongCodeFunc q R // LongCodeFolded (q := q) (R := R) F}
      ≃
    LongCodeQuotientLabel q R where
  toFun F := longCodeFoldedToQuotientLabel (q := q) (R := R) F.1 F.2
  invFun f := ⟨longCodeQuotientLabelToFolded (q := q) (R := R) f,
    longCodeQuotientLabelToFolded_folded (q := q) (R := R) f⟩
  left_inv F := by
    ext x
    exact congrFun (longCodeQuotientLabel_leftInverse (q := q) (R := R) F.1 F.2) x
  right_inv f := longCodeQuotientLabel_rightInverse (q := q) (R := R) f

/-- Quotient labelings and canonical-slice labelings are the same data. -/
def longCodeQuotientLabelEquivCanonicalSliceLabel
    {q R : ℕ} [NeZero q] [NeZero R] :
    LongCodeQuotientLabel q R ≃ LongCodeCanonicalSliceLabel q R where
  toFun f := fun x => f (longCodeCanonicalSliceToShiftQuotient x)
  invFun f := fun x => f (longCodeShiftQuotientToCanonicalSlice x)
  left_inv f := by
    funext x
    simp [longCodeCanonicalSliceToShiftQuotient_toCanonicalSlice]
  right_inv f := by
    funext x
    simp [longCodeShiftQuotientToCanonicalSlice_toShiftQuotient]

/-- Folded long-code proofs are equivalent to arbitrary labelings of the canonical slice. -/
def longCodeFoldedEquivCanonicalSliceLabel
    {q R : ℕ} [NeZero q] [NeZero R] :
    {F : LongCodeFunc q R // LongCodeFolded (q := q) (R := R) F}
      ≃
    LongCodeCanonicalSliceLabel q R :=
  (longCodeFoldedEquivQuotientLabel (q := q) (R := R)).trans
    (longCodeQuotientLabelEquivCanonicalSliceLabel (q := q) (R := R))

/-- The additive offset in the literal unique constraint induced by a sampled equality test
between two folded long-code evaluations. -/
def longCodeLiteralConstraintOffset
    {q R : ℕ} [NeZero q] [NeZero R]
    (x y : LongCodePoint q R) : LongCodeValue q :=
  y 0 - x 0

/-- Equality of two folded evaluations is exactly a `q`-ary unique constraint on the corresponding
quotient labels. -/
theorem longCodeQuotientLabelToFolded_eq_iff
    {q R : ℕ} [NeZero q] [NeZero R]
    (f g : LongCodeQuotientLabel q R)
    (x y : LongCodePoint q R) :
    longCodeQuotientLabelToFolded (q := q) (R := R) f x
        =
      longCodeQuotientLabelToFolded (q := q) (R := R) g y
      ↔
    f (Quotient.mk (longCodeConstShiftSetoid q R) x)
        =
      g (Quotient.mk (longCodeConstShiftSetoid q R) y)
        + longCodeLiteralConstraintOffset (q := q) x y := by
  constructor
  · intro h
    simp [longCodeQuotientLabelToFolded, longCodeLiteralConstraintOffset] at h ⊢
    calc
      f (Quotient.mk (longCodeConstShiftSetoid q R) x)
          = (f (Quotient.mk (longCodeConstShiftSetoid q R) x) + x 0) - x 0 := by
              abel
      _ = (g (Quotient.mk (longCodeConstShiftSetoid q R) y) + y 0) - x 0 := by
            rw [h]
      _ = g (Quotient.mk (longCodeConstShiftSetoid q R) y) + (y 0 - x 0) := by
            abel
  · intro h
    simp [longCodeQuotientLabelToFolded, longCodeLiteralConstraintOffset] at h ⊢
    calc
      f (Quotient.mk (longCodeConstShiftSetoid q R) x) + x 0
          = (g (Quotient.mk (longCodeConstShiftSetoid q R) y) + (y 0 - x 0)) + x 0 := by
              rw [h]
      _ = g (Quotient.mk (longCodeConstShiftSetoid q R) y) + y 0 := by
            abel

end

end
end UniqueGames
