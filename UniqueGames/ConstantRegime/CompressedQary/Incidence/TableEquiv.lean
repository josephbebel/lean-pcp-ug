import UniqueGames.ConstantRegime.CompressedQary.Route2.Completeness

/-!
# Incidence table labels as long-code tables

The incidence sampler stores local table labels as functions on `SmallQuery q r`.  The local
cross decoder uses `LongCodeFunc q R`, after choosing an equivalence
`SmallLabelSpace q r ≃ Fin R`.  This file records the coordinate transport and the honest raw
table labeling induced by affine-projection outer labels.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- A small-query coordinate is the same as a long-code point after choosing `ιA`. -/
def smallQueryLongCodePointEquiv
    (ιA : SmallLabelSpace q r ≃ Fin R) :
    SmallQuery q r ≃ LongCodePoint q R where
  toFun g := fun i => g (ιA.symm i)
  invFun x := fun a => x (ιA a)
  left_inv g := by
    funext a
    simp
  right_inv x := by
    funext i
    simp

@[simp]
theorem smallQueryLongCodePointEquiv_apply
    (ιA : SmallLabelSpace q r ≃ Fin R) (g : SmallQuery q r) (i : Fin R) :
    smallQueryLongCodePointEquiv (q := q) (r := r) ιA g i = g (ιA.symm i) :=
  rfl

@[simp]
theorem smallQueryLongCodePointEquiv_symm_apply
    (ιA : SmallLabelSpace q r ≃ Fin R) (x : LongCodePoint q R)
    (a : SmallLabelSpace q r) :
    (smallQueryLongCodePointEquiv (q := q) (r := r) ιA).symm x a = x (ιA a) :=
  rfl

/-- Transport incidence table labels to the long-code table representation used by the decoder. -/
def incidenceTableLabelLongCodeFuncEquiv
    (ιA : SmallLabelSpace q r ≃ Fin R) :
    AffineProjectionIncidenceTableLabel q r ≃ LongCodeFunc q R where
  toFun t := fun x => t ((smallQueryLongCodePointEquiv (q := q) (r := r) ιA).symm x)
  invFun F := fun g => F (smallQueryLongCodePointEquiv (q := q) (r := r) ιA g)
  left_inv t := by
    funext g
    simp
  right_inv F := by
    funext x
    simp

@[simp]
theorem incidenceTableLabelLongCodeFuncEquiv_apply
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (t : AffineProjectionIncidenceTableLabel q r) (x : LongCodePoint q R) :
    incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t x =
      t ((smallQueryLongCodePointEquiv (q := q) (r := r) ιA).symm x) :=
  rfl

@[simp]
theorem incidenceTableLabelLongCodeFuncEquiv_symm_apply
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (F : LongCodeFunc q R) (g : SmallQuery q r) :
    (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA).symm F g =
      F (smallQueryLongCodePointEquiv (q := q) (r := r) ιA g) :=
  rfl

/-- Honest raw incidence table labels induced by affine-projection outer labels. -/
def incidenceRawHonestTableLabeling
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    AffineProjectionIncidenceVertex G r → AffineProjectionIncidenceTableLabel q r
  | Sum.inl x =>
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA).symm
        (localQuotientDictator (q := q) ιA
          (x.2.2.eval ((G.proj x.1 x.2.1).eval (labU x.1))))
  | Sum.inr y =>
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA).symm
        (localQuotientDictator (q := q) ιA (y.2.eval (labV y.1)))

/--
Transporting the honest raw table labeling to long-code coordinates recovers the folded honest
labeling used by the route-2 local completeness theorem.
-/
theorem incidenceRawHonestTableLabeling_toLongCode_eq
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (v : AffineProjectionIncidenceVertex G r) :
    incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA
        (incidenceRawHonestTableLabeling (G := G) (r := r) ιA labU labV v)
      =
    (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV v).1 := by
  cases v <;> simp [incidenceRawHonestTableLabeling, incidenceFoldedHonestLabeling]

/-- The honest raw table labeling is folded after transporting to long-code coordinates. -/
theorem incidenceRawHonestTableLabeling_folded
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (v : AffineProjectionIncidenceVertex G r) :
    LongCodeFolded
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA
        (incidenceRawHonestTableLabeling (G := G) (r := r) ιA labU labV v)) := by
  rw [incidenceRawHonestTableLabeling_toLongCode_eq
    (G := G) (r := r) ιA labU labV v]
  exact (incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV v).2

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
