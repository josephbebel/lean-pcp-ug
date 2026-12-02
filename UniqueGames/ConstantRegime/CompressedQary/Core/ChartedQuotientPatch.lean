import UniqueGames.ConstantRegime.CompressedQary.Quotient.PatchUG

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.ChartedQuotientPatch

Charted quotient patches for the polynomial Grassmann/shortcode route.

An affine chart acts on a quotient patch's small label space. The decoded-label relation compares
labels after undoing their respective charts; charting a common label preserves this relation.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- An affine chart of the small quotient space `F_q^r`. -/
structure AffineChart (q r : ℕ) [NeZero q] where
  equiv : AffineEquivData q r

namespace AffineChart

variable {q r : ℕ} [NeZero q]

/-- Apply a chart to an uncharted small label. -/
def apply (S : AffineChart q r) (a : SmallLabelSpace q r) : SmallLabelSpace q r :=
  S.equiv.toMap.eval a

/-- Undo a chart. -/
def symmApply (S : AffineChart q r) (a : SmallLabelSpace q r) : SmallLabelSpace q r :=
  S.equiv.invMap.eval a

@[simp]
theorem symmApply_apply (S : AffineChart q r) (a : SmallLabelSpace q r) :
    S.symmApply (S.apply a) = a :=
  S.equiv.left_inv a

@[simp]
theorem apply_symmApply (S : AffineChart q r) (a : SmallLabelSpace q r) :
    S.apply (S.symmApply a) = a :=
  S.equiv.right_inv a

/-- The permutation of the small label space induced by a chart. -/
def toPerm (S : AffineChart q r) : Equiv.Perm (SmallLabelSpace q r) :=
  S.equiv.toEquiv

@[simp]
theorem toPerm_apply (S : AffineChart q r) (a : SmallLabelSpace q r) :
    S.toPerm a = S.apply a := rfl

@[simp]
theorem toPerm_symm_apply (S : AffineChart q r) (a : SmallLabelSpace q r) :
    S.toPerm.symm a = S.symmApply a := rfl

end AffineChart

/-- A quotient patch together with an affine chart of its small quotient space. -/
structure ChartedQuotientPatch (q m r : ℕ) [NeZero q] where
  quotient : QuotientPatch q m r
  chart : AffineChart q r

namespace ChartedQuotientPatch

variable {q m r : ℕ} [NeZero q]

/-- Evaluate a charted quotient patch. -/
def eval (P : ChartedQuotientPatch q m r) (x : AffineLabelSpace q m) :
    SmallLabelSpace q r :=
  P.chart.apply (P.quotient.eval x)

end ChartedQuotientPatch

/--
Decoded charted labels agree when they have the same uncharted value after undoing each chart.
-/
def chartedDecodedLabelRelation {q r : ℕ} [NeZero q]
    (S₁ S₂ : AffineChart q r) (a₁ a₂ : SmallLabelSpace q r) : Prop :=
  S₁.symmApply a₁ = S₂.symmApply a₂

@[simp]
theorem chartedDecodedLabelRelation_apply_apply {q r : ℕ} [NeZero q]
    (S₁ S₂ : AffineChart q r) (a : SmallLabelSpace q r) :
    chartedDecodedLabelRelation S₁ S₂ (S₁.apply a) (S₂.apply a) := by
  simp [chartedDecodedLabelRelation]

end

end UniqueGames.ConstantRegime
