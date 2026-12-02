import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Outer

/-!
# UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction

Reduction-facing interface for the non-circular outer layer.

The compressed quotient-patch route should consume affine projection label-cover instances, not
affine unique games.  This file records the exact black-box outer family needed downstream:
bounded right degree, near-perfect completeness, and arbitrarily small ordinary soundness.  The
standard intended construction is bounded-occurrence Max-3LIN followed by projection-game
parallel repetition.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v w

/--
An affine projection outer reduction family with tunable completeness and ordinary soundness.

For each completeness error `ε` and ordinary soundness target `s`, `reduce` outputs an affine
projection label-cover instance.  The final compressed gadget will turn this projection outer into
a unique game; using a unique-game outer here would be circular.
-/
structure AffineProjectionOuterGapReductionFamily
    (q : ℕ) [NeZero q] (Source : Type w) (IsYes : Source → Prop) where
  reduce :
    (ε s : ℝ) → 0 < ε → 0 < s → Source → Σ D : ℕ, AffineProjectionOuter.{u, v} q D
  rightDegreeBound :
    ∀ (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s),
      ∃ B : ℕ,
        ∀ φ : Source,
          ((reduce ε s hε hs φ).2).RightDegreeBound B
  completeness :
    ∀ (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source),
      IsYes φ →
        ∃ labU : ((reduce ε s hε hs φ).2).LeftLabeling,
        ∃ labV : ((reduce ε s hε hs φ).2).RightLabeling,
          1 - ε ≤ ((reduce ε s hε hs φ).2).value labU labV
  soundness :
    ∀ (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source),
      ¬ IsYes φ →
        ∀ labU : ((reduce ε s hε hs φ).2).LeftLabeling,
        ∀ labV : ((reduce ε s hε hs φ).2).RightLabeling,
          ((reduce ε s hε hs φ).2).value labU labV ≤ s

namespace AffineProjectionOuterGapReductionFamily

variable {q : ℕ} [NeZero q] {Source : Type w} {IsYes : Source → Prop}

/-- The affine projection outer instance output by a reduction family. -/
def outer (F : AffineProjectionOuterGapReductionFamily q Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    AffineProjectionOuter q (F.reduce ε s hε hs φ).1 :=
  (F.reduce ε s hε hs φ).2

/-- The output outer instance inherits the family right-degree bound. -/
theorem exists_rightDegreeBound
    (F : AffineProjectionOuterGapReductionFamily q Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) :
    ∃ B : ℕ, ∀ φ : Source, (F.outer ε s hε hs φ).RightDegreeBound B := by
  rcases F.rightDegreeBound ε s hε hs with ⟨B, hB⟩
  exact ⟨B, hB⟩

/--
Ordinary no-case soundness from the reduction family gives bounded-list soundness with the
standard `NU * NV` loss.
-/
theorem listSound_of_no
    (F : AffineProjectionOuterGapReductionFamily q Source IsYes)
    {ε s ν : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {NU NV : ℕ} {φ : Source}
    (hno : ¬ IsYes φ)
    (hbudget : (NU : ℝ) * (NV : ℝ) * s ≤ ν) :
    (F.outer ε s hε hs φ).ListSound NU NV ν := by
  exact AffineProjectionOuter.ListSound.of_ordinarySound
    (G := F.outer ε s hε hs φ) NU NV
    (F.soundness ε s hε hs φ hno) hbudget

/--
Combining no-case ordinary soundness with a right-degree bound controls the induced right lists
generated from any bounded left list assignment.
-/
theorem inducedRightLists_value_le_of_no
    (F : AffineProjectionOuterGapReductionFamily q Source IsYes)
    {ε s ν : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {N B : ℕ} {φ : Source}
    (hno : ¬ IsYes φ)
    (hright : (F.outer ε s hε hs φ).RightDegreeBound B)
    (LU : (F.outer ε s hε hs φ).U →
      Finset (AffineLabelSpace q (F.outer ε s hε hs φ).a))
    (hLU : ∀ u, (LU u).card ≤ N)
    (hbudget : (N : ℝ) * ((B * N : ℕ) : ℝ) * s ≤ ν) :
    (F.outer ε s hε hs φ).listValue LU
        ((F.outer ε s hε hs φ).rightListsFromLeft LU) ≤ ν := by
  exact (F.outer ε s hε hs φ).listValue_rightListsFromLeft_le_of_ordinarySound
    LU hLU hright (F.soundness ε s hε hs φ hno) hbudget

end AffineProjectionOuterGapReductionFamily

end

end UniqueGames.ConstantRegime
