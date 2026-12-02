import UniqueGames.ConstantRegime.ShortCodeUG.Composition.GrowthDiagnosis

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.FinalRoute

Expanded-size bounds for real-chain shortcode UG outer composition.

For fixed `ε, δ`, the shortcode construction gives a family of finite UG instances whose size
is controlled by the explicit expanded shortcode bound. That bound contains exponential
dependence on the exposed outer-size parameter.

This estimate does not establish polynomial size in the ordinary source-size parameter.
A compressed construction would require its own size proof; using an expanded source-size model
requires proving that it dominates the displayed shortcode bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Explicit expanded-size measure supplied by the shortcode construction. -/
def longCodeRealChainUGExplicitExpandedSize
    {Source : Type*}
    (size : Source → ℕ)
    (constants : LongCodeRealChainUGFixedGapSizeConstants)
    (φ : Source) : ℕ :=
  longCodeRealChainUGConstantParameterOuterSizeBound
    (size φ) constants.q constants.ρden

theorem longCodeRealChainUGExpandedSizeAssumptions_explicit
    {Source : Type*}
    (size : Source → ℕ)
    (constants : LongCodeRealChainUGFixedGapSizeConstants) :
    LongCodeRealChainUGExpandedSizeAssumptions
      size (longCodeRealChainUGExplicitExpandedSize size constants) constants := by
  constructor
  intro φ
  rfl

/-- Fixed-gap output family together with the explicit expanded-size bound.

The `exponentialWarning` field records that this endpoint is not an ordinary polynomial-size
statement in the exposed outer dimension. -/
structure LongCodeRealChainUGCurrentShortcodeFinalRoute
    {Source : Type*} (IsYes : Source → Prop)
    (size : Source → ℕ) (ε δ : ℝ) where
  family : LongCodeRealChainUGFixedGapOutputFamily IsYes size ε δ
  scalarSize :
    ∀ φ : Source,
      LongCodeRealChainUGGapOutputScalarSizeBounds (family.output φ)
        (longCodeRealChainUGExplicitExpandedSize size family.constants φ)
  exponentialWarning :
    ∀ φ : Source,
      0 < size φ →
        2 ^ size φ
          ≤ longCodeRealChainUGExplicitExpandedSize size family.constants φ

/-- The supplied outer reduction and size assumptions yield a fixed-gap family with the
expanded-size estimate; this estimate is exponential in the exposed outer-size parameter. -/
theorem outer_hardness_composition_interface_for_realChainWolff_currentShortcodeFinalRoute
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty (LongCodeRealChainUGCurrentShortcodeFinalRoute IsYes size ε δ) := by
  rcases outer_hardness_composition_interface_for_realChainWolff_fixedGapOutputFamily
      houter size hsize hε hδ with
    ⟨family⟩
  have hscalar :
      ∀ φ : Source,
        LongCodeRealChainUGGapOutputScalarSizeBounds (family.output φ)
          (longCodeRealChainUGExplicitExpandedSize size family.constants φ) := by
    intro φ
    exact family.scalarSize φ
  have hwarn :
      ∀ φ : Source,
        0 < size φ →
          2 ^ size φ
            ≤ longCodeRealChainUGExplicitExpandedSize size family.constants φ := by
    intro φ hφ
    exact
      two_pow_le_longCodeRealChainUGConstantParameterOuterSizeBound
        (N := size φ) (q := family.constants.q) (ρden := family.constants.ρden)
        hφ family.constants.q_ge_two
  exact
    ⟨{ family := family,
        scalarSize := hscalar,
        exponentialWarning := hwarn }⟩

end

end UniqueGames.ConstantRegime
