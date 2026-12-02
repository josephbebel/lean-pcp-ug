import UniqueGames.ConstantRegime.ShortCodeUG.Composition.FixedGapSize

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.Family

Family-level interface for the current real-chain shortcode UG outer composition.

This file packages the fixed-gap size corollary into a single output family: fixed constants are
chosen once from `ε, δ`, and each source instance is assigned one composed shortcode UG output with
the corresponding scalar size certificate.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A fixed-gap family of composed shortcode UG outputs. -/
structure LongCodeRealChainUGFixedGapOutputFamily
    {Source : Type*} (IsYes : Source → Prop)
    (size : Source → ℕ) (ε δ : ℝ) where
  constants : LongCodeRealChainUGFixedGapSizeConstants
  output : ∀ φ : Source, LongCodeRealChainUGGapOutput (IsYes φ) ε δ
  q_eq : ∀ φ : Source, ((output φ).q : ℕ) = constants.q
  rho_den_eq : ∀ φ : Source, (output φ).ρ.den = constants.ρden
  scalarSize :
    ∀ φ : Source,
      LongCodeRealChainUGGapOutputScalarSizeBounds (output φ)
        (longCodeRealChainUGConstantParameterOuterSizeBound
          (size φ) constants.q constants.ρden)

/-- Fixed-gap family-level outer-composition statement for the current shortcode route. -/
theorem outer_hardness_composition_interface_for_realChainWolff_fixedGapOutputFamily
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty (LongCodeRealChainUGFixedGapOutputFamily IsYes size ε δ) := by
  classical
  rcases outer_hardness_composition_interface_for_realChainWolff_fixedGapSizeCorollary
      houter size hsize hε hδ with
    ⟨constants, houtputs⟩
  let output : ∀ φ : Source, LongCodeRealChainUGGapOutput (IsYes φ) ε δ :=
    fun φ => (Classical.choice (houtputs φ)).1
  have hcert :
      ∀ φ : Source,
        ((output φ).q : ℕ) = constants.q ∧
          (output φ).ρ.den = constants.ρden ∧
          LongCodeRealChainUGGapOutputScalarSizeBounds (output φ)
            (longCodeRealChainUGConstantParameterOuterSizeBound
              (size φ) constants.q constants.ρden) := by
    intro φ
    exact (Classical.choice (houtputs φ)).2
  exact
    ⟨{ constants := constants,
        output := output,
        q_eq := fun φ => (hcert φ).1,
        rho_den_eq := fun φ => (hcert φ).2.1,
        scalarSize := fun φ => (hcert φ).2.2 }⟩

end

end UniqueGames.ConstantRegime
