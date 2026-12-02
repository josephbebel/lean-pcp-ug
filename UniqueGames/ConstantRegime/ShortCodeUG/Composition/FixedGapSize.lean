import UniqueGames.ConstantRegime.ShortCodeUG.Composition.UniformParameters

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.FixedGapSize

Fixed-gap scalar size corollary for the real-chain shortcode UG outer composition.

For fixed target gap parameters `ε, δ`, the inner alphabet and rational-denominator constants are
selected once.  Every source instance is then assigned a composed shortcode UG output whose scalar
size bound uses only the source-size measure and those fixed constants.

This remains a size-accounting corollary, not an ordinary polynomial-time theorem: the scalar bound
still contains the explicit long-code expansion from the current shortcode representation.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The exposed natural constants in a fixed-gap size statement. -/
structure LongCodeRealChainUGFixedGapSizeConstants where
  q : ℕ
  ρden : ℕ
  q_ge_two : 2 ≤ q
  ρden_pos : 0 < ρden

/-- Fixed-gap outer-composition size corollary.

For fixed `ε, δ`, the natural constants `q` and `ρden` are chosen once, independently of the source
instance.  The produced output for each `φ` uses those constants and has scalar size bounded by the
corresponding fixed-parameter bound. -/
theorem outer_hardness_composition_interface_for_realChainWolff_fixedGapSizeCorollary
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ constants : LongCodeRealChainUGFixedGapSizeConstants,
      ∀ φ : Source,
        Nonempty
          { out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ //
            (out.q : ℕ) = constants.q ∧
            out.ρ.den = constants.ρden ∧
            LongCodeRealChainUGGapOutputScalarSizeBounds out
              (longCodeRealChainUGConstantParameterOuterSizeBound
                (size φ) constants.q constants.ρden) } := by
  rcases outer_hardness_composition_interface_for_realChainWolff_with_selected_uniform_innerParameters
      houter size hsize hε hδ with
    ⟨params, houtputs⟩
  let constants : LongCodeRealChainUGFixedGapSizeConstants :=
    { q := (params.q : ℕ),
      ρden := params.ρ.den,
      q_ge_two := params.q_ge_two,
      ρden_pos := Rat.den_pos params.ρ }
  refine ⟨constants, ?_⟩
  intro φ
  rcases houtputs φ with ⟨out, hq, hρ, hscalar⟩
  have hqNat : (out.q : ℕ) = constants.q := by
    simp [constants, hq]
  have hρden : out.ρ.den = constants.ρden := by
    simp [constants, hρ]
  exact ⟨⟨out, hqNat, hρden, hscalar⟩⟩

end

end UniqueGames.ConstantRegime
