import UniqueGames.ConstantRegime.ShortCodeUG.OutputEfficiency

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.Efficiency

Outer-composition interface with the finite efficiency certificate attached.

This is the efficiency-carrying version of
`outer_hardness_composition_interface_for_realChainWolff`: it returns the finite shortcode UG gap
output together with the size, total-weight, edge-weight, and denominator bounds from
`LongCodeRealChainUGGapOutputSizeAndWeightBounds`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem outer_hardness_composition_interface_for_realChainWolff_with_efficiency
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (φ : Source) :
    Nonempty
      { out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ //
        LongCodeRealChainUGGapOutputSizeAndWeightBounds out } := by
  rcases outer_hardness_composition_interface_for_realChainWolff
      houter hε hδ φ with ⟨out⟩
  exact ⟨⟨out, longCodeRealChainUGGapOutput_sizeAndWeightBounds out⟩⟩

end

end UniqueGames.ConstantRegime
