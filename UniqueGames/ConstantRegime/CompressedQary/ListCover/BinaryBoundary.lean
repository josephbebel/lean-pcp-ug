import UniqueGames.ConstantRegime.CompressedQary.ListCover.CompactnessAffineReal

/-!
# The binary full-atlas list-cover theorem

`fullAtlasListRobustCoverTheorem_binary` supplies the robust full-atlas list-cover result over
`F₂`, using `fullAtlasListRobustCoverTheoremOfZeroDeficitApprox_real` from
`CompactnessAffineReal.lean`. The latter obtains the robust cover result from zero-deficit
approximate covers by finite compactness.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The binary full-atlas robust list-cover theorem, obtained from zero-deficit approximate
covers by finite compactness. -/
noncomputable def fullAtlasListRobustCoverTheorem_binary :
    AffineProjectionQuotientEdge.FullAtlasListRobustCoverTheorem :=
  AffineProjectionQuotientEdge.fullAtlasListRobustCoverTheoremOfZeroDeficitApprox_real

end

end UniqueGames.ConstantRegime
