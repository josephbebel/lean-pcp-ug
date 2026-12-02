import PCP.BGHSV04.LowDegree.FarAlternative

/-!
# Rescaling the low-degree distance bound

The arithmetic step after the field-to-binary distance inequality in the low-degree alternative of
the soundness analysis: given `lowCard·lowDistance ≤ algebraicCard·fieldDistance` and
`(algebraicCard/localCard)·fieldDistance ≤ shortDistance`, clear the denominator `localCard` and
replace it by an upper bound `carrierBound` (`lowDegreeMass_le_carrier_mul_shortDistance`).  It does
not depend on the query types.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- If `lowCard·lowDistance ≤ algebraicCard·fieldDistance`,
`(algebraicCard/localCard)·fieldDistance ≤ shortDistance`, `0 < localCard ≤ carrierBound` and
`0 ≤ shortDistance`, then `lowCard·lowDistance ≤ carrierBound·shortDistance`. -/
theorem lowDegreeMass_le_carrier_mul_shortDistance
    {lowCard algebraicCard localCard carrierBound : ℝ}
    {lowDistance fieldDistance shortDistance : ℝ}
    (hfield : lowCard * lowDistance ≤ algebraicCard * fieldDistance)
    (hbinary : algebraicCard / localCard * fieldDistance ≤ shortDistance)
    (hlocalPos : 0 < localCard)
    (hcarrier : localCard ≤ carrierBound)
    (hshortNonneg : 0 ≤ shortDistance) :
    lowCard * lowDistance ≤ carrierBound * shortDistance := by
  have hmul : algebraicCard * fieldDistance ≤ localCard * shortDistance := by
    calc
      algebraicCard * fieldDistance =
          localCard * (algebraicCard / localCard * fieldDistance) := by
        field_simp [ne_of_gt hlocalPos]
      _ ≤ localCard * shortDistance :=
        mul_le_mul_of_nonneg_left hbinary (le_of_lt hlocalPos)
  have hscale : localCard * shortDistance ≤ carrierBound * shortDistance :=
    mul_le_mul_of_nonneg_right hcarrier hshortNonneg
  exact hfield.trans (hmul.trans hscale)

end

end
end PCP.BGHSV04
