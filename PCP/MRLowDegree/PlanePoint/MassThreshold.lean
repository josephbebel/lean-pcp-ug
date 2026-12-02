import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Threshold arithmetic for the point-consistency mass hypothesis

The point-consistency consolidation `subspaceLDT_pointConsistency_consolidation` takes a
hypothesis `hConsMass : γ + δ ≤ Pr[level ≤ rate]`. The reverse-Markov lemmas
(`div_le_eventProb_of_avg_ge`,
`div_le_eventProb_level_le_pointSetAgreementRate_of_prodMass`) give
`(μ - level) / (1 - level) ≤ Pr[level ≤ rate]`, so it remains to check the numeric
comparison `γ + δ ≤ (μ - level) / (1 - level)` and conclude by transitivity.

This file proves that comparison: for `level < 1`, the inequality
`(γ + δ) * (1 - level) + level ≤ μ` (the conclusion multiplied through by the positive factor
`1 - level` and shifted by `level`) implies `γ + δ ≤ (μ - level) / (1 - level)`.
-/

namespace PCP.MRLowDegree
section

/-- For `level < 1`, `(γ + δ) * (1 - level) + level ≤ μ` implies
`γ + δ ≤ (μ - level) / (1 - level)`. -/
theorem add_le_div_sub_of_le_eventProb_threshold
    {γ δ μ level : ℝ}
    (hlevel : level < 1)
    (hμ : (γ + δ) * (1 - level) + level ≤ μ) :
    γ + δ ≤ (μ - level) / (1 - level) := by
  have hpos : 0 < 1 - level := by linarith
  rw [le_div_iff₀ hpos]
  linarith [hμ]

end
end PCP.MRLowDegree
