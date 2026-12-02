import Gaussian.RobustBorell.PerLevel.SetLevelFromGMT
import Gaussian.Halfspace.CanonicalThresholdLinearForm

/-!
# Mean-matched halfspace thresholds

In the one-function argument of Mossel–Neeman, *Robust optimality of Gaussian noise stability*,
each strict level set `{f > u}` is compared with a halfspace of the same Gaussian measure. For a
fixed normal `a`, this amounts to choosing a threshold `b(u)` with

`gaussianMeasure' n {x | ∑ i, a i * x i ≥ b(u)} = gaussianMeasure' n {f > u}`.

This file defines the threshold `meanMatchedThreshold a m` via the one-dimensional Gaussian
quantile, proves that it vanishes at `m = 1/2`, and that the halfspace has measure `m` for
`0 < m < 1` and `a ≠ 0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace Section6

/-- The threshold `b` for which the halfspace `{⟨a,x⟩ ≥ b}` has Gaussian measure `m`. -/
noncomputable def meanMatchedThreshold (a : Fin n → ℝ) (m : ℝ) : ℝ :=
  GaussianHalfspace.canonicalThreshold (n := n) a m

lemma meanMatchedThreshold_half (a : Fin n → ℝ) :
    meanMatchedThreshold (n := n) a (1 / 2 : ℝ) = 0 := by
  -- `canonicalThreshold a (1/2) = σ(a) * canonicalHalfspaceThreshold(1/2) = σ(a) * 0`.
  have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by norm_num
  suffices meanMatchedThreshold (n := n) a (2⁻¹ : ℝ) = 0 by
    simpa [hhalf] using this
  have hq : stdNormalQuantile (2⁻¹ : ℝ) = 0 := by
    have h' : (2⁻¹ : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [h']
    exact (stdNormalQuantile_half : stdNormalQuantile (1 / 2 : ℝ) = 0)
  have hsub : (1 : ℝ) - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) := by norm_num
  have hth : canonicalHalfspaceThreshold (2⁻¹ : ℝ) = 0 := by
    unfold canonicalHalfspaceThreshold
    have h0 : (0 : ℝ) < (2⁻¹ : ℝ) := by norm_num
    have h1 : (2⁻¹ : ℝ) < (1 : ℝ) := by norm_num
    simp [h0, h1, hsub, hq]
  unfold meanMatchedThreshold GaussianHalfspace.canonicalThreshold
  simp [hth]

lemma gaussianMeasure'_meanMatched_halfspace
    (a : Fin n → ℝ) (m : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2)
    (hm0 : 0 < m) (hm1 : m < 1) :
    gaussianMeasure' n (section6TargetHalfspace (n := n) a (meanMatchedThreshold (n := n) a m)) = m := by
  -- Both `GaussianHalfspace` and `section6TargetHalfspace` use the closed halfspace `{⟨a,x⟩ ≥ b}`.
  simpa [meanMatchedThreshold, section6TargetHalfspace, GaussianHalfspace.linearForm] using
    (GaussianHalfspace.gaussianMeasure'_halfspace_linearForm_canonicalThreshold (n := n)
      (a := a) (m := m) hσ_pos hm0 hm1)

end Section6

end

end Gaussian.RobustBorell
