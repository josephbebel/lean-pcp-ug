import UniqueGames.ConstantRegime.MixedGrassmann.Sampler
import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseRobustStitching

/-!
# Mixed Grassmann robust soundness

This file formalizes the sampler-level conclusions for the mixed-Grassmann route: robust
vertexwise decoding feeds the projection stitching inequality, and the mixed sampler obtains a
constant soundness bound once the robust list/collision/outer-list budget closes.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Projection-value bound obtained by plugging robust vertexwise decoding into projection stitching.

The theorem is deliberately stated at the abstract edge-mass level used by the existing mixed
sampler layer: concrete Grassmann instances only need to instantiate the pointwise cover, miss
mass bounds, quotient-collision bound, and outer-list soundness.
-/
theorem projectionValue_le_of_robustVertexwiseDecoding
    {q r : ℕ} [NeZero q]
    (D : VertexwiseQuotientGrassmannRobustDecoding q r)
    {E : Type*} [Fintype E] (w : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ξ η χ s outerListValue projectionValue τ : ℝ}
    (hτ1 : τ ≤ 1)
    (hlocal :
      projectionValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass w Compatible)
    (hξ0 : 0 ≤ ξ)
    (hη0 : 0 < η)
    (hpoint :
      ∀ e, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterListSat e)
    (hleft : CompatibleEdgeMass.weightedMass w LeftMiss ≤ D.miss ξ η)
    (hright : CompatibleEdgeMass.weightedMass w RightMiss ≤ D.miss ξ η)
    (hcollision :
      CompatibleEdgeMass.weightedMass w FalseCollision ≤
        ((D.listSize ξ η : ℝ) ^ 2) * χ)
    (houterMass :
      CompatibleEdgeMass.weightedMass w OuterListSat ≤ outerListValue)
    (houterList :
      outerListValue ≤ ((D.listSize ξ η : ℝ) ^ 2) * s) :
    projectionValue ≤
      τ + (1 - τ) *
        (2 * η + ((D.listSize ξ η : ℝ) ^ 2) * (χ + s)) := by
  have hstitch :=
    projectionCompatibleMass_le_outerListValue_of_robustVertexwiseDecoding
      D w Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hξ0 hη0 hpoint hleft hright hcollision houterMass
  exact projectionValue_le_of_vertexwiseStitching
    hτ1 hlocal hstitch houterList

/--
Combined mixed-sampler soundness: either a consistency component is already low, or robust
vertexwise decoding and quotient stitching control the projection component.
-/
theorem mixedGrassmannSampler_soundness_of_robustVertexwiseDecoding
    {q r : ℕ} [NeZero q]
    (D : VertexwiseQuotientGrassmannRobustDecoding q r)
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {wL wR wP ξ η χ s outerListValue τ
      mixedValue leftValue rightValue projectionValue : ℝ}
    (hwL0 : 0 ≤ wL)
    (hwR0 : 0 ≤ wR)
    (hwP0 : 0 ≤ wP)
    (hξ0 : 0 ≤ ξ)
    (hη0 : 0 < η)
    (hsum : wL + wR + wP = 1)
    (hleftOne : leftValue ≤ 1)
    (hrightOne : rightValue ≤ 1)
    (hprojectionOne : projectionValue ≤ 1)
    (hmixed :
      mixedValue =
        mixedGrassmannValue wL wR wP leftValue rightValue projectionValue)
    (hτ1 : τ ≤ 1)
    (hlocal :
      projectionValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass edgeWeight Compatible)
    (hpoint :
      ∀ e, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterListSat e)
    (hcollision :
      CompatibleEdgeMass.weightedMass edgeWeight FalseCollision ≤
        ((D.listSize ξ η : ℝ) ^ 2) * χ)
    (houterMass :
      CompatibleEdgeMass.weightedMass edgeWeight OuterListSat ≤ outerListValue)
    (houterList :
      outerListValue ≤ ((D.listSize ξ η : ℝ) ^ 2) * s)
    (hcase :
      (leftValue ≤ 1 - ξ ∨ rightValue ≤ 1 - ξ) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤ D.miss ξ η ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤ D.miss ξ η)) :
    mixedValue ≤
      max (1 - min wL wR * ξ)
        (1 - wP *
          (1 - (τ + (1 - τ) *
            (2 * η + ((D.listSize ξ η : ℝ) ^ 2) * (χ + s))))) := by
  rcases hcase with hlow | hrobust
  · rw [hmixed]
    exact le_trans
      (mixedSoundness_lowConsistency_case
        hwL0 hwR0 hwP0 hξ0 hsum hleftOne hrightOne hprojectionOne hlow)
      (le_max_left _ _)
  · rcases hrobust with ⟨hleft, hright⟩
    have hprojection :
        projectionValue ≤
          τ + (1 - τ) *
            (2 * η + ((D.listSize ξ η : ℝ) ^ 2) * (χ + s)) :=
      projectionValue_le_of_robustVertexwiseDecoding
        D edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
        hτ1 hlocal hξ0 hη0 hpoint hleft hright hcollision houterMass houterList
    have hmixed_le :
        mixedValue ≤ wP * projectionValue + (1 - wP) := by
      rw [hmixed]
      have hleft_mul := mul_le_mul_of_nonneg_left hleftOne hwL0
      have hright_mul := mul_le_mul_of_nonneg_left hrightOne hwR0
      unfold mixedGrassmannValue
      nlinarith
    have hhigh :=
      mixedGrassmannSampler_soundness_of_vertexwiseStitching
        hwP0 hmixed_le hprojection
    exact le_trans hhigh (le_max_right _ _)

/--
With the balanced weights from the mixed sampler and a closed robust projection budget, the
combined low/high soundness bound is at most `15/16`.
-/
theorem mixedGrassmannSampler_constantSoundness
    {mixedValue τ η L χ s γ : ℝ}
    (hcombined :
      mixedValue ≤
        max (1 - min ((1 : ℝ) / 4) ((1 : ℝ) / 4) * ((1 : ℝ) / 4))
          (1 - ((1 : ℝ) / 2) *
            (1 - (τ + (1 - τ) * (2 * η + L ^ 2 * (χ + s))))))
    (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1)
    (hτ : τ ≤ (1 : ℝ) / 2 + γ)
    (hbudget : 2 * η + L ^ 2 * (χ + s) ≤ γ)
    (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ (1 : ℝ) / 32) :
    mixedValue ≤ (15 : ℝ) / 16 := by
  have hcoef_nonneg : 0 ≤ 1 - τ := by linarith
  have hcoef_le_one : 1 - τ ≤ 1 := by linarith
  have hmul_budget :
      (1 - τ) * (2 * η + L ^ 2 * (χ + s)) ≤ (1 - τ) * γ :=
    mul_le_mul_of_nonneg_left hbudget hcoef_nonneg
  have hmul_gamma : (1 - τ) * γ ≤ γ := by
    have hmul := mul_le_mul_of_nonneg_right hcoef_le_one hγ0
    nlinarith
  have hprojectionSound :
      τ + (1 - τ) * (2 * η + L ^ 2 * (χ + s)) ≤
        (1 : ℝ) / 2 + 2 * γ := by
    nlinarith
  have hlow :
      1 - min ((1 : ℝ) / 4) ((1 : ℝ) / 4) * ((1 : ℝ) / 4) ≤
        (15 : ℝ) / 16 := by
    norm_num
  have hhigh :
      1 - ((1 : ℝ) / 2) *
        (1 - (τ + (1 - τ) * (2 * η + L ^ 2 * (χ + s)))) ≤
        (15 : ℝ) / 16 := by
    nlinarith
  exact le_trans hcombined (max_le hlow hhigh)

end

end UniqueGames.ConstantRegime
