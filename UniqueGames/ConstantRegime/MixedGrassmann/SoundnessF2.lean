import UniqueGames.ConstantRegime.MixedGrassmann.Soundness
import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseRobustParametersF2

/-!
# Binary singleton-list mixed Grassmann soundness

The generic robust mixed-sampler theorem is parameterized by an abstract vertexwise decoder
structure.  The binary high-consistency route is stronger: after quotient conversion it produces
a singleton list with miss bounded by `robustGrassmannErrorF2 r ξ`.  This file specializes the
sampler bookkeeping to that singleton-list surface and the concrete parameter choice
`ξ ≤ η / (100 * 9^r)`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Projection-value bound for the binary singleton-list robust Grassmann route.

The false-collision and outer-list terms have no list-size multiplier here because the robust
vertexwise theorem produces one ambient label at each endpoint.
-/
theorem projectionValue_le_of_singletonRobustGrassmannF2
    {r : ℕ}
    {E : Type*} [Fintype E] (w : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ξ η χ s outerListValue projectionValue τ : ℝ}
    (hτ1 : τ ≤ 1)
    (hlocal :
      projectionValue ≤
        τ + (1 - τ) * CompatibleEdgeMass.weightedMass w Compatible)
    (hξ :
      ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r))
    (hpoint :
      ∀ e, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterListSat e)
    (hleft :
      CompatibleEdgeMass.weightedMass w LeftMiss ≤
        GrassmannAgreement.robustGrassmannErrorF2 r ξ)
    (hright :
      CompatibleEdgeMass.weightedMass w RightMiss ≤
        GrassmannAgreement.robustGrassmannErrorF2 r ξ)
    (hcollision :
      CompatibleEdgeMass.weightedMass w FalseCollision ≤ χ)
    (houterMass :
      CompatibleEdgeMass.weightedMass w OuterListSat ≤ outerListValue)
    (houterList : outerListValue ≤ s) :
    projectionValue ≤ τ + (1 - τ) * (2 * η + (χ + s)) := by
  have hrobust_le_eta :
      GrassmannAgreement.robustGrassmannErrorF2 r ξ ≤ η :=
    GrassmannAgreement.robustGrassmannErrorF2_le_eta_of_xi_le hξ
  have hleft_eta :
      CompatibleEdgeMass.weightedMass w LeftMiss ≤ η :=
    le_trans hleft hrobust_le_eta
  have hright_eta :
      CompatibleEdgeMass.weightedMass w RightMiss ≤ η :=
    le_trans hright hrobust_le_eta
  have hstitch :=
    projectionCompatibleMass_le_outerListValue_of_vertexwiseStitching
      w Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hpoint hleft_eta hright_eta hcollision houterMass
  have hstitch_one :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        2 * η + (1 : ℝ) ^ 2 * χ + outerListValue := by
    nlinarith
  have houter_one : outerListValue ≤ (1 : ℝ) ^ 2 * s := by
    norm_num
    exact houterList
  have hprojection :=
    projectionValue_le_of_vertexwiseStitching
      (L := (1 : ℝ)) hτ1 hlocal hstitch_one houter_one
  simpa using hprojection

/--
Mixed-sampler soundness specialized to the binary singleton-list robust route.
-/
theorem mixedGrassmannSampler_soundness_of_singletonRobustGrassmannF2
    {r : ℕ}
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
    (hξ :
      ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r))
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
      CompatibleEdgeMass.weightedMass edgeWeight FalseCollision ≤ χ)
    (houterMass :
      CompatibleEdgeMass.weightedMass edgeWeight OuterListSat ≤ outerListValue)
    (houterList : outerListValue ≤ s)
    (hcase :
      (leftValue ≤ 1 - ξ ∨ rightValue ≤ 1 - ξ) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ)) :
    mixedValue ≤
      max (1 - min wL wR * ξ)
        (1 - wP *
          (1 - (τ + (1 - τ) * (2 * η + (χ + s))))) := by
  rcases hcase with hlow | hrobust
  · rw [hmixed]
    exact le_trans
      (mixedSoundness_lowConsistency_case
        hwL0 hwR0 hwP0 hξ0 hsum hleftOne hrightOne hprojectionOne hlow)
      (le_max_left _ _)
  · rcases hrobust with ⟨hleft, hright⟩
    have hprojection :
        projectionValue ≤ τ + (1 - τ) * (2 * η + (χ + s)) :=
      projectionValue_le_of_singletonRobustGrassmannF2
        (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
        hτ1 hlocal hξ hpoint hleft hright hcollision houterMass houterList
    have hmixed_le :
        mixedValue ≤ wP * projectionValue + (1 - wP) := by
      rw [hmixed]
      have hleft_mul := mul_le_mul_of_nonneg_left hleftOne hwL0
      have hright_mul := mul_le_mul_of_nonneg_left hrightOne hwR0
      unfold mixedGrassmannValue
      nlinarith
    have hhigh :=
      mixedGrassmannSampler_soundness_of_vertexwiseStitching
        (L := (1 : ℝ)) hwP0 hmixed_le (by simpa using hprojection)
    have hhigh_one :
        mixedValue ≤
          1 - wP *
            (1 - (τ + (1 - τ) * (2 * η + (χ + s)))) := by
      simpa using hhigh
    exact le_trans hhigh_one (le_max_right _ _)

/--
Constant `15/16` soundness budget for the binary singleton-list specialization.
-/
theorem mixedGrassmannSampler_constantSoundness_singletonF2
    {mixedValue τ η χ s γ : ℝ}
    (hcombined :
      mixedValue ≤
        max (1 - min ((1 : ℝ) / 4) ((1 : ℝ) / 4) * ((1 : ℝ) / 4))
          (1 - ((1 : ℝ) / 2) *
            (1 - (τ + (1 - τ) * (2 * η + (χ + s))))))
    (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1)
    (hτ : τ ≤ (1 : ℝ) / 2 + γ)
    (hbudget : 2 * η + (χ + s) ≤ γ)
    (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ (1 : ℝ) / 32) :
    mixedValue ≤ (15 : ℝ) / 16 := by
  have hcombined_one :
      mixedValue ≤
        max (1 - min ((1 : ℝ) / 4) ((1 : ℝ) / 4) * ((1 : ℝ) / 4))
          (1 - ((1 : ℝ) / 2) *
            (1 - (τ + (1 - τ) * (2 * η + (1 : ℝ) ^ 2 * (χ + s))))) := by
    simpa using hcombined
  have hbudget_one : 2 * η + (1 : ℝ) ^ 2 * (χ + s) ≤ γ := by
    simpa using hbudget
  exact mixedGrassmannSampler_constantSoundness
    (L := (1 : ℝ)) hcombined_one hτ0 hτ1 hτ hbudget_one hγ0 hγ

end

end UniqueGames.ConstantRegime
