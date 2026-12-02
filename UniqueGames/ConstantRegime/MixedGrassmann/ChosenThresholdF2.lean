import UniqueGames.ConstantRegime.MixedGrassmann.BudgetF2

/-!
# Canonical binary Grassmann consistency threshold

The binary singleton-list theorem has a natural consistency threshold for a target missed mass
`η`:

`ξ = η / (100 * 9^r)`.

This file packages the mixed Grassmann budget with that choice.  The resulting balanced gap is
`min (ξ / 4) (1 / 4 - γ)`, i.e. the high-branch gap capped by the consistency-test threshold.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Canonical binary consistency threshold that makes `robustGrassmannErrorF2 r ξ ≤ η`. -/
def singletonRobustGrassmannThresholdF2 (r : ℕ) (η : ℝ) : ℝ :=
  η / ((100 : ℝ) * (9 : ℝ) ^ r)

lemma singletonRobustGrassmannThresholdF2_nonneg
    {r : ℕ} {η : ℝ} (hη0 : 0 ≤ η) :
    0 ≤ singletonRobustGrassmannThresholdF2 r η := by
  unfold singletonRobustGrassmannThresholdF2
  exact div_nonneg hη0
    (le_of_lt (GrassmannAgreement.robustGrassmannErrorF2_coeff_pos r))

lemma singletonRobustGrassmannThresholdF2_le_parameter_div
    {r : ℕ} {η : ℝ} :
    singletonRobustGrassmannThresholdF2 r η ≤
      η / ((100 : ℝ) * (9 : ℝ) ^ r) := by
  rfl

lemma singletonRobustGrassmannThresholdF2_div_four_eq
    {r : ℕ} {η : ℝ} :
    singletonRobustGrassmannThresholdF2 r η / 4 =
      η / (400 * (9 : ℝ) ^ r) := by
  unfold singletonRobustGrassmannThresholdF2
  have hden : (100 : ℝ) * (9 : ℝ) ^ r ≠ 0 := by
    exact ne_of_gt (GrassmannAgreement.robustGrassmannErrorF2_coeff_pos r)
  have hfour : (4 : ℝ) ≠ 0 := by norm_num
  field_simp [hden, hfour]
  ring

/-- The canonical threshold makes the public robust Grassmann miss budget exactly `η`. -/
theorem robustGrassmannErrorF2_chosenThreshold_eq_eta
    {r : ℕ} {η : ℝ} :
    GrassmannAgreement.robustGrassmannErrorF2 r
      (singletonRobustGrassmannThresholdF2 r η) = η := by
  unfold singletonRobustGrassmannThresholdF2 GrassmannAgreement.robustGrassmannErrorF2
  have hden : (100 : ℝ) * (9 : ℝ) ^ r ≠ 0 := by
    exact ne_of_gt (GrassmannAgreement.robustGrassmannErrorF2_coeff_pos r)
  field_simp [hden]

/-- Eta-facing inequality form of `robustGrassmannErrorF2_chosenThreshold_eq_eta`. -/
theorem robustGrassmannErrorF2_chosenThreshold_le_eta
    {r : ℕ} {η : ℝ} :
    GrassmannAgreement.robustGrassmannErrorF2 r
      (singletonRobustGrassmannThresholdF2 r η) ≤ η := by
  rw [robustGrassmannErrorF2_chosenThreshold_eq_eta]

/--
Balanced mixed-sampler gap with the canonical binary robust Grassmann threshold
`ξ = η / (100 * 9^r)`.
-/
theorem mixedGrassmannSampler_balanced_gap_of_singletonRobustGrassmannF2_chosenThreshold
    {r : ℕ}
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {η χ s outerListValue τ γ
      mixedValue leftValue rightValue projectionValue : ℝ}
    (hη0 : 0 ≤ η)
    (hleftOne : leftValue ≤ 1)
    (hrightOne : rightValue ≤ 1)
    (hprojectionOne : projectionValue ≤ 1)
    (hmixed :
      mixedValue =
        mixedGrassmannValue ((1 : ℝ) / 4) ((1 : ℝ) / 4) ((1 : ℝ) / 2)
          leftValue rightValue projectionValue)
    (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1)
    (hτ : τ ≤ (1 : ℝ) / 2 + γ)
    (hbudget : 2 * η + (χ + s) ≤ γ)
    (hγ0 : 0 ≤ γ)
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
      (leftValue ≤ 1 - singletonRobustGrassmannThresholdF2 r η ∨
          rightValue ≤ 1 - singletonRobustGrassmannThresholdF2 r η) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r
              (singletonRobustGrassmannThresholdF2 r η) ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r
              (singletonRobustGrassmannThresholdF2 r η))) :
    mixedValue ≤
      1 - min (η / (400 * (9 : ℝ) ^ r)) ((1 : ℝ) / 4 - γ) := by
  have hgap :=
    mixedGrassmannSampler_balanced_gap_of_singletonRobustGrassmannF2_budget
      (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
      (ξ := singletonRobustGrassmannThresholdF2 r η)
      (η := η) (χ := χ) (s := s) (outerListValue := outerListValue)
      (τ := τ) (γ := γ) (mixedValue := mixedValue) (leftValue := leftValue)
      (rightValue := rightValue) (projectionValue := projectionValue)
      (singletonRobustGrassmannThresholdF2_nonneg hη0)
      (singletonRobustGrassmannThresholdF2_le_parameter_div (r := r) (η := η))
      hleftOne hrightOne hprojectionOne hmixed hτ0 hτ1 hτ hbudget hγ0
      hlocal hpoint hcollision houterMass houterList hcase
  have hthreshold :
      singletonRobustGrassmannThresholdF2 r η / 4 =
        η / (400 * (9 : ℝ) ^ r) :=
    singletonRobustGrassmannThresholdF2_div_four_eq (r := r) (η := η)
  simpa [hthreshold] using hgap

/--
Target-gap form of the chosen-threshold theorem.  Any `δ` below both available gap terms gives
soundness at most `1 - δ`.
-/
theorem mixedGrassmannSampler_balanced_one_sub_delta_of_singletonRobustGrassmannF2_chosenThreshold
    {r : ℕ}
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {η χ s outerListValue τ γ δ
      mixedValue leftValue rightValue projectionValue : ℝ}
    (hη0 : 0 ≤ η)
    (hδ_consistency : δ ≤ η / (400 * (9 : ℝ) ^ r))
    (hδ_high : δ ≤ (1 : ℝ) / 4 - γ)
    (hleftOne : leftValue ≤ 1)
    (hrightOne : rightValue ≤ 1)
    (hprojectionOne : projectionValue ≤ 1)
    (hmixed :
      mixedValue =
        mixedGrassmannValue ((1 : ℝ) / 4) ((1 : ℝ) / 4) ((1 : ℝ) / 2)
          leftValue rightValue projectionValue)
    (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1)
    (hτ : τ ≤ (1 : ℝ) / 2 + γ)
    (hbudget : 2 * η + (χ + s) ≤ γ)
    (hγ0 : 0 ≤ γ)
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
      (leftValue ≤ 1 - singletonRobustGrassmannThresholdF2 r η ∨
          rightValue ≤ 1 - singletonRobustGrassmannThresholdF2 r η) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r
              (singletonRobustGrassmannThresholdF2 r η) ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r
              (singletonRobustGrassmannThresholdF2 r η))) :
    mixedValue ≤ 1 - δ := by
  have hgap :=
    mixedGrassmannSampler_balanced_gap_of_singletonRobustGrassmannF2_chosenThreshold
      (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hη0 hleftOne hrightOne hprojectionOne hmixed
      hτ0 hτ1 hτ hbudget hγ0 hlocal hpoint hcollision houterMass houterList hcase
  have hmin_ge :
      δ ≤ min (η / (400 * (9 : ℝ) ^ r)) ((1 : ℝ) / 4 - γ) :=
    le_min hδ_consistency hδ_high
  nlinarith

end

end UniqueGames.ConstantRegime
