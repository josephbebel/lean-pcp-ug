import UniqueGames.ConstantRegime.MixedGrassmann.SoundnessF2

/-!
# Binary singleton-list mixed Grassmann budget

This file packages the honest quantitative consequence of the binary singleton-list route.
The high-consistency branch closes with the small budget `2η + χ + s`, while the low-consistency
branch still loses only `min wL wR * ξ`.  The balanced sampler therefore gives the exact bound

`max (1 - ξ / 4) (3 / 4 + γ)`

under the usual high-branch budget assumptions.  A `15/16` corollary is included separately under
the explicit threshold `1 / 4 ≤ ξ`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
If the local projection baseline is at most `1/2 + γ` and the remaining singleton-list budget is
at most `γ`, then the projection soundness expression is at most `1/2 + 2γ`.
-/
theorem singletonRobustGrassmannF2_projectionSoundness_le_half_add_two_mul_gamma
    {τ η χ s γ : ℝ}
    (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1)
    (hτ : τ ≤ (1 : ℝ) / 2 + γ)
    (hbudget : 2 * η + (χ + s) ≤ γ)
    (hγ0 : 0 ≤ γ) :
    τ + (1 - τ) * (2 * η + (χ + s)) ≤ (1 : ℝ) / 2 + 2 * γ := by
  have hcoef_nonneg : 0 ≤ 1 - τ := by
    linarith
  have hcoef_le_one : 1 - τ ≤ 1 := by
    linarith
  have hmul_budget :
      (1 - τ) * (2 * η + (χ + s)) ≤ (1 - τ) * γ :=
    mul_le_mul_of_nonneg_left hbudget hcoef_nonneg
  have hmul_gamma : (1 - τ) * γ ≤ γ := by
    have hmul := mul_le_mul_of_nonneg_right hcoef_le_one hγ0
    nlinarith
  nlinarith

/--
Budgeted mixed-sampler soundness for the binary singleton-list route.

This keeps the low-consistency term explicit.  It is the theorem downstream code should use before
choosing the consistency threshold `ξ`.
-/
theorem mixedGrassmannSampler_soundness_of_singletonRobustGrassmannF2_budget
    {r : ℕ}
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {wL wR wP ξ η χ s outerListValue τ γ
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
      (leftValue ≤ 1 - ξ ∨ rightValue ≤ 1 - ξ) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ)) :
    mixedValue ≤
      max (1 - min wL wR * ξ)
        (1 - wP * (1 - ((1 : ℝ) / 2 + 2 * γ))) := by
  have hcombined :
      mixedValue ≤
        max (1 - min wL wR * ξ)
          (1 - wP *
            (1 - (τ + (1 - τ) * (2 * η + (χ + s))))) :=
    mixedGrassmannSampler_soundness_of_singletonRobustGrassmannF2
      (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hwL0 hwR0 hwP0 hξ0 hξ hsum hleftOne hrightOne hprojectionOne hmixed
      hτ1 hlocal hpoint hcollision houterMass houterList hcase
  have hprojection :
      τ + (1 - τ) * (2 * η + (χ + s)) ≤ (1 : ℝ) / 2 + 2 * γ :=
    singletonRobustGrassmannF2_projectionSoundness_le_half_add_two_mul_gamma
      hτ0 hτ1 hτ hbudget hγ0
  have hhigh :
      1 - wP * (1 - (τ + (1 - τ) * (2 * η + (χ + s)))) ≤
        1 - wP * (1 - ((1 : ℝ) / 2 + 2 * γ)) := by
    nlinarith
  have hmax :
      max (1 - min wL wR * ξ)
          (1 - wP *
            (1 - (τ + (1 - τ) * (2 * η + (χ + s))))) ≤
        max (1 - min wL wR * ξ)
          (1 - wP * (1 - ((1 : ℝ) / 2 + 2 * γ))) := by
    exact max_le
      (le_max_left _ _)
      (le_trans hhigh (le_max_right _ _))
  exact le_trans hcombined hmax

/--
Balanced-weight version of the singleton-list budget: the remaining soundness is exactly
controlled by the maximum of the low-consistency term `1 - ξ/4` and the high-branch term
`3/4 + γ`.
-/
theorem mixedGrassmannSampler_balanced_soundness_of_singletonRobustGrassmannF2_budget
    {r : ℕ}
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ξ η χ s outerListValue τ γ
      mixedValue leftValue rightValue projectionValue : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hξ :
      ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r))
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
      (leftValue ≤ 1 - ξ ∨ rightValue ≤ 1 - ξ) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ)) :
    mixedValue ≤ max (1 - ξ / 4) ((3 : ℝ) / 4 + γ) := by
  have hmain :=
    mixedGrassmannSampler_soundness_of_singletonRobustGrassmannF2_budget
      (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
      (wL := (1 : ℝ) / 4) (wR := (1 : ℝ) / 4) (wP := (1 : ℝ) / 2)
      (ξ := ξ) (η := η) (χ := χ) (s := s) (outerListValue := outerListValue)
      (τ := τ) (γ := γ) (mixedValue := mixedValue) (leftValue := leftValue)
      (rightValue := rightValue) (projectionValue := projectionValue)
      (by norm_num) (by norm_num) (by norm_num) hξ0 hξ
      (by norm_num) hleftOne hrightOne hprojectionOne hmixed
      hτ0 hτ1 hτ hbudget hγ0 hlocal hpoint hcollision houterMass houterList hcase
  have hlow_eq :
      1 - min ((1 : ℝ) / 4) ((1 : ℝ) / 4) * ξ = 1 - ξ / 4 := by
    have hmin : min ((1 : ℝ) / 4) ((1 : ℝ) / 4) = (1 : ℝ) / 4 := by
      simp
    rw [hmin]
    ring
  have hhigh_eq :
      1 - ((1 : ℝ) / 2) * (1 - ((1 : ℝ) / 2 + 2 * γ)) =
        (3 : ℝ) / 4 + γ := by
    ring
  rw [hlow_eq, hhigh_eq] at hmain
  exact hmain

/--
Gap form of the balanced singleton-list budget.

The available soundness gap is the minimum of the consistency-test gap `ξ / 4` and the
high-branch projection gap `1/4 - γ`.
-/
theorem mixedGrassmannSampler_balanced_gap_of_singletonRobustGrassmannF2_budget
    {r : ℕ}
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ξ η χ s outerListValue τ γ
      mixedValue leftValue rightValue projectionValue : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hξ :
      ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r))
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
      (leftValue ≤ 1 - ξ ∨ rightValue ≤ 1 - ξ) ∨
        (CompatibleEdgeMass.weightedMass edgeWeight LeftMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ ∧
          CompatibleEdgeMass.weightedMass edgeWeight RightMiss ≤
            GrassmannAgreement.robustGrassmannErrorF2 r ξ)) :
    mixedValue ≤ 1 - min (ξ / 4) ((1 : ℝ) / 4 - γ) := by
  have hbalanced :=
    mixedGrassmannSampler_balanced_soundness_of_singletonRobustGrassmannF2_budget
      (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hξ0 hξ hleftOne hrightOne hprojectionOne hmixed
      hτ0 hτ1 hτ hbudget hγ0 hlocal hpoint hcollision houterMass houterList hcase
  have hlow :
      1 - ξ / 4 ≤ 1 - min (ξ / 4) ((1 : ℝ) / 4 - γ) := by
    have hmin := min_le_left (ξ / 4) ((1 : ℝ) / 4 - γ)
    nlinarith
  have hhigh :
      (3 : ℝ) / 4 + γ ≤ 1 - min (ξ / 4) ((1 : ℝ) / 4 - γ) := by
    have hmin := min_le_right (ξ / 4) ((1 : ℝ) / 4 - γ)
    nlinarith
  exact le_trans hbalanced (max_le hlow hhigh)

/--
The parameter conversion `ξ ≤ η / (100 * 9^r)` is incompatible with a constant low-consistency
threshold unless `η` is correspondingly large.  In particular, the threshold `1/4 ≤ ξ` forces
`25 * 9^r ≤ η`.
-/
theorem singletonRobustGrassmannF2_eta_large_of_quarter_le_xi
    {r : ℕ} {ξ η : ℝ}
    (hξ_gap : (1 : ℝ) / 4 ≤ ξ)
    (hξ :
      ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r)) :
    25 * (9 : ℝ) ^ r ≤ η := by
  have hden_pos : 0 < (100 : ℝ) * (9 : ℝ) ^ r :=
    GrassmannAgreement.robustGrassmannErrorF2_coeff_pos r
  have hquarter :
      (1 : ℝ) / 4 ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r) :=
    le_trans hξ_gap hξ
  rw [le_div_iff₀ hden_pos] at hquarter
  nlinarith

/--
The balanced singleton-list route gives `15/16` once the low-consistency threshold is at least
`1/4` and the high-branch error parameter satisfies `γ ≤ 1/32`.
-/
theorem mixedGrassmannSampler_balanced_constantSoundness_of_singletonRobustGrassmannF2_budget
    {r : ℕ}
    {E : Type*} [Fintype E] (edgeWeight : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ξ η χ s outerListValue τ γ
      mixedValue leftValue rightValue projectionValue : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hξ :
      ξ ≤ η / ((100 : ℝ) * (9 : ℝ) ^ r))
    (hξ_gap : (1 : ℝ) / 4 ≤ ξ)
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
    (hγ : γ ≤ (1 : ℝ) / 32)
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
    mixedValue ≤ (15 : ℝ) / 16 := by
  have hbalanced :=
    mixedGrassmannSampler_balanced_soundness_of_singletonRobustGrassmannF2_budget
      (r := r) edgeWeight Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hξ0 hξ hleftOne hrightOne hprojectionOne hmixed
      hτ0 hτ1 hτ hbudget hγ0 hlocal hpoint hcollision houterMass houterList hcase
  have hlow : 1 - ξ / 4 ≤ (15 : ℝ) / 16 := by
    nlinarith
  have hhigh : (3 : ℝ) / 4 + γ ≤ (15 : ℝ) / 16 := by
    nlinarith
  exact le_trans hbalanced (max_le hlow hhigh)

end

end UniqueGames.ConstantRegime
