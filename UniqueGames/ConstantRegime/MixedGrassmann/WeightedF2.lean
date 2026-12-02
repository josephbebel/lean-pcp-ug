import UniqueGames.ConstantRegime.MixedGrassmann.ChosenThresholdF2

/-!
# Weighted binary mixed-Grassmann soundness algebra

This file averages pointwise singleton-miss bounds and absorbs their coefficients into the
mixed sampler's error budget. The geometric input is the vertexwise singleton-miss bound;
the results here are finite weighted inequalities.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/-- The explicit constant in the public binary robust Grassmann error budget. -/
def robustGrassmannConstantF2 (r : ℕ) : ℝ :=
  (100 : ℝ) * (9 : ℝ) ^ r

theorem robustGrassmannErrorF2_eq_const_mul (r : ℕ) (ξ : ℝ) :
    robustGrassmannErrorF2 r ξ = robustGrassmannConstantF2 r * ξ := by
  rfl

/-- Linear form of the public binary robust Grassmann error budget. -/
theorem robustGrassmannErrorF2_le_const_mul {r : ℕ} {ξ : ℝ} :
    robustGrassmannErrorF2 r ξ ≤ robustGrassmannConstantF2 r * ξ := by
  rw [robustGrassmannErrorF2_eq_const_mul]

end GrassmannAgreement

/-- Weighted average of the vertexwise consistency values. -/
def weightedConsistencyValue
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal) (Obs : Z → QuotientObservationSystem 2 dim r) : ℝ :=
  CompatibleEdgeMass.weightedValue m (fun z => (Obs z).consistencyValue)

/-- Weighted missed mass for a singleton decoded label at every vertex. -/
def weightedMissMass
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal) (Obs : Z → QuotientObservationSystem 2 dim r)
    (label : Z → AffineLabelSpace 2 dim) : ℝ :=
  CompatibleEdgeMass.weightedValue m
    (fun z => (Obs z).missedMassBy ({label z} : Finset (AffineLabelSpace 2 dim)))

/--
Finite weighted form of vertexwise singleton robust decoding.

The geometric theorem only has to provide the pointwise hypothesis; finite choice and
linearity turn it into the averaged miss bound used by the mixed sampler.
-/
theorem weighted_vertexwiseQuotientDecode_F2
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (hm : (∑ z : Z, (m z : ℝ)) = 1)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    {Cr : ℝ}
    (hdecode :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          (Obs z).missedMassBy ({label} : Finset (AffineLabelSpace 2 dim)) ≤
            Cr * (1 - (Obs z).consistencyValue)) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤ Cr * (1 - weightedConsistencyValue m Obs) := by
  classical
  choose label hlabel using hdecode
  refine ⟨label, ?_⟩
  unfold weightedMissMass weightedConsistencyValue CompatibleEdgeMass.weightedValue
  have hsum_le :
      (∑ z : Z,
          (m z : ℝ) *
            (Obs z).missedMassBy
              ({label z} : Finset (AffineLabelSpace 2 dim))) ≤
        ∑ z : Z, (m z : ℝ) * (Cr * (1 - (Obs z).consistencyValue)) := by
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (hlabel z) (NNReal.coe_nonneg _)
  have hrewrite :
      (∑ z : Z, (m z : ℝ) * (Cr * (1 - (Obs z).consistencyValue))) =
        Cr * (1 - ∑ z : Z, (m z : ℝ) * (Obs z).consistencyValue) := by
    calc
      (∑ z : Z, (m z : ℝ) * (Cr * (1 - (Obs z).consistencyValue)))
          = Cr * ∑ z : Z, (m z : ℝ) * (1 - (Obs z).consistencyValue) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z _
            ring
      _ = Cr *
            ((∑ z : Z, (m z : ℝ)) -
              ∑ z : Z, (m z : ℝ) * (Obs z).consistencyValue) := by
            congr 1
            calc
              (∑ z : Z, (m z : ℝ) * (1 - (Obs z).consistencyValue))
                  =
                    ∑ z : Z,
                      ((m z : ℝ) - (m z : ℝ) * (Obs z).consistencyValue) := by
                    apply Finset.sum_congr rfl
                    intro z _
                    ring
              _ =
                    (∑ z : Z, (m z : ℝ)) -
                      ∑ z : Z, (m z : ℝ) * (Obs z).consistencyValue := by
                    rw [Finset.sum_sub_distrib]
      _ = Cr * (1 - ∑ z : Z, (m z : ℝ) * (Obs z).consistencyValue) := by
            rw [hm]
  exact le_trans hsum_le (le_of_eq hrewrite)

/--
Weighted vertexwise decoding in the direct form produced by the binary robust
Grassmann hit-mass theorem.

Each observation supplies a singleton label hit by all but
`robustGrassmannErrorF2 r (1 - consistencyValue)` mass.  Normalized observation
weights convert this to missed mass, and the explicit linear error budget then
feeds the weighted averaging theorem.
-/
theorem weighted_vertexwiseQuotientDecode_F2_of_robustGrassmannHitMass
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (hm : (∑ z : Z, (m z : ℝ)) = 1)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (hObsWeight :
      ∀ z : Z, (∑ P : (Obs z).Patch, ((Obs z).weight P : ℝ)) = 1)
    (hhit :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
              (1 - (Obs z).consistencyValue) ≤
            (Obs z).hitMass ({label} : Finset (AffineLabelSpace 2 dim))) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        GrassmannAgreement.robustGrassmannConstantF2 r *
          (1 - weightedConsistencyValue m Obs) := by
  classical
  apply weighted_vertexwiseQuotientDecode_F2 m hm Obs
  intro z
  rcases hhit z with ⟨label, hlabel_hit⟩
  refine ⟨label, ?_⟩
  have hmiss :=
    quotientObservation_missedMass_singleton_le_of_hitMass_ge
      (Obs z) label (hObsWeight z) hlabel_hit
  calc
    (Obs z).missedMassBy ({label} : Finset (AffineLabelSpace 2 dim))
        ≤ GrassmannAgreement.robustGrassmannErrorF2 r
            (1 - (Obs z).consistencyValue) := hmiss
    _ ≤ GrassmannAgreement.robustGrassmannConstantF2 r *
          (1 - (Obs z).consistencyValue) := by
        rw [GrassmannAgreement.robustGrassmannErrorF2_eq_const_mul]

/--
If a local consistency value is at most `τ + (1 - τ) * dec`, then the decoded
consistency deficit is bounded by the normalized local value deficit.
-/
theorem decodedConsistencyDeficit_le_valueDeficit
    {τ val dec : ℝ}
    (hτ1 : τ < 1)
    (hval_le : val ≤ τ + (1 - τ) * dec) :
    1 - dec ≤ (1 - val) / (1 - τ) := by
  have hden_pos : 0 < 1 - τ := by linarith
  rw [le_div_iff₀ hden_pos]
  nlinarith

/--
Combines vertexwise missed-mass control with the local-to-decoded consistency
inequality, producing the `K = Cr / (1 - τ)` value-deficit coefficient.
-/
theorem weightedMissMass_le_K_mul_valueDeficit
    {τ Cr consistencyValue decodedConsistencyMass missMass : ℝ}
    (hτ1 : τ < 1)
    (hCr0 : 0 ≤ Cr)
    (hmiss : missMass ≤ Cr * (1 - decodedConsistencyMass))
    (hlocal :
      consistencyValue ≤ τ + (1 - τ) * decodedConsistencyMass) :
    missMass ≤ (Cr / (1 - τ)) * (1 - consistencyValue) := by
  have hdeficit :=
    decodedConsistencyDeficit_le_valueDeficit (τ := τ)
      (val := consistencyValue) (dec := decodedConsistencyMass) hτ1 hlocal
  have hscaled := mul_le_mul_of_nonneg_left hdeficit hCr0
  calc
    missMass ≤ Cr * (1 - decodedConsistencyMass) := hmiss
    _ ≤ Cr * ((1 - consistencyValue) / (1 - τ)) := hscaled
    _ = (Cr / (1 - τ)) * (1 - consistencyValue) := by ring

/--
Projection value bound after singleton vertexwise decoding: once compatible mass is
bounded by the two missed masses plus the quotient-collision and outer-soundness
terms, and missed masses are bounded by consistency deficits, the projection value
has the advertised tradeoff form.
-/
theorem projectionValue_le_tau_add_consistencyDeficits
    {τP K χ s projectionValue compatibleMass missL missR leftValue rightValue : ℝ}
    (hτP1 : τP ≤ 1)
    (hprojection : projectionValue ≤ τP + (1 - τP) * compatibleMass)
    (hcompatible : compatibleMass ≤ missL + missR + χ + s)
    (hmissL : missL ≤ K * (1 - leftValue))
    (hmissR : missR ≤ K * (1 - rightValue)) :
    projectionValue ≤
      τP + (1 - τP) *
        (K * (1 - leftValue) + K * (1 - rightValue) + χ + s) := by
  have hcoef_nonneg : 0 ≤ 1 - τP := by linarith
  have hcompatible' :
      compatibleMass ≤
        K * (1 - leftValue) + K * (1 - rightValue) + χ + s := by
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcompatible' hcoef_nonneg
  nlinarith

/--
Pure coefficient absorption for the mixed sampler.  The consistency-deficit terms in
the projection component are paid for by the left and right consistency weights.
-/
theorem mixedValue_le_one_sub_gap_of_projectionTradeoff
    {wL wR wP τ K χ s VL VR VP : ℝ}
    (hw_sum : wL + wR + wP = 1)
    (hwP0 : 0 ≤ wP)
    (hVP_bound :
      VP ≤ τ + (1 - τ) *
        (K * (1 - VL) + K * (1 - VR) + χ + s))
    (habsL : wP * (1 - τ) * K ≤ wL)
    (habsR : wP * (1 - τ) * K ≤ wR)
    (hVL1 : VL ≤ 1)
    (hVR1 : VR ≤ 1) :
    wL * VL + wR * VR + wP * VP
      ≤
    1 - wP * (1 - τ) * (1 - (χ + s)) := by
  have hDL0 : 0 ≤ 1 - VL := by linarith
  have hDR0 : 0 ≤ 1 - VR := by linarith
  have hcoefL_nonpos : wP * (1 - τ) * K - wL ≤ 0 := by
    nlinarith
  have hcoefR_nonpos : wP * (1 - τ) * K - wR ≤ 0 := by
    nlinarith
  have htermL : (wP * (1 - τ) * K - wL) * (1 - VL) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefL_nonpos hDL0
  have htermR : (wP * (1 - τ) * K - wR) * (1 - VR) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefR_nonpos hDR0
  have hVP_weighted :
      wP * VP ≤
        wP * (τ + (1 - τ) *
          (K * (1 - VL) + K * (1 - VR) + χ + s)) :=
    mul_le_mul_of_nonneg_left hVP_bound hwP0
  have hmain :
      wL * VL + wR * VR + wP * VP ≤
        wL * VL + wR * VR +
          wP * (τ + (1 - τ) *
            (K * (1 - VL) + K * (1 - VR) + χ + s)) := by
    nlinarith
  nlinarith

/--
Concrete balanced weights that absorb the consistency-deficit coefficient `K`.
-/
theorem mixedWeights_absorb
    {K τ : ℝ}
    (hK0 : 0 ≤ K)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL + wR + wP = 1 ∧
      0 < wP ∧
      0 ≤ wL ∧
      0 ≤ wR ∧
      wP * (1 - τ) * K ≤ wL ∧
      wP * (1 - τ) * K ≤ wR := by
  have hden_pos : 0 < 4 * (1 + K) := by nlinarith
  let wP : ℝ := 1 / (4 * (1 + K))
  let wL : ℝ := (1 - wP) / 2
  let wR : ℝ := (1 - wP) / 2
  have hwP_pos : 0 < wP := by
    unfold wP
    positivity
  have hwP_nonneg : 0 ≤ wP := le_of_lt hwP_pos
  have hwP_le_quarter : wP ≤ 1 / 4 := by
    unfold wP
    field_simp [hden_pos.ne']
    nlinarith
  have hwL_nonneg : 0 ≤ wL := by
    unfold wL
    nlinarith
  have hwR_nonneg : 0 ≤ wR := by
    unfold wR
    nlinarith
  have hwPK_le_wL : wP * K ≤ wL := by
    unfold wP wL
    field_simp [hden_pos.ne']
    nlinarith
  have hcoef_le_one : 1 - τ ≤ 1 := by nlinarith
  have hcoef_nonneg : 0 ≤ 1 - τ := by nlinarith
  have habsL : wP * (1 - τ) * K ≤ wL := by
    have hleft_le : wP * (1 - τ) * K ≤ wP * 1 * K := by
      nlinarith [mul_nonneg hwP_nonneg hK0, hcoef_nonneg]
    nlinarith
  have habsR : wP * (1 - τ) * K ≤ wR := by
    have hwPK_le_wR : wP * K ≤ wR := by
      unfold wP wR
      field_simp [hden_pos.ne']
      nlinarith
    have hleft_le : wP * (1 - τ) * K ≤ wP * 1 * K := by
      nlinarith [mul_nonneg hwP_nonneg hK0, hcoef_nonneg]
    nlinarith
  refine ⟨?_, hwP_pos, hwL_nonneg, hwR_nonneg, habsL, habsR⟩
  ring

/-- Constant-gap closure after coefficient absorption. -/
theorem mixedGrassmann_constantGap
    {mixedValue wP τ χ s γ : ℝ}
    (hwP0 : 0 ≤ wP)
    (hτ : τ ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hbound :
      mixedValue ≤ 1 - wP * (1 - τ) * (1 - (χ + s))) :
    mixedValue ≤ 1 - 3 * wP / 16 := by
  have hτ_le : τ ≤ 3 / 4 := by nlinarith
  have hleft : 1 / 4 ≤ 1 - τ := by nlinarith
  have hright : 3 / 4 ≤ 1 - (χ + s) := by nlinarith
  have hproduct :
      3 * wP / 16 ≤ wP * (1 - τ) * (1 - (χ + s)) := by
    nlinarith [mul_le_mul hleft hright (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by nlinarith : 0 ≤ 1 - τ)]
  nlinarith

/--
Chosen-weight endpoint for the projection-tradeoff route.

This packages the chosen-weight scalar closure: use the balanced weights, absorb
the left/right consistency deficits, and close the advertised constant
gap from the projection threshold and collision/outer budget assumptions.
-/
theorem mixedValue_le_constantGap_of_projectionTradeoff_chosenWeights
    {K τ χ s γ VL VR VP : ℝ}
    (hK0 : 0 ≤ K)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτgap : τ ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hVL1 : VL ≤ 1)
    (hVR1 : VR ≤ 1)
    (hVP_bound :
      VP ≤ τ + (1 - τ) *
        (K * (1 - VL) + K * (1 - VR) + χ + s)) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * VL + wR * VR + wP * VP ≤ 1 - 3 * wP / 16 := by
  let wP : ℝ := 1 / (4 * (1 + K))
  let wL : ℝ := (1 - wP) / 2
  let wR : ℝ := (1 - wP) / 2
  change wL * VL + wR * VR + wP * VP ≤ 1 - 3 * wP / 16
  have hweights :
      wL + wR + wP = 1 ∧
        0 < wP ∧
        0 ≤ wL ∧
        0 ≤ wR ∧
        wP * (1 - τ) * K ≤ wL ∧
        wP * (1 - τ) * K ≤ wR := by
    simpa [wP, wL, wR] using
      mixedWeights_absorb (K := K) (τ := τ) hK0 hτ0 hτ1
  rcases hweights with ⟨hsum, hwP_pos, _hwL0, _hwR0, habsL, habsR⟩
  have htradeoff :
      wL * VL + wR * VR + wP * VP
        ≤ 1 - wP * (1 - τ) * (1 - (χ + s)) :=
    mixedValue_le_one_sub_gap_of_projectionTradeoff
      hsum (le_of_lt hwP_pos) hVP_bound habsL habsR hVL1 hVR1
  exact mixedGrassmann_constantGap
    (mixedValue := wL * VL + wR * VR + wP * VP)
    (wP := wP) (τ := τ) (χ := χ) (s := s) (γ := γ)
    (le_of_lt hwP_pos) hτgap hγ hχs htradeoff

/--
Mixed-sampler completeness accounting with a common local loss and an additional
outer projection loss.

If the two consistency components are complete up to `εloc` and the projection
component is complete up to `εout + εloc`, then the whole mixed value is
complete up to `εout + εloc`.  The construction of the honest labeling is handled by the
concrete sampler files.
-/
theorem mixedGrassmannSampler_completeness_outerLocalLoss
    {wL wR wP εout εloc leftValue rightValue projectionValue : ℝ}
    (hwL0 : 0 ≤ wL)
    (hwR0 : 0 ≤ wR)
    (hwP0 : 0 ≤ wP)
    (hsum : wL + wR + wP = 1)
    (hεout0 : 0 ≤ εout)
    (hleft : 1 - εloc ≤ leftValue)
    (hright : 1 - εloc ≤ rightValue)
    (hprojection : 1 - (εout + εloc) ≤ projectionValue) :
    1 - (εout + εloc) ≤
      mixedGrassmannValue wL wR wP leftValue rightValue projectionValue := by
  have hbase :=
    mixedGrassmannSampler_completeness
      hwL0 hwR0 hwP0 hsum hleft hright hprojection
  have hwP_le_one : wP ≤ 1 := by
    nlinarith
  have hweighted_error :
      wL * εloc + wR * εloc + wP * (εout + εloc) ≤ εout + εloc := by
    have hrewrite :
        wL * εloc + wR * εloc + wP * (εout + εloc) =
          εloc + wP * εout := by
      calc
        wL * εloc + wR * εloc + wP * (εout + εloc)
            = (wL + wR + wP) * εloc + wP * εout := by ring
        _ = εloc + wP * εout := by
            rw [hsum]
            ring
    have houter_weighted : wP * εout ≤ εout :=
      calc
        wP * εout ≤ 1 * εout :=
          mul_le_mul_of_nonneg_right hwP_le_one hεout0
        _ = εout := by ring
    rw [hrewrite]
    nlinarith
  nlinarith

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level chosen-weight constant-gap theorem for the projection-tradeoff route.

This is the `MixedGrassmannUG` surface of the scalar theorem above: once the
component weights are the balanced weights from `K`, and every labeling satisfies
the projection-deficit tradeoff, every mixed value has the advertised constant
gap.
-/
theorem value_le_constantGap_of_projectionTradeoff_chosenWeights
    {K τ χ s γ : ℝ}
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτgap : τ ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (hProjection :
      ∀ ℓ : Labeling,
        M.projectionValue ℓ ≤ τ + (1 - τ) *
          (K * (1 - M.leftConsistencyValue ℓ) +
            K * (1 - M.rightConsistencyValue ℓ) + χ + s)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  intro ℓ
  have hscalar :=
    mixedValue_le_constantGap_of_projectionTradeoff_chosenWeights
      (K := K) (τ := τ) (χ := χ) (s := s) (γ := γ)
      (VL := M.leftConsistencyValue ℓ)
      (VR := M.rightConsistencyValue ℓ)
      (VP := M.projectionValue ℓ)
      hK0 hτ0 hτ1 hτgap hγ hχs (hleftOne ℓ) (hrightOne ℓ) (hProjection ℓ)
  simpa [MixedGrassmannUG.value, hwL, hwR, hwP] using hscalar

/-- Object-level form of the common-local plus outer-loss completeness accounting. -/
theorem value_completeness_outerLocalLoss
    (ℓ : Labeling)
    {εout εloc : ℝ}
    (hwL0 : 0 ≤ M.wL)
    (hwR0 : 0 ≤ M.wR)
    (hwP0 : 0 ≤ M.wP)
    (hsum : M.wL + M.wR + M.wP = 1)
    (hεout0 : 0 ≤ εout)
    (hleft : 1 - εloc ≤ M.leftConsistencyValue ℓ)
    (hright : 1 - εloc ≤ M.rightConsistencyValue ℓ)
    (hprojection : 1 - (εout + εloc) ≤ M.projectionValue ℓ) :
    1 - (εout + εloc) ≤ M.value ℓ := by
  rw [value_eq_mixedGrassmannValue]
  exact
    mixedGrassmannSampler_completeness_outerLocalLoss
      hwL0 hwR0 hwP0 hsum hεout0 hleft hright hprojection

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
