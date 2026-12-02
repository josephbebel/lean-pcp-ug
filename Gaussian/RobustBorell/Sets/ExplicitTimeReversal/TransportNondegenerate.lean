import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Helpers
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.SetupNondegenerate
import Gaussian.RobustBorell.Halfspace.ShiftZero

/-!
# Moving the `L²` bound to the halfspace with the measure of `A`

In the nonzero-slope case of the time-reversal argument, `P_{t₀} 1_A` is `L²`-close to
`P_{t₀+s} 1_{B_raw}` for a halfspace `B_raw = {⟪a, x⟫ ≥ b_raw}`
(`ExplicitTimeReversalNondegenerateSetupOfMean`). This file bounds the `L²` distance between
`P_t 1_A` and `P_{t+s} 1_B` at the base time `t = -log ρ`, where `B = {⟪a, x⟫ ≥ b_match}` is the
parallel halfspace with `γ(B) = γ(A)`. For general mean the bound is
`εcloseTR = ((1 + max cOU cMM) * Eclose)^(1/(1+α))`, where the constants `cOU` and `cMM` account
for the change of threshold from `b_raw` to `b_match` and the exponent comes from the partial
pull-back inequality. For mean `1/2` (`explicitTimeReversalNondegenerate_closeTR`) the bound is
`section6SameTimePrefactor t₀ s α * section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- For `γ(A) = μ ∈ (0,1)` and nonzero-slope data `setup`, with `Eclose` the `L²` bound for
`P_{t₀} 1_A`, the parallel halfspace `B = {⟪a, x⟫ ≥ b_match}` satisfies
`‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ((1 + max cOU cMM) * Eclose)^(1/(1+α))` at `t = -log ρ`, with `cOU`
and `cMM` as in the statement. -/
theorem explicitTimeReversalNondegenerate_closeTR_of_mean
    (μ : ℝ)
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ α t₀ r δ' η ηreg : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hα : 0 < α)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (f : (Fin n → ℝ) → ℝ)
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := n) A)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (setup : ExplicitTimeReversalNondegenerateSetupOfMean
      (n := n) μ ρ α t₀ r δ' η ηreg A f_reg gAff) :
    let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) setup.a setup.bMatch
    let Eclose : ℝ := section6PaperEcloseExpr ηreg ρ t₀ r δ'
    let cOU : ℝ :=
      (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + setup.s))))
    let cMM : ℝ :=
      max
        ((1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + setup.s)))) *
          Real.exp
            ((max
                |stdNormalQuantile (1 - μ - Eclose)|
                |stdNormalQuantile (1 - μ + Eclose)|) ^ 2 / 2))
        (2 / min μ (1 - μ))
    let εcloseTR : ℝ := ((1 + max cOU cMM) * Eclose) ^ (1 / (1 + α))
    l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + setup.s) (gaussianIndicator (n := n) B)) ≤
      εcloseTR := by
  let Braw : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ i : Fin n, setup.a i * x i ≥ setup.bRaw}
  let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) setup.a setup.bMatch
  let Eclose : ℝ := section6PaperEcloseExpr ηreg ρ t₀ r δ'
  let cOU : ℝ :=
    (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
      (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + setup.s))))
  let cMM : ℝ :=
    max
      ((1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + setup.s)))) *
        Real.exp
          ((max
              |stdNormalQuantile (1 - μ - Eclose)|
              |stdNormalQuantile (1 - μ + Eclose)|) ^ 2 / 2))
      (2 / min μ (1 - μ))
  let Cmm : ℝ := max cOU cMM
  have hmean_PtA :
      gaussianMean n (ornsteinUhlenbeck' n t₀ f) = μ := by
    have hf_int : MeasureTheory.Integrable f (gaussianPi n) :=
      integrable_of_measurable_abs_le_one (n := n) f hf_meas hf_range
    calc
      gaussianMean n (ornsteinUhlenbeck' n t₀ f) = gaussianMean n f := by
        exact ornsteinUhlenbeck'_preserves_mean f hf_int t₀ ht0pos.le
      _ = μ := by simpa [hf_def] using gaussianMean_gaussianIndicator (n := n) (A := A) hA |>.trans hμ
  have hmean_gAff :
      gaussianMean n gAff = gaussianMeasure' n Braw := by
    calc
      gaussianMean n gAff =
          gaussianMean n
            (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) Braw)) := by
              simpa [Braw] using congrArg (gaussianMean n) setup.h_cdf_eq
      _ = gaussianMean n (gaussianIndicator (n := n) Braw) := by
            exact ornsteinUhlenbeck'_preserves_mean
              (gaussianIndicator (n := n) Braw)
              (integrable_gaussianIndicator (n := n) (A := Braw) setup.hBraw_meas)
              (t₀ + setup.s) (add_nonneg ht0pos.le setup.hs_nonneg)
      _ = gaussianMeasure' n Braw := by
            exact gaussianMean_gaussianIndicator (n := n) (A := Braw) setup.hBraw_meas
  have hμBraw_gap :
      |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤ Eclose := by
    change |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤
      section6PaperEcloseExpr ηreg ρ t₀ r δ'
    exact gaussianMeasure'_raw_gap_le_of_l2_close (n := n)
      (Braw := Braw) (B := B)
      (PtA := ornsteinUhlenbeck' n t₀ f) (gAff := gAff)
      (μ := μ)
      (hμB := setup.hμB) (hPtA_mean := hmean_PtA) (hgAff_mean := hmean_gAff)
      (hPtA01 := by simpa [hf_def] using
        range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
      (hgAff01 := hgAff01)
      (hPtA_meas := by
        simpa [hf_def] using
          (measurable_ornsteinUhlenbeck' (n := n) (t := t₀)
            (f := gaussianIndicator (n := n) A)
            (measurable_gaussianIndicator (n := n) A hA)))
      (hgAff_meas := hgAff_meas) hL2_aff
  have hμBraw_gap_mean :
      |gaussianMeasure' n Braw - μ| ≤ Eclose := by
    simpa [B, section6TargetHalfspace, setup.hμB] using hμBraw_gap
  have htrans_l2 :
      l2Dist (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) Braw))
        (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) B)) ≤
          cMM * Eclose := by
    have ht0s_pos : 0 < t₀ + setup.s := add_pos_of_pos_of_nonneg ht0pos setup.hs_nonneg
    have hσ_pos : 0 < ∑ i : Fin n, (setup.a i) ^ 2 := by
      rw [setup.ha_norm]
      norm_num
    have hbMatch : setup.bMatch = Section6.meanMatchedThreshold (n := n) setup.a μ := by
      have hmeas_bMatch :
          gaussianMeasure' n (section6TargetHalfspace (n := n) setup.a setup.bMatch) =
            1 - stdNormalCDF (setup.bMatch / GaussianHalfspace.sigma (n := n) setup.a) := by
        simpa [section6TargetHalfspace, GaussianHalfspace.linearForm] using
          GaussianHalfspace.gaussianMeasure'_halfspace_linearForm
            (n := n) (a := setup.a) (b := setup.bMatch) hσ_pos
      have hμB_match :
          gaussianMeasure' n
              (section6TargetHalfspace (n := n) setup.a
                (Section6.meanMatchedThreshold (n := n) setup.a μ)) = μ :=
        Section6.gaussianMeasure'_meanMatched_halfspace
          (n := n) (a := setup.a) (m := μ) hσ_pos hμIoo.1 hμIoo.2
      have hmeas_match :
          gaussianMeasure' n
              (section6TargetHalfspace (n := n) setup.a
                (Section6.meanMatchedThreshold (n := n) setup.a μ)) =
            1 - stdNormalCDF
              (Section6.meanMatchedThreshold (n := n) setup.a μ /
                GaussianHalfspace.sigma (n := n) setup.a) := by
        simpa [section6TargetHalfspace, GaussianHalfspace.linearForm] using
          GaussianHalfspace.gaussianMeasure'_halfspace_linearForm
            (n := n) (a := setup.a)
            (b := Section6.meanMatchedThreshold (n := n) setup.a μ) hσ_pos
      have hcdf_bMatch :
          1 - stdNormalCDF setup.bMatch = μ := by
        have hcdf_bMatch' :
            1 - stdNormalCDF (setup.bMatch / GaussianHalfspace.sigma (n := n) setup.a) = μ := by
          simpa [hmeas_bMatch] using setup.hμB
        simpa [GaussianHalfspace.sigma, setup.ha_norm] using hcdf_bMatch'
      have hcdf_match :
          1 - stdNormalCDF (Section6.meanMatchedThreshold (n := n) setup.a μ) = μ := by
        have hcdf_match' :
            1 - stdNormalCDF
                (Section6.meanMatchedThreshold (n := n) setup.a μ /
                  GaussianHalfspace.sigma (n := n) setup.a) = μ := by
          simpa [hmeas_match] using hμB_match
        simpa [GaussianHalfspace.sigma, setup.ha_norm] using hcdf_match'
      have hcdf_eq :
          stdNormalCDF setup.bMatch =
            stdNormalCDF (Section6.meanMatchedThreshold (n := n) setup.a μ) := by
        linarith [hcdf_bMatch, hcdf_match]
      exact stdNormalCDF_injective hcdf_eq
    simpa [l2Dist, Braw, B, cMM, Eclose, section6TargetHalfspace, hbMatch]
      using BorellTexUniform.gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_to_meanMatched_le_of_gap
        (n := n) (a := setup.a) setup.ha_norm (t := t₀ + setup.s) ht0s_pos
        (b := setup.bRaw) (μ := μ) (E := Eclose) hμIoo.1 hμIoo.2
        setup.hEclose_nonneg hμBraw_gap_mean
  have hclose_t0 :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) B)) ≤
          (1 + Cmm) * Eclose := by
    have htrans_l2' :
        l2Dist (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) Braw))
          (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) B)) ≤
            Cmm * Eclose := by
      refine le_trans htrans_l2 ?_
      gcongr
      exact le_max_right _ _
    simpa [B, Eclose] using close_t0_le_of_raw_and_matched
      (n := n) (A := A) (B := B) (Braw := Braw)
      (t₀ := t₀) (s := setup.s) (Cmm := Cmm) (Eclose := Eclose)
      hA setup.hBraw_meas setup.hB_meas setup.hclose_raw htrans_l2'
  have hclose_base :
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + setup.s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α)) := by
    have ht0_le : t₀ ≤ (1 + α) * section6_paperBaseTime ρ := ht₀.2.le
    simpa [B, Eclose] using close_base_le_of_close_t0
      (n := n) (A := A) (B := B)
      (tBase := section6_paperBaseTime ρ) (t₀ := t₀) (s := setup.s) (α := α)
      (M := (1 + Cmm) * Eclose)
      hA setup.hB_meas setup.hs_nonneg
      (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
      ht0pos ht₀.1 hα ht0_le hclose_t0
  simpa [B, Eclose, cOU, cMM, Cmm]
    using hclose_base

/-- For `γ(A) = 1/2` and nonzero-slope data `setup`, with `ηreg = min η (1/4)`,
`r = section6_paperR ρ` and `δ'` bounded by `section6_paperMomentDeltaPrimeKmin`, the halfspace
`B = {⟪a, x⟫ ≥ b_match}` satisfies `‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ εcloseTR` at `t = -log ρ`, where
`εcloseTR` is `section6SameTimePrefactor t₀ s α` times
`section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ`.
-/
theorem explicitTimeReversalNondegenerate_closeTR
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1 / 2)
    (ρ α t₀ r δ' η ηreg δ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hα : 0 < α)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (f : (Fin n → ℝ) → ℝ)
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := n) A)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (hηreg_def : ηreg = min η (1 / 4 : ℝ))
    (hr : section6_paperR ρ = r)
    (hδ'_explicit :
      δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r (section6_paperBaseTime ρ) ηreg
        (section6_paperDelta α ρ δ η))
    (setup : ExplicitTimeReversalNondegenerateSetup (n := n) ρ α t₀ r δ' η ηreg A f_reg gAff) :
    let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) setup.a setup.bMatch
    let εcloseTR : ℝ :=
      section6SameTimePrefactor t₀ setup.s α *
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ
    l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + setup.s) (gaussianIndicator (n := n) B)) ≤
      εcloseTR := by
  let Braw : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ i : Fin n, setup.a i * x i ≥ setup.bRaw}
  let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) setup.a setup.bMatch
  let Eclose : ℝ := section6PaperEcloseExpr ηreg ρ t₀ r δ'
  let cOU : ℝ :=
    (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
      (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + setup.s))))
  let Cmm : ℝ := max cOU 8
  let εcloseTR : ℝ :=
    section6SameTimePrefactor t₀ setup.s α *
      section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ
  have hmean_PtA :
      gaussianMean n (ornsteinUhlenbeck' n t₀ f) = (1 / 2 : ℝ) := by
    have hf_int : MeasureTheory.Integrable f (gaussianPi n) :=
      integrable_of_measurable_abs_le_one (n := n) f hf_meas hf_range
    calc
      gaussianMean n (ornsteinUhlenbeck' n t₀ f) = gaussianMean n f := by
        exact ornsteinUhlenbeck'_preserves_mean f hf_int t₀ ht0pos.le
      _ = (1 / 2 : ℝ) := by
        simpa [hf_def] using gaussianMean_gaussianIndicator (n := n) (A := A) hA |>.trans hμ
  have hmean_gAff :
      gaussianMean n gAff = gaussianMeasure' n Braw := by
    calc
      gaussianMean n gAff =
          gaussianMean n
            (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) Braw)) := by
              simpa [Braw] using congrArg (gaussianMean n) setup.h_cdf_eq
      _ = gaussianMean n (gaussianIndicator (n := n) Braw) := by
            exact ornsteinUhlenbeck'_preserves_mean
              (gaussianIndicator (n := n) Braw)
              (integrable_gaussianIndicator (n := n) (A := Braw) setup.hBraw_meas)
              (t₀ + setup.s) (add_nonneg ht0pos.le setup.hs_nonneg)
      _ = gaussianMeasure' n Braw := by
            exact gaussianMean_gaussianIndicator (n := n) (A := Braw) setup.hBraw_meas
  have hμBraw_gap :
      |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤ Eclose := by
    change |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤
      section6PaperEcloseExpr ηreg ρ t₀ r δ'
    exact gaussianMeasure'_raw_gap_le_of_l2_close (n := n)
      (Braw := Braw) (B := B)
      (PtA := ornsteinUhlenbeck' n t₀ f) (gAff := gAff)
      (μ := (1 / 2 : ℝ))
      (hμB := setup.hμB) (hPtA_mean := hmean_PtA) (hgAff_mean := hmean_gAff)
      (hPtA01 := by simpa [hf_def] using
        range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
      (hgAff01 := hgAff01)
      (hPtA_meas := by
        simpa [hf_def] using
          (measurable_ornsteinUhlenbeck' (n := n) (t := t₀)
            (f := gaussianIndicator (n := n) A)
            (measurable_gaussianIndicator (n := n) A hA)))
      (hgAff_meas := hgAff_meas) hL2_aff
  have hσ_pos : 0 < ∑ i : Fin n, (setup.a i) ^ 2 := by
    simp [setup.ha_norm]
  have hbMatch_zero : setup.bMatch = 0 := by
    exact GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half
      (n := n) (a := setup.a) (b := setup.bMatch) hσ_pos
      (by simpa [section6TargetHalfspace, GaussianHalfspace.linearForm] using setup.hμB)
  have htrans_l2 :
      l2Dist (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) Braw))
        (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) B)) ≤
          Cmm * Eclose := by
    have hμBraw_gap_half :
        |gaussianMeasure' n Braw - (1 / 2 : ℝ)| ≤ Eclose := by
      simpa [B, Eclose, setup.hμB] using hμBraw_gap
    have ht0s_pos : 0 < t₀ + setup.s := add_pos_of_pos_of_nonneg ht0pos setup.hs_nonneg
    simpa [l2Dist, Braw, B, section6TargetHalfspace, hbMatch_zero, Cmm, cOU, Eclose]
      using linear_mean_match_transport_l2_bound
        (n := n) (a := setup.a) setup.ha_norm (bRaw := setup.bRaw) (t := t₀ + setup.s)
        (Eclose := Eclose) ht0s_pos setup.hEclose_nonneg hμBraw_gap_half
  have hclose_t0 :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + setup.s) (gaussianIndicator (n := n) B)) ≤
          (1 + Cmm) * Eclose := by
    simpa [B, Eclose] using close_t0_le_of_raw_and_matched
      (n := n) (A := A) (B := B) (Braw := Braw)
      (t₀ := t₀) (s := setup.s) (Cmm := Cmm) (Eclose := Eclose)
      hA setup.hBraw_meas setup.hB_meas setup.hclose_raw htrans_l2
  have hclose_base :
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + setup.s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α)) := by
    have ht0_le : t₀ ≤ (1 + α) * section6_paperBaseTime ρ := ht₀.2.le
    simpa [B, Eclose] using close_base_le_of_close_t0
      (n := n) (A := A) (B := B)
      (tBase := section6_paperBaseTime ρ) (t₀ := t₀) (s := setup.s) (α := α)
      (M := (1 + Cmm) * Eclose)
      hA setup.hB_meas setup.hs_nonneg
      (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
      ht0pos ht₀.1 hα ht0_le hclose_t0
  have hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ' := by
    simpa [Eclose] using section6PaperEcloseExpr_eq_paperMomentEclose ηreg ρ t₀ r δ'
  simpa [B, εcloseTR, Eclose, section6SameTimePrefactor]
    using closeTR_le_explicit_sameTimeWitnessKminMixed
      (n := n) (A := A) (B := B)
      (tBase := section6_paperBaseTime ρ) (t₀ := t₀) (s := setup.s) (α := α)
      (η := η) (ηreg := ηreg) (ρ := ρ) (r := r)
      (δ := δ) (Δ := section6_paperDelta α ρ δ η) (δ' := δ')
      (Eclose := Eclose) (cOU := cOU) (Cmm := Cmm)
      hα hδ'_explicit hEclose_def setup.hEclose_nonneg hηreg_def
      rfl hr rfl rfl rfl hclose_base

end

end Gaussian.RobustBorell
