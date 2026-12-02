import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Payload
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Helpers

/-!
# Nonzero-slope setup for the explicit time-reversal witness

In the time-reversal argument for sets, `P_{t₀} 1_A` is compared in `L²` with the model
`gAff = Φ(⟨g, x⟩ + m)` built from the expected gradient `g` and mean `m` of `v_{t₀} f_reg`. When
`g ≠ 0`, `gAff = P_{t₀+s} 1_{B_raw}` for a halfspace `B_raw = {⟨a,x⟩ ≥ b_raw}` with unit normal `a`
and some `s ≥ 0`. `ExplicitTimeReversalNondegenerateSetup` records this together with the
parallel halfspace `{⟨a,x⟩ ≥ b_match}` of the same measure as `A` and the `L²` closeness of
`P_{t₀} 1_A` to `P_{t₀+s} 1_{B_raw}`; `explicitTimeReversalNondegenerate_setup` constructs it.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- Nonzero-slope data for a set `A` of Gaussian measure `μ`: a unit vector `a`, thresholds
`bRaw`, `bMatch` and a shift `s ≥ 0` such that `γ{⟨a,x⟩ ≥ bMatch} = μ`, the model `gAff` equals
`P_{t₀+s} 1_{⟨a,x⟩ ≥ bRaw}`, and `P_{t₀} 1_A` is within `section6PaperEcloseExpr ηreg ρ t₀ r δ'`
of it in `L²`. The parameters `α`, `η` and `f_reg` do not enter the fields. -/
structure ExplicitTimeReversalNondegenerateSetupOfMean
    (μ ρ α t₀ r δ' η ηreg : ℝ)
    (A : Set (Fin n → ℝ))
    (f_reg gAff : (Fin n → ℝ) → ℝ) where
  a : Fin n → ℝ
  bRaw : ℝ
  bMatch : ℝ
  s : ℝ
  ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1
  hμB :
    gaussianMeasure' n (section6TargetHalfspace (n := n) a bMatch) = μ
  hs_nonneg : 0 ≤ s
  hB_meas : MeasurableSet (section6TargetHalfspace (n := n) a bMatch)
  hBraw_meas : MeasurableSet {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}
  h_cdf_eq :
    gAff =
      ornsteinUhlenbeck' n (t₀ + s)
        (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw})
  hEclose_nonneg : 0 ≤ section6PaperEcloseExpr ηreg ρ t₀ r δ'
  hclose_raw :
    l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (t₀ + s)
        (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw})) ≤
      section6PaperEcloseExpr ηreg ρ t₀ r δ'

/-- The mean-`1/2` form of `ExplicitTimeReversalNondegenerateSetupOfMean`, with `bMatch = 0` and
`γ{⟨a,x⟩ ≥ 0} = 1/2`. -/
structure ExplicitTimeReversalNondegenerateSetup
    (ρ α t₀ r δ' η ηreg : ℝ)
    (A : Set (Fin n → ℝ))
    (f_reg gAff : (Fin n → ℝ) → ℝ) where
  a : Fin n → ℝ
  bRaw : ℝ
  bMatch : ℝ
  s : ℝ
  ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1
  hbMatch_zero : bMatch = 0
  hμB :
    gaussianMeasure' n (section6TargetHalfspace (n := n) a bMatch) = (1 / 2 : ℝ)
  hs_nonneg : 0 ≤ s
  hB_meas : MeasurableSet (section6TargetHalfspace (n := n) a bMatch)
  hBraw_meas : MeasurableSet {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}
  h_cdf_eq :
    gAff =
      ornsteinUhlenbeck' n (t₀ + s)
        (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw})
  hEclose_nonneg : 0 ≤ section6PaperEcloseExpr ηreg ρ t₀ r δ'
  hclose_raw :
    l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (t₀ + s)
        (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw})) ≤
      section6PaperEcloseExpr ηreg ρ t₀ r δ'

/-- Construction of `ExplicitTimeReversalNondegenerateSetupOfMean` from a nonzero expected gradient:
the unit normal is `a = g/|g|`, the shift is `s = timeOfSlope |g| - t₀` (nonnegative under the
stated hypotheses), and
`bRaw` comes from writing `Φ(k_{t₀+s} ⟨a,x⟩ + m)` as the Ornstein–Uhlenbeck smoothing of a
halfspace indicator. -/
def explicitTimeReversalNondegenerate_setup_of_mean
    (μ : ℝ)
    (hμ : 0 < μ ∧ μ < 1)
    (A : Set (Fin n → ℝ))
    (ρ α t₀ r δ' η ηreg ε : ℝ)
    (hε : 0 < ε ∧ ε < (1 / 2 : ℝ))
    (ht0pos : 0 < t₀)
    (f_reg gAff : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1)
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (hgrad_ne : expectedGradient (n := n) (v_t t₀ f_reg) ≠ 0)
    (hgAff_def :
      gAff = fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) :
    ExplicitTimeReversalNondegenerateSetupOfMean
      (n := n) μ ρ α t₀ r δ' η ηreg A f_reg gAff := by
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t₀ f_reg)
  let m : ℝ := expectedValue (n := n) (v_t t₀ f_reg)
  let L : ℝ := slopeNorm (n := n) g
  have hL_pos : 0 < L := slopeNorm_pos_of_ne_zero (n := n) g hgrad_ne
  let tAff : ℝ := timeOfSlope L
  have htAff_pos : 0 < tAff := timeOfSlope_pos hL_pos
  have hk_tAff : k_t tAff = L := k_t_timeOfSlope hL_pos
  let a : Fin n → ℝ := slopeUnit (n := n) g
  have ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1 := slopeUnit_sum_sq (n := n) g hgrad_ne
  let hBraw :
      ∃ b,
        have B := {y | ∑ i : Fin n, a i * y i ≥ b}
        (fun x => stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m)) =
          ornsteinUhlenbeck' n tAff (gaussianIndicator (n := n) B) :=
    stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace (n := n)
      (t := tAff) htAff_pos a ha_norm m
  let bRaw : ℝ := Classical.choose hBraw
  have hBraw_eq :
      let B := {y | ∑ i : Fin n, a i * y i ≥ bRaw}
      (fun x => stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m)) =
        ornsteinUhlenbeck' n tAff (gaussianIndicator (n := n) B) :=
    Classical.choose_spec hBraw
  have h_aff :
      affineOfExpectedGradient (n := n) (v_t t₀ f_reg) =
        fun x => k_t tAff * (∑ i : Fin n, a i * x i) + m := by
    funext x
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hlin : (∑ i : Fin n, x i * g i) = L * (∑ i : Fin n, a i * x i) := by
      simpa [a, slopeUnit, L] using
        sum_mul_div_eq_mul_sum_div (n := n) (x := x) (g := g) (L := L) hL_ne
    simp [affineOfExpectedGradient, g, m, hlin, hk_tAff, add_comm]
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by
    have : (0 : ℝ) < 1 := by norm_num
    simp [ha_norm]
  let bMatch : ℝ := Section6.meanMatchedThreshold (n := n) a μ
  let s : ℝ := tAff - t₀
  have hs_nonneg : 0 ≤ s := by
    have hε_half : ε ≤ (1 / 2 : ℝ) := hε.2.le
    have hf_reg_strict01 : ∀ x, 0 < f_reg x ∧ f_reg x < 1 := by
      intro x
      have hx := hf_reg_interior x
      constructor
      · exact lt_of_lt_of_le hε.1 hx.1
      · exact lt_of_le_of_lt hx.2 (sub_lt_self 1 hε.1)
    have hf_smooth2 : ContDiff ℝ 2 f_reg := hf_reg_smooth.of_le (by norm_num)
    have hL_le' :
        slopeNorm (n := n) (expectedGradient (n := n) (v_t t₀ f_reg)) ≤ k_t t₀ := by
      exact slopeNorm_expectedGradient_le_k_t (n := n)
        (f := f_reg) (t := t₀) ht0pos
        (hf_smooth := hf_smooth2)
        (hf_range := hf_reg_range)
        (hf_interior := hf_reg_strict01)
        (hf_grad_growth := hf_reg_grad)
        (hf_meas := hf_reg_meas)
        (hPt_interior := hPt_interior)
        (hgradv_L2 := by
          intro i
          have hf_smooth2 : ContDiff ℝ 2 f_reg := hf_reg_smooth.of_le (by norm_num)
          exact memLp_grad_v_t_two_of_uniformInterior (n := n)
            (t := t₀) (ht := ht0pos) (f := f_reg)
            (hf_meas := hf_reg_meas) (hf_smooth := hf_smooth2) (hf_range := hf_reg_range)
            (hf_grad_growth := hf_reg_grad) (ε := ε) (hε := hε.1)
            (_hε_half := hε_half)
            (hf_uniform_interior := hf_reg_interior) i)
    have hL_le : L ≤ k_t t₀ := by
      simpa [L, g] using hL_le'
    have ht_inv : timeOfSlope (k_t t₀) = t₀ := timeOfSlope_k_t (t := t₀) ht0pos
    have hmono : t₀ ≤ timeOfSlope L := by
      have hkpos : 0 < k_t t₀ := k_t_pos t₀ ht0pos
      have hts : timeOfSlope (k_t t₀) ≤ timeOfSlope L :=
        timeOfSlope_le_timeOfSlope_of_le (L1 := L) (L2 := k_t t₀) hL_pos hkpos hL_le
      simpa [ht_inv] using hts
    dsimp [s, tAff]
    exact sub_nonneg.2 hmono
  have h_cdf_eq :
      gAff =
        ornsteinUhlenbeck' n (t₀ + s)
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}) := by
    funext x
    have hgAff_x :
        gAff x = stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x) := by
      simp [hgAff_def]
    have hstd :
        stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x) =
          stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m) := by
      simp [h_aff]
    have htAff : t₀ + s = tAff := by simp [s, tAff]
    calc
      gAff x = stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x) := hgAff_x
      _ = stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m) := hstd
      _ = ornsteinUhlenbeck' n tAff
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}) x := by
              simpa using congrArg (fun F => F x) hBraw_eq
      _ = ornsteinUhlenbeck' n (t₀ + s)
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}) x := by
              simp [htAff]
  have hμB :
      gaussianMeasure' n (section6TargetHalfspace (n := n) a bMatch) = μ :=
    Section6.gaussianMeasure'_meanMatched_halfspace (n := n)
      (a := a) (m := μ) hσ_pos hμ.1 hμ.2
  have hB_meas : MeasurableSet (section6TargetHalfspace (n := n) a bMatch) :=
    measurableSet_halfspace_ge' (n := n) a bMatch
  have hBraw_meas : MeasurableSet {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw} :=
    measurableSet_halfspace_ge' (n := n) a bRaw
  have hEclose_nonneg : 0 ≤ section6PaperEcloseExpr ηreg ρ t₀ r δ' := by
    exact section6PaperEcloseExpr_nonneg ηreg ρ t₀ r δ'
  have hclose_raw :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + s)
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw})) ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ' := by
    simpa [h_cdf_eq] using hL2_aff
  exact
    { a := a
      bRaw := bRaw
      bMatch := bMatch
      s := s
      ha_norm := ha_norm
      hμB := hμB
      hs_nonneg := hs_nonneg
      hB_meas := hB_meas
      hBraw_meas := hBraw_meas
      h_cdf_eq := h_cdf_eq
      hEclose_nonneg := hEclose_nonneg
      hclose_raw := hclose_raw }

/-- The mean-`1/2` construction, analogous to `explicitTimeReversalNondegenerate_setup_of_mean`. -/
def explicitTimeReversalNondegenerate_setup
    (A : Set (Fin n → ℝ))
    (ρ α t₀ r δ' η ηreg ε : ℝ)
    (hε : 0 < ε ∧ ε < (1 / 2 : ℝ))
    (ht0pos : 0 < t₀)
    (f_reg gAff : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1)
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (hgrad_ne : expectedGradient (n := n) (v_t t₀ f_reg) ≠ 0)
    (hgAff_def :
      gAff = fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) :
    ExplicitTimeReversalNondegenerateSetup (n := n) ρ α t₀ r δ' η ηreg A f_reg gAff := by
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t₀ f_reg)
  let m : ℝ := expectedValue (n := n) (v_t t₀ f_reg)
  let L : ℝ := slopeNorm (n := n) g
  have hL_pos : 0 < L := slopeNorm_pos_of_ne_zero (n := n) g hgrad_ne
  let tAff : ℝ := timeOfSlope L
  have htAff_pos : 0 < tAff := timeOfSlope_pos hL_pos
  have hk_tAff : k_t tAff = L := k_t_timeOfSlope hL_pos
  let a : Fin n → ℝ := slopeUnit (n := n) g
  have ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1 := slopeUnit_sum_sq (n := n) g hgrad_ne
  let hBraw :
      ∃ b,
        have B := {y | ∑ i : Fin n, a i * y i ≥ b}
        (fun x => stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m)) =
          ornsteinUhlenbeck' n tAff (gaussianIndicator (n := n) B) :=
    stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace (n := n)
      (t := tAff) htAff_pos a ha_norm m
  let bRaw : ℝ := Classical.choose hBraw
  have hBraw_eq :
      let B := {y | ∑ i : Fin n, a i * y i ≥ bRaw}
      (fun x => stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m)) =
        ornsteinUhlenbeck' n tAff (gaussianIndicator (n := n) B) :=
    Classical.choose_spec hBraw
  have h_aff :
      affineOfExpectedGradient (n := n) (v_t t₀ f_reg) =
        fun x => k_t tAff * (∑ i : Fin n, a i * x i) + m := by
    funext x
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hlin : (∑ i : Fin n, x i * g i) = L * (∑ i : Fin n, a i * x i) := by
      simpa [a, slopeUnit, L] using
        sum_mul_div_eq_mul_sum_div (n := n) (x := x) (g := g) (L := L) hL_ne
    simp [affineOfExpectedGradient, g, m, hlin, hk_tAff, add_comm]
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by
    have : (0 : ℝ) < 1 := by norm_num
    simp [ha_norm]
  let bMatch : ℝ := Section6.meanMatchedThreshold (n := n) a (1 / 2 : ℝ)
  let s : ℝ := tAff - t₀
  have hs_nonneg : 0 ≤ s := by
    have hε_half : ε ≤ (1 / 2 : ℝ) := hε.2.le
    have hf_reg_strict01 : ∀ x, 0 < f_reg x ∧ f_reg x < 1 := by
      intro x
      have hx := hf_reg_interior x
      constructor
      · exact lt_of_lt_of_le hε.1 hx.1
      · exact lt_of_le_of_lt hx.2 (sub_lt_self 1 hε.1)
    have hf_smooth2 : ContDiff ℝ 2 f_reg := hf_reg_smooth.of_le (by norm_num)
    have hL_le' :
        slopeNorm (n := n) (expectedGradient (n := n) (v_t t₀ f_reg)) ≤ k_t t₀ := by
      exact slopeNorm_expectedGradient_le_k_t (n := n)
        (f := f_reg) (t := t₀) ht0pos
        (hf_smooth := hf_smooth2)
        (hf_range := hf_reg_range)
        (hf_interior := hf_reg_strict01)
        (hf_grad_growth := hf_reg_grad)
        (hf_meas := hf_reg_meas)
        (hPt_interior := hPt_interior)
        (hgradv_L2 := by
          intro i
          have hf_smooth2 : ContDiff ℝ 2 f_reg := hf_reg_smooth.of_le (by norm_num)
          exact memLp_grad_v_t_two_of_uniformInterior (n := n)
            (t := t₀) (ht := ht0pos) (f := f_reg)
            (hf_meas := hf_reg_meas) (hf_smooth := hf_smooth2) (hf_range := hf_reg_range)
            (hf_grad_growth := hf_reg_grad) (ε := ε) (hε := hε.1)
            (_hε_half := hε_half)
            (hf_uniform_interior := hf_reg_interior) i)
    have hL_le : L ≤ k_t t₀ := by
      simpa [L, g] using hL_le'
    have ht_inv : timeOfSlope (k_t t₀) = t₀ := timeOfSlope_k_t (t := t₀) ht0pos
    have hmono : t₀ ≤ timeOfSlope L := by
      have hkpos : 0 < k_t t₀ := k_t_pos t₀ ht0pos
      have hts : timeOfSlope (k_t t₀) ≤ timeOfSlope L :=
        timeOfSlope_le_timeOfSlope_of_le (L1 := L) (L2 := k_t t₀) hL_pos hkpos hL_le
      simpa [ht_inv] using hts
    dsimp [s, tAff]
    exact sub_nonneg.2 hmono
  have h_cdf_eq :
      gAff =
        ornsteinUhlenbeck' n (t₀ + s)
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}) := by
    funext x
    have hgAff_x :
        gAff x = stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x) := by
      simp [hgAff_def]
    have hstd :
        stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x) =
          stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m) := by
      simp [h_aff]
    have htAff : t₀ + s = tAff := by simp [s, tAff]
    calc
      gAff x = stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x) := hgAff_x
      _ = stdNormalCDF (k_t tAff * (∑ i : Fin n, a i * x i) + m) := hstd
      _ = ornsteinUhlenbeck' n tAff
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}) x := by
              simpa using congrArg (fun F => F x) hBraw_eq
      _ = ornsteinUhlenbeck' n (t₀ + s)
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw}) x := by
              simp [htAff]
  have hμB :
      gaussianMeasure' n (section6TargetHalfspace (n := n) a bMatch) = (1 / 2 : ℝ) :=
    Section6.gaussianMeasure'_meanMatched_halfspace (n := n)
      (a := a) (m := (1 / 2 : ℝ)) hσ_pos (by norm_num) (by norm_num)
  have hbMatch_zero : bMatch = 0 := by
    simpa [bMatch] using (Section6.meanMatchedThreshold_half (n := n) a)
  have hB_meas : MeasurableSet (section6TargetHalfspace (n := n) a bMatch) :=
    measurableSet_halfspace_ge' (n := n) a bMatch
  have hBraw_meas : MeasurableSet {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw} :=
    measurableSet_halfspace_ge' (n := n) a bRaw
  have hEclose_nonneg : 0 ≤ section6PaperEcloseExpr ηreg ρ t₀ r δ' := by
    exact section6PaperEcloseExpr_nonneg ηreg ρ t₀ r δ'
  have hclose_raw :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + s)
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ bRaw})) ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ' := by
    simpa [h_cdf_eq] using hL2_aff
  exact
    { a := a
      bRaw := bRaw
      bMatch := bMatch
      s := s
      ha_norm := ha_norm
      hbMatch_zero := hbMatch_zero
      hμB := hμB
      hs_nonneg := hs_nonneg
      hB_meas := hB_meas
      hBraw_meas := hBraw_meas
      h_cdf_eq := h_cdf_eq
      hEclose_nonneg := hEclose_nonneg
      hclose_raw := hclose_raw }

end

end Gaussian.RobustBorell
