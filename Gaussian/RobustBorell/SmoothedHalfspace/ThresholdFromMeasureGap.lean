import Gaussian.CDF.LinearBound
import Gaussian.CDF.Derivatives
import Gaussian.CDF.Neg
import Gaussian.Halfspace.CanonicalThresholdLinearForm
import Gaussian.RobustBorell.SmoothedHalfspace.MeanMatched
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Threshold bounds from Gaussian measure gaps for normalized halfspaces

Deterministic estimates for the mean-matching step at the end of the argument of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*. For a unit vector `a`, the halfspace
`{x | ⟨a, x⟩ ≥ b}` has Gaussian measure `1 - Φ(b)`, so its threshold is controlled by its
measure:

* `stdNormalQuantile_lipschitz_on_Icc`: `Φ⁻¹` is Lipschitz on `[u, v] ⊆ (0,1)` with constant
  `√(2π) · exp(q² / 2)`, `q = max |Φ⁻¹ u| |Φ⁻¹ v|`;
* `abs_halfspace_threshold_sub_meanMatched_le_of_gap_small`: if the measure is within
  `E ≤ min μ (1 - μ) / 2` of `μ`, then `b` is within `√(2π) · exp(q² / 2) · E` of the
  mean-matched threshold;
* `abs_halfspace_threshold_le_eight_mul_abs_measure_gap_of_lt_one_eighth`: if the measure is
  within `E < 1/8` of `1/2`, then `|b| ≤ 8E`, from the bound
  `1/2 - Φ(-y) ≥ min(y, 1)/8` (`stdNormalCDF_gap_ge_min_div_eight`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BorellTexUniform

/-- On `[u, v] ⊆ (0,1)`, `|Φ⁻¹ x| ≤ max |Φ⁻¹ u| |Φ⁻¹ v|`. -/
lemma stdNormalQuantile_abs_le_max_endpoints_of_mem_Icc
    {u v x : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1)
    (hx : x ∈ Set.Icc u v) :
    |stdNormalQuantile x| ≤ max |stdNormalQuantile u| |stdNormalQuantile v| := by
  have hx0 : 0 < x := lt_of_lt_of_le hu0 hx.1
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 hv1
  have hux :
      stdNormalQuantile u ≤ stdNormalQuantile x :=
    stdNormalQuantile_monotone_on u x hu0 hu1 hx0 hx1 hx.1
  have hxv :
      stdNormalQuantile x ≤ stdNormalQuantile v :=
    stdNormalQuantile_monotone_on x v hx0 hx1 hv0 hv1 hx.2
  exact abs_le_max_abs_abs hux hxv

/-- The normal quantile `Φ⁻¹` is Lipschitz on `[u, v] ⊆ (0,1)` with constant
`√(2π) · exp(q² / 2)`, where `q = max |Φ⁻¹ u| |Φ⁻¹ v|`. -/
lemma stdNormalQuantile_lipschitz_on_Icc
    {u v x y : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1)
    (hx : x ∈ Set.Icc u v)
    (hy : y ∈ Set.Icc u v) :
    |stdNormalQuantile x - stdNormalQuantile y| ≤
      (Real.sqrt (2 * Real.pi) *
        Real.exp ((max |stdNormalQuantile u| |stdNormalQuantile v|) ^ 2 / 2)) * |x - y| := by
  have hmain :
      ∀ {x y : ℝ}, x ≤ y → x ∈ Set.Icc u v → y ∈ Set.Icc u v →
        |stdNormalQuantile x - stdNormalQuantile y| ≤
          (Real.sqrt (2 * Real.pi) *
            Real.exp ((max |stdNormalQuantile u| |stdNormalQuantile v|) ^ 2 / 2)) * |x - y| := by
    intro x y hxy hx hy
    have hx0 : 0 < x := lt_of_lt_of_le hu0 hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hv1
    have hy0 : 0 < y := lt_of_lt_of_le hu0 hy.1
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 hv1
    let C : ℝ :=
      Real.sqrt (2 * Real.pi) *
        Real.exp ((max |stdNormalQuantile u| |stdNormalQuantile v|) ^ 2 / 2)
    have hdiff :
        DifferentiableOn ℝ stdNormalQuantile (Set.Icc x y) := by
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
      have hz1 : z < 1 := lt_of_le_of_lt hz.2 hy1
      exact (stdNormalQuantile_hasDerivAt hz0 hz1).differentiableAt.differentiableWithinAt
    have hbound :
        ∀ z ∈ Set.Ico x y, ‖derivWithin stdNormalQuantile (Set.Icc x y) z‖ ≤ C := by
      intro z hz
      have hzIcc : z ∈ Set.Icc u v := ⟨le_trans hx.1 hz.1, le_trans (le_of_lt hz.2) hy.2⟩
      have hz0 : 0 < z := lt_of_lt_of_le hu0 hzIcc.1
      have hz1 : z < 1 := lt_of_le_of_lt hzIcc.2 hv1
      have hq_abs :
          |stdNormalQuantile z| ≤ max |stdNormalQuantile u| |stdNormalQuantile v| :=
        stdNormalQuantile_abs_le_max_endpoints_of_mem_Icc hu0 hu1 hv0 hv1 hzIcc
      have hsq :
          (stdNormalQuantile z) ^ 2 ≤
            (max |stdNormalQuantile u| |stdNormalQuantile v|) ^ 2 := by
        have hmax_nonneg : 0 ≤ max |stdNormalQuantile u| |stdNormalQuantile v| := by
          exact le_trans (abs_nonneg (stdNormalQuantile u)) (le_max_left _ _)
        have hq_sq :
            |stdNormalQuantile z| ^ 2 ≤
              (max |stdNormalQuantile u| |stdNormalQuantile v|) ^ 2 := by
          have hq_abs' :
              |stdNormalQuantile z| ≤ |(max |stdNormalQuantile u| |stdNormalQuantile v|)| := by
            simpa [abs_of_nonneg hmax_nonneg] using hq_abs
          exact sq_le_sq.mpr (by simpa [abs_abs] using hq_abs')
        simpa [sq_abs] using hq_sq
      have hz_mem : z ∈ Set.Icc x y := ⟨hz.1, le_of_lt hz.2⟩
      have hxy' : x < y := lt_of_le_of_lt hz.1 hz.2
      have hderiv :
          derivWithin stdNormalQuantile (Set.Icc x y) z =
            Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile z) ^ 2 / 2) := by
        rw [(stdNormalQuantile_hasDerivAt hz0 hz1).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hxy' z hz_mem)]
        simpa [(stdNormalQuantile_hasDerivAt hz0 hz1).deriv] using
          stdNormalQuantile_deriv_eq hz0 hz1
      rw [hderiv, Real.norm_of_nonneg]
      · dsimp [C]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)
      · positivity
    have hmv :=
      norm_image_sub_le_of_norm_deriv_le_segment
        (f := stdNormalQuantile) (a := x) (b := y) hdiff hbound y (Set.right_mem_Icc.2 hxy)
    have habs : |x - y| = y - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    simpa [C, habs, abs_sub_comm] using hmv
  by_cases hxy : x ≤ y
  · exact hmain hxy hx hy
  · simpa [abs_sub_comm, mul_comm, mul_left_comm, mul_assoc] using
      hmain (x := y) (y := x) (le_of_not_ge hxy) hy hx

/-- For a unit vector `a` and `μ ∈ (0,1)`, if the halfspace `{⟨a, x⟩ ≥ b}` has Gaussian measure
within `E` of `μ`, with `0 ≤ E ≤ min μ (1 - μ) / 2`, then
`|b - meanMatchedThreshold a μ| ≤ √(2π) · exp(q² / 2) · E`, where
`q = max |Φ⁻¹(1 - μ - E)| |Φ⁻¹(1 - μ + E)|`. -/
lemma abs_halfspace_threshold_sub_meanMatched_le_of_gap_small
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (b μ E : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hE_nonneg : 0 ≤ E)
    (hE_small : E ≤ min μ (1 - μ) / 2)
    (hgap : |gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) - μ| ≤ E) :
    |b - Section6.meanMatchedThreshold (n := n) a μ| ≤
      (Real.sqrt (2 * Real.pi) *
        Real.exp
          ((max
              |stdNormalQuantile (1 - μ - E)|
              |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2)) * E := by
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by simp [ha_norm]
  have hmu_raw_eq :
      gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) =
        1 - stdNormalCDF b := by
    simpa [GaussianHalfspace.sigma, GaussianHalfspace.linearForm, ha_norm] using
      (GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := b) hσ_pos)
  let μraw : ℝ := gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b})
  have hμraw_gap : |μraw - μ| ≤ E := by simpa [μraw] using hgap
  have hμraw0 : 0 < μraw := by
    have hE_lt : E < μ := by
      have : E ≤ μ / 2 := by
        calc
          E ≤ min μ (1 - μ) / 2 := hE_small
          _ ≤ μ / 2 := by
            gcongr
            exact min_le_left _ _
      linarith
    have hμraw_ge : μ - E ≤ μraw := by
      have := abs_sub_le_iff.1 hμraw_gap
      linarith
    linarith
  have hμraw1 : μraw < 1 := by
    have hE_lt : E < 1 - μ := by
      have : E ≤ (1 - μ) / 2 := by
        calc
          E ≤ min μ (1 - μ) / 2 := hE_small
          _ ≤ (1 - μ) / 2 := by
            gcongr
            exact min_le_right _ _
      linarith
    have hμraw_le : μraw ≤ μ + E := by
      have := abs_sub_le_iff.1 hμraw_gap
      linarith
    linarith
  have h1mμraw :
      stdNormalCDF b = 1 - μraw := by
    have hμraw_eq : μraw = 1 - stdNormalCDF b := by
      simpa [μraw] using hmu_raw_eq
    linarith
  have hb :
      b = stdNormalQuantile (1 - μraw) := by
    have hq := stdNormalCDF_quantile b
    rw [h1mμraw] at hq
    simpa using hq.symm
  have hbMatch :
      Section6.meanMatchedThreshold (n := n) a μ = stdNormalQuantile (1 - μ) := by
    calc
      Section6.meanMatchedThreshold (n := n) a μ
          = GaussianHalfspace.canonicalThreshold (n := n) a μ := rfl
      _ = GaussianHalfspace.sigma (n := n) a * canonicalHalfspaceThreshold μ := rfl
      _ = canonicalHalfspaceThreshold μ := by simp [GaussianHalfspace.sigma, ha_norm]
      _ = stdNormalQuantile (1 - μ) := by
        simp [canonicalHalfspaceThreshold, hμ0, hμ1]
  have hu0 : 0 < 1 - μ - E := by
    have : E < 1 - μ := by
      have hE_le : E ≤ (1 - μ) / 2 := by
        calc
          E ≤ min μ (1 - μ) / 2 := hE_small
          _ ≤ (1 - μ) / 2 := by
            gcongr
            exact min_le_right _ _
      linarith
    linarith
  have hu1 : 1 - μ - E < 1 := by linarith
  have hv0 : 0 < 1 - μ + E := by linarith
  have hv1 : 1 - μ + E < 1 := by
    have : E < μ := by
      have hE_le : E ≤ μ / 2 := by
        calc
          E ≤ min μ (1 - μ) / 2 := hE_small
          _ ≤ μ / 2 := by
            gcongr
            exact min_le_left _ _
      linarith
    linarith
  have huv : 1 - μ - E ≤ 1 - μ + E := by linarith
  have hx :
      1 - μraw ∈ Set.Icc (1 - μ - E) (1 - μ + E) := by
    constructor
    · have hleft : μraw ≤ μ + E := by
        have := abs_sub_le_iff.1 hμraw_gap
        linarith
      linarith
    · have hright : μ - E ≤ μraw := by
        have := abs_sub_le_iff.1 hμraw_gap
        linarith
      linarith
  have hy :
      1 - μ ∈ Set.Icc (1 - μ - E) (1 - μ + E) := by
    constructor <;> linarith
  have hlip :=
    stdNormalQuantile_lipschitz_on_Icc
      (u := 1 - μ - E) (v := 1 - μ + E) (x := 1 - μraw) (y := 1 - μ)
      hu0 hu1 hv0 hv1 hx hy
  have hgap' : |(1 - μraw) - (1 - μ)| ≤ E := by
    simpa [abs_sub_comm] using hμraw_gap
  calc
    |b - Section6.meanMatchedThreshold (n := n) a μ|
        = |stdNormalQuantile (1 - μraw) - stdNormalQuantile (1 - μ)| := by
            rw [hb, hbMatch]
    _ ≤
        (Real.sqrt (2 * Real.pi) *
          Real.exp
            ((max
                |stdNormalQuantile (1 - μ - E)|
                |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2)) * |(1 - μraw) - (1 - μ)| := hlip
    _ ≤
        (Real.sqrt (2 * Real.pi) *
          Real.exp
            ((max
                |stdNormalQuantile (1 - μ - E)|
                |stdNormalQuantile (1 - μ + E)|) ^ 2 / 2)) * E := by
          gcongr

/-- `|Φ(x) - 1/2| = 1/2 - Φ(-|x|)`. -/
lemma abs_stdNormalCDF_sub_half_eq_gap_neg_abs
    (x : ℝ) :
    |stdNormalCDF x - (2⁻¹ : ℝ)| = (2⁻¹ : ℝ) - stdNormalCDF (-|x|) := by
  by_cases hx : 0 ≤ x
  · have hx_abs : |x| = x := abs_of_nonneg hx
    have hx_cdf : (2⁻¹ : ℝ) ≤ stdNormalCDF x := by
      have := stdNormalCDF_strictMono.monotone (show (0 : ℝ) ≤ x by exact hx)
      simpa [stdNormalCDF_zero] using this
    have hx_abs_sub : |stdNormalCDF x - (2⁻¹ : ℝ)| = stdNormalCDF x - (2⁻¹ : ℝ) := by
      simp [abs_of_nonneg (sub_nonneg.2 hx_cdf)]
    -- `Φ(x) - 1/2 = 1/2 - Φ(-x)` by symmetry.
    have hsymm :
        stdNormalCDF x - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) - stdNormalCDF (-x) := by
      rw [stdNormalCDF_neg x]
      ring
    have hx_abs' : -|x| = -x := by simp [hx_abs]
    calc
      |stdNormalCDF x - (2⁻¹ : ℝ)| = stdNormalCDF x - (2⁻¹ : ℝ) := hx_abs_sub
      _ = (2⁻¹ : ℝ) - stdNormalCDF (-x) := hsymm
      _ = (2⁻¹ : ℝ) - stdNormalCDF (-|x|) := by simp [hx_abs']
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hx_cdf : stdNormalCDF x ≤ (2⁻¹ : ℝ) := by
      have := stdNormalCDF_strictMono.monotone hx'
      simpa [stdNormalCDF_zero] using this
    have hx_abs_sub : |stdNormalCDF x - (2⁻¹ : ℝ)| = (2⁻¹ : ℝ) - stdNormalCDF x := by
      simp [abs_of_nonpos (sub_nonpos.2 hx_cdf)]
    have hx_abs : -|x| = x := by
      have : |x| = -x := abs_of_nonpos hx'
      linarith
    simp [hx_abs_sub, hx_abs]

/-- For a unit vector `a`, if the halfspace `{⟨a, x⟩ ≥ b}` has Gaussian measure within `E < 1/8`
of `1/2`, then `|b| ≤ 8E`. -/
lemma abs_halfspace_threshold_le_eight_mul_abs_measure_gap_of_lt_one_eighth
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (b E : ℝ)
    (hE : |gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) - (2⁻¹ : ℝ)| ≤ E)
    (hE_lt : E < (1 / 8 : ℝ)) :
    |b| ≤ 8 * E := by
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by simp [ha_norm]
  have hμ :
      gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) =
        1 - stdNormalCDF (b / GaussianHalfspace.sigma (n := n) a) :=
    GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := b) hσ_pos
  have hsigma : GaussianHalfspace.sigma (n := n) a = 1 := by
    simp [GaussianHalfspace.sigma, ha_norm]
  have hgap_le :
      |stdNormalCDF b - (2⁻¹ : ℝ)| ≤ E := by
    have h' : |(1 - stdNormalCDF b) - (2⁻¹ : ℝ)| ≤ E := by
      simpa [hμ, hsigma] using hE
    -- `|(1 - Φ(b)) - 1/2| = |Φ(b) - 1/2|`.
    have : |(2⁻¹ : ℝ) - stdNormalCDF b| ≤ E := by
      -- `(1 - Φ(b)) - 1/2 = 1/2 - Φ(b)`.
      have hrew : (1 - stdNormalCDF b) - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) - stdNormalCDF b := by ring
      simpa [hrew] using h'
    simpa [abs_sub_comm] using this
  -- Use the explicit `1/8` lower bound on the CDF gap:
  --   |Φ(b) - 1/2| = 1/2 - Φ(-|b|) ≥ min(|b|, 1)/8.
  have hgap_eq : |stdNormalCDF b - (2⁻¹ : ℝ)| = (2⁻¹ : ℝ) - stdNormalCDF (-|b|) :=
    abs_stdNormalCDF_sub_half_eq_gap_neg_abs (x := b)
  have habs_nonneg : 0 ≤ |b| := abs_nonneg b
  have hgap_lower :
      min |b| 1 / 8 ≤ |stdNormalCDF b - (2⁻¹ : ℝ)| := by
    have h := stdNormalCDF_gap_ge_min_div_eight (y := |b|) habs_nonneg
    have : min |b| 1 / 8 ≤ (2⁻¹ : ℝ) - stdNormalCDF (-|b|) := by
      simpa [ge_iff_le] using h
    simpa [hgap_eq] using this
  have hmin_le : min |b| 1 ≤ 8 * E := by
    have hmin_div_le : min |b| 1 / 8 ≤ E := by
      exact le_trans (le_trans hgap_lower (by simpa [hgap_eq] using hgap_le)) (le_rfl)
    nlinarith [hmin_div_le]
  have h8E_lt_one : 8 * E < (1 : ℝ) := by nlinarith
  have habs_le_one : |b| ≤ 1 := by
    by_contra hcontra
    have habs_gt : (1 : ℝ) < |b| := lt_of_not_ge hcontra
    have hmin_one : min |b| 1 = 1 := by
      have : (1 : ℝ) ≤ |b| := le_of_lt habs_gt
      simp [min_eq_right this]
    have : (1 : ℝ) ≤ 8 * E := by simpa [hmin_one] using hmin_le
    exact (not_lt_of_ge this) h8E_lt_one
  have hmin_eq : min |b| 1 = |b| := by
    simp [min_eq_left habs_le_one]
  simpa [hmin_eq] using hmin_le

end BorellTexUniform

end

end Gaussian.RobustBorell
