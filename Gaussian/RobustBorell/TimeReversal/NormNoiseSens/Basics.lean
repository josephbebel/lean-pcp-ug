import Gaussian.RobustBorell.TimeReversal.HalfspaceCrossflow1D
import Gaussian.Bivariate.Plackett.Formula
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Properties
import Gaussian.Bivariate.LinearForm
import Gaussian.NoiseStability.ExpectationSwap
import Gaussian.Halfspace.CanonicalThresholdLinearForm
import Gaussian.RobustBorell.FirstMoment.HalfspaceGradient
import Gaussian.Isoperimetry.Profile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Field.Lemmas
import Gaussian.RobustBorell.Halfspace.AffineOU

/-!
# Norm/noise-sensitivity lemma: halfspace identities

Analytic ingredients for the norm/noise-sensitivity lemma of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*, which is used in its small-`s` time-synchronization proposition.

For parallel halfspaces `B, B'`, the crossflow quantity

`E[1_B(X) · (P_t 1_{B'}(X) - P_{t+s} 1_{B'}(X))]`

reduces to a difference of bivariate Gaussian quadrant probabilities, whose derivative in the
correlation parameter is given by Plackett's formula
(`Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Plackett`). This file contains the shared
identities: the isoperimetric profile of a halfspace, `I(γ(B)) = φ(b/σ)`, the symmetry of
bivariate Gaussian quadrants, and the tower law
`E[1_B(X) · (U_ρ 1_{B'})(X)] = E_ρ[1_B(X) · 1_{B'}(Y)]`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-! ## Basic halfspace profile identity -/

namespace NormNoiseSensPaper

/--
For a 1D halfspace `{z ≥ t}` of Gaussian measure `1 - Φ(t)`, the isoperimetric profile is `φ(t)`:
`I(1 - Φ(t)) = φ(t)`. The same identity appears in
`HalfspaceFirstMoment.halfspace_achieves_first_moment_bound`.
-/
lemma gaussianIsoProfile_one_sub_stdNormalCDF (t : ℝ) :
    gaussianIsoProfile (1 - stdNormalCDF t) = stdNormalPDF t := by
  have h01 : 1 - stdNormalCDF t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [stdNormalCDF_pos t, stdNormalCDF_lt_one t]
  rw [gaussianIsoProfile_of_mem_Ioo h01]
  -- Quantile symmetry: Φ⁻¹(1 - Φ(t)) = -t.
  have hquant : stdNormalQuantile (1 - stdNormalCDF t) = -t := by
    have h1 : 0 < stdNormalCDF t := stdNormalCDF_pos t
    have h2 : stdNormalCDF t < 1 := stdNormalCDF_lt_one t
    rw [stdNormalQuantile_one_sub (stdNormalCDF t) h1 h2]
    rw [stdNormalCDF_quantile t]
  rw [hquant]
  -- PDF symmetry: φ(-t) = φ(t).
  unfold stdNormalPDF
  ring_nf

/--
Evaluate the isoperimetric profile of an `n`-dimensional halfspace in terms of the corresponding
1D threshold.

For `B = {x | ∑ i, a i * x i ≥ b}` with variance `σ² = ∑ i (a i)² > 0`, we have

`I(γ(B)) = φ(b/σ)`.
-/
lemma gaussianIsoProfile_gaussianMeasure'_halfspace_linearForm
    (a : Fin n → ℝ) (b : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    gaussianIsoProfile (gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b})) =
      stdNormalPDF (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) := by
  -- Compute the halfspace measure and apply the 1D profile identity.
  have hmeas :
      gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b}) =
        1 - stdNormalCDF (b / GaussianHalfspace.sigma (n := n) a) :=
    (GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := b) hσ_pos).trans
      (by simp [GaussianHalfspace.sigma])
  have hsigma : GaussianHalfspace.sigma (n := n) a = Real.sqrt (∑ i : Fin n, (a i) ^ 2) := rfl
  simpa [hmeas, hsigma] using gaussianIsoProfile_one_sub_stdNormalCDF (t := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))

/--
If a halfspace `{x | ∑ i, a i * x i ≥ b}` has Gaussian measure strictly between `0` and `1`, then
`∑ (a i)² > 0`.
-/
lemma sum_sq_pos_of_gaussianMeasure'_halfspace_mem_Ioo
    (a : Fin n → ℝ) (b : ℝ)
    (hμ : gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b} : Set (Rn(n)))
      ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∑ i : Fin n, (a i) ^ 2 := by
  classical
  by_contra h
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (a i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hsum : (∑ i : Fin n, (a i) ^ 2) = 0 := le_antisymm (le_of_not_gt h) hsum_nonneg
  -- From `∑ (a i)^2 = 0`, deduce `a = 0`.
  have ha0 : ∀ i : Fin n, a i = 0 := by
    have hsq :
        ∀ i : Fin n, (a i) ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 hsum
      intro i
      exact this i (by simp)
    intro i
    exact sq_eq_zero_iff.mp (hsq i)
  have hlin0 : ∀ x : Rn(n), (∑ i : Fin n, a i * x i) = 0 := by
    intro x
    simp [ha0]
  -- Therefore the halfspace is constant: either `univ` or `∅`, hence has measure `1` or `0`.
  by_cases hb : b ≤ 0
  · have hB : ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b} : Set (Rn(n))) = Set.univ := by
      ext x
      have : (∑ i : Fin n, a i * x i) = 0 := hlin0 x
      simp [this, hb]
    have hμ1 : gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b} : Set (Rn(n))) = 1 := by
      simp [gaussianMeasure', hB]
    exact (lt_irrefl (1 : ℝ)) (by simpa [hμ1] using hμ.2)
  · have hb' : 0 < b := lt_of_not_ge hb
    have hB : ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b} : Set (Rn(n))) = (∅ : Set (Rn(n))) := by
      ext x
      have : (∑ i : Fin n, a i * x i) = 0 := hlin0 x
      simp [this, not_le_of_gt hb']
    have hμ0 : gaussianMeasure' n ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b} : Set (Rn(n))) = 0 := by
      simp [gaussianMeasure', hB]
    exact (lt_irrefl (0 : ℝ)) (by simpa [hμ0] using hμ.1)

/-! ## `E[1_B · P_t 1_{B'}]` as a bivariate Gaussian rectangle -/

/--
For any `ρ` and thresholds `a b`, the bivariate Gaussian has the symmetry
`P[X ≥ a, Y ≥ b] = P[X ≤ -a, Y ≤ -b]` (negation of both coordinates).
-/
lemma bivariateGaussian_real_Ici_prod_Ici_eq_Iic_prod_Iic (ρ a b : ℝ) :
    (bivariateGaussian ρ).real (Set.Ici a ×ˢ Set.Ici b) =
      (bivariateGaussian ρ).real (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
  -- Use invariance under `negBoth`.
  have hmap : (bivariateGaussian ρ).map Gaussian.negBoth = bivariateGaussian ρ :=
    bivariateGaussian_map_negBoth (ρ := ρ)
  -- Preimage of an upper quadrant under `(x,y) ↦ (-x,-y)` is the corresponding lower quadrant.
  have hpre :
      Gaussian.negBoth ⁻¹' (Set.Ici a ×ˢ Set.Ici b) = (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · intro hp
      have hx : a ≤ -x := by simpa [Gaussian.negBoth] using hp.1
      have hy : b ≤ -y := by simpa [Gaussian.negBoth] using hp.2
      have hx' : x ≤ -a := by linarith
      have hy' : y ≤ -b := by linarith
      exact ⟨hx', hy'⟩
    · intro hp
      have hx : x ≤ -a := hp.1
      have hy : y ≤ -b := hp.2
      have hx' : a ≤ -x := by linarith
      have hy' : b ≤ -y := by linarith
      refine ⟨?_, ?_⟩
      · simpa [Gaussian.negBoth] using hx'
      · simpa [Gaussian.negBoth] using hy'
  have hmeas : MeasurableSet (Set.Ici a ×ˢ Set.Ici b) :=
    measurableSet_Ici.prod measurableSet_Ici
  have hμ :
      bivariateGaussian ρ (Set.Ici a ×ˢ Set.Ici b) =
        bivariateGaussian ρ (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
    calc
      bivariateGaussian ρ (Set.Ici a ×ˢ Set.Ici b) =
          (Measure.map Gaussian.negBoth (bivariateGaussian ρ)) (Set.Ici a ×ˢ Set.Ici b) := by
            simp [hmap]
      _ = bivariateGaussian ρ (Gaussian.negBoth ⁻¹' (Set.Ici a ×ˢ Set.Ici b)) := by
            rw [MeasureTheory.Measure.map_apply (measurable_negBoth) hmeas]
      _ = bivariateGaussian ρ (Set.Iic (-a) ×ˢ Set.Iic (-b)) := by
            rw [hpre]
  simpa [MeasureTheory.Measure.real] using congrArg ENNReal.toReal hμ

/-! ## Tower law: `E[1_B · P_t 1_{B'}]` as a correlated expectation -/

/-- `(z₁, z₂) ↦ 1_B(z₁) · 1_{B'}(ρ z₁ + √(1 - ρ²) z₂)` is integrable for `γⁿ ⊗ γⁿ`, for measurable
`B, B'`. -/
lemma integrable_indicator_mul_indicator_affine
    (ρ : ℝ) (B B' : Set (Rn(n))) (hB : MeasurableSet B) (hB' : MeasurableSet B') :
    Integrable
      (fun z₁z₂ : (Rn(n)) × (Rn(n)) =>
        gaussianIndicator (n := n) B z₁z₂.1 *
          gaussianIndicator (n := n) B'
            (fun i =>
              ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
      ((gaussianPi n).prod (gaussianPi n)) := by
  -- Bounded measurable functions are integrable on probability spaces.
  have hmeasB : Measurable (gaussianIndicator (n := n) B) := by
    classical
    unfold gaussianIndicator setIndicator'
    refine Measurable.ite ?_ measurable_const measurable_const
    simpa using hB
  have hmeasB' : Measurable (gaussianIndicator (n := n) B') := by
    classical
    unfold gaussianIndicator setIndicator'
    refine Measurable.ite ?_ measurable_const measurable_const
    simpa using hB'
  have haff : Measurable fun z₁z₂ : (Rn(n)) × (Rn(n)) =>
      (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i) := by
    refine Measurable.of_eval ?_
    intro i
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hmeas :
      Measurable
        (fun z₁z₂ : (Rn(n)) × (Rn(n)) =>
          gaussianIndicator (n := n) B z₁z₂.1 *
            gaussianIndicator (n := n) B'
              (fun i =>
                ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)) := by
    exact (hmeasB.comp measurable_fst).mul (hmeasB'.comp haff)
  have hbdd :
      ∀ z₁z₂ : (Rn(n)) × (Rn(n)),
        ‖gaussianIndicator (n := n) B z₁z₂.1 *
            gaussianIndicator (n := n) B'
              (fun i =>
                ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)‖ ≤ (1 : ℝ) := by
    intro z
    -- Both factors are in `[0,1]`.
    have hB0 : 0 ≤ gaussianIndicator (n := n) B z.1 ∧ gaussianIndicator (n := n) B z.1 ≤ 1 := by
      by_cases hz : z.1 ∈ B <;> simp [gaussianIndicator, setIndicator', hz]
    have hB'0 :
        0 ≤ gaussianIndicator (n := n) B'
              (fun i =>
                ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i) ∧
          gaussianIndicator (n := n) B'
              (fun i =>
                ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i) ≤ 1 := by
      by_cases hz :
          (fun i => ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i) ∈ B' <;>
        simp [gaussianIndicator, setIndicator', hz]
    have hBabs : |gaussianIndicator (n := n) B z.1| ≤ 1 := by
      simpa [abs_of_nonneg hB0.1] using hB0.2
    have hB'abs :
        |gaussianIndicator (n := n) B'
            (fun i =>
              ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i)| ≤ 1 := by
      simpa [abs_of_nonneg hB'0.1] using hB'0.2
    have habs :
        |gaussianIndicator (n := n) B z.1 *
            gaussianIndicator (n := n) B'
              (fun i =>
                ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i)| ≤ 1 := by
      calc
        |gaussianIndicator (n := n) B z.1 *
            gaussianIndicator (n := n) B'
              (fun i =>
                ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i)|
            = |gaussianIndicator (n := n) B z.1| *
                |gaussianIndicator (n := n) B'
                  (fun i =>
                    ρ * z.1 i + Real.sqrt (1 - ρ ^ 2) * z.2 i)| := by
                simp [abs_mul]
        _ ≤ 1 * 1 := by
              exact mul_le_mul hBabs hB'abs (abs_nonneg _) (by linarith)
        _ = 1 := by ring
    simpa [Real.norm_eq_abs] using habs
  exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbdd)

/--
Specialized tower law: for indicators `1_B,1_{B'}` we have

`E[1_B(X) · (U_ρ 1_{B'})(X)] = E_ρ[1_B(X) · 1_{B'}(Y)]`.
-/
lemma gaussianMean_mul_gaussianNoiseOp_indicator_eq_gaussianExpectation
    (ρ : ℝ) (B B' : Set (Rn(n))) (hB : MeasurableSet B) (hB' : MeasurableSet B') :
    gaussianMean n (fun x =>
        gaussianIndicator (n := n) B x *
          gaussianNoiseOp n ρ (gaussianIndicator (n := n) B') x) =
      gaussianExpectation (n := n) ρ (fun x y =>
        gaussianIndicator (n := n) B x * gaussianIndicator (n := n) B' y) := by
  have hg_meas : Measurable (gaussianIndicator (n := n) B) := by
    classical
    unfold gaussianIndicator setIndicator'
    refine Measurable.ite ?_ measurable_const measurable_const
    simpa using hB
  have hf_meas : Measurable (gaussianIndicator (n := n) B') := by
    classical
    unfold gaussianIndicator setIndicator'
    refine Measurable.ite ?_ measurable_const measurable_const
    simpa using hB'
  have h_int :
      Integrable
        (fun z₁z₂ : (Rn(n)) × (Rn(n)) =>
          (gaussianIndicator (n := n) B z₁z₂.1) *
            (gaussianIndicator (n := n) B')
              (fun i =>
                ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((gaussianPi n).prod (gaussianPi n)) :=
    integrable_indicator_mul_indicator_affine (n := n) ρ B B' hB hB'
  have h :=
    gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp (n := n) (ρ := ρ)
      (g := gaussianIndicator (n := n) B) (f := gaussianIndicator (n := n) B')
      hg_meas hf_meas h_int
  change
    (∫ x : Fin n → ℝ,
      gaussianIndicator (n := n) B x *
        gaussianNoiseOp n ρ (gaussianIndicator (n := n) B') x ∂gaussianPi n) =
      gaussianExpectation ρ fun x y =>
        gaussianIndicator (n := n) B x * gaussianIndicator (n := n) B' y
  simpa [mul_assoc, mul_left_comm, mul_comm] using h.symm

end NormNoiseSensPaper

end

end Gaussian.RobustBorell
