import Gaussian.CDF.Basic
import Gaussian.CDF.Quantile
import Gaussian.CDF.Interval
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-!
# Derivatives of the standard normal CDF and quantile function

The standard normal density `gaussianPDF01`, the derivative `Φ' = φ` of the CDF, and the
derivative `(Φ⁻¹)'(p) = 1/φ(Φ⁻¹(p))` of the quantile function on `(0, 1)`, together with its
continuity and strict monotonicity there.
-/

open ProbabilityTheory

/-- The standard normal density `φ(x) = (2π)^{-1/2} exp(-x²/2)`, as mathlib's
`gaussianPDFReal 0 1`. -/
noncomputable abbrev gaussianPDF01 (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard normal PDF is positive everywhere. -/
lemma gaussianPDF01_pos (x : ℝ) : 0 < gaussianPDF01 x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal PDF is nonzero everywhere. -/
lemma gaussianPDF01_ne_zero (x : ℝ) : gaussianPDF01 x ≠ 0 :=
  (gaussianPDF01_pos x).ne'

/-- The standard normal PDF is continuous. -/
lemma gaussianPDF01_continuous : Continuous gaussianPDF01 := by
  unfold gaussianPDF01 gaussianPDFReal
  continuity

/-- The quantile function is strictly monotone on (0,1). -/
lemma stdNormalQuantile_strictMono_on :
    StrictMonoOn stdNormalQuantile (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  have hp0 := hp.1; have hp1 := hp.2
  have hq0 := hq.1; have hq1 := hq.2
  have hp_eq := stdNormalQuantile_spec p hp0 hp1
  have hq_eq := stdNormalQuantile_spec q hq0 hq1
  by_contra h_neg
  push Not at h_neg
  have := stdNormalCDF_strictMono.monotone h_neg
  rw [hp_eq, hq_eq] at this
  linarith

/-- The standard normal quantile function is continuous at every `p ∈ (0, 1)`.

It is strictly monotone on `(0, 1)` and maps `(0, 1)` onto `ℝ` (since `Φ⁻¹(Φ(y)) = y`), so
`StrictMonoOn.continuousAt_of_image_mem_nhds` applies. -/
lemma stdNormalQuantile_continuousAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt stdNormalQuantile p := by
  -- `Φ⁻¹` is strictly monotone on `(0,1)` with image `ℝ`
  apply StrictMonoOn.continuousAt_of_image_mem_nhds stdNormalQuantile_strictMono_on
  -- (0,1) ∈ 𝓝 p
  · exact Ioo_mem_nhds hp0 hp1
  -- The image of (0,1) under quantile is ℝ, which is a neighborhood of any point
  · -- every `y` is `Φ⁻¹(Φ(y))` with `Φ(y) ∈ (0,1)`
    have h_image : stdNormalQuantile '' Set.Ioo 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioo, Set.mem_univ, iff_true]
      -- For any y ∈ ℝ, stdNormalCDF y ∈ (0,1) and stdNormalQuantile(stdNormalCDF y) = y
      use stdNormalCDF y
      refine ⟨⟨stdNormalCDF_pos y, stdNormalCDF_lt_one y⟩, ?_⟩
      exact stdNormalCDF_quantile y
    rw [h_image]
    exact Filter.univ_mem

/-- The standard normal CDF has derivative `φ(x)` at every `x`.

Writing `Φ(y) = Φ(0) + ∫_0^y φ(t) dt` (from `stdNormalCDF_Ioc` and the density of
`gaussianReal 0 1`), the fundamental theorem of calculus for the continuous integrand `φ` gives
`Φ'(x) = φ(x)`. -/
lemma stdNormalCDF_hasDerivAt (x : ℝ) :
    HasDerivAt stdNormalCDF (gaussianPDF01 x) x := by
  have h_cont : Continuous (gaussianPDFReal 0 1) := gaussianPDF01_continuous
  -- The PDF is integrable, hence interval integrable
  have h_int : Integrable (gaussianPDFReal 0 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have h_int_int : IntervalIntegrable (gaussianPDFReal 0 1) MeasureTheory.volume 0 x :=
    h_int.intervalIntegrable
  -- FTC: derivative of ∫ t in 0..y, f t at y = x is f(x)
  have h_deriv : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t)
      (gaussianPDFReal 0 1 x) x := by
    apply intervalIntegral.integral_hasDerivAt_right h_int_int
    · exact h_cont.stronglyMeasurableAtFilter _ _
    · exact h_cont.continuousAt
  -- `Φ(y) = Φ(0) + ∫_0^y φ`
  have h_eq : ∀ y, stdNormalCDF y = stdNormalCDF 0 + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
    intro y
    have hv : (1 : NNReal) ≠ 0 := one_ne_zero
    have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
    by_cases hy : 0 ≤ y
    · -- y ≥ 0: use CDF(y) - CDF(0) = μ((0,y])
      have h1 := stdNormalCDF_Ioc 0 y hy
      have h2 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc 0 y) =
          ∫ t in Set.Ioc 0 y, gaussianPDFReal 0 1 t ∂MeasureTheory.volume := by
        rw [MeasureTheory.Measure.real_def]
        have h_apply := ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ioc 0 y)
        rw [h_apply, ENNReal.toReal_ofReal]
        exact MeasureTheory.integral_nonneg (fun _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
      have h3 : stdNormalCDF y - stdNormalCDF 0 =
          ∫ t in Set.Ioc 0 y, gaussianPDFReal 0 1 t ∂MeasureTheory.volume := by
        rw [← h1, h2]
      -- Convert set integral to interval integral: ∫ in Ioc 0 y = ∫ in 0..y when 0 ≤ y
      have h4 : ∫ t in Set.Ioc 0 y, gaussianPDFReal 0 1 t ∂MeasureTheory.volume =
          ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
        simpa using (intervalIntegral.integral_of_le hy
          (f := gaussianPDFReal 0 1)).symm
      linarith [h3.trans h4]
    · -- y < 0: use CDF(0) - CDF(y) = μ((y,0])
      push Not at hy
      have h1 := stdNormalCDF_Ioc y 0 (le_of_lt hy)
      have h2 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc y 0) =
          ∫ t in Set.Ioc y 0, gaussianPDFReal 0 1 t ∂MeasureTheory.volume := by
        rw [MeasureTheory.Measure.real_def]
        have h_apply := ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ioc y 0)
        rw [h_apply, ENNReal.toReal_ofReal]
        exact MeasureTheory.integral_nonneg (fun _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
      have h3 : stdNormalCDF 0 - stdNormalCDF y =
          ∫ t in Set.Ioc y 0, gaussianPDFReal 0 1 t ∂MeasureTheory.volume := by
        rw [← h1, h2]
      -- For y < 0: ∫ in Ioc y 0 = ∫ in y..0 = -∫ in 0..y
      have h4 : ∫ t in Set.Ioc y 0, gaussianPDFReal 0 1 t ∂MeasureTheory.volume =
          -∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
        calc
          ∫ t in Set.Ioc y 0, gaussianPDFReal 0 1 t ∂MeasureTheory.volume
              = ∫ t in y..(0 : ℝ), gaussianPDFReal 0 1 t := by
                  simpa using (intervalIntegral.integral_of_le (f := gaussianPDFReal 0 1) (le_of_lt hy)).symm
          _ = -∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
                rw [intervalIntegral.integral_symm]
      linarith [h3.trans h4]
  -- Combine: stdNormalCDF = const + integral, so derivative = derivative of integral
  have h_add := h_deriv.const_add (stdNormalCDF 0)
  have h_fun : stdNormalCDF = fun y => stdNormalCDF 0 + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
    funext y
    exact h_eq y
  rw [h_fun]
  simpa [gaussianPDF01] using h_add

/-- The standard normal quantile function has derivative `1/φ(Φ⁻¹(p))` at `p ∈ (0,1)`.

By the inverse function theorem (`HasDerivAt.of_local_left_inverse`): `Φ⁻¹` is continuous at
`p`, `Φ` has derivative `φ(Φ⁻¹(p)) ≠ 0` there, and `Φ(Φ⁻¹(y)) = y` for `y` near `p`. -/
lemma stdNormalQuantile_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile p))⁻¹ p := by
  apply HasDerivAt.of_local_left_inverse
  -- 1. g = stdNormalQuantile is continuous at p
  · exact stdNormalQuantile_continuousAt hp0 hp1
  -- 2. f = stdNormalCDF has derivative gaussianPDF01 at stdNormalQuantile p
  · exact stdNormalCDF_hasDerivAt (stdNormalQuantile p)
  -- 3. gaussianPDF01 (stdNormalQuantile p) ≠ 0
  · exact gaussianPDF01_ne_zero (stdNormalQuantile p)
  -- 4. f(g(y)) = y for y near p (specifically for y ∈ (0,1))
  · filter_upwards [Ioo_mem_nhds hp0 hp1] with y hy
    exact stdNormalQuantile_spec y hy.1 hy.2

/-- Explicit formula for the derivative of stdNormalQuantile.

The derivative is √(2π) · exp((Φ⁻¹(p))²/2), which equals 1/φ(Φ⁻¹(p)). -/
lemma stdNormalQuantile_deriv_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv stdNormalQuantile p =
      Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile p)^2 / 2) := by
  rw [(stdNormalQuantile_hasDerivAt hp0 hp1).deriv]
  -- gaussianPDF01 x = (√(2π))⁻¹ * exp(-x²/2), so its inverse is √(2π) * exp(x²/2)
  unfold gaussianPDF01 gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [mul_inv, inv_inv]
  congr 1
  rw [← Real.exp_neg]
  congr 1
  ring

end Gaussian
