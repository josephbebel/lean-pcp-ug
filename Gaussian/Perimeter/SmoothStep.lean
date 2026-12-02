import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convolution

/-!
# Smooth step functions on `ℝ`

For `ε > 0`, `baseKernel` is a nonnegative `C^∞` bump centered at `0`, supported in
`(-ε, ε)`, with integral `1`. Its interval integral `smoothStep s = ∫ x in (-1)..s, baseKernel x`
is `C¹` with derivative `baseKernel`.

The one-sided variant `oneSidedKernel` is centered at `ε / 2`, supported in
`(0, ε)`, and has integral `1`. Its interval integral `oneSidedSmoothStep`
is `C¹` with derivative `oneSidedKernel`, equals `0` for `s ≤ 0`, and equals
`1` for `ε ≤ s`. It is a smooth cutoff approximating the indicator of `(0, ∞)`, used in coarea
arguments for strict superlevel sets.
-/

namespace Gaussian

open scoped Topology Interval
open Real _root_.MeasureTheory

noncomputable section

namespace BV

/-! ## A compactly supported nonnegative density with integral `1` -/

/-- A `C^∞` nonnegative bump kernel on `ℝ`, centered at `0` and supported in `(-ε, ε)`, normalized
to have Lebesgue integral `1`. -/
def baseKernel (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ :=
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  φ.normed (MeasureTheory.volume)

lemma baseKernel_nonneg (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    0 ≤ baseKernel (ε := ε) hε x := by
  simpa [baseKernel] using
    (ContDiffBump.nonneg_normed
      (f := (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : ℝ)))
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      x)

lemma contDiff_baseKernel (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 1 (baseKernel (ε := ε) hε) := by
  -- `φ.normed` is `C^∞`, hence `C^1`.
  simpa [baseKernel] using (ContDiffBump.contDiff_normed (n := (1 : ℕ∞))
    (f := (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : ℝ)))
    (μ := MeasureTheory.volume)).of_le (by simp)

lemma continuous_baseKernel (ε : ℝ) (hε : 0 < ε) :
    Continuous (baseKernel (ε := ε) hε) := by
  simpa [baseKernel] using
    (ContDiffBump.continuous_normed
      (f := (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : ℝ)))
      (μ := MeasureTheory.volume))

lemma integrable_baseKernel (ε : ℝ) (hε : 0 < ε) :
    MeasureTheory.Integrable (baseKernel (ε := ε) hε) MeasureTheory.volume := by
  -- `φ.normed` is compactly supported and continuous, hence integrable.
  have hcont : Continuous (baseKernel (ε := ε) hε) :=
    continuous_baseKernel (ε := ε) hε
  have hcs : HasCompactSupport (baseKernel (ε := ε) hε) := by
    -- `φ.normed` has compact support.
    classical
    simpa [baseKernel] using
      (ContDiffBump.hasCompactSupport_normed (μ := MeasureTheory.volume)
        (f := (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : ℝ))))
  exact hcont.integrable_of_hasCompactSupport hcs

lemma integral_baseKernel (ε : ℝ) (hε : 0 < ε) :
    (∫ x : ℝ, baseKernel (ε := ε) hε x) = 1 := by
  -- `ContDiffBump.integral_normed` requires `μ.IsOpenPosMeasure`.
  have : ((MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsOpenPosMeasure := by infer_instance
  simpa [baseKernel] using
    (ContDiffBump.integral_normed
      (f := (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : ℝ)))
      (μ := MeasureTheory.volume))

/-! ## Smooth step by integrating the kernel -/

/-- Smooth step function obtained by integrating `baseKernel` on `(-1)..s`. -/
def smoothStep (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ :=
  fun s => ∫ x in (-1 : ℝ)..s, baseKernel (ε := ε) hε x

lemma smoothStep_contDiff (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothStep (ε := ε) hε) := by
  -- Use the FTC: derivative is the integrand, and the integrand is continuous.
  have hcont : Continuous (baseKernel (ε := ε) hε) :=
    continuous_baseKernel (ε := ε) hε
  have hdiff : Differentiable ℝ (smoothStep (ε := ε) hε) := by
    intro s
    have hderiv :
        HasDerivAt (smoothStep (ε := ε) hε) (baseKernel (ε := ε) hε s) s := by
      -- Interval FTC for `(-1)..s`.
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · -- interval integrable on `(-1)..s`
        have hint : MeasureTheory.Integrable (baseKernel (ε := ε) hε) MeasureTheory.volume :=
          integrable_baseKernel (ε := ε) hε
        simpa using hint.intervalIntegrable
      · -- strongly measurable at `𝓝 s`
        exact Continuous.stronglyMeasurableAtFilter hcont MeasureTheory.volume (𝓝 s)
      · -- continuous at `s`
        exact hcont.continuousAt
    exact hderiv.differentiableAt
  -- Now show `Continuous (deriv smoothStep)` from the explicit derivative formula below.
  have hderiv_eq : deriv (smoothStep (ε := ε) hε) = baseKernel (ε := ε) hε := by
    funext s
    have hcont : Continuous (baseKernel (ε := ε) hε) :=
      continuous_baseKernel (ε := ε) hε
    -- Apply FTC to compute `deriv`.
    refine (intervalIntegral.deriv_integral_right ?_ ?_ hcont.continuousAt).trans ?_
    · have hint : MeasureTheory.Integrable (baseKernel (ε := ε) hε) MeasureTheory.volume :=
        integrable_baseKernel (ε := ε) hε
      simpa using hint.intervalIntegrable
    · exact Continuous.stronglyMeasurableAtFilter hcont MeasureTheory.volume (𝓝 s)
    · simp
  -- `ContDiff 1` iff differentiable and continuous derivative.
  rw [contDiff_one_iff_deriv]
  refine ⟨?_, ?_⟩
  · -- differentiable
    simpa [Differentiable] using hdiff
  · -- continuous derivative
    simpa [hderiv_eq] using (continuous_baseKernel (ε := ε) hε)

lemma smoothStep_deriv (ε : ℝ) (hε : 0 < ε) :
    deriv (smoothStep (ε := ε) hε) = baseKernel (ε := ε) hε := by
  funext s
  have hcont : Continuous (baseKernel (ε := ε) hε) :=
    continuous_baseKernel (ε := ε) hε
  refine (intervalIntegral.deriv_integral_right ?_ ?_ hcont.continuousAt).trans ?_
  · have hint : MeasureTheory.Integrable (baseKernel (ε := ε) hε) MeasureTheory.volume :=
      integrable_baseKernel (ε := ε) hε
    simpa using hint.intervalIntegrable
  · exact Continuous.stronglyMeasurableAtFilter hcont MeasureTheory.volume (𝓝 s)
  · simp

lemma smoothStep_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (smoothStep (ε := ε) hε) (baseKernel (ε := ε) hε s) s := by
  have hcont : Continuous (baseKernel (ε := ε) hε) :=
    continuous_baseKernel (ε := ε) hε
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont.continuousAt
  · have hint : MeasureTheory.Integrable (baseKernel (ε := ε) hε) MeasureTheory.volume :=
      integrable_baseKernel (ε := ε) hε
    simpa using hint.intervalIntegrable
  · exact Continuous.stronglyMeasurableAtFilter hcont MeasureTheory.volume (𝓝 s)

/-!
## One-sided kernel supported in `(0, ε)`

Strict-superlevel coarea arguments need a kernel with one-sided support. We take a bump centered
at `ε/2` with radius `ε/2`, so its support is contained in `Metric.ball (ε/2) (ε/2) = (0, ε)`.
-/

/-- A nonnegative `C^∞` kernel supported in the open interval `(0, ε)`, with Lebesgue integral
`1`. -/
def oneSidedKernel (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ :=
  let c : ℝ := ε / 2
  let φ : ContDiffBump c := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  φ.normed (MeasureTheory.volume)

lemma oneSidedKernel_nonneg (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    0 ≤ oneSidedKernel (ε := ε) hε x := by
  simpa [oneSidedKernel] using
    (ContDiffBump.nonneg_normed
      (f := (⟨ε / 4, ε / 2, by linarith [hε], by linarith [hε]⟩ : ContDiffBump (ε / 2)))
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      x)

lemma contDiff_oneSidedKernel (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 1 (oneSidedKernel (ε := ε) hε) := by
  simpa [oneSidedKernel] using
    (ContDiffBump.contDiff_normed (n := (1 : ℕ∞))
      (f := (⟨ε / 4, ε / 2, by linarith [hε], by linarith [hε]⟩ : ContDiffBump (ε / 2)))
      (μ := MeasureTheory.volume)).of_le (by simp)

lemma continuous_oneSidedKernel (ε : ℝ) (hε : 0 < ε) :
    Continuous (oneSidedKernel (ε := ε) hε) := by
  simpa [oneSidedKernel] using
    (ContDiffBump.continuous_normed
      (f := (⟨ε / 4, ε / 2, by linarith [hε], by linarith [hε]⟩ : ContDiffBump (ε / 2)))
      (μ := MeasureTheory.volume))

lemma integrable_oneSidedKernel (ε : ℝ) (hε : 0 < ε) :
    MeasureTheory.Integrable (oneSidedKernel (ε := ε) hε) MeasureTheory.volume := by
  have hcont : Continuous (oneSidedKernel (ε := ε) hε) :=
    continuous_oneSidedKernel (ε := ε) hε
  have hcs : HasCompactSupport (oneSidedKernel (ε := ε) hε) := by
    classical
    simpa [oneSidedKernel] using
      (ContDiffBump.hasCompactSupport_normed (μ := MeasureTheory.volume)
        (f := (⟨ε / 4, ε / 2, by linarith [hε], by linarith [hε]⟩ : ContDiffBump (ε / 2))))
  exact hcont.integrable_of_hasCompactSupport hcs

lemma integral_oneSidedKernel (ε : ℝ) (hε : 0 < ε) :
    (∫ x : ℝ, oneSidedKernel (ε := ε) hε x) = 1 := by
  have : ((MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsOpenPosMeasure := by infer_instance
  simpa [oneSidedKernel] using
    (ContDiffBump.integral_normed
      (f := (⟨ε / 4, ε / 2, by linarith [hε], by linarith [hε]⟩ : ContDiffBump (ε / 2)))
      (μ := MeasureTheory.volume))

lemma support_oneSidedKernel (ε : ℝ) (hε : 0 < ε) :
    Function.support (oneSidedKernel (ε := ε) hε) = Metric.ball (ε / 2) (ε / 2) := by
  have : ((MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsOpenPosMeasure := by infer_instance
  simpa [oneSidedKernel] using
    (ContDiffBump.support_normed_eq (μ := MeasureTheory.volume)
      (f := (⟨ε / 4, ε / 2, by linarith [hε], by linarith [hε]⟩ : ContDiffBump (ε / 2))))

lemma oneSidedKernel_eq_zero_of_le_zero (ε : ℝ) (hε : 0 < ε) {x : ℝ} (hx : x ≤ 0) :
    oneSidedKernel (ε := ε) hε x = 0 := by
  have hsupp : x ∉ Function.support (oneSidedKernel (ε := ε) hε) := by
    -- show `x` is outside `ball (ε/2) (ε/2)`
    have hxball : x ∉ Metric.ball (ε / 2) (ε / 2) := by
      set c : ℝ := ε / 2
      have hc0 : 0 ≤ c := by dsimp [c]; linarith [hε.le]
      have hdist : c ≤ dist x c := by
        -- `dist x c = |x - c| = |c - x| = c - x` (since `x ≤ 0 ≤ c`)
        have hcx0 : 0 ≤ c - x := by linarith
        calc
          c ≤ c - x := by linarith
          _ = |c - x| := (abs_of_nonneg hcx0).symm
          _ = |x - c| := by simp [abs_sub_comm]
          _ = dist x c := by simp [Real.dist_eq]
      intro hxmem
      have hxlt : dist x c < c := by
        simpa [Metric.mem_ball] using hxmem
      exact (not_lt_of_ge hdist) hxlt
    simpa [support_oneSidedKernel (ε := ε) hε] using hxball
  simpa [Function.support] using hsupp

lemma oneSidedKernel_eq_zero_of_ge_eps (ε : ℝ) (hε : 0 < ε) {x : ℝ} (hx : ε ≤ x) :
    oneSidedKernel (ε := ε) hε x = 0 := by
  have hsupp : x ∉ Function.support (oneSidedKernel (ε := ε) hε) := by
    have hxball : x ∉ Metric.ball (ε / 2) (ε / 2) := by
      set c : ℝ := ε / 2
      have hc0 : 0 ≤ c := by dsimp [c]; linarith [hε.le]
      have hdist : c ≤ dist x c := by
        have hxc0 : 0 ≤ x - c := by
          -- `x - ε/2 ≥ ε/2 ≥ 0`
          have h1 : (ε / 2) ≤ x - ε / 2 := by linarith [hx]
          have h2 : 0 ≤ (ε / 2) := by linarith [hε.le]
          simpa [c] using (le_trans h2 h1)
        calc
          c ≤ x - c := by
            -- `x - ε/2 ≥ ε/2`
            dsimp [c]
            linarith [hx]
          _ = |x - c| := (abs_of_nonneg hxc0).symm
          _ = dist x c := by simp [Real.dist_eq]
      intro hxmem
      have hxlt : dist x c < c := by
        simpa [Metric.mem_ball] using hxmem
      exact (not_lt_of_ge hdist) hxlt
    simpa [support_oneSidedKernel (ε := ε) hε] using hxball
  simpa [Function.support] using hsupp

/-- One-sided smooth step by integrating `oneSidedKernel` on `(-1)..s`. -/
def oneSidedSmoothStep (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ :=
  fun s => ∫ x in (-1 : ℝ)..s, oneSidedKernel (ε := ε) hε x

lemma oneSidedSmoothStep_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (oneSidedSmoothStep (ε := ε) hε)
      (oneSidedKernel (ε := ε) hε s) s := by
  have hcont : Continuous (oneSidedKernel (ε := ε) hε) :=
    continuous_oneSidedKernel (ε := ε) hε
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont.continuousAt
  · have hint : MeasureTheory.Integrable (oneSidedKernel (ε := ε) hε) MeasureTheory.volume :=
      integrable_oneSidedKernel (ε := ε) hε
    simpa using hint.intervalIntegrable
  · exact Continuous.stronglyMeasurableAtFilter hcont MeasureTheory.volume (𝓝 s)

lemma contDiff_oneSidedSmoothStep (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 1 (oneSidedSmoothStep (ε := ε) hε) := by
  have hcont : Continuous (oneSidedKernel (ε := ε) hε) :=
    continuous_oneSidedKernel (ε := ε) hε
  have hdiff : Differentiable ℝ (oneSidedSmoothStep (ε := ε) hε) := by
    intro s
    exact (oneSidedSmoothStep_hasDerivAt (ε := ε) hε s).differentiableAt
  have hderiv_eq : deriv (oneSidedSmoothStep (ε := ε) hε) = oneSidedKernel (ε := ε) hε := by
    funext s
    have hcont' : Continuous (oneSidedKernel (ε := ε) hε) :=
      continuous_oneSidedKernel (ε := ε) hε
    refine (intervalIntegral.deriv_integral_right ?_ ?_ hcont'.continuousAt).trans ?_
    · have hint : MeasureTheory.Integrable (oneSidedKernel (ε := ε) hε) MeasureTheory.volume :=
        integrable_oneSidedKernel (ε := ε) hε
      simpa using hint.intervalIntegrable
    · exact Continuous.stronglyMeasurableAtFilter hcont' MeasureTheory.volume (𝓝 s)
    · simp
  rw [contDiff_one_iff_deriv]
  refine ⟨?_, ?_⟩
  · simpa [Differentiable] using hdiff
  · simpa [hderiv_eq] using hcont

lemma oneSidedSmoothStep_eq_zero_of_le_zero (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : s ≤ 0) :
    oneSidedSmoothStep (ε := ε) hε s = 0 := by
  -- `oneSidedKernel` vanishes on `(-∞, 0]`, hence the interval integral is `0`.
  have hzero :
      ∀ᵐ x ∂(MeasureTheory.volume),
        x ∈ Ι (-1 : ℝ) s → oneSidedKernel (ε := ε) hε x = 0 := by
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rcases (Set.mem_uIoc.mp hx) with ⟨hxlt, hxle⟩ | ⟨hxlt, hxle⟩
    · -- `x ∈ Ioc (-1) s`
      have hx0 : x ≤ 0 := le_trans hxle hs
      exact oneSidedKernel_eq_zero_of_le_zero (ε := ε) hε hx0
    · -- `x ∈ Ioc s (-1)` so `x ≤ -1 ≤ 0`
      have hx0 : x ≤ 0 := le_trans hxle (by linarith)
      exact oneSidedKernel_eq_zero_of_le_zero (ε := ε) hε hx0
  simpa [oneSidedSmoothStep] using (intervalIntegral.integral_zero_ae (μ := MeasureTheory.volume) hzero)

lemma oneSidedSmoothStep_eq_one_of_le (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : ε ≤ s) :
    oneSidedSmoothStep (ε := ε) hε s = 1 := by
  -- For `s ≥ ε`, `support oneSidedKernel ⊆ Ioc (-1) s`, so the interval integral is the full
  -- integral.
  have hsupp :
      Function.support (oneSidedKernel (ε := ε) hε) ⊆ Set.Ioc (-1 : ℝ) s := by
    intro x hx
    have hxball : x ∈ Metric.ball (ε / 2) (ε / 2) := by
      simpa [support_oneSidedKernel (ε := ε) hε] using hx
    have hxlt : dist x (ε / 2) < ε / 2 := by
      simpa [Metric.mem_ball] using hxball
    have habs : |x - ε / 2| < ε / 2 := by
      simpa [Real.dist_eq] using hxlt
    have hx0 : 0 < x := by
      have hleft : -(ε / 2) < x - ε / 2 := (abs_lt.mp habs).1
      linarith
    have hxε : x < ε := by
      have hright : x - ε / 2 < ε / 2 := (abs_lt.mp habs).2
      linarith
    have hxs : x ≤ s := le_trans hxε.le hs
    exact ⟨by linarith [hx0], hxs⟩
  have hint :
      (∫ x in (-1 : ℝ)..s, oneSidedKernel (ε := ε) hε x ∂MeasureTheory.volume) =
        ∫ x : ℝ, oneSidedKernel (ε := ε) hε x ∂MeasureTheory.volume := by
    simpa using
      (intervalIntegral.integral_eq_integral_of_support_subset
        (μ := MeasureTheory.volume) (f := oneSidedKernel (ε := ε) hε) hsupp)
  -- conclude using `∫ η = 1`
  have hintegral : (∫ x : ℝ, oneSidedKernel (ε := ε) hε x) = 1 :=
    integral_oneSidedKernel (ε := ε) hε
  simpa [oneSidedSmoothStep, hintegral] using hint

end BV

end

end Gaussian
