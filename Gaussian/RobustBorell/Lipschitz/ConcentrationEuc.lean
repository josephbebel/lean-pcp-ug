import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.SetLevel
import ForMathlib.Data.Real.MulCancelCompat
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian concentration for Lipschitz functions in the Euclidean metric

This file proves the Gaussian tail bound used in the Section 6 weight-moment bound of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, for the Euclidean metric on
`GaussianSpaceEuc n` (the metric of the paper). It is the Gaussian concentration inequality in
median-zero form: if `g` is `L`-Lipschitz and `μ{g ≤ 0} ≥ 1/2` under the standard Gaussian, then
for `s > 0`,

`μ{g ≥ L*s} ≤ 1 - Φ(s)`.

The proof applies Euclidean Gaussian isoperimetry (`gaussian_isoperimetric_inequality_euc`) to the
sublevel set `{g ≤ 0}` at radius `s`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace DerivativeLowerBound

/-- Gaussian concentration with median zero: if `g` is `L`-Lipschitz on `GaussianSpaceEuc n`
(`L > 0`) and `μ{g ≤ 0} ≥ 1/2`, then `μ{g ≥ L s} ≤ 1 - Φ(s)` for every `s > 0`. -/
lemma gaussian_concentration_lipschitz_median_zero_euc
    (g : GaussianSpaceEuc n → ℝ) (L : ℝ) (hL : 0 < L)
    (hg_meas : Measurable g) (hg_lip : LipschitzWith ⟨L, hL.le⟩ g)
    (h_median :
      (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | g x ≤ 0})
    (s : ℝ) (hs : 0 < s) :
    (gaussianMeasureEuc n) {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
  classical
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  have : IsProbabilityMeasure (gaussianMeasureEuc n) := by
    -- `gaussianMeasureEuc n` is the pushforward of a probability measure.
    unfold gaussianMeasureEuc gaussianPiEuclidean
    infer_instance
  have : IsFiniteMeasure μ := by
    infer_instance

  -- Median sublevel set.
  let A : Set (GaussianSpaceEuc n) := {x | g x ≤ 0}
  have hA_meas : MeasurableSet A := by
    have : MeasurableSet (g ⁻¹' Set.Iic (0 : ℝ)) := hg_meas measurableSet_Iic
    simpa [A, Set.preimage, Set.mem_Iic] using this

  -- Tail set.
  let T : Set (GaussianSpaceEuc n) := {x | g x ≥ L * s}
  have hT_meas : MeasurableSet T := by
    have : MeasurableSet (g ⁻¹' Set.Ici (L * s)) := hg_meas measurableSet_Ici
    simpa [T, Set.preimage, Set.mem_Ici] using this

  -- Lipschitz thickening inclusion: `T ⊆ (thickening s A)ᶜ`.
  have hTail_subset :
      T ⊆ (Metric.thickening s A)ᶜ := by
    intro x hxT hxThick
    rcases (Metric.mem_thickening_iff.mp hxThick) with ⟨z, hzA, hxz⟩
    have hz0 : g z ≤ 0 := hzA
    have hLip := hg_lip.norm_sub_le x z
    have hxz_lt : dist x z < s := hxz
    have hdist_lt : L * dist x z < L * s := by
      -- `ForMathlib.Compat.mul_lt_mul_of_pos_left_real` replaces `mul_lt_mul_of_pos_left`, which
      -- needs a `PosMulStrictMono ℝ` instance.
      exact ForMathlib.Compat.mul_lt_mul_of_pos_left_real (a := L) (b := dist x z) (c := s) hL hxz_lt
    have habs : |g x - g z| < L * s := lt_of_le_of_lt hLip hdist_lt
    have hsub : g x - g z < L * s := lt_of_le_of_lt (le_abs_self _) habs
    have hx_lt : g x < L * s := by
      have : g x < L * s + g z := by linarith
      exact lt_of_lt_of_le this (by linarith [hz0])
    exact (not_lt_of_ge hxT) hx_lt

  have hTail_le_compl : μ T ≤ μ (Metric.thickening s A)ᶜ :=
    MeasureTheory.measure_mono hTail_subset

  -- Convert the median hypothesis to the `real` measure used by
  -- `gaussian_isoperimetric_inequality_euc`.
  have hA_real_ge : (1 / 2 : ℝ) ≤ μ.real A := by
    have hhalf_ne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    have hμA_ne : μ A ≠ ⊤ := MeasureTheory.measure_ne_top μ A
    have htoReal : (1 / 2 : ℝ) ≤ (μ A).toReal := by
      simpa using (ENNReal.toReal_le_toReal hhalf_ne hμA_ne).2 h_median
    simpa [MeasureTheory.Measure.real] using htoReal

  -- If `μ.real A = 1` then `A = univ` a.e., hence `T` is null and the conclusion is trivial.
  by_cases hAfull : μ.real A = 1
  · have hcompl0 : μ (Metric.thickening s A)ᶜ = 0 := by
      -- `A` has full measure, so so does its thickening.
      have hA_meas0 : NullMeasurableSet A μ := hA_meas.nullMeasurableSet
      have hμA : μ A = 1 := by
        -- from `μ.real A = 1` for a probability measure
        have : (μ A).toReal = (1 : ℝ) := by simpa [MeasureTheory.Measure.real] using hAfull
        exact (ENNReal.toReal_eq_one_iff (μ A)).1 this
      have hthick_full : μ (Metric.thickening s A) = 1 := by
        have hsub : A ⊆ Metric.thickening s A := Metric.self_subset_thickening hs A
        have hthick_le : μ (Metric.thickening s A) ≤ 1 := by
          -- `μ(thickening) ≤ μ univ = 1`
          simpa [measure_univ] using
            (MeasureTheory.measure_mono (μ := μ) (Set.subset_univ (Metric.thickening s A)))
        have hthick_ge : (1 : ENNReal) ≤ μ (Metric.thickening s A) := by
          have hle : μ A ≤ μ (Metric.thickening s A) := MeasureTheory.measure_mono hsub
          simpa [hμA] using hle
        exact le_antisymm hthick_le hthick_ge
      -- complement of a full-measure set has measure zero
      have hS_meas : MeasurableSet (Metric.thickening s A) :=
        Metric.isOpen_thickening.measurableSet
      have hcompl :
          μ (Metric.thickening s A)ᶜ = μ Set.univ - μ (Metric.thickening s A) := by
        simpa using (MeasureTheory.measure_compl (μ := μ) (s := Metric.thickening s A) hS_meas)
      simp only [hcompl, measure_univ, hthick_full, tsub_self]
    -- `μ T ≤ μ(thick)ᶜ = 0 ≤ ofReal(...)`.
    have hnonneg : 0 ≤ 1 - stdNormalCDF s := by
      have : stdNormalCDF s ≤ 1 := stdNormalCDF_le_one s
      linarith
    calc
      μ T ≤ μ (Metric.thickening s A)ᶜ := hTail_le_compl
      _ = 0 := hcompl0
      _ ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by simp only [zero_le]

  have hA_real_pos : 0 < μ.real A := by
    have : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    exact lt_of_lt_of_le this hA_real_ge
  have hA_real_lt1 : μ.real A < 1 := by
    have hle : μ.real A ≤ 1 := MeasureTheory.measureReal_le_one (μ := μ) (s := A)
    exact lt_of_le_of_ne hle hAfull

  -- Apply Euclidean Gaussian isoperimetry to `A` at radius `s`.
  have hthick_real :
      μ.real (Metric.thickening s A) ≥
        stdNormalCDF (stdNormalQuantile (μ.real A) + s) := by
    simpa [μ] using
      (gaussian_isoperimetric_inequality_euc (n := n) (A := A) (s := s) hs hA_real_pos hA_real_lt1)

  -- Since `μ.real A ≥ 1/2`, `stdNormalQuantile (μ.real A) ≥ 0`, hence `Φ(s) ≤ Φ(quantile + s)`.
  have hquant_nonneg : 0 ≤ stdNormalQuantile (μ.real A) := by
    -- If `quantile < 0` then `μ.real A = Φ(quantile) < Φ(0) = 1/2`, contradiction.
    by_contra hneg
    have hlt0 : stdNormalQuantile (μ.real A) < 0 := lt_of_not_ge hneg
    have hΦ_lt :
        stdNormalCDF (stdNormalQuantile (μ.real A)) < stdNormalCDF 0 :=
      stdNormalCDF_strictMono hlt0
    have hA_mem : μ.real A ∈ Set.Ioo (0 : ℝ) 1 := ⟨hA_real_pos, hA_real_lt1⟩
    have hΦeq : stdNormalCDF (stdNormalQuantile (μ.real A)) = μ.real A :=
      stdNormalQuantile_spec (μ.real A) hA_mem.1 hA_mem.2
    have hΦ0 : stdNormalCDF (0 : ℝ) = (1 / 2 : ℝ) := by simpa using stdNormalCDF_zero
    have : μ.real A < (1 / 2 : ℝ) := by simpa [hΦ0, hΦeq] using hΦ_lt
    linarith

  have hΦ_mono : stdNormalCDF s ≤ stdNormalCDF (stdNormalQuantile (μ.real A) + s) := by
    have := (stdNormalCDF_strictMono.monotone (show s ≤ stdNormalQuantile (μ.real A) + s by linarith [hquant_nonneg]))
    simpa [add_comm, add_left_comm, add_assoc] using this

  have hthick_real_ge : stdNormalCDF s ≤ μ.real (Metric.thickening s A) :=
    le_trans hΦ_mono hthick_real

  -- Convert to an upper bound on the complement.
  have hcompl_toReal : (μ (Metric.thickening s A)ᶜ).toReal ≤ 1 - stdNormalCDF s := by
    let S : Set (GaussianSpaceEuc n) := Metric.thickening s A
    have hS_meas : MeasurableSet S := Metric.isOpen_thickening.measurableSet
    have hcompl_real : μ.real Sᶜ = 1 - μ.real S := by
      -- `μ.real Sᶜ = μ.real univ - μ.real S` and `μ.real univ = 1`
      have huniv : μ.real (Set.univ : Set (GaussianSpaceEuc n)) = 1 := by
        simp only [probReal_univ]
      simpa [huniv] using (MeasureTheory.measureReal_compl (μ := μ) (s := S) hS_meas)
    have hcompl_toReal' : (μ Sᶜ).toReal = 1 - μ.real S := by
      simpa [MeasureTheory.Measure.real, S] using hcompl_real
    have hle : 1 - μ.real S ≤ 1 - stdNormalCDF s := by
      -- `μ.real S ≥ Φ(s)`
      have hS_ge : stdNormalCDF s ≤ μ.real S := by simpa [S] using hthick_real_ge
      linarith
    simpa [hcompl_toReal', S] using hle

  have hnonneg : 0 ≤ 1 - stdNormalCDF s := by
    have : stdNormalCDF s ≤ 1 := stdNormalCDF_le_one s
    linarith
  have hof_ne : (ENNReal.ofReal (1 - stdNormalCDF s)) ≠ ⊤ := by simp
  have hENN' :
      μ (Metric.thickening s A)ᶜ ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
    have htoReal :
        (μ (Metric.thickening s A)ᶜ).toReal ≤ (ENNReal.ofReal (1 - stdNormalCDF s)).toReal := by
      simpa [ENNReal.toReal_ofReal hnonneg] using hcompl_toReal
    exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top μ _) hof_ne).1 htoReal

  exact le_trans hTail_le_compl hENN'

end DerivativeLowerBound
