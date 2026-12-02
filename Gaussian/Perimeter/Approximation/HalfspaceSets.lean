import Gaussian.Perimeter.Approximation.Superlevel
import Gaussian.RobustBorell.PerLevel.SmoothThreshold
import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import Gaussian.Halfspace.MassTransportBound

/-!
# Halfspace smooth-step set approximants: threshold sets converge in Gaussian measure

This file supplies one of the concrete GMT approximation ingredients needed in the Section 6
pipeline: the threshold sets of the smooth-step halfspace approximants converge (in Gaussian
measure of symmetric difference) to the corresponding halfspace.

This is a real analytic ingredient (not wrapper/bridge): it is where we use dominated
convergence together with the explicit pointwise limit `tendsto_oneSidedSmoothStep_epsSeq`.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

/-- Threshold set associated to the smooth-step halfspace approximant. -/
def halfspaceApproxSet (a : Fin n → ℝ) (b : ℝ) (k : ℕ) : Set (Rn(n)) :=
  {x : Rn(n) | halfspaceApprox (n := n) a b k x ≥ (1 / 2 : ℝ)}

lemma measurableSet_halfspaceApproxSet (a : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    MeasurableSet (halfspaceApproxSet (n := n) a b k) := by
  have hmeas : Measurable (halfspaceApprox (n := n) a b k) :=
    halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)
  have hIci : MeasurableSet (Set.Ici (1 / 2 : ℝ)) := isClosed_Ici.measurableSet
  exact hIci.preimage hmeas

lemma tendsto_halfspaceApprox_pointwise_indicator_strict (a : Fin n → ℝ) (b : ℝ) (x : Rn(n)) :
    Tendsto (fun k : ℕ => halfspaceApprox (n := n) a b k x) atTop
      (nhds (gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x)) := by
  -- Reduce to the pointwise limit for `oneSidedSmoothStep` at shrinking `epsSeq`.
  have :=
    tendsto_oneSidedSmoothStep_epsSeq (s := (∑ i : Fin n, a i * x i) - b)
  -- Re-express `if 0 < s then 1 else 0` as the strict indicator.
  -- Here `0 < (sum - b)` iff `sum > b`.
  have hrewrite :
      (if 0 < (∑ i : Fin n, a i * x i) - b then (1 : ℝ) else 0) =
        gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x := by
    classical
    by_cases hs : (∑ i : Fin n, a i * x i) > b
    · have : 0 < (∑ i : Fin n, a i * x i) - b := by linarith
      simp [gaussianIndicator, setIndicator', hs, this]
    · have : ¬ 0 < (∑ i : Fin n, a i * x i) - b := by
        have : (∑ i : Fin n, a i * x i) - b ≤ 0 := by linarith [le_of_not_gt hs]
        exact not_lt_of_ge this
      simp [gaussianIndicator, setIndicator', hs, this]
  rw [hrewrite] at this
  exact this

lemma tendsto_integral_abs_halfspaceApprox_sub_indicator_strict (a : Fin n → ℝ) (b : ℝ) :
    Tendsto
        (fun k : ℕ =>
          ∫ x : Rn(n),
            |halfspaceApprox (n := n) a b k x -
                gaussianIndicator (n := n) {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} x|
            ∂gaussianPi n)
        atTop (nhds (0 : ℝ)) := by
  classical
  let μ : Measure (Rn(n)) := gaussianPi n
  let H : Set (Rn(n)) := {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}
  have hmeasF : ∀ k : ℕ, AEStronglyMeasurable
      (fun x : Rn(n) => |halfspaceApprox (n := n) a b k x - gaussianIndicator (n := n) H x|) μ := by
    intro k
    have hmeas1 : Measurable (halfspaceApprox (n := n) a b k) :=
      halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)
    have hmeas2 : Measurable (gaussianIndicator (n := n) H) := by
      -- indicators are measurable when the set is measurable
      have hHmeas : MeasurableSet H := by
        -- `{x | sum > b}` is open hence measurable
        have hcont : Continuous fun x : Rn(n) => (∑ i : Fin n, a i * x i) := by
          classical
          simpa using
            (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
              (fun i _ => (continuous_const.mul (continuous_apply i))))
        have : MeasurableSet {x : Rn(n) | (∑ i : Fin n, a i * x i) > b} :=
          (isOpen_lt continuous_const hcont).measurableSet
        simpa [H] using this
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hHmeas measurable_const measurable_const
    exact ((hmeas1.sub hmeas2).abs).aestronglyMeasurable
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        ∀ᵐ x ∂μ,
          |halfspaceApprox (n := n) a b k x -
              gaussianIndicator (n := n) H x| ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall ?_
    intro k
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
    have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
    exact abs_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) H x ⟨hx0, hx1⟩
  have hbound_int : Integrable (fun _x : Rn(n) => (1 : ℝ)) μ := by simp [μ]
  have hlim :
      ∀ᵐ x : Rn(n) ∂μ,
        Tendsto
            (fun k : ℕ =>
              |halfspaceApprox (n := n) a b k x -
                  gaussianIndicator (n := n) H x|)
            atTop (nhds (0 : ℝ)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have ht : Tendsto (fun k : ℕ => halfspaceApprox (n := n) a b k x) atTop
        (nhds (gaussianIndicator (n := n) H x)) :=
      tendsto_halfspaceApprox_pointwise_indicator_strict (n := n) (a := a) (b := b) x
    -- Apply continuity of `fun y => |y - c|`.
    have hcont : Continuous fun y : ℝ => |y - gaussianIndicator (n := n) H x| := by
      exact continuous_abs.comp (continuous_id.sub continuous_const)
    have habs := (hcont.tendsto _).comp ht
    change Tendsto (fun k => |halfspaceApprox a b k x - gaussianIndicator H x|)
      atTop (nhds |gaussianIndicator H x - gaussianIndicator H x|) at habs
    rw [sub_self, abs_zero] at habs
    exact habs
  -- Dominated convergence.
  have htend :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (bound := fun _x : Rn(n) => (1 : ℝ))
      (F := fun k x =>
        |halfspaceApprox (n := n) a b k x -
            gaussianIndicator (n := n) H x|)
      (f := fun _x : Rn(n) => (0 : ℝ))
      (hF_meas := Filter.Eventually.of_forall hmeasF)
      (h_bound := by simpa only [Real.norm_eq_abs, abs_abs] using hbound)
      (bound_integrable := hbound_int)
      (h_lim := by
        -- pointwise: the integrand tends to 0
        simpa using hlim)
  simpa only [integral_zero] using htend

lemma tendsto_gaussianMeasure'_symmDiff_halfspaceApproxSet_halfspace_strict
    (a : Fin n → ℝ) (b : ℝ) :
    Tendsto
        (fun k : ℕ =>
          gaussianMeasure' n
            (symmDiff (halfspaceApproxSet (n := n) a b k)
              {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}))
        atTop (nhds (0 : ℝ)) := by
  classical
  let H : Set (Rn(n)) := {x | (∑ i : Fin n, a i * x i) > b}
  have hH : MeasurableSet H := by
    apply IsOpen.measurableSet
    apply isOpen_lt continuous_const
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  let v (k : ℕ) := halfspaceApprox (n := n) a b k
  let g (k : ℕ) (x : Rn(n)) := v k x - gaussianIndicator (n := n) H x
  have hbound (k : ℕ) (x : Rn(n)) : |g k x| ≤ 1 :=
    abs_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) H x
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x)
  have hmeas : Measurable (gaussianIndicator (n := n) H) := by
    unfold gaussianIndicator setIndicator'
    exact Measurable.ite hH measurable_const measurable_const
  have hint (k : ℕ) : Integrable (fun x => |g k x|) (gaussianPi n) := by
    apply ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const
    · exact ((halfspaceApprox_measurable a b k).sub hmeas).abs.aestronglyMeasurable
    · simpa only [abs_abs] using Filter.Eventually.of_forall (hbound k)
  have hsq_le (k : ℕ) :
      (∫ x, (g k x) ^ 2 ∂gaussianPi n) ≤ ∫ x, |g k x| ∂gaussianPi n := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      (hint k) (Filter.Eventually.of_forall (fun x => ?_))
    change (g k x) ^ 2 ≤ |g k x|
    rw [← sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (g k x)) (sub_nonneg.mpr (hbound k x))]
  have h₀ :
      Tendsto (fun k => 4 * ∫ x, |g k x| ∂gaussianPi n) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_integral_abs_halfspaceApprox_sub_indicator_strict a b)
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => ?_))
    (Filter.Eventually.of_forall (fun k => ?_)) h₀
  · exact ENNReal.toReal_nonneg
  · have h := GaussianThreshold.gaussianMeasure'_symmDiff_thresholdSet_le_four_mul_integral_sq_sub_gaussianIndicator
      (n := n) (A := H) (v := v k) hH (halfspaceApprox_measurable a b k)
      (halfspaceApprox_range_Icc a b k)
    exact h.trans (mul_le_mul_of_nonneg_left (hsq_le k) (by norm_num))

end BV

end

end Gaussian
