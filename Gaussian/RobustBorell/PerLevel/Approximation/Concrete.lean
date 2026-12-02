import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import Gaussian.Perimeter.Approximation.Superlevel
import Gaussian.Perimeter.Boundary.FunctionalLimit
import Gaussian.RobustBorell.PerLevel.Approximation.BoundaryLimit
import Gaussian.RobustBorell.PerLevel.SmoothThreshold

/-!
# Concrete strict-superlevel set approximants for the Section 6 GMT/Poincare limit step

This file provides the *non-wrapper* approximation facts needed to instantiate the abstract
limit lemma `BV.setLevelPoincareGMT_limit_step` with the concrete strict superlevel
approximants built from the strict one-sided smooth step.

Key point: from the `L¹(γ)` convergence of the smooth-step function approximation to the strict
indicator `1_{t < u}`, we build an actual *set* approximation

`Aseq k := {x | superlevelApprox u t k x ≥ 1/2}`

and prove `γ(Aseq k △ {u > t}) → 0`.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

/-- Concrete set approximant associated to `superlevelApprox`. -/
def superlevelApproxSet (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) : Set (Rn(n)) :=
  {x : Rn(n) | (superlevelApprox (n := n) u t k x) ≥ (1 / 2 : ℝ)}

lemma measurableSet_superlevelApproxSet (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u) :
    MeasurableSet (superlevelApproxSet (n := n) u t k) := by
  have hmeas : Measurable (superlevelApprox (n := n) u t k) :=
    superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth
  -- `{x | approx x ≥ 1/2} = approx ⁻¹' Ici (1/2)`.
  have hIci : MeasurableSet (Set.Ici (1 / 2 : ℝ)) := isClosed_Ici.measurableSet
  simpa [superlevelApproxSet, Set.preimage, Set.Ici] using hIci.preimage hmeas

lemma gaussianIndicator_superlevelApproxSet_le_one
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) (x : Rn(n)) :
    gaussianIndicator (n := n) (superlevelApproxSet (n := n) u t k) x ≤ 1 := by
  by_cases hx : x ∈ superlevelApproxSet (n := n) u t k
  · simp only [gaussianIndicator, setIndicator', hx, ↓reduceIte, le_refl]
  · simp only [gaussianIndicator, setIndicator', hx, ↓reduceIte, zero_le_one]

/--
Pointwise comparison: misclassification by thresholding the smooth-step approximation forces
at least a `1/2` pointwise error against the target strict indicator.

This yields the useful bound
`|1_{Aseq k}(x) - 1_A(x)| ≤ 2 * |approx(x) - 1_A(x)|`.
-/
lemma abs_gaussianIndicator_sub_le_two_mul_abs_superlevelApprox_sub_indicator
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) (x : Rn(n)) :
    |gaussianIndicator (n := n) (superlevelApproxSet (n := n) u t k) x -
        gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| ≤
      2 *
        |superlevelApprox (n := n) u t k x -
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| := by
  classical
  -- Denote the smooth-step value at `x` by `y ∈ [0,1]`.
  set y : ℝ := superlevelApprox (n := n) u t k x
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [y] using superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x
  have hy0 : 0 ≤ y := hyIcc.1
  have hy1 : y ≤ 1 := hyIcc.2
  -- Split on target membership.
  by_cases hA : x ∈ superlevelSet (n := n) u t
  · -- Target indicator is `1`.
    have hA1 : gaussianIndicator (n := n) (superlevelSet (n := n) u t) x = 1 := by
      simp only [gaussianIndicator, setIndicator', hA, ↓reduceIte]
    by_cases hAseq : x ∈ superlevelApproxSet (n := n) u t k
    · -- Both indicators are `1`, LHS = 0.
      have hseq1 : gaussianIndicator (n := n) (superlevelApproxSet (n := n) u t k) x = 1 := by
        simp only [gaussianIndicator, setIndicator', hAseq, ↓reduceIte]
      simp only [hseq1, hA1, sub_self, abs_zero, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left,
        abs_nonneg]
    · -- Misclassification: `y < 1/2`, so `|y-1| >= 1/2`.
      have hseq0 : gaussianIndicator (n := n) (superlevelApproxSet (n := n) u t k) x = 0 := by
        simp only [gaussianIndicator, setIndicator', hAseq, ↓reduceIte]
      have hylt : y < (1 / 2 : ℝ) := by
        have : ¬ y ≥ (1 / 2 : ℝ) := by
          simpa [superlevelApproxSet, y] using hAseq
        exact lt_of_not_ge this
      have hdiff : (1 / 2 : ℝ) ≤ |y - 1| := by
        have : (1 / 2 : ℝ) ≤ 1 - y := by linarith
        have habs : |y - 1| = 1 - y := by
          have : y - 1 ≤ 0 := by linarith [hy1]
          simp only [abs_of_nonpos this, neg_sub]
        simpa [habs] using this
      have : (1 : ℝ) ≤ 2 * |y - 1| := by nlinarith [hdiff]
      simpa [hseq0, hA1, y, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, abs_sub_comm] using this
  · -- Target indicator is `0`.
    have hA0 : gaussianIndicator (n := n) (superlevelSet (n := n) u t) x = 0 := by
      simp only [gaussianIndicator, setIndicator', hA, ↓reduceIte]
    by_cases hAseq : x ∈ superlevelApproxSet (n := n) u t k
    · -- Misclassification: `y >= 1/2`, so `|y-0| >= 1/2`.
      have hseq1 : gaussianIndicator (n := n) (superlevelApproxSet (n := n) u t k) x = 1 := by
        simp only [gaussianIndicator, setIndicator', hAseq, ↓reduceIte]
      have hyge : (1 / 2 : ℝ) ≤ y := by
        simpa [superlevelApproxSet, y] using hAseq
      have hdiff : (1 / 2 : ℝ) ≤ |y - 0| := by
        simpa [abs_of_nonneg hy0] using hyge
      have : (1 : ℝ) ≤ 2 * |y - 0| := by nlinarith [hdiff]
      simpa [hseq1, hA0, y] using this
    · -- Both indicators are `0`, LHS = 0.
      have hseq0 : gaussianIndicator (n := n) (superlevelApproxSet (n := n) u t k) x = 0 := by
        simp only [gaussianIndicator, setIndicator', hAseq, ↓reduceIte]
      simp only [hseq0, hA0, sub_self, abs_zero, sub_zero, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left, abs_nonneg]

lemma gaussianMeasure'_symmDiff_le_two_mul_integral_abs_superlevelApprox_sub_indicator
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u) :
    gaussianMeasure' n
        (symmDiff (superlevelApproxSet (n := n) u t k) (superlevelSet (n := n) u t)) ≤
      2 *
        (∫ x : Rn(n),
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x|
          ∂gaussianPi n) := by
  classical
  -- Use `γ(A △ B) = ∫ 1_{A △ B}` and the pointwise `2*|approx-1_A|` bound.
  let Aseq : Set (Rn(n)) := superlevelApproxSet (n := n) u t k
  let A : Set (Rn(n)) := superlevelSet (n := n) u t
  have hAseq_meas : MeasurableSet Aseq := measurableSet_superlevelApproxSet (n := n) (u := u) (t := t) (k := k) hu_smooth
  have hu_meas : Measurable u := hu_smooth.continuous.measurable
  have hA_meas : MeasurableSet A := measurableSet_superlevelSet (n := n) hu_meas t
  have hsymm_meas : MeasurableSet (symmDiff Aseq A) := hAseq_meas.symmDiff hA_meas
  have hrepr :
      gaussianMeasure' n (symmDiff Aseq A) =
        ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff Aseq A) x ∂gaussianPi n := by
    simpa [gaussianMeasure', gaussianIndicator, setIndicator', Set.indicator, gaussianPi,
      MeasureTheory.Measure.real, hsymm_meas] using
      (MeasureTheory.integral_indicator_one (μ := gaussianPi n) (s := symmDiff Aseq A) hsymm_meas).symm
  have hind :
      (fun x : Rn(n) =>
          gaussianIndicator (n := n) (symmDiff Aseq A) x) =
        fun x : Rn(n) =>
          |gaussianIndicator (n := n) Aseq x - gaussianIndicator (n := n) A x| := by
    funext x
    -- For `0/1` indicators, `|1_A-1_B| = 1_{A △ B}`.
    classical
    by_cases hxAseq : x ∈ Aseq <;> by_cases hxA : x ∈ A
    · simp [gaussianIndicator, setIndicator', symmDiff, hxAseq, hxA]
    · simp [gaussianIndicator, setIndicator', symmDiff, hxAseq, hxA]
    · simp [gaussianIndicator, setIndicator', symmDiff, hxAseq, hxA]
    · simp [gaussianIndicator, setIndicator', symmDiff, hxAseq, hxA]
  have hpoint :
      (fun x : Rn(n) =>
          gaussianIndicator (n := n) (symmDiff Aseq A) x) ≤ᵐ[gaussianPi n]
        fun x : Rn(n) =>
          2 *
            |superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) A x| := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have h :=
      abs_gaussianIndicator_sub_le_two_mul_abs_superlevelApprox_sub_indicator
        (n := n) (u := u) (t := t) (k := k) (x := x)
    -- Rewrite the LHS using the `|ind - ind|` representation.
    simpa [hind] using h
  have hInt :
      MeasureTheory.Integrable
        (fun x : Rn(n) =>
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x|)
        (gaussianPi n) := by
    -- Bounded by `1`.
    have hIntDiff :
        MeasureTheory.Integrable
          (fun x : Rn(n) =>
            superlevelApprox (n := n) u t k x - gaussianIndicator (n := n) A x)
          (gaussianPi n) := by
      refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n)
        (g := fun x : Rn(n) =>
          superlevelApprox (n := n) u t k x - gaussianIndicator (n := n) A x) (C := (1 : ℝ)) ?_ ?_
      · have hmeas :
            Measurable fun x : Rn(n) =>
              superlevelApprox (n := n) u t k x - gaussianIndicator (n := n) A x := by
          refine (superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth).sub ?_
          -- measurability of the indicator
          classical
          unfold gaussianIndicator setIndicator'
          exact Measurable.ite hA_meas measurable_const measurable_const
        exact hmeas.aestronglyMeasurable
      · refine Filter.Eventually.of_forall ?_
        intro x
        -- both terms are in `[0,1]`
        have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
          (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
        have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
          (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
        exact abs_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) A x ⟨hx0, hx1⟩
    exact hIntDiff.abs
  have hmono :
      ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff Aseq A) x ∂gaussianPi n ≤
        ∫ x : Rn(n), 2 *
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x| ∂gaussianPi n :=
    by
      have hInt' :
          MeasureTheory.Integrable
            (fun x : Rn(n) => gaussianIndicator (n := n) (symmDiff Aseq A) x) (gaussianPi n) := by
        -- bounded by `1`
        refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n)
          (g := fun x : Rn(n) => gaussianIndicator (n := n) (symmDiff Aseq A) x) (C := (1 : ℝ)) ?_ ?_
        · classical
          unfold gaussianIndicator setIndicator'
          have hmeas : Measurable fun x : Rn(n) => if x ∈ symmDiff Aseq A then (1 : ℝ) else 0 :=
            Measurable.ite hsymm_meas measurable_const measurable_const
          exact hmeas.aestronglyMeasurable
        · refine Filter.Eventually.of_forall ?_
          intro x
          have : |gaussianIndicator (n := n) (symmDiff Aseq A) x| ≤ 1 := by
            by_cases hx : x ∈ symmDiff Aseq A <;> simp [gaussianIndicator, setIndicator', hx]
          simpa [Real.norm_eq_abs] using this
      exact
        MeasureTheory.integral_mono_ae (μ := gaussianPi n) hInt' (hInt.const_mul 2) hpoint
  -- Finish by rewriting the LHS as `gaussianMeasure'`.
  have hmul :
      (∫ x : Rn(n), 2 *
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x| ∂gaussianPi n) =
        2 * (∫ x : Rn(n),
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x| ∂gaussianPi n) := by
    simpa using
      (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := (2 : ℝ))
        (f := fun x : Rn(n) =>
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x|))
  calc
    gaussianMeasure' n (symmDiff Aseq A)
        = ∫ x : Rn(n), gaussianIndicator (n := n) (symmDiff Aseq A) x ∂gaussianPi n := by
            simp only [hrepr]
    _ ≤ ∫ x : Rn(n), 2 *
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x| ∂gaussianPi n := hmono
    _ = 2 * (∫ x : Rn(n),
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) A x| ∂gaussianPi n) := hmul

theorem tendsto_gaussianMeasure'_symmDiff_superlevelApproxSet_superlevelSet
    (u : Rn(n) → ℝ) (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u) :
    Tendsto
        (fun k : ℕ =>
          gaussianMeasure' n
            (symmDiff (superlevelApproxSet (n := n) u t k) (superlevelSet (n := n) u t)))
        atTop (nhds (0 : ℝ)) := by
  have htend :=
    tendsto_integral_sq_superlevelApprox_sub_indicator (n := n) (u := u) (t := t) hu_smooth
  refine squeeze_zero'
    (Filter.Eventually.of_forall (fun k => by
      have : 0 ≤ gaussianMeasure' n
          (symmDiff (superlevelApproxSet (n := n) u t k) (superlevelSet (n := n) u t)) := by
        simp [gaussianMeasure']
      exact this))
    (Filter.Eventually.of_forall (fun k => by
      -- Paper-faithful `L²` control: symmDiff is dominated by squared error against the strict indicator.
      have hu_meas : Measurable u := hu_smooth.continuous.measurable
      have hA_meas : MeasurableSet (superlevelSet (n := n) u t) :=
        measurableSet_superlevelSet (n := n) hu_meas t
      have hv_meas : Measurable (superlevelApprox (n := n) u t k) :=
        superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth
      have hv01 : ∀ x, superlevelApprox (n := n) u t k x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x
        simpa using superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x
      -- Apply the threshold-vs-indicator lemma at level `1/2`.
      have hbound :=
        GaussianThreshold.gaussianMeasure'_symmDiff_thresholdSet_le_four_mul_integral_sq_sub_gaussianIndicator
          (n := n) (A := superlevelSet (n := n) u t) (v := superlevelApprox (n := n) u t k)
          (hA := hA_meas) (hv := hv_meas) (hv01 := hv01)
      -- Rewrite `thresholdSet` as `superlevelApproxSet`.
      simpa [BV.superlevelApproxSet, GaussianThreshold.thresholdSet, ge_iff_le, mul_assoc] using hbound))
    (by
      -- RHS tends to `0` since the integral tends to `0`.
      simpa [mul_comm, mul_left_comm, mul_assoc] using (htend.const_mul (4 : ℝ)))

theorem tendsto_gaussianBoundaryFunctional_superlevelApproxSet
    (u : Rn(n) → ℝ) (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (F : GaussianTestField n) :
    Tendsto
        (fun k : ℕ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelApproxSet (n := n) u t k)
            (F := (F : Rn(n) → Rn(n))))
        atTop
        (nhds (gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := (F : Rn(n) → Rn(n))))) := by
  -- Use the set-level boundary-functional limit lemma, driven by symmDiff convergence.
  have hu_meas : Measurable u := hu_smooth.continuous.measurable
  have hA_meas : MeasurableSet (superlevelSet (n := n) u t) :=
    measurableSet_superlevelSet (n := n) hu_meas t
  have hAseq_meas : ∀ k : ℕ, MeasurableSet (superlevelApproxSet (n := n) u t k) := by
    intro k
    exact measurableSet_superlevelApproxSet (n := n) (u := u) (t := t) (k := k) hu_smooth
  refine tendsto_gaussianBoundaryFunctional_of_tendsto_gaussianMeasure'_symmDiff (n := n)
    (A := superlevelSet (n := n) u t) (hA := hA_meas)
    (Aseq := fun k : ℕ => superlevelApproxSet (n := n) u t k) (hAseq := hAseq_meas)
    (F := F) ?_
  exact tendsto_gaussianMeasure'_symmDiff_superlevelApproxSet_superlevelSet
    (n := n) (u := u) (t := t) hu_smooth

end BV

end

end Gaussian
