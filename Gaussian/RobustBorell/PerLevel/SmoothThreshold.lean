import Gaussian.Measure.Basic
import Gaussian.NoiseStability.BorellDefs
import Gaussian.NoiseStability.Indicator

/-!
# Smooth threshold sets vs indicator sets (correct L² control)

This file contains a small but genuinely useful analytic lemma for the Section 6 GMT pipeline.

Important: for general `[0,1]`-valued `v,w`, it is **false** that
`μ({v ≥ 1/2} △ {w ≥ 1/2})` is controlled by `∫ (v-w)^2`. (Take `v=0.51`, `w=0.49`.)

What *is* true and what we use is the one-sided variant:
if `v : Rⁿ → [0,1]` is close in `L²(γ)` to an **indicator** `1_A`, then the threshold set
`{v ≥ 1/2}` is close in symmetric difference to `A`.

This is the correct “threshold extraction” step for smooth approximations of indicator functions.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

noncomputable section

namespace GaussianThreshold

/-- `1/2`-threshold set of a real function. -/
def thresholdSet (v : Rn(n) → ℝ) : Set (Rn(n)) :=
  {x : Rn(n) | (1 / 2 : ℝ) ≤ v x}

lemma measurableSet_thresholdSet (v : Rn(n) → ℝ) (hv : Measurable v) :
    MeasurableSet (thresholdSet (n := n) v) := by
  -- `{x | 1/2 ≤ v x} = v ⁻¹' Ici (1/2)`.
  simpa [thresholdSet, Set.preimage, Set.Ici] using (isClosed_Ici.measurableSet.preimage hv)

/-!
## Pointwise bound: symmDiff of threshold vs indicator

If `v(x) ∈ [0,1]`, then disagreement between `1_{v≥1/2}` and `1_A` forces
`|v(x) - 1_A(x)| ≥ 1/2`, hence `1 ≤ 4 * (v-1_A)^2`.
-/

lemma indicator_symmDiff_thresholdSet_indicator_le_four_mul_sq_sub_gaussianIndicator
    (A : Set (Rn(n))) (v : Rn(n) → ℝ) (x : Rn(n))
    :
    (Set.indicator (symmDiff (thresholdSet (n := n) v) A)
        (fun _x : Rn(n) => (1 : ℝ)) x) ≤
      4 * (v x - gaussianIndicator (n := n) A x) ^ 2 := by
  classical
  by_cases hx : x ∈ symmDiff (thresholdSet (n := n) v) A
  · have hthr : x ∈ thresholdSet (n := n) v ∨ x ∉ thresholdSet (n := n) v := em _
    -- On the symmetric difference, exactly one of the two membership predicates holds.
    have hxor :
        (x ∈ thresholdSet (n := n) v ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ thresholdSet (n := n) v) := by
      simpa [symmDiff, Set.mem_sdiff, Set.mem_union] using hx
    have hdist : (1 / 2 : ℝ) ≤ |v x - gaussianIndicator (n := n) A x| := by
      rcases hxor with ⟨hthr_mem, hxA_not⟩ | ⟨hxA_mem, hthr_not⟩
      · -- `threshold(v)` says 1, `A` says 0
        have hvge : (1 / 2 : ℝ) ≤ v x := hthr_mem
        have hAx0 : gaussianIndicator (n := n) A x = 0 := by
          have : x ∉ A := hxA_not
          simp [gaussianIndicator, setIndicator', this]
        have : (1 / 2 : ℝ) ≤ |v x - 0| := by
          simpa [hAx0, abs_of_nonneg (le_trans (by norm_num) hvge)] using hvge
        simpa [hAx0] using this
      · -- `A` says 1, `threshold(v)` says 0
        have hvlt : v x < (1 / 2 : ℝ) := by
          simpa [thresholdSet, not_le] using hthr_not
        have hAx1 : gaussianIndicator (n := n) A x = 1 := by
          simp [gaussianIndicator, setIndicator', hxA_mem]
        have : (1 / 2 : ℝ) ≤ |v x - 1| := by
          have : (1 / 2 : ℝ) ≤ 1 - v x := by linarith
          have habs : |v x - 1| = 1 - v x := by
            have : v x - 1 ≤ 0 := by linarith
            -- `abs_of_nonpos` gives `|v-1| = -(v-1) = 1-v`.
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (abs_of_nonpos this)
          simpa [habs] using this
        simpa [hAx1] using this
    have hsq : (1 : ℝ) ≤ 4 * (v x - gaussianIndicator (n := n) A x) ^ 2 := by
      have hsq' : (1 / 4 : ℝ) ≤ (v x - gaussianIndicator (n := n) A x) ^ 2 := by
        -- `|z| ≥ 1/2` implies `z^2 ≥ 1/4`.
        set z : ℝ := v x - gaussianIndicator (n := n) A x
        have hz0 : 0 ≤ |z| := abs_nonneg z
        have hhalf0 : 0 ≤ (1 / 2 : ℝ) := by norm_num
        have hmul : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ |z| * |z| :=
          mul_le_mul hdist hdist hhalf0 hz0
        -- rewrite to squares, then use `sq_abs : |z|^2 = z^2`.
        have : (1 / 4 : ℝ) ≤ z ^ 2 := by
          have hmul' : (1 / 4 : ℝ) ≤ |z| * |z| := by
            nlinarith [hmul]
          -- `|z|*|z| = |z|^2 = z^2`
          simpa [pow_two, sq_abs] using hmul'
        simpa [z] using this
      nlinarith [hsq']
    simp [Set.indicator_of_mem, hx, hsq]
  · have : 0 ≤ 4 * (v x - gaussianIndicator (n := n) A x) ^ 2 := by
      nlinarith [sq_nonneg (v x - gaussianIndicator (n := n) A x)]
    simp [Set.indicator_of_notMem, hx, this]

lemma gaussianMeasure'_symmDiff_thresholdSet_le_four_mul_integral_sq_sub_gaussianIndicator
    (A : Set (Rn(n))) (v : Rn(n) → ℝ)
    (hA : MeasurableSet A) (hv : Measurable v)
    (hv01 : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1) :
    gaussianMeasure' n (symmDiff (thresholdSet (n := n) v) A) ≤
      4 * ∫ x : Rn(n), (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n := by
  classical
  have hsymm : MeasurableSet (symmDiff (thresholdSet (n := n) v) A) :=
    (measurableSet_thresholdSet (n := n) v hv).symmDiff hA
  have hrepr :
      gaussianMeasure' n (symmDiff (thresholdSet (n := n) v) A) =
        ∫ x : Rn(n),
          (Set.indicator (symmDiff (thresholdSet (n := n) v) A)
            (fun _x : Rn(n) => (1 : ℝ)) x) ∂gaussianPi n := by
    unfold gaussianMeasure' gaussianPi _root_.gaussianPi
    rw [integral_indicator_const (1 : ℝ) hsymm]
    simp [MeasureTheory.Measure.real]
  have hpoint :
      (fun x : Rn(n) =>
          Set.indicator (symmDiff (thresholdSet (n := n) v) A) (fun _x : Rn(n) => (1 : ℝ)) x) ≤ᵐ[
          gaussianPi n]
        (fun x : Rn(n) => 4 * (v x - gaussianIndicator (n := n) A x) ^ 2) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    exact indicator_symmDiff_thresholdSet_indicator_le_four_mul_sq_sub_gaussianIndicator
      (n := n) (A := A) (v := v) (x := x)
  have hInt_rhs :
      Integrable (fun x : Rn(n) => 4 * (v x - gaussianIndicator (n := n) A x) ^ 2) (gaussianPi n) := by
    -- dominated by the constant `4` since `v ∈ [0,1]` and the indicator is `0/1`.
    have hmeas :
        AEStronglyMeasurable (fun x : Rn(n) => 4 * (v x - gaussianIndicator (n := n) A x) ^ 2)
          (gaussianPi n) := by
      have hv' : Measurable v := hv
      have hind : Measurable (gaussianIndicator (n := n) A) := by
        classical
        unfold gaussianIndicator setIndicator'
        exact Measurable.ite hA measurable_const measurable_const
      exact ((measurable_const.mul ((hv'.sub hind).pow_const 2))).aestronglyMeasurable
    have hdom :
        (fun x : Rn(n) => ‖4 * (v x - gaussianIndicator (n := n) A x) ^ 2‖) ≤ᵐ[gaussianPi n]
          (fun _x : Rn(n) => ‖(4 : ℝ)‖) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hsq :
          (v x - gaussianIndicator (n := n) A x) ^ 2 ≤ 1 :=
        sq_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) A x ⟨(hv01 x).1, (hv01 x).2⟩
      have hnonneg : 0 ≤ 4 * (v x - gaussianIndicator (n := n) A x) ^ 2 := by
        nlinarith [sq_nonneg (v x - gaussianIndicator (n := n) A x)]
      have habs : |4 * (v x - gaussianIndicator (n := n) A x) ^ 2| ≤ 4 := by
        have : 4 * (v x - gaussianIndicator (n := n) A x) ^ 2 ≤ 4 := by
          nlinarith [hsq]
        simpa [abs_of_nonneg hnonneg] using this
      simpa [Real.norm_eq_abs] using habs
    have hconst : Integrable (fun _x : Rn(n) => (4 : ℝ)) (gaussianPi n) := by
      simp only [ne_eq, enorm_ne_top, not_false_eq_true, integrable_const_enorm]
    exact MeasureTheory.Integrable.mono (μ := gaussianPi n) hconst hmeas hdom
  have hInt_lhs :
      Integrable
        (fun x : Rn(n) =>
          Set.indicator (symmDiff (thresholdSet (n := n) v) A) (fun _x : Rn(n) => (1 : ℝ)) x)
        (gaussianPi n) := by
    -- bounded by `1`.
    have hmeas :
        AEStronglyMeasurable
          (fun x : Rn(n) =>
            Set.indicator (symmDiff (thresholdSet (n := n) v) A) (fun _x : Rn(n) => (1 : ℝ)) x)
          (gaussianPi n) := (measurable_const.indicator hsymm).aestronglyMeasurable
    have hdom :
        (fun x : Rn(n) =>
            ‖Set.indicator (symmDiff (thresholdSet (n := n) v) A) (fun _x : Rn(n) => (1 : ℝ)) x‖) ≤ᵐ[
            gaussianPi n]
          (fun _x : Rn(n) => ‖(1 : ℝ)‖) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      by_cases hx : x ∈ symmDiff (thresholdSet (n := n) v) A
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    have hconst : Integrable (fun _x : Rn(n) => (1 : ℝ)) (gaussianPi n) := by
      simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]
    exact MeasureTheory.Integrable.mono (μ := gaussianPi n) hconst hmeas hdom
  have hmono :
      ∫ x : Rn(n),
          Set.indicator (symmDiff (thresholdSet (n := n) v) A) (fun _x : Rn(n) => (1 : ℝ)) x ∂
            gaussianPi n ≤
        ∫ x : Rn(n), 4 * (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n :=
    MeasureTheory.integral_mono_ae (μ := gaussianPi n) hInt_lhs hInt_rhs hpoint
  calc
    gaussianMeasure' n (symmDiff (thresholdSet (n := n) v) A)
        = ∫ x : Rn(n),
            Set.indicator (symmDiff (thresholdSet (n := n) v) A) (fun _x : Rn(n) => (1 : ℝ)) x ∂
              gaussianPi n := hrepr
    _ ≤ ∫ x : Rn(n), 4 * (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n := hmono
    _ = 4 * ∫ x : Rn(n), (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n := by
          simpa [mul_assoc] using
            (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := (4 : ℝ))
              (f := fun x : Rn(n) => (v x - gaussianIndicator (n := n) A x) ^ 2))

end GaussianThreshold

end

end Gaussian
