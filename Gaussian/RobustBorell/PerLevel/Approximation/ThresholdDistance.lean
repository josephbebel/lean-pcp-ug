import Gaussian.RobustBorell.PerLevel.SmoothThreshold

/-!
# Threshold sets: symmDiff is controlled by L2 distance

Important correction (paper-aligned):
for general `[0,1]`-valued `v,w`, it is false that
`γ({v ≥ 1/2} △ {w ≥ 1/2})` is controlled by `∫ (v-w)^2` (take `v=0.51`, `w=0.49`).

What we actually use in the GMT/per-level pipeline is the one-sided variant:
if `v : ℝⁿ → [0,1]` is close in `L²(γ)` to an indicator `1_A`, then the threshold set
`{v ≥ 1/2}` is close to `A` in symmetric difference.

This file adds one nontrivial algebraic lemma on top of the proved `SetLevelPoincareSmoothThreshold`
API: a clean way to split the `L²` error `v - 1_A` into `(v-w) + (w-1_A)` without introducing
coarse fallbacks.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

noncomputable section

namespace BV

/--
Error splitting for threshold extraction.

This is the exact algebraic step used in the approximant-level inequality:
if `v` is the main approximant and `w` is an auxiliary approximant close to `1_A`, then
`‖v-1_A‖₂² ≤ 2‖v-w‖₂² + 2‖w-1_A‖₂²`, hence the symmDiff bound for `{v≥1/2}` against `A`
can be reduced to controlling `‖v-w‖₂²` and `‖w-1_A‖₂²` separately.
-/
theorem gaussianMeasure'_symmDiff_thresholdSet_le_eight_mul_integral_sq_split
    (A : Set (Rn(n))) (v w : Rn(n) → ℝ)
    (hA : MeasurableSet A) (hv : Measurable v) (hw : Measurable w)
    (hv01 : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1)
    (hw01 : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) :
    gaussianMeasure' n (symmDiff (GaussianThreshold.thresholdSet (n := n) v) A) ≤
      8 * (∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) +
        8 * (∫ x : Rn(n), (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) := by
  -- Start from the proved threshold-extraction lemma against an indicator.
  have hthr :
      gaussianMeasure' n (symmDiff (GaussianThreshold.thresholdSet (n := n) v) A) ≤
        4 * (∫ x : Rn(n), (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) :=
    GaussianThreshold.gaussianMeasure'_symmDiff_thresholdSet_le_four_mul_integral_sq_sub_gaussianIndicator
      (n := n) (A := A) (v := v) hA hv hv01
  -- Split `v - 1_A = (v-w) + (w-1_A)` pointwise and bound the square by `2` times the sum of squares.
  have hsplit :
      (∫ x : Rn(n), (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) ≤
        2 * (∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) +
          2 * (∫ x : Rn(n), (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) := by
    -- Use `((a+b)^2 ≤ 2a^2 + 2b^2)` pointwise, then integrate.
    have hpoint :
        (fun x : Rn(n) => (v x - gaussianIndicator (n := n) A x) ^ 2) ≤ᵐ[gaussianPi n]
          fun x : Rn(n) => 2 * (v x - w x) ^ 2 + 2 * (w x - gaussianIndicator (n := n) A x) ^ 2 := by
      refine Filter.Eventually.of_forall ?_
      intro x
      -- Let `a = v-w`, `b = w-1_A`, then `a+b = v-1_A`.
      set a : ℝ := v x - w x
      set b : ℝ := w x - gaussianIndicator (n := n) A x
      have hab : v x - gaussianIndicator (n := n) A x = a + b := by
        -- pure algebra; avoid `simp` loops by `ring`.
        simp [a, b]
      -- `0 ≤ (a-b)^2 = 2a^2 + 2b^2 - (a+b)^2`.
      have : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        have hnonneg : 0 ≤ (a - b) ^ 2 := sq_nonneg _
        have hid : 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 := by ring
        have : 0 ≤ 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 := by simpa [hid] using hnonneg
        linarith
      -- rewrite back
      -- First replace `(a+b)` by `v-1_A`, then expand `a` and `b`.
      have : (v x - gaussianIndicator (n := n) A x) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        simpa [hab] using this
      -- Unfold `a,b` without touching `gaussianIndicator`.
      simpa [a, b] using this
    -- Integrate the AE inequality.
    have hInt1 : Integrable (fun x : Rn(n) => (v x - w x) ^ 2) (gaussianPi n) := by
      -- bounded by 1, since `v,w ∈ [0,1]`.
      have hbound : (fun x : Rn(n) => ‖(v x - w x) ^ 2‖) ≤ᵐ[gaussianPi n] fun _x => ‖(1 : ℝ)‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have hv0 : 0 ≤ v x := (hv01 x).1
        have hv1 : v x ≤ 1 := (hv01 x).2
        have hw0 : 0 ≤ w x := (hw01 x).1
        have hw1 : w x ≤ 1 := (hw01 x).2
        have hle : v x - w x ≤ 1 := by linarith
        have hge : (-1 : ℝ) ≤ v x - w x := by linarith
        have habs : |v x - w x| ≤ 1 := abs_le.2 ⟨hge, hle⟩
        have : (v x - w x) ^ 2 ≤ 1 := by
          -- From `|d| ≤ 1`, deduce `d^2 ≤ 1`.
          have habs0 : 0 ≤ |v x - w x| := abs_nonneg _
          have hmul : |v x - w x| * |v x - w x| ≤ (1 : ℝ) * 1 :=
            mul_le_mul habs habs habs0 (by norm_num)
          -- `|d|*|d| = |d|^2 = d^2`.
          have : (v x - w x) ^ 2 ≤ 1 := by
            simpa [pow_two, sq_abs] using hmul
          exact this
        have hnonneg : 0 ≤ (v x - w x) ^ 2 := sq_nonneg _
        have : ‖(v x - w x) ^ 2‖ ≤ ‖(1 : ℝ)‖ := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using this
        exact this
      have hmeas : AEStronglyMeasurable (fun x : Rn(n) => (v x - w x) ^ 2) (gaussianPi n) :=
        ((hv.sub hw).pow_const 2).aestronglyMeasurable
      have hconst : Integrable (fun _x : Rn(n) => (1 : ℝ)) (gaussianPi n) := by
        simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]
      exact MeasureTheory.Integrable.mono (μ := gaussianPi n) hconst hmeas hbound
    have hInt2 :
        Integrable (fun x : Rn(n) => (w x - gaussianIndicator (n := n) A x) ^ 2) (gaussianPi n) := by
      -- bounded by 1 since `w ∈ [0,1]` and indicator is `0/1`.
      have hind : Measurable (gaussianIndicator (n := n) A) := by
        classical
        unfold gaussianIndicator setIndicator'
        exact Measurable.ite hA measurable_const measurable_const
      have hmeas : AEStronglyMeasurable (fun x : Rn(n) => (w x - gaussianIndicator (n := n) A x) ^ 2)
          (gaussianPi n) := ((hw.sub hind).pow_const 2).aestronglyMeasurable
      have hbound : (fun x : Rn(n) => ‖(w x - gaussianIndicator (n := n) A x) ^ 2‖) ≤ᵐ[gaussianPi n]
          fun _x => ‖(1 : ℝ)‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have hsq :
            (w x - gaussianIndicator (n := n) A x) ^ 2 ≤ 1 :=
          sq_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) A x ⟨(hw01 x).1, (hw01 x).2⟩
        have hnonneg : 0 ≤ (w x - gaussianIndicator (n := n) A x) ^ 2 := sq_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
      have hconst : Integrable (fun _x : Rn(n) => (1 : ℝ)) (gaussianPi n) := by
        simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]
      exact MeasureTheory.Integrable.mono (μ := gaussianPi n) hconst hmeas hbound
    have hInt_lhs :
        Integrable (fun x : Rn(n) => (v x - gaussianIndicator (n := n) A x) ^ 2) (gaussianPi n) := by
      -- bounded by 1 since `v ∈ [0,1]` and indicator is `0/1`.
      have hind : Measurable (gaussianIndicator (n := n) A) := by
        classical
        unfold gaussianIndicator setIndicator'
        exact Measurable.ite hA measurable_const measurable_const
      have hmeas : AEStronglyMeasurable (fun x : Rn(n) => (v x - gaussianIndicator (n := n) A x) ^ 2)
          (gaussianPi n) := ((hv.sub hind).pow_const 2).aestronglyMeasurable
      have hbound : (fun x : Rn(n) => ‖(v x - gaussianIndicator (n := n) A x) ^ 2‖) ≤ᵐ[gaussianPi n]
          fun _x => ‖(1 : ℝ)‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have hsq :
            (v x - gaussianIndicator (n := n) A x) ^ 2 ≤ 1 :=
          sq_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) A x ⟨(hv01 x).1, (hv01 x).2⟩
        have hnonneg : 0 ≤ (v x - gaussianIndicator (n := n) A x) ^ 2 := sq_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
      have hconst : Integrable (fun _x : Rn(n) => (1 : ℝ)) (gaussianPi n) := by
        simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]
      exact MeasureTheory.Integrable.mono (μ := gaussianPi n) hconst hmeas hbound
    -- Now integrate the pointwise inequality.
    have hInt_rhs :
        Integrable (fun x : Rn(n) => 2 * (v x - w x) ^ 2 + 2 * (w x - gaussianIndicator (n := n) A x) ^ 2)
          (gaussianPi n) := by
      exact (hInt1.const_mul 2).add (hInt2.const_mul 2)
    have hmono :=
      MeasureTheory.integral_mono_ae (μ := gaussianPi n) hInt_lhs hInt_rhs hpoint
    -- Pull out the constants.
    have hmul1 :
        (∫ x : Rn(n), 2 * (v x - w x) ^ 2 ∂gaussianPi n) =
          2 * (∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) := by
      simpa using
        (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := (2 : ℝ))
          (f := fun x : Rn(n) => (v x - w x) ^ 2))
    have hmul2 :
        (∫ x : Rn(n), 2 * (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) =
          2 * (∫ x : Rn(n), (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) := by
      simpa using
        (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := (2 : ℝ))
          (f := fun x : Rn(n) => (w x - gaussianIndicator (n := n) A x) ^ 2))
    -- finish
    calc
      (∫ x : Rn(n), (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) ≤
          ∫ x : Rn(n), 2 * (v x - w x) ^ 2 + 2 * (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n := hmono
      _ = (∫ x : Rn(n), 2 * (v x - w x) ^ 2 ∂gaussianPi n) +
            ∫ x : Rn(n), 2 * (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n := by
          -- integral of sum
          exact (MeasureTheory.integral_add (hInt1.const_mul 2) (hInt2.const_mul 2))
      _ = 2 * (∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) +
            2 * (∫ x : Rn(n), (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) := by
          simp [hmul1, hmul2]
  -- Combine `hthr` and `hsplit`.
  calc
    gaussianMeasure' n (symmDiff (GaussianThreshold.thresholdSet (n := n) v) A) ≤
        4 * (∫ x : Rn(n), (v x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) := hthr
    _ ≤ 4 * (2 * (∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) +
          2 * (∫ x : Rn(n), (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n)) := by
        have hnonneg : 0 ≤ (4 : ℝ) := by norm_num
        exact mul_le_mul_of_nonneg_left hsplit hnonneg
    _ = 8 * (∫ x : Rn(n), (v x - w x) ^ 2 ∂gaussianPi n) +
          8 * (∫ x : Rn(n), (w x - gaussianIndicator (n := n) A x) ^ 2 ∂gaussianPi n) := by
        ring

end BV

end

end Gaussian
