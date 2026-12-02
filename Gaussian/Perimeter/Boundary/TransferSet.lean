import Mathlib.Analysis.Normed.Group.Bounded
import Gaussian.Perimeter.Basic
import Gaussian.NoiseStability.Indicator
import Gaussian.NoiseStability.BorellDefs

/-!
# Boundary functional transfer bounds for sets

This file records an estimate used in the GMT/per-level Poincare limit step:
if a field has bounded Gaussian divergence, then the Gaussian boundary functional is Lipschitz in
the set argument with respect to Gaussian symmetric-difference measure.

For measurable sets `A,B` and any `C¹_c` Gaussian test field `F`,

`|BF(A,F) - BF(B,F)| ≤ (sup |div_γ F|) * γ(A △ B)`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)
local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

lemma exists_bound_norm_gaussianDiv (F : GaussianTestField n) :
    ∃ C : ℝ, ∀ x : Rn(n), ‖gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x‖ ≤ C := by
  have hcont :
      Continuous fun x : Rn(n) => gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x :=
    continuous_gaussianDiv (n := n) F.contDiff
  have hcomp :
      HasCompactSupport fun x : Rn(n) => gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x :=
    hasCompactSupport_gaussianDiv (n := n) F.hasCompactSupport
  simpa using hcont.bounded_above_of_compact_support hcomp

lemma gaussianBoundaryFunctional_eq_integral_setIndicator'_mul_div
    (A : Set (Rn(n))) (F : GaussianTestField n) :
    gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))) =
      ∫ x : Rn(n), setIndicator' (n := n) A x *
        gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x ∂γn := by
  -- `A.indicator (fun _ => 1) = setIndicator' A` pointwise.
  have hind :
      (fun x : Rn(n) => A.indicator (fun _ : Rn(n) => (1 : ℝ)) x) =
        setIndicator' (n := n) A := by
    funext x
    by_cases hx : x ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, setIndicator', hx]
  simp [gaussianBoundaryFunctional, hind]

lemma abs_gaussianBoundaryFunctional_sub_le_gaussianMeasure'_symmDiff_mul
    (A B : Set (Rn(n))) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : GaussianTestField n) (C : ℝ)
    (hC : ∀ x : Rn(n), |gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x| ≤ C) :
    |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))) -
        gaussianBoundaryFunctional (n := n) (A := B) (F := (F : Rn(n) → Rn(n)))| ≤
      C * gaussianMeasure' n (symmDiff A B) := by
  classical
  set divF : Rn(n) → ℝ := fun x => gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x
  set g : Rn(n) → ℝ := fun x =>
    (setIndicator' (n := n) A x - setIndicator' (n := n) B x) * divF x
  have hdiv_int : Integrable divF γn :=
    integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
      (F := (F : Rn(n) → Rn(n))) (hFdiff := F.contDiff) F.hasCompactSupport
  have hg_meas : AEStronglyMeasurable g γn := by
    have hmeas_g : Measurable g := by
      have hdiv_meas : Measurable divF := (continuous_gaussianDiv (n := n) F.contDiff).measurable
      -- `setIndicator'` is measurable for measurable sets.
      have hA_meas : Measurable (setIndicator' (n := n) A) :=
        measurable_const.indicator hA
      have hB_meas : Measurable (setIndicator' (n := n) B) :=
        measurable_const.indicator hB
      exact ((hA_meas.sub hB_meas).mul hdiv_meas)
    exact hmeas_g.aestronglyMeasurable
  have hg_int : Integrable g γn := by
    -- Dominate by the constant `2 * |divF|`.
    have hdom : ∀ᵐ x : Rn(n) ∂γn, ‖g x‖ ≤ ‖(2 : ℝ) * divF x‖ := by
      refine Filter.Eventually.of_forall ?_
      intro x
      -- `|1_A - 1_B| ≤ 1 + 1`.
      have h01 :
          ‖setIndicator' (n := n) A x - setIndicator' (n := n) B x‖ ≤ 2 := by
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
          simp [setIndicator', hxA, hxB]
      calc
        ‖g x‖ = ‖setIndicator' (n := n) A x - setIndicator' (n := n) B x‖ * ‖divF x‖ := by
          simp [g, divF, norm_mul]
        _ ≤ 2 * ‖divF x‖ := by
          gcongr
        _ = ‖(2 : ℝ) * divF x‖ := by simp [norm_mul]
    have h2div_int : Integrable (fun x : Rn(n) => (2 : ℝ) * divF x) γn :=
      hdiv_int.const_mul 2
    exact MeasureTheory.Integrable.mono (μ := γn) h2div_int hg_meas hdom
  have hdiff :
      gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))) -
          gaussianBoundaryFunctional (n := n) (A := B) (F := (F : Rn(n) → Rn(n))) =
        ∫ x : Rn(n), g x ∂γn := by
    have hA_int : Integrable (fun x : Rn(n) => setIndicator' (n := n) A x * divF x) γn := by
      -- `|setIndicator'| ≤ 1`, so dominate by `|divF|`.
      have hmeas : AEStronglyMeasurable (fun x : Rn(n) => setIndicator' (n := n) A x * divF x) γn := by
        have hA_meas : Measurable (setIndicator' (n := n) A) :=
          measurable_const.indicator hA
        have hdiv_meas : Measurable divF := (continuous_gaussianDiv (n := n) F.contDiff).measurable
        exact ((hA_meas.mul hdiv_meas)).aestronglyMeasurable
      have hdom : ∀ᵐ x : Rn(n) ∂γn, ‖setIndicator' (n := n) A x * divF x‖ ≤ ‖divF x‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        by_cases hx : x ∈ A
        · simp [setIndicator', hx]
        · have hnonneg : 0 ≤ |divF x| := abs_nonneg (divF x)
          simp [setIndicator', hx]
      exact MeasureTheory.Integrable.mono (μ := γn) hdiv_int hmeas hdom
    have hB_int : Integrable (fun x : Rn(n) => setIndicator' (n := n) B x * divF x) γn := by
      have hmeas : AEStronglyMeasurable (fun x : Rn(n) => setIndicator' (n := n) B x * divF x) γn := by
        have hB_meas : Measurable (setIndicator' (n := n) B) :=
          measurable_const.indicator hB
        have hdiv_meas : Measurable divF := (continuous_gaussianDiv (n := n) F.contDiff).measurable
        exact ((hB_meas.mul hdiv_meas)).aestronglyMeasurable
      have hdom : ∀ᵐ x : Rn(n) ∂γn, ‖setIndicator' (n := n) B x * divF x‖ ≤ ‖divF x‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        by_cases hx : x ∈ B
        · simp [setIndicator', hx]
        · have hnonneg : 0 ≤ |divF x| := abs_nonneg (divF x)
          simp [setIndicator', hx]
      exact MeasureTheory.Integrable.mono (μ := γn) hdiv_int hmeas hdom
    calc
      gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))) -
          gaussianBoundaryFunctional (n := n) (A := B) (F := (F : Rn(n) → Rn(n)))
          = (∫ x : Rn(n), setIndicator' (n := n) A x * divF x ∂γn) -
              ∫ x : Rn(n), setIndicator' (n := n) B x * divF x ∂γn := by
                simp [gaussianBoundaryFunctional_eq_integral_setIndicator'_mul_div (n := n) (A := A) (F := F),
                  gaussianBoundaryFunctional_eq_integral_setIndicator'_mul_div (n := n) (A := B) (F := F), divF]
      _ = ∫ x : Rn(n),
            (setIndicator' (n := n) A x * divF x - setIndicator' (n := n) B x * divF x) ∂γn := by
              simpa using (MeasureTheory.integral_sub hA_int hB_int).symm
      _ = ∫ x : Rn(n), g x ∂γn := by
            have hfun :
                (fun x : Rn(n) => setIndicator' (n := n) A x * divF x -
                    setIndicator' (n := n) B x * divF x) =
                  fun x : Rn(n) => g x := by
              funext x
              -- `a*b - c*b = (a-c)*b`.
              simp [g, divF]
              ring
            simp [hfun]
  -- `|∫ g| ≤ ∫ |g|` and pointwise `|g| ≤ C * 1_{A △ B}`.
  have hpoint :
      (fun x : Rn(n) => |g x|) ≤ᵐ[γn]
        (fun x : Rn(n) => C * setIndicator' (n := n) (symmDiff A B) x) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have habs_ind :
        |setIndicator' (n := n) A x - setIndicator' (n := n) B x| =
          setIndicator' (n := n) (symmDiff A B) x := by
      simpa [gaussianIndicator] using
        (abs_sub_gaussianIndicator_eq_gaussianIndicator_symmDiff (n := n) A B x)
    have hdiv : |divF x| ≤ C := by simpa [divF] using hC x
    -- now do case split on membership in the symmetric difference
    by_cases hx : x ∈ symmDiff A B
    · -- indicator is 1
      have hind : setIndicator' (n := n) (symmDiff A B) x = 1 := by simp [setIndicator', hx]
      have : |g x| ≤ C := by
        simpa [g, divF, abs_mul, habs_ind, hind] using hdiv
      simpa [hind] using this
    · -- indicator is 0, and `g x = 0`
      have hind : setIndicator' (n := n) (symmDiff A B) x = 0 := by simp [setIndicator', hx]
      have : setIndicator' (n := n) A x = setIndicator' (n := n) B x := by
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
          simp [symmDiff, hxA, hxB] at hx <;>
          simp [setIndicator', hxA, hxB]
      simp [g, this, hind]
  have h_rhs_int :
      Integrable (fun x : Rn(n) => C * setIndicator' (n := n) (symmDiff A B) x) γn := by
    have hind_int : Integrable (setIndicator' (n := n) (symmDiff A B)) γn := by
      have hmeas : Measurable (setIndicator' (n := n) (symmDiff A B)) :=
        measurable_const.indicator (hA.symmDiff hB)
      have hconst : Integrable (fun _ : Rn(n) => (1 : ℝ)) γn := by
        simp
      have hdom : ∀ᵐ x : Rn(n) ∂γn, ‖setIndicator' (n := n) (symmDiff A B) x‖ ≤ ‖(1 : ℝ)‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        by_cases hx : x ∈ symmDiff A B <;> simp [setIndicator', hx]
      exact MeasureTheory.Integrable.mono (μ := γn) hconst hmeas.aestronglyMeasurable hdom
    simpa [mul_assoc] using hind_int.const_mul C
  have habs :
      |∫ x : Rn(n), g x ∂γn| ≤ ∫ x : Rn(n), |g x| ∂γn :=
    MeasureTheory.abs_integral_le_integral_abs (f := g)
  have hmono :
      (∫ x : Rn(n), |g x| ∂γn) ≤ ∫ x : Rn(n), C * setIndicator' (n := n) (symmDiff A B) x ∂γn :=
    MeasureTheory.integral_mono_ae (μ := γn) (hg_int.abs) (h_rhs_int) hpoint
  have hsymm :
      ∫ x : Rn(n), setIndicator' (n := n) (symmDiff A B) x ∂γn =
        gaussianMeasure' n (symmDiff A B) := by
    -- `setIndicator'` is an `if`-indicator, so the integral is the measure.
    simpa [gaussianMeasure', setIndicator', Set.indicator, Measure.real] using
      (MeasureTheory.integral_indicator_one (μ := γn) (s := symmDiff A B) (hA.symmDiff hB))
  calc
    |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))) -
        gaussianBoundaryFunctional (n := n) (A := B) (F := (F : Rn(n) → Rn(n)))|
        = |∫ x : Rn(n), g x ∂γn| := by simp [hdiff]
    _ ≤ ∫ x : Rn(n), |g x| ∂γn := habs
    _ ≤ ∫ x : Rn(n), C * setIndicator' (n := n) (symmDiff A B) x ∂γn := hmono
    _ = C * gaussianMeasure' n (symmDiff A B) := by
          have hmul :
              ∫ x : Rn(n), C * setIndicator' (n := n) (symmDiff A B) x ∂γn =
                C * ∫ x : Rn(n), setIndicator' (n := n) (symmDiff A B) x ∂γn := by
            simpa using (MeasureTheory.integral_const_mul
              (r := C)
              (f := fun x : Rn(n) => setIndicator' (n := n) (symmDiff A B) x)
              (μ := γn))
          rw [hmul, hsymm]
    _ = C * gaussianMeasure' n (symmDiff A B) := rfl

end

end Gaussian
