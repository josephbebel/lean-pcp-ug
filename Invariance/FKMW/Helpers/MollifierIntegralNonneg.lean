import Invariance.FKMW.Sigma.Expressions

/-!
# Nonnegativity of mollifier-kernel constants

The integrals `∫ |D^j mollifierKernel 0|` for `j = 1, 2, 3`, and the constants built from them in
the smoothing error terms, are nonnegative.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

lemma mollifierKernel_deriv_integral_abs_nonneg :
    0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) := by
  exact MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)

lemma mollifierKernel_iteratedDeriv_two_integral_abs_nonneg :
    0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
  exact MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)

lemma mollifierKernel_iteratedDeriv_three_integral_abs_nonneg :
    0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
  exact MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)

lemma mollifierKernel_t1_const_nonneg :
    0 ≤ (130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
  positivity [mollifierKernel_iteratedDeriv_three_integral_abs_nonneg]

lemma mollifierKernel_t23_const_nonneg :
    0 ≤ (3 : ℝ) *
        (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
          (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) := by
  positivity [mollifierKernel_deriv_integral_abs_nonneg,
    mollifierKernel_iteratedDeriv_two_integral_abs_nonneg]

lemma mollifierKernel_t32_const_nonneg :
    0 ≤ (3 : ℝ) *
        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
          (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) := by
  positivity [mollifierKernel_deriv_integral_abs_nonneg,
    mollifierKernel_iteratedDeriv_two_integral_abs_nonneg]

end

end

end

end Invariance.FKMW
