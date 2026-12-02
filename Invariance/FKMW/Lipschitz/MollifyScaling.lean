import Invariance.FKMW.Lipschitz.Mollify
open Finset

/-!
# Scaling of mollifier-kernel derivative integrals

`LipschitzSmoothApprox1D.mollifierKernel k` is `mollifierKernel 0` rescaled by the factor
`c = k + 1`, that is `x ↦ c · mollifierKernel 0 (c x)`. Consequently `∫ |deriv …|` scales like
`c` and `∫ |iteratedDeriv 2 …|` scales like `c²`. These identities are used when choosing the
smoothing parameter in the approximation of Lipschitz test functions by smooth ones.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory

noncomputable section

namespace LipschitzSmoothApprox1D

/-- `∫ |(mollifierKernel k)''| = (k+1)² ∫ |(mollifierKernel 0)''|`. -/
lemma integral_abs_iteratedDeriv_two_mollifierKernel_eq (k : ℕ) :
    (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel k) t|)
      = (k + 1 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
  classical
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  set c : ℝ := (k + 1 : ℝ)
  have hc_pos : 0 < c := hk_pos
  have hcd0 : ContDiff ℝ 2 (mollifierKernel 0) := by
    simpa [mollifierKernel] using
      (mollifierBump 0).contDiff_normed (μ := (volume : Measure ℝ)) (n := (2 : ℕ∞))
  have hker : mollifierKernel k = fun x : ℝ => c * mollifierKernel 0 (c * x) := by
    funext x
    simpa [c, mul_assoc] using
      (mollifierKernel_eq_mul_comp_mollifierKernel_zero (k := k) (x := x))
  have hderiv :
      ∀ x : ℝ,
        iteratedDeriv 2 (mollifierKernel k) x =
          (c ^ 3) * iteratedDeriv 2 (mollifierKernel 0) (c * x) := by
    intro x
    rw [hker]
    have hcdAt : ContDiffAt ℝ 2 (fun x : ℝ => mollifierKernel 0 (c * x)) x := by
      simpa [Function.comp_def] using (hcd0.contDiffAt.comp x (by fun_prop))
    have hmul :
        iteratedDeriv 2 (fun x : ℝ => c * mollifierKernel 0 (c * x)) x =
          c * iteratedDeriv 2 (fun x : ℝ => mollifierKernel 0 (c * x)) x := by
      exact
        (iteratedDeriv_const_mul (n := 2) (c := c)
          (f := fun x : ℝ => mollifierKernel 0 (c * x)) (x := x) hcdAt)
    have hcomp :
        iteratedDeriv 2 (fun x : ℝ => mollifierKernel 0 (c * x)) x =
          c ^ 2 * iteratedDeriv 2 (mollifierKernel 0) (c * x) := by
      have hfun :=
        congrArg (fun f : ℝ → ℝ => f x)
          (iteratedDeriv_comp_const_mul (n := 2) (f := mollifierKernel 0) (h := hcd0) (c := c))
      simpa [Function.comp, mul_assoc] using hfun
    calc
      iteratedDeriv 2 (fun x : ℝ => c * mollifierKernel 0 (c * x)) x
          = c * iteratedDeriv 2 (fun x : ℝ => mollifierKernel 0 (c * x)) x := hmul
      _ = c * (c ^ 2 * iteratedDeriv 2 (mollifierKernel 0) (c * x)) := by simp [hcomp]
      _ = (c ^ 3) * iteratedDeriv 2 (mollifierKernel 0) (c * x) := by ring
  have hcomp_int :
      (∫ x : ℝ, |iteratedDeriv 2 (mollifierKernel 0) (c * x)|)
        = |c⁻¹| • (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|) := by
    simpa [smul_eq_mul] using
      (MeasureTheory.Measure.integral_comp_mul_left
        (g := fun y : ℝ => |iteratedDeriv 2 (mollifierKernel 0) y|) (a := c))
  calc
    (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel k) t|)
        = ∫ t : ℝ, |(c ^ 3) * iteratedDeriv 2 (mollifierKernel 0) (c * t)| := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with t
              simp [hderiv]
    _ = |c ^ 3| * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) (c * t)|) := by
          simp [abs_mul, MeasureTheory.integral_const_mul]
    _ = |c ^ 3| * (|c⁻¹| * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|)) := by
            rw [hcomp_int]
            simp [smul_eq_mul]
    _ = (c ^ 2) * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|) := by
          have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
          have habs_c3 : |c ^ 3| = c ^ 3 := abs_of_pos (pow_pos hc_pos _)
          have habs_cinv : |c⁻¹| = c⁻¹ := abs_of_pos (inv_pos.2 hc_pos)
          -- `c^3 * c^{-1} = c^2` (and keep the integral factor untouched).
          have hmul : c ^ 3 * c⁻¹ = c ^ 2 := by
            calc
              c ^ 3 * c⁻¹ = (c ^ 2 * c) * c⁻¹ := by simp [pow_succ, mul_assoc]
              _ = c ^ 2 * (c * c⁻¹) := by ring_nf
              _ = c ^ 2 := by simp [hc_ne]
          calc
            |c ^ 3| * (|c⁻¹| * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|))
                = (c ^ 3) * (c⁻¹ * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|)) := by
                    simp [habs_c3, habs_cinv]
            _ = (c ^ 2) * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|) := by
                    calc
                      (c ^ 3) * (c⁻¹ * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|))
                          = (c ^ 3 * c⁻¹) * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|) := by
                              simp [mul_assoc]
                      _ = (c ^ 2) * (∫ y : ℝ, |iteratedDeriv 2 (mollifierKernel 0) y|) := by
                              simp [hmul]
    _ = (k + 1 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
          simp [c, pow_two, mul_assoc]

/-- `∫ |(mollifierKernel k)'| = (k+1) ∫ |(mollifierKernel 0)'|`. -/
lemma integral_abs_deriv_mollifierKernel_eq (k : ℕ) :
    (∫ t : ℝ, |deriv (mollifierKernel k) t|)
      = (k + 1 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|) := by
  -- Reduce to the `iteratedDeriv` statement for `n = 1`.
  have h1 :
      (∫ t : ℝ, |iteratedDeriv 1 (mollifierKernel k) t|)
        = (k + 1 : ℝ) ^ (1 : ℕ) * (∫ t : ℝ, |iteratedDeriv 1 (mollifierKernel 0) t|) := by
    classical
    have hk_pos : 0 < (k + 1 : ℝ) := by positivity
    set c : ℝ := (k + 1 : ℝ)
    have hc_pos : 0 < c := hk_pos
    have hcd0 : ContDiff ℝ 1 (mollifierKernel 0) := by
      simpa [mollifierKernel] using
        (mollifierBump 0).contDiff_normed (μ := (volume : Measure ℝ)) (n := (1 : ℕ∞))
    have hker : mollifierKernel k = fun x : ℝ => c * mollifierKernel 0 (c * x) := by
      funext x
      simpa [c, mul_assoc] using
        (mollifierKernel_eq_mul_comp_mollifierKernel_zero (k := k) (x := x))
    have hderiv :
        ∀ x : ℝ,
          iteratedDeriv 1 (mollifierKernel k) x =
            (c ^ 2) * iteratedDeriv 1 (mollifierKernel 0) (c * x) := by
      intro x
      rw [hker]
      have hcdAt : ContDiffAt ℝ 1 (fun x : ℝ => mollifierKernel 0 (c * x)) x := by
        simpa [Function.comp_def] using (hcd0.contDiffAt.comp x (by fun_prop))
      have hmul :
          iteratedDeriv 1 (fun x : ℝ => c * mollifierKernel 0 (c * x)) x =
            c * iteratedDeriv 1 (fun x : ℝ => mollifierKernel 0 (c * x)) x := by
        exact
          (iteratedDeriv_const_mul (n := 1) (c := c)
            (f := fun x : ℝ => mollifierKernel 0 (c * x)) (x := x) hcdAt)
      have hcomp :
          iteratedDeriv 1 (fun x : ℝ => mollifierKernel 0 (c * x)) x =
            c ^ 1 * iteratedDeriv 1 (mollifierKernel 0) (c * x) := by
        have hfun :=
          congrArg (fun f : ℝ → ℝ => f x)
            (iteratedDeriv_comp_const_mul (n := 1) (f := mollifierKernel 0) (h := hcd0) (c := c))
        simpa [Function.comp, mul_assoc] using hfun
      calc
        iteratedDeriv 1 (fun x : ℝ => c * mollifierKernel 0 (c * x)) x
            = c * iteratedDeriv 1 (fun x : ℝ => mollifierKernel 0 (c * x)) x := hmul
        _ = c * (c ^ 1 * iteratedDeriv 1 (mollifierKernel 0) (c * x)) := by simp [hcomp]
        _ = (c ^ 2) * iteratedDeriv 1 (mollifierKernel 0) (c * x) := by ring
    have hcomp_int :
        (∫ x : ℝ, |iteratedDeriv 1 (mollifierKernel 0) (c * x)|)
          = |c⁻¹| • (∫ y : ℝ, |iteratedDeriv 1 (mollifierKernel 0) y|) := by
      simpa [smul_eq_mul] using
        (MeasureTheory.Measure.integral_comp_mul_left
          (g := fun y : ℝ => |iteratedDeriv 1 (mollifierKernel 0) y|) (a := c))
    calc
      (∫ t : ℝ, |iteratedDeriv 1 (mollifierKernel k) t|)
          = ∫ t : ℝ, |(c ^ 2) * iteratedDeriv 1 (mollifierKernel 0) (c * t)| := by
                refine MeasureTheory.integral_congr_ae ?_
                filter_upwards with t
                simp [hderiv]
      _ = |c ^ 2| * (∫ t : ℝ, |iteratedDeriv 1 (mollifierKernel 0) (c * t)|) := by
            simp [abs_mul, MeasureTheory.integral_const_mul]
      _ = |c ^ 2| * (|c⁻¹| * (∫ y : ℝ, |iteratedDeriv 1 (mollifierKernel 0) y|)) := by
            rw [hcomp_int]
            simp [smul_eq_mul]
      _ = (c ^ 1) * (∫ y : ℝ, |iteratedDeriv 1 (mollifierKernel 0) y|) := by
            have habs_c2 : |c ^ 2| = c ^ 2 := abs_of_pos (pow_pos hc_pos _)
            have habs_cinv : |c⁻¹| = c⁻¹ := abs_of_pos (inv_pos.2 hc_pos)
            have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
            -- `c^2 * c^{-1} = c`.
            have hmul : c ^ 2 * c⁻¹ = c ^ 1 := by
              calc
                c ^ 2 * c⁻¹ = (c ^ 1 * c) * c⁻¹ := by simp [pow_succ, mul_assoc]
                _ = c ^ 1 * (c * c⁻¹) := by ring_nf
                _ = c ^ 1 := by simp [hc_ne]
            set I : ℝ := ∫ y : ℝ, |iteratedDeriv 1 (mollifierKernel 0) y|
            have hmulI : (c ^ 2 * c⁻¹) * I = (c ^ 1) * I := by
              simpa [mul_assoc, I] using congrArg (fun z : ℝ => z * I) hmul
            calc
              |c ^ 2| * (|c⁻¹| * I) = (c ^ 2) * (c⁻¹ * I) := by
                simp [habs_c2, habs_cinv, I]
              _ = (c ^ 2 * c⁻¹) * I := by simp [mul_assoc]
              _ = (c ^ 1) * I := hmulI
      _ = (k + 1 : ℝ) ^ (1 : ℕ) * (∫ t : ℝ, |iteratedDeriv 1 (mollifierKernel 0) t|) := by
            simp [c]
  simpa [iteratedDeriv_one, pow_one] using h1

end LipschitzSmoothApprox1D

end

end Invariance.FKMW
