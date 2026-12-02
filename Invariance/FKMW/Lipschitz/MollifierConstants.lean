import Invariance.FKMW.Lipschitz.Mollify

/-!
# Mollifier constants

Named constants for the error terms of the invariance bound for Lipschitz test functions: the
`L¹` norms `mollifierI1`, `mollifierI2`, `mollifierI3` of the first three derivatives of the
mollifier kernel `LipschitzSmoothApprox1D.mollifierKernel k`, their nonnegativity, and the
Berry–Esseen-type constant `berryEsseenKernelConst`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

/-- `L¹` norm of the first derivative of the mollifier kernel of index `k`. -/
noncomputable def mollifierI1 (k : ℕ) : ℝ :=
  ∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) t|

/-- `L¹` norm of the second derivative of the mollifier kernel of index `k`. -/
noncomputable def mollifierI2 (k : ℕ) : ℝ :=
  ∫ t : ℝ, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) t|

/-- `L¹` norm of the third derivative of the mollifier kernel of index `k`. -/
noncomputable def mollifierI3 (k : ℕ) : ℝ :=
  ∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|

/-- The Berry–Esseen-type constant `(mollifierI3 k / 6) * (1 / sqrt (p(1-p)) + 3)` in the
denominator (cutoff mass) comparison of the invariance bound. -/
noncomputable def berryEsseenKernelConst (p : ℝ) (k : ℕ) : ℝ :=
  (mollifierI3 k / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3)

@[simp] lemma mollifierI1_def (k : ℕ) :
    mollifierI1 k =
      ∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) t| := rfl

@[simp] lemma mollifierI2_def (k : ℕ) :
    mollifierI2 k =
      ∫ t : ℝ, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) t| := rfl

@[simp] lemma mollifierI3_def (k : ℕ) :
    mollifierI3 k =
      ∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t| := rfl

@[simp] lemma berryEsseenKernelConst_def (p : ℝ) (k : ℕ) :
    berryEsseenKernelConst p k =
      (mollifierI3 k / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) := rfl

lemma mollifierI1_nonneg (k : ℕ) : 0 ≤ mollifierI1 k := by
  exact MeasureTheory.integral_nonneg (by intro _; exact abs_nonneg _)

lemma mollifierI2_nonneg (k : ℕ) : 0 ≤ mollifierI2 k := by
  exact MeasureTheory.integral_nonneg (by intro _; exact abs_nonneg _)

lemma mollifierI3_nonneg (k : ℕ) : 0 ≤ mollifierI3 k := by
  exact MeasureTheory.integral_nonneg (by intro _; exact abs_nonneg _)

end

end

end

end Invariance.FKMW
