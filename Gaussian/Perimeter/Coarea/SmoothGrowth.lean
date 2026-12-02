import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Polynomial growth for compactly supported smooth functions

A continuous compactly supported `f : ℝⁿ → ℝ` satisfies `‖f z‖ ≤ C (1 + ‖z‖²)` for some `C`, and so
does the Fréchet derivative of a compactly supported `C¹` function. These bounds supply the growth
hypotheses of Gaussian integration by parts (`gaussianIBP`) in the Gauss–Green arguments applied
to smooth approximations of superlevel-set indicators.
-/

namespace Gaussian

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma polyGrowth_of_hasCompactSupport_continuous
    (f : Rn(n) → ℝ) (hf_cs : HasCompactSupport f) (hf_cont : Continuous f) :
    ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
  rcases hf_cs.exists_bound_of_continuous hf_cont with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro z
  have h1 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by
    have : 0 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ : ℝ)]
    linarith
  have h0 : 0 ≤ C := by
    have : ‖f z‖ ≤ C := hC z
    exact le_trans (abs_nonneg (f z)) this
  have : C ≤ C * (1 + ‖z‖ ^ 2) := by
    simpa [one_mul] using (mul_le_mul_of_nonneg_left h1 h0)
  exact (hC z).trans this

lemma polyGrowth_of_hasCompactSupport_contDiff_fderiv
    (f : Rn(n) → ℝ) (hf_cs : HasCompactSupport f) (hf_c1 : ContDiff ℝ 1 f) :
    ∃ C : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
  have hcont : Continuous (fderiv ℝ f) :=
    hf_c1.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have hcs : HasCompactSupport (fun z : Rn(n) => fderiv ℝ f z) :=
    hf_cs.fderiv (𝕜 := ℝ) (E := Rn(n)) (F := ℝ)
  rcases polyGrowth_of_hasCompactSupport_continuous (n := n) (fun z => ‖fderiv ℝ f z‖) hcs.norm
      (by simpa using (Continuous.norm hcont)) with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro z
  simpa using hC z

end BV

end

end Gaussian
