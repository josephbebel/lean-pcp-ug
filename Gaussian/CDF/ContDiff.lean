import Gaussian.CDF.Basic
import Gaussian.CDF.Derivatives

/-!
# Smoothness of the standard normal CDF

The standard Gaussian density `gaussianPDF01` is `C^∞`, and hence `stdNormalCDF` is `C^n` for
every `n : ℕ`.
-/

namespace Gaussian
open Gaussian
/-- The standard Gaussian PDF is smooth (C^∞). -/
lemma contDiff_gaussianPDF01 : ContDiff ℝ ⊤ gaussianPDF01 := by
  -- gaussianPDF01 x = (√(2π))⁻¹ * exp(-x²/2)
  have h_eq : gaussianPDF01 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2 / 2) := by
    ext x
    unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal
    simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [h_eq]
  apply ContDiff.mul contDiff_const
  apply Real.contDiff_exp.comp
  apply ContDiff.div_const
  apply ContDiff.neg
  exact contDiff_id.pow 2

/-- stdNormalCDF is smooth (C^n for any n : ℕ). -/
lemma contDiff_stdNormalCDF_nat : ∀ n : ℕ, ContDiff ℝ n stdNormalCDF := by
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr stdNormalCDF_continuous
  | succ m ih =>
    -- Rewrite (m + 1 : ℕ) to ↑m + 1 for contDiff_succ_iff_deriv
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp [Nat.cast_succ]]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (stdNormalCDF_hasDerivAt x).differentiableAt, ?_, ?_⟩
    · intro h_omega
      -- m : ℕ can't equal ω = ⊤ : WithTop ℕ∞, this gives False
      exact absurd h_omega (WithTop.coe_ne_top (a := (m : ℕ∞)))
    · -- The derivative is gaussianPDF01, which is smooth
      have h_deriv_eq : deriv stdNormalCDF = gaussianPDF01 := by
        ext x; exact (stdNormalCDF_hasDerivAt x).deriv
      rw [h_deriv_eq]
      exact
        ContDiff.of_le (m := (m : WithTop ℕ∞)) (n := (⊤ : WithTop ℕ∞))
          contDiff_gaussianPDF01 (le_of_lt (WithTop.coe_lt_top (m : ℕ∞)))

/-- stdNormalCDF is smooth for any finite smoothness level. -/
lemma contDiff_stdNormalCDF (n : ℕ) : ContDiff ℝ n stdNormalCDF :=
  contDiff_stdNormalCDF_nat n
end Gaussian
