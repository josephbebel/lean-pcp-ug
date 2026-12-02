import Gaussian.CDF.LinearBound
import Gaussian.Calculus.Arithmetic

/-!
# Density ratios for Borell's `J`

Two identities for the standard normal density `φ`: a ratio `φ(u)/φ(v)` is a single
exponential, and with `σ = √(1 - ρ²)`,
`φ((a - ρ b)/σ) / φ(a) = φ((b - ρ a)/σ) / φ(b)` for `|ρ| < 1`. The second identity is used in
the computation of the Hessian determinant of `J` in Borell's inequality.
-/

namespace Gaussian

open Gaussian

/-- `φ(u) / φ(v) = exp(-u²/2 + v²/2)` for the standard normal density `φ`. -/
theorem gaussianPDF01_mul_inv_eq_exp_diff (u v : ℝ) :
    gaussianPDF01 u * (gaussianPDF01 v)⁻¹ =
      Real.exp (-(u ^ (2 : ℕ)) / 2 + v ^ (2 : ℕ) / 2) := by
  rw [gaussianPDF01_eq, gaussianPDF01_eq]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (sqrt_two_pi_pos).ne'
  have hexp : Real.exp (-(v ^ (2 : ℕ)) / 2) ≠ 0 :=
    Real.exp_ne_zero _
  field_simp [hsqrt, hexp]
  rw [← Real.exp_add]
  congr 1
  ring

/-- For `|ρ| < 1` and `σ = √(1 - ρ²)`, `φ((a - ρ b)/σ) / φ(a) = φ((b - ρ a)/σ) / φ(b)`: both
sides equal `exp((2ρ a b - ρ²(a² + b²))/(2σ²))`. -/
theorem gaussianPDF01_borell_ratio_symm
    {a b ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianPDF01 ((a - ρ * b) / Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        (gaussianPDF01 a)⁻¹ =
      gaussianPDF01 ((b - ρ * a) / Real.sqrt (1 - ρ ^ (2 : ℕ))) *
        (gaussianPDF01 b)⁻¹ := by
  have hσsq_pos : 0 < 1 - ρ ^ (2 : ℕ) :=
    one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ ^ (2 : ℕ)) ≠ 0 :=
    (Real.sqrt_pos_of_pos hσsq_pos).ne'
  have hσ_sq : Real.sqrt (1 - ρ ^ (2 : ℕ)) ^ (2 : ℕ) =
      1 - ρ ^ (2 : ℕ) :=
    Real.sq_sqrt (le_of_lt hσsq_pos)
  rw [gaussianPDF01_mul_inv_eq_exp_diff,
    gaussianPDF01_mul_inv_eq_exp_diff]
  congr 1
  field_simp [hσ_ne]
  rw [hσ_sq]
  ring

end Gaussian
