import Gaussian.Hermite.Orthogonal

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory
/-! # Normalized univariate Hermite polynomials

The univariate Hermite polynomials satisfy `∫ h_m(x) h_n(x) dγ(x) = n! δ_{m,n}`, so the
polynomials `ĥ_n = h_n / √(n!)` are orthonormal in `L²(γ)`. -/

/-- Normalized univariate Hermite polynomial: `ĥ_k(x) = h_k(x) / √(k!)`. -/
noncomputable def hermiteNormalized (k : ℕ) (x : ℝ) : ℝ :=
  aeval x (hermite k) / Real.sqrt (k.factorial : ℝ)

/-- Univariate orthonormality: `∫ ĥ_m(x) ĥ_k(x) dγ(x) = δ_{m,k}`.

It follows from `integral_hermite_mul_hermite_gaussianReal`, which gives
`∫ h_m h_k dγ = k! δ_{m,k}`, after dividing by `√(m!) √(k!)`. -/
theorem integral_hermiteNormalized_mul_hermiteNormalized (m k : ℕ) :
    ∫ x, hermiteNormalized m x * hermiteNormalized k x ∂(gaussianReal 0 1) =
      if m = k then 1 else 0 := by
  simp only [hermiteNormalized]
  -- Factor out constants: ∫ (h_m/√m!) * (h_k/√k!) = (1/√m!√k!) * ∫ h_m * h_k
  have h_sqrt_m_pos : 0 < Real.sqrt (m.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have h_sqrt_k_pos : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have h_sqrt_m_ne : Real.sqrt (m.factorial : ℝ) ≠ 0 := ne_of_gt h_sqrt_m_pos
  have h_sqrt_k_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 := ne_of_gt h_sqrt_k_pos
  have h_integrand : (fun x => aeval x (hermite m) / Real.sqrt (m.factorial : ℝ) *
      (aeval x (hermite k) / Real.sqrt (k.factorial : ℝ))) =
      (fun x => (aeval x (hermite m) * aeval x (hermite k)) /
        (Real.sqrt (m.factorial : ℝ) * Real.sqrt (k.factorial : ℝ))) := by
    funext x; field_simp
  rw [h_integrand]
  rw [integral_div (Real.sqrt (m.factorial : ℝ) * Real.sqrt (k.factorial : ℝ))]
  rw [integral_hermite_mul_hermite_gaussianReal]
  by_cases hmk : m = k
  · -- m = k case: k! / (√k! * √k!) = k! / k! = 1
    simp only [hmk, ↓reduceIte]
    rw [Real.mul_self_sqrt (Nat.cast_nonneg (k.factorial))]
    field_simp
  · -- m ≠ k case: 0 / (√m! * √k!) = 0
    simp only [hmk, ↓reduceIte, Nat.cast_zero, zero_div]
end Gaussian
