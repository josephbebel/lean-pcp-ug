import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.Index
import Gaussian.Hermite.NoiseOp
import Gaussian.Hermite.NoiseOpEigenfunction

/-!
# The noise operator on multivariate Hermite polynomials

The Gaussian noise operator `T_ρ` acts diagonally on the product Hermite polynomials:
`T_ρ H_α = ρ^{|α|} H_α` for `0 ≤ ρ ≤ 1`. The proof factors the Gaussian integral over coordinates
and applies the univariate eigenvalue identity `noiseOp_univariate_hermite`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory
/-- Eigenvalue property: `T_ρ H_α = ρ^{|α|} H_α` for `0 ≤ ρ ≤ 1`, where `|α|` is the total
degree. -/
theorem noiseOp_hermiteMulti (α : Fin n → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (x : Fin n → ℝ) :
    noiseOp ρ (hermiteMulti α) x = ρ ^ (multiDegree α) * hermiteMulti α x := by
  simp only [noiseOp, hermiteMulti, _root_.gaussianPi]
  set σ := Real.sqrt (1 - ρ^2) with hσ_def
  let f : (i : Fin n) → ℝ → ℝ := fun i y => aeval (ρ * x i + σ * y) (hermite (α i))
  -- Apply Fubini: ∫ ∏ᵢ fᵢ(zᵢ) dγⁿ = ∏ᵢ ∫ fᵢ dγ
  have h_fubini := @MeasureTheory.integral_fintype_prod_eq_prod ℝ (Fin n) _ _
    (fun _ => ℝ) f (fun _ => inferInstance) (fun _ => gaussianReal 0 1) (fun _ => inferInstance)
  convert h_fubini using 1
  -- Each factor: ∫ h_{αᵢ}(ρxᵢ + σz) dγ = ρ^{αᵢ} · h_{αᵢ}(xᵢ)
  have h_each : ∀ i, ∫ y, f i y ∂(gaussianReal 0 1) =
      ρ ^ (α i) * aeval (x i) (hermite (α i)) := fun i => by
    have := noiseOp_univariate_hermite (α i) ρ hρ (x i)
    convert this using 2
  simp only [h_each]
  -- ∏ᵢ (ρ^{αᵢ} · h_{αᵢ}(xᵢ)) = ρ^{∑αᵢ} · ∏ᵢ h_{αᵢ}(xᵢ)
  rw [Finset.prod_mul_distrib]
  congr 1
  -- ∏ᵢ ρ^{αᵢ} = ρ^{∑αᵢ}
  simp only [multiDegree]
  rw [Finset.prod_pow_eq_pow_sum]
end Gaussian
