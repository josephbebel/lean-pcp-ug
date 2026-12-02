import Gaussian.Hermite.IntegralComposedBound
import Gaussian.Hermite.Multi.Gradient
import Mathlib

open Polynomial ProbabilityTheory MeasureTheory

namespace Gaussian

variable {n : ℕ}

/-- The integral of ‖H_β(ρx + σz)‖ over z factors as a product of 1D integrals.

Using ‖H_β(y)‖ = |∏_i h_{βᵢ}(yᵢ)| = ∏_i |h_{βᵢ}(yᵢ)| and Fubini for product measures. -/
lemma integral_norm_hermiteMulti_composed_eq_prod (β : Fin n → ℕ) (ρ σ : ℝ) (x : Fin n → ℝ) :
    ∫ z, ‖hermiteMulti β (fun i => ρ * x i + σ * z i)‖ ∂gaussianPi n =
    ∏ i, ∫ zi, ‖aeval (ρ * x i + σ * zi) (hermite (β i))‖ ∂gaussianReal 0 1 := by
  -- Rewrite hermiteMulti as product
  simp only [hermiteMulti, Real.norm_eq_abs]
  -- Use |∏ f| = ∏ |f| for real products
  have h_abs : ∀ z : Fin n → ℝ, |∏ i : Fin n, aeval (ρ * x i + σ * z i) (hermite (β i))| =
      ∏ i : Fin n, |aeval (ρ * x i + σ * z i) (hermite (β i))| :=
    fun z => Finset.abs_prod Finset.univ _
  simp_rw [h_abs]
  -- Use Fubini: ∫ ∏_i f_i(z_i) d(∏_i μ_i) = ∏_i ∫ f_i dμ_i
  rw [gaussianPi]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun i (zi : ℝ) => |aeval (ρ * x i + σ * zi) (hermite (β i))|)
    (μ := fun _ => gaussianReal 0 1)

/-- Bound on integral of composed Hermite norm: product of 1D bounds.

Each factor ∫|h_{βᵢ}(ρxᵢ + σzᵢ)| dγ(zᵢ) ≤ Cᵢ * (1 + |ρxᵢ|^{βᵢ}) by integral_norm_hermite_composed_le. -/
lemma integral_norm_hermiteMulti_composed_le (β : Fin n → ℕ) (ρ σ : ℝ) (x : Fin n → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∫ z, ‖hermiteMulti β (fun i => ρ * x i + σ * z i)‖ ∂gaussianPi n ≤
      C * ∏ i, (1 + |ρ * x i|^(β i)) := by
  -- Get bounds for each coordinate
  have h_bounds : ∀ i, ∃ Ci : ℝ, 0 < Ci ∧
      ∫ zi, ‖aeval (ρ * x i + σ * zi) (hermite (β i))‖ ∂gaussianReal 0 1 ≤ Ci * (1 + |ρ * x i|^(β i)) :=
    fun i => integral_norm_hermite_composed_le (β i) (ρ * x i) σ
  -- Extract constants using choice
  choose C hC_pos hC_bound using h_bounds
  use ∏ i, C i
  constructor
  · exact Finset.prod_pos (fun i _ => hC_pos i)
  · rw [integral_norm_hermiteMulti_composed_eq_prod]
    calc ∏ i, ∫ zi, ‖aeval (ρ * x i + σ * zi) (hermite (β i))‖ ∂gaussianReal 0 1
        ≤ ∏ i, (C i * (1 + |ρ * x i|^(β i))) := Finset.prod_le_prod₀
          (fun i _ => integral_nonneg (fun _ => norm_nonneg _))
          (fun i _ => hC_bound i)
      _ = (∏ i, C i) * ∏ i, (1 + |ρ * x i|^(β i)) := Finset.prod_mul_distrib

end Gaussian
