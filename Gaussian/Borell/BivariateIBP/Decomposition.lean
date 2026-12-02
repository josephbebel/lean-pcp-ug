import Gaussian.Bivariate.Density.HasPDF

/-!
# Decomposition of the bivariate Gaussian

If `(X, Y)` is a standard bivariate Gaussian with correlation `ρ`, `|ρ| < 1`, then
`(X, (Y - ρX)/σ)` with `σ = √(1 - ρ²)` is a pair of independent standard Gaussians.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The bivariate Gaussian decomposition: if (X, Y) ~ N_ρ, then Y = ρX + σZ
    where Z ~ N(0,1) is independent of X and σ = √(1-ρ²). Formally, the pushforward of
    `bivariateGaussian ρ` under `(x, y) ↦ (x, (y - ρx)/σ)` is the product of two standard
    Gaussians. -/
lemma bivariateGaussian_decomposition (ρ : ℝ) (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    let γ2 := bivariateGaussian ρ
    -- The pushforward of γ2 under (x, y) ↦ (x, (y - ρx)/σ) is the product measure
    γ2.map (fun p : ℝ × ℝ => (p.1, (p.2 - ρ * p.1) / σ)) =
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by
  intro σ γ2
  -- The inverse map is gaussianCouplingInv
  have h_inv_eq : (fun p : ℝ × ℝ => (p.1, (p.2 - ρ * p.1) / σ)) = gaussianCouplingInv ρ hρ := by
    simp only [σ]
    ext ⟨x, y⟩ <;> simp only [gaussianCouplingInv_apply]
  rw [h_inv_eq]
  -- bivariateGaussian ρ = γ.prod γ .map (gaussianCoupling ρ)
  simp only [γ2, bivariateGaussian]
  -- Compose the maps: map inv ∘ map coupling = map (inv ∘ coupling)
  have h_meas_coupling : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
  have h_meas_inv : Measurable (gaussianCouplingInv ρ hρ) := (gaussianCouplingInv ρ hρ).measurable
  rw [MeasureTheory.Measure.map_map h_meas_inv h_meas_coupling]
  -- inv ∘ coupling = id
  have h_comp :
      (⇑(gaussianCouplingInv ρ hρ) ∘ ⇑(gaussianCoupling ρ)) =
        id := by
    funext z
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L z)
      (gaussianCouplingInv_comp_gaussianCoupling ρ hρ)
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, id_eq] using h
  rw [h_comp]
  simp only [MeasureTheory.Measure.map_id]

end Gaussian
