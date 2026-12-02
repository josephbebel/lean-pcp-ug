import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Coupling.Basic
import Gaussian.Bivariate.Coupling.SwapInvariant

/-!
# Swap symmetry of the bivariate Gaussian

`(X, Y)` and `(Y, X)` have the same law under `bivariateGaussian ρ` for `ρ² ≤ 1`.
-/

namespace Gaussian
/-- Swap symmetry of the bivariate Gaussian on product sets: for `ρ² ≤ 1` and measurable `s`, `t`,
`P[(X, Y) ∈ s × t] = P[(X, Y) ∈ t × s]`.

This reflects the symmetry of the covariance matrix `[[1, ρ], [ρ, 1]]`; the proof uses
`gaussianCoupling_swap_invariant`, which says that composing the coupling with `Prod.swap` does not
change the pushforward of the product of two standard Gaussians. -/
lemma bivariateGaussian_symmetric (ρ : ℝ) (hρ : ρ^2 ≤ 1) (s : Set ℝ) (t : Set ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (bivariateGaussian ρ).real (s ×ˢ t) = (bivariateGaussian ρ).real (t ×ˢ s) := by
  unfold bivariateGaussian
  let μ := ProbabilityTheory.gaussianReal 0 1
  have h_prod_sym : (μ.prod μ).map Prod.swap = μ.prod μ := by
    rw [MeasureTheory.Measure.prod_swap]
  have coupling_meas : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable

  -- s × t = Prod.swap⁻¹(t × s)
  have preimage_eq : (s ×ˢ t : Set (ℝ × ℝ)) = Prod.swap ⁻¹' (t ×ˢ s) := by
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_preimage, Prod.swap]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

  calc (bivariateGaussian ρ).real (s ×ˢ t)
      = ((μ.prod μ).map (gaussianCoupling ρ)).real (s ×ˢ t) := rfl
    _ = ((μ.prod μ).map (gaussianCoupling ρ)).real (Prod.swap ⁻¹' (t ×ˢ s)) := by
        rw [preimage_eq]
    _ = (((μ.prod μ).map (gaussianCoupling ρ)).map Prod.swap).real (t ×ˢ s) := by
        rw [← MeasureTheory.map_measureReal_apply measurable_swap (ht.prod hs)]
    _ = ((μ.prod μ).map (Prod.swap ∘ gaussianCoupling ρ)).real (t ×ˢ s) := by
        congr 1
        exact MeasureTheory.Measure.map_map measurable_swap coupling_meas
    _ = ((μ.prod μ).map (gaussianCoupling ρ)).real (t ×ˢ s) := by
        congr 1
        exact gaussianCoupling_swap_invariant ρ hρ
    _ = (bivariateGaussian ρ).real (t ×ˢ s) := rfl
end Gaussian
