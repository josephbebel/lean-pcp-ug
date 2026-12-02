import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.MulIntegrable
import Gaussian.Hermite.Multi.Integrable
import Gaussian.Measure.Mean

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory
/-! # Normalized multivariate Hermite polynomials

The normalized multivariate Hermite polynomials `Ĥ_α = H_α / √(∏ᵢ αᵢ!)`, with their
integrability and membership in `L²(γⁿ)`. `Gaussian.Hermite.Multi.L2` uses these to build the
orthonormal family `hermiteL2`. -/

/-- Normalized multivariate Hermite polynomial:
`Ĥ_α(x) = H_α(x) / √(∏ᵢ (αᵢ)!)`. -/
noncomputable def hermiteNormalizedMulti (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  hermiteMulti α x / ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)

lemma hermiteNormalizedMulti_integrable_gaussianPi (α : Fin n → ℕ) :
    Integrable (hermiteNormalizedMulti (n := n) α) (_root_.gaussianPi n) := by
  exact ((hermiteMulti_integrable_gaussianPi (n := n) α).mul_const
    ((∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹)).congr
      (Filter.Eventually.of_forall (fun x => by
        simp [hermiteNormalizedMulti, div_eq_mul_inv]))

lemma hermiteNormalizedMulti_memLp_two_gaussianPi (α : Fin n → ℕ) :
    MeasureTheory.MemLp (hermiteNormalizedMulti (n := n) α) 2 (_root_.gaussianPi n) := by
  -- Use `memLp_two_iff_integrable_sq` and the explicit integrability of `Ĥ_α^2`.
  have h_ae : AEStronglyMeasurable (hermiteNormalizedMulti (n := n) α) (_root_.gaussianPi n) :=
    (hermiteNormalizedMulti_integrable_gaussianPi (n := n) α).aestronglyMeasurable
  refine (MeasureTheory.memLp_two_iff_integrable_sq h_ae).2 ?_
  -- `Ĥ_α^2` is a constant multiple of `H_α * H_α`, which is integrable by product structure.
  set d : ℝ := ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)
  have hd_pos : 0 < d := by
    have : 0 < ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ) :=
      Finset.prod_pos (fun i _ =>
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (α i))))
    simpa [d] using this
  have h_eq : (fun x => (hermiteNormalizedMulti (n := n) α x) ^ 2) =
      (fun x => (hermiteMulti (n := n) α x * hermiteMulti (n := n) α x) / (d * d)) := by
    funext x
    simpa [hermiteNormalizedMulti, d, pow_two] using
      (mul_div_mul_comm (a := hermiteMulti (n := n) α x) (b := hermiteMulti (n := n) α x)
        (c := d) (d := d)).symm
  simpa [h_eq] using
    (hermiteMulti_mul_integrable_gaussianPi (n := n) α α).div_const (d * d)
end Gaussian
