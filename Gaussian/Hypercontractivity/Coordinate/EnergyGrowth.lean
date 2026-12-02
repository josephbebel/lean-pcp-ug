import Gaussian.Measure.ProductMoments
import Gaussian.Hypercontractivity.Coordinate.EnergyCore

/-!
# Integrability of the product energy integrands

This file proves that the two energy integrands of `G` on `ℝ × ℝⁿ` are integrable for
`γ₁ ⊗ γₙ` when `G` is bounded below by a positive constant and the squared partial derivatives
are bounded by a polynomial `C (1 + ‖p‖^m)`.
-/

namespace Gaussian

open Gaussian
open MeasureTheory Gaussian

noncomputable section

theorem integrable_gaussianEnergyProdLeft_of_polyBounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    {c C m : ℝ}
    (hmeas : Measurable (gaussianEnergyProdLeftIntegrand n G))
    (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hG : ∀ p : ℝ × (Fin n → ℝ), c ≤ G p)
    (hnum :
      ∀ p : ℝ × (Fin n → ℝ),
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          C * (1 + ‖p‖ ^ m)) :
    Integrable (gaussianEnergyProdLeftIntegrand n G)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  let bound : ℝ × (Fin n → ℝ) → ℝ := fun p => ((1 / 2 : ℝ) * (C / c)) * (1 + ‖p‖ ^ m)
  have hbound_int : Integrable bound
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    have hmom := integrable_one_add_prodNorm_rpow_productGaussian (n := n) hm
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      hmom.const_mul (((1 / 2 : ℝ) * (C / c)))
  refine Integrable.mono' hbound_int hmeas.aestronglyMeasurable ?_
  filter_upwards with p
  have hGp : 0 < G p := lt_of_lt_of_le hc (hG p)
  have hpoly_nonneg : 0 ≤ C * (1 + ‖p‖ ^ m) := by
    positivity
  have hfrac :
      ((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ)) / G p ≤
        (C * (1 + ‖p‖ ^ m)) / c := by
    calc
      ((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ)) / G p
          ≤ (C * (1 + ‖p‖ ^ m)) / G p := by
              gcongr
              exact hnum p
      _ ≤ (C * (1 + ‖p‖ ^ m)) / c := by
            exact div_le_div_of_nonneg_left hpoly_nonneg hc (hG p)
  have hint_nonneg : 0 ≤ gaussianEnergyProdLeftIntegrand n G p := by
    dsimp [gaussianEnergyProdLeftIntegrand]
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hint_nonneg]
  dsimp [gaussianEnergyProdLeftIntegrand, bound]
  have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by positivity
  calc
    (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ)) / G p)
      ≤ (1 / 2 : ℝ) * ((C * (1 + ‖p‖ ^ m)) / c) := by
          gcongr
    _ = ((1 / 2 : ℝ) * (C / c)) * (1 + ‖p‖ ^ m) := by
          ring

theorem integrable_gaussianEnergyProdRight_of_polyBounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    {c C m : ℝ}
    (hmeas : Measurable (gaussianEnergyProdRightIntegrand n G))
    (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hG : ∀ p : ℝ × (Fin n → ℝ), c ≤ G p)
    (hnum :
      ∀ p : ℝ × (Fin n → ℝ),
        (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) ≤
          C * (1 + ‖p‖ ^ m)) :
    Integrable (gaussianEnergyProdRightIntegrand n G)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  let bound : ℝ × (Fin n → ℝ) → ℝ := fun p => ((1 / 2 : ℝ) * (C / c)) * (1 + ‖p‖ ^ m)
  have hbound_int : Integrable bound
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    have hmom := integrable_one_add_prodNorm_rpow_productGaussian (n := n) hm
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      hmom.const_mul (((1 / 2 : ℝ) * (C / c)))
  refine Integrable.mono' hbound_int hmeas.aestronglyMeasurable ?_
  filter_upwards with p
  have hGp : 0 < G p := lt_of_lt_of_le hc (hG p)
  have hpoly_nonneg : 0 ≤ C * (1 + ‖p‖ ^ m) := by
    positivity
  have hfrac :
      ((∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) / G p) ≤
        (C * (1 + ‖p‖ ^ m)) / c := by
    calc
      ((∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) / G p)
          ≤ (C * (1 + ‖p‖ ^ m)) / G p := by
              exact div_le_div_of_nonneg_right (hnum p) hGp.le
      _ ≤ (C * (1 + ‖p‖ ^ m)) / c := by
            exact div_le_div_of_nonneg_left hpoly_nonneg hc (hG p)
  have hsum_nonneg :
      0 ≤ ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ) := by
    refine Finset.sum_nonneg ?_
    intro j _
    exact sq_nonneg _
  have hint_nonneg : 0 ≤ gaussianEnergyProdRightIntegrand n G p := by
    dsimp [gaussianEnergyProdRightIntegrand]
    exact mul_nonneg (by positivity) (div_nonneg hsum_nonneg hGp.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hint_nonneg]
  dsimp [gaussianEnergyProdRightIntegrand, bound]
  calc
    (1 / 2 : ℝ) *
        ((∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) / G p)
      ≤ (1 / 2 : ℝ) * ((C * (1 + ‖p‖ ^ m)) / c) := by
          gcongr
    _ = ((1 / 2 : ℝ) * (C / c)) * (1 + ‖p‖ ^ m) := by
          ring

/-- If `G ≥ c > 0` and both squared-derivative numerators are at most `C (1 + ‖p‖^m)`, then both
product energy integrands of `G` are integrable for `γ₁ ⊗ γₙ`. -/
theorem mooGaussianCoordinateEnergyProdIntegrable_of_polyBounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    {c C m : ℝ}
    (hleft_meas : Measurable (gaussianEnergyProdLeftIntegrand n G))
    (hright_meas : Measurable (gaussianEnergyProdRightIntegrand n G))
    (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hG : ∀ p : ℝ × (Fin n → ℝ), c ≤ G p)
    (hleft_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          C * (1 + ‖p‖ ^ m))
    (hright_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) ≤
          C * (1 + ‖p‖ ^ m)) :
    Integrable (gaussianEnergyProdLeftIntegrand n G)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) ∧
    Integrable (gaussianEnergyProdRightIntegrand n G)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  refine ⟨?_, ?_⟩
  · exact
      integrable_gaussianEnergyProdLeft_of_polyBounds
        hleft_meas hc hC hm hG hleft_num
  · exact
      integrable_gaussianEnergyProdRight_of_polyBounds
        hright_meas hc hC hm hG hright_num

end

end Gaussian
