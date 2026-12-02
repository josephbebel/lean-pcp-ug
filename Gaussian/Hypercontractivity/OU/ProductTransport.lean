import Gaussian.Hypercontractivity.Coordinate.EnergyFubini
import Gaussian.Hypercontractivity.Coordinate.EnergyGrowth
import Gaussian.Hypercontractivity.Coordinate.TensorizationReduction

/-!
# Log-Sobolev on `ℝ × ℝⁿ` from tensorization

For a `C¹` function `G` on `ℝ × ℝⁿ` with `c ≤ G ≤ C` (`c > 0`) whose squared partial
gradients grow at most polynomially, the two section energies add up to the full energy
`∫ ½ |∇G|²/G d(γ₁ ⊗ γₙ)`. With entropy tensorization and the section-wise comparison of
entropy and energy (both taken as hypotheses), this gives the log-Sobolev inequality
`Ent(G) ≤ ∫ ½ |∇G|²/G` on the product space.

Both hypotheses assume no integrability; `MooGaussianCoordinateSectionEntropyEnergyComparison` is
false as stated (see its docstring), so
`gaussianEntropyProd_transport_of_bounds_and_polyBounds` is a conditional reduction.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- For `G ≥ c > 0` with polynomially bounded squared partial gradients in the two factors, the
averaged section energies add up to the full energy:
`∫ E₁(G(·, y)) dγₙ(y) + ∫ Eₙ(G(x, ·)) dγ₁(x) = ∫ ½ |∇G|²/G d(γ₁ ⊗ γₙ)`. -/
theorem gaussianEnergyProdDecomposition_of_polyBounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    {c C m : ℝ}
    (hleft_meas : Measurable (gaussianEnergyProdLeftIntegrand n G))
    (hright_meas : Measurable (gaussianEnergyProdRightIntegrand n G))
    (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hG : ∀ p, c ≤ G p)
    (hleft_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          C * (1 + ‖p‖ ^ m))
    (hright_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) ≤
          C * (1 + ‖p‖ ^ m)) :
    (∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) +
      (∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) =
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  obtain ⟨hleft_int, hright_int⟩ :=
    mooGaussianCoordinateEnergyProdIntegrable_of_polyBounds
      hleft_meas hright_meas hc hC hm hG hleft_num hright_num
  rw [gaussianEnergyProd_leftSection_eq_integral G hleft_int]
  rw [gaussianEnergyProd_rightSection_eq_integral G hright_int]
  rw [← MeasureTheory.integral_add hleft_int hright_int]
  simp [gaussianEnergyProd_integrand_eq_add]

/-- Assuming entropy tensorization (`MooGaussianCoordinateEntropyTensorizationProd`) and the
section-wise entropy–energy comparison (`MooGaussianCoordinateSectionEntropyEnergyComparison`),
`Ent(G) ≤ ∫ ½ |∇G|²/G d(γ₁ ⊗ γₙ)` for every `C¹` function `G` on `ℝ × ℝⁿ` with `c ≤ G ≤ C`,
`c > 0`, and polynomially bounded squared partial gradients. -/
theorem gaussianEntropyProd_transport_of_bounds_and_polyBounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    {c C K m : ℝ}
    (hc : 0 < c)
    (hbounds : ∀ p, c ≤ G p ∧ G p ≤ C)
    (hG_smooth : ContDiff ℝ 1 G)
    (hleft_meas : Measurable (gaussianEnergyProdLeftIntegrand n G))
    (hright_meas : Measurable (gaussianEnergyProdRightIntegrand n G))
    (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hleft_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          K * (1 + ‖p‖ ^ m))
    (hright_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) ≤
          K * (1 + ‖p‖ ^ m))
    (hent : MooGaussianCoordinateEntropyTensorizationProd)
    (hsec : MooGaussianCoordinateSectionEntropyEnergyComparison) :
    gaussianEntropyProd n G ≤
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  have hbase := hent n G (fun p => lt_of_lt_of_le hc (hbounds p).1) hG_smooth
  obtain ⟨hleft, hright⟩ := hsec n G (fun p => lt_of_lt_of_le hc (hbounds p).1) hG_smooth
  have henergy_eq :=
    gaussianEnergyProdDecomposition_of_polyBounds
      hleft_meas hright_meas hc hK hm (fun p => (hbounds p).1) hleft_num hright_num
  calc
    gaussianEntropyProd n G
      ≤
        ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n +
          ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 := hbase
    _ ≤
        (∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) +
          (∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) := by
        linarith
    _ = _ := henergy_eq

end

end Gaussian
