import Gaussian.Hypercontractivity.Coordinate.ProductReduction

/-!
# Section entropies and energies on `ℝ × ℝⁿ`

For a function `G` on `ℝ × (Fin n → ℝ)`, this file defines the entropies and energies of its
sections `z ↦ G (z, y)` (for the standard Gaussian on `ℝ`) and `w ↦ G (x, w)` (for the standard
Gaussian on `Fin n → ℝ`), states entropy tensorization and the Fubini energy decomposition as
propositions, and records that the sections of a positive `C¹` function are positive and `C¹`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The entropy, for the standard Gaussian on `ℝ`, of the section `z ↦ G (z, y)`. -/
def gaussianEntropyProdLeftSection
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  gaussianEntropyReal (fun z => G (z, y))

/-- The entropy, for the standard Gaussian on `Fin n → ℝ`, of the section `w ↦ G (x, w)`. -/
def gaussianEntropyProdRightSection
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (x : ℝ) : ℝ :=
  gaussianEntropyCoord n (fun y => G (x, y))

/-- The energy `∫ ½ |∂_z G(z, y)|² / G(z, y) dγ₁(z)` of the section `z ↦ G (z, y)`. -/
def gaussianEnergyProdLeftSection
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ z, (1 / 2 : ℝ) * ((deriv (fun t : ℝ => G (t, y)) z) ^ (2 : ℕ) / G (z, y))
    ∂ProbabilityTheory.gaussianReal 0 1

/-- The energy `∫ ½ |∇_w G(x, w)|² / G(x, w) dγₙ(w)` of the section `w ↦ G (x, w)`. -/
def gaussianEnergyProdRightSection
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (1 / 2 : ℝ) *
      ((∑ j : Fin n, (gradient' (fun w : Fin n → ℝ => G (x, w)) y j) ^ (2 : ℕ)) / G (x, y))
    ∂Gaussian.coordinateGaussian n

/-- Entropy tensorization on `ℝ × ℝⁿ` with measure `γ₁ ⊗ γₙ`: for every positive `C¹` function `G`,
the entropy of `G` is at most the integrated entropy of its sections `z ↦ G (z, y)` plus the
integrated entropy of its sections `w ↦ G (x, w)`.

No integrability is assumed and the integrals are Bochner integrals (`0` on non-integrable
functions), so this universal statement claims more than the textbook inequality; it is used only
as a hypothesis. -/
def MooGaussianCoordinateEntropyTensorizationProd : Prop :=
  ∀ n (G : ℝ × (Fin n → ℝ) → ℝ),
    (∀ p, 0 < G p) →
    ContDiff ℝ 1 G →
    gaussianEntropyProd n G ≤
      ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n +
      ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1

/-- The energy decomposition on `ℝ × ℝⁿ`: for every positive `C¹` function `G`, the integrated
section energies sum to at most `½ ∫ (|∂₁G|² + |∇₂G|²)/G d(γ₁ ⊗ γₙ)`. Fubini gives equality
when both integrands are integrable.

No integrability is assumed and the integrals are Bochner integrals (`0` on non-integrable
functions), so this universal statement claims more than Fubini's theorem gives; it is used only
as a hypothesis. -/
def MooGaussianCoordinateEnergyProdDecomposition : Prop :=
  ∀ n (G : ℝ × (Fin n → ℝ) → ℝ),
    (∀ p, 0 < G p) →
    ContDiff ℝ 1 G →
    (∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) +
      (∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) ≤
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))

lemma contDiff_leftSection_of_prod
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G) (y : Fin n → ℝ) :
    ContDiff ℝ 1 (fun z : ℝ => G (z, y)) := by
  let sy : ℝ → ℝ × (Fin n → ℝ) := fun z => (z, y)
  have hsy : ContDiff ℝ 1 sy := by
    exact contDiff_id.prodMk contDiff_const
  exact hG.comp hsy

lemma contDiff_rightSection_of_prod
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G) (x : ℝ) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => G (x, y)) := by
  let sx : (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun y => (x, y)
  have hsx : ContDiff ℝ 1 sx := by
    exact contDiff_const.prodMk contDiff_id
  exact hG.comp hsx

lemma pos_leftSection_of_prod
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    (hGpos : ∀ p, 0 < G p) (y : Fin n → ℝ) :
    ∀ z, 0 < G (z, y) := by
  intro z
  exact hGpos (z, y)

lemma pos_rightSection_of_prod
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ}
    (hGpos : ∀ p, 0 < G p) (x : ℝ) :
    ∀ y, 0 < G (x, y) := by
  intro y
  exact hGpos (x, y)

end

end Gaussian
