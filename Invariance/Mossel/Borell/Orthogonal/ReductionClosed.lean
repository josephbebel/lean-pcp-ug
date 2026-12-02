import Invariance.Mossel.Borell.Diagonal.CommonScalarClosed
import Invariance.Mossel.Borell.Orthogonal.Reduction

/-!
# Closed-interval orthogonal-diagonal Borell reduction

This file extends the post-SVD transfer form of Corollary 5.2 of Mossel, *Gaussian bounds for
noise correlation of functions*, to the full interval `0 ≤ ρ ≤ 1`.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

variable {n : ℕ}

/--
Closed-interval orthogonal-diagonal transfer form of Mossel's Corollary 5.2.

Once SVD/orthogonal invariance gives a
`BorellOrthogonalDiagonalReduction`, the extended Borell conclusion follows
for every `0 ≤ ρ ≤ 1`.
-/
theorem mossel_cor_bor_extended_closed_from_orthogonalDiagonalReduction
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (f g : (Fin n → ℝ) → ℝ) (μ ν V : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν)
    (hred : BorellOrthogonalDiagonalReduction n ρ f g V) :
    stabThrMin₂ ρ μ ν ≤ V ∧ V ≤ stabThrMax₂ ρ μ ν := by
  let fDiag : (Fin n → ℝ) → ℝ := fun x => f (hred.leftMap x)
  let gDiag : (Fin n → ℝ) → ℝ := fun x => g (hred.rightMap x)
  have hfDiag_meas : Measurable fDiag := hf_meas.comp hred.leftMap.measurable
  have hgDiag_meas : Measurable gDiag := hg_meas.comp hred.rightMap.measurable
  have hfDiag_range : ∀ x, 0 ≤ fDiag x ∧ fDiag x ≤ 1 := fun x =>
    hf_range (hred.leftMap x)
  have hgDiag_range : ∀ x, 0 ≤ gDiag x ∧ gDiag x ≤ 1 := fun x =>
    hg_range (hred.rightMap x)
  have hfDiag_mean : gaussianMean n fDiag = μ := by
    rw [show fDiag = fun x => f (hred.leftMap x) by rfl]
    rw [gaussianMean_comp_measurableEquiv_preserving hred.leftMap hred.left_preserving f,
      hf_mean]
  have hgDiag_mean : gaussianMean n gDiag = ν := by
    rw [show gDiag = fun x => g (hred.rightMap x) by rfl]
    rw [gaussianMean_comp_measurableEquiv_preserving hred.rightMap hred.right_preserving g,
      hg_mean]
  have hdiag :=
    mossel_cor_bor_extended_diagonal_commonScalar_closed
      (n := n) ρ hρ hred.s hred.coeff_sq_le fDiag gDiag μ ν
      hfDiag_meas hgDiag_meas hfDiag_range hgDiag_range hfDiag_mean hgDiag_mean
  constructor
  · rw [hred.value_eq]
    exact hdiag.1
  · rw [hred.value_eq]
    exact hdiag.2

end

end Invariance.Mossel
