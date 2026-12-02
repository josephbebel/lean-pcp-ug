import Invariance.Mossel.Borell.Diagonal.CommonScalar

/-!
# Orthogonal-diagonal reduction for Mossel's extended Borell corollary

The proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*,
reduces the general cross-covariance contraction case to the diagonal common-scalar case by
orthogonal changes of Gaussian coordinates and a singular value decomposition (SVD) of the
cross-covariance matrix.

This file proves the transfer theorem that applies after the SVD: given
`BorellOrthogonalDiagonalReduction` data, the extended Borell conclusion follows. The data is
built from an orthogonal-diagonal joint law in `Invariance.Mossel.Borell.Orthogonal.JointLaw`,
and from SVD data of the cross-covariance operator in the `Invariance.Mossel.Borell.SVD` modules.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

variable {n : ℕ}

/--
Gaussian means are invariant under a measure-preserving measurable equivalence
of the standard Gaussian product space.

This is the analytic part of the orthogonal-change-of-variables step in
Mossel's Corollary 5.2.
-/
lemma gaussianMean_comp_measurableEquiv_preserving
    (e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ))
    (he : MeasurePreserving e (gaussianPi n) (gaussianPi n))
    (f : (Fin n → ℝ) → ℝ) :
    gaussianMean n (fun x => f (e x)) = gaussianMean n f := by
  simpa [gaussianMean] using
    (MeasurePreserving.integral_comp' (μ := gaussianPi n) (ν := gaussianPi n)
      he (g := f))

/--
The diagonalization data supplied by the SVD and orthogonal-invariance step in the proof of
Mossel's Corollary 5.2.

The value `V` is the original Gaussian joint expectation.  The fields say that,
after Gaussian-measure-preserving coordinate changes on the two sides, `V` is a
diagonal product stability with correlations `ρ * s_i` and `s_i² ≤ 1`.
-/
structure BorellOrthogonalDiagonalReduction
    (n : ℕ) (ρ : ℝ) (f g : (Fin n → ℝ) → ℝ) (V : ℝ) where
  s : Fin n → ℝ
  coeff_sq_le : ∀ i, s i ^ 2 ≤ 1
  leftMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)
  rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)
  left_preserving : MeasurePreserving leftMap (gaussianPi n) (gaussianPi n)
  right_preserving : MeasurePreserving rightMap (gaussianPi n) (gaussianPi n)
  value_eq :
    V =
      diagonalGaussianProductStability n (fun i => ρ * s i)
        (fun x => f (leftMap x)) (fun y => g (rightMap y))

/--
Orthogonal-diagonal transfer form of Mossel's Corollary 5.2, for `0 < ρ < 1`: given a
`BorellOrthogonalDiagonalReduction` for `f`, `g` and the value `V`, the bounds
`stabThrMin₂ ρ μ ν ≤ V ≤ stabThrMax₂ ρ μ ν` follow from the diagonal common-scalar theorem.
-/
theorem mossel_cor_bor_extended_from_orthogonalDiagonalReduction
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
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
    mossel_cor_bor_extended_diagonal_commonScalar
      (n := n) ρ hρ hred.s hred.coeff_sq_le fDiag gDiag μ ν
      hfDiag_meas hgDiag_meas hfDiag_range hgDiag_range hfDiag_mean hgDiag_mean
  constructor
  · rw [hred.value_eq]
    exact hdiag.1
  · rw [hred.value_eq]
    exact hdiag.2

end

end Invariance.Mossel
