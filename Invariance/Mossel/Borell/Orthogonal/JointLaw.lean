import Invariance.Mossel.Borell.Orthogonal.ReductionClosed

/-!
# Measure-level orthogonal diagonal Borell reduction

This file states the step after the singular value decomposition (SVD) in the proof of Corollary
5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, at the level of joint laws.
The original Gaussian pair is represented as the image of a diagonal Gaussian pair under
Gaussian-measure-preserving orthogonal coordinate changes (`BorellOrthogonalDiagonalJointLaw`).
The change of variables is done once for the law and then applies to arbitrary measurable test
functions.

For an arbitrary jointly Gaussian pair whose cross-covariance operator norm is bounded by `ρ`,
this joint-law equality is constructed from SVD data in the `Invariance.Mossel.Borell.SVD`
modules.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

variable {n : ℕ}

/--
The map sending a diagonal Gaussian pair `(xᵢ, yᵢ)ᵢ` to `(leftMap x, rightMap y)`. In the SVD
step of the proof of Mossel's Corollary 5.2, `leftMap` and `rightMap` are the two orthogonal
coordinate changes, and this map returns to the original coordinates.
-/
def orthogonalDiagonalPairMap
    (leftMap rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)) :
    (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
  fun xy =>
    (leftMap (fun i => (xy i).1),
      rightMap (fun i => (xy i).2))

/-- The orthogonal-diagonal pair map is measurable. -/
lemma measurable_orthogonalDiagonalPairMap
    (leftMap rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)) :
    Measurable (orthogonalDiagonalPairMap (n := n) leftMap rightMap) := by
  have hfst : Measurable fun xy : Fin n → ℝ × ℝ => (fun i => (xy i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hsnd : Measurable fun xy : Fin n → ℝ × ℝ => (fun i => (xy i).2) :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  exact Measurable.prodMk (leftMap.measurable.comp hfst) (rightMap.measurable.comp hsnd)

/--
The joint law obtained from a diagonal Gaussian pair by the SVD orthogonal
coordinate changes.
-/
def orthogonalDiagonalGaussianJoint (n : ℕ) (ρ : ℝ) (s : Fin n → ℝ)
    (leftMap rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (diagonalBivariateGaussianPi n (fun i => ρ * s i)).map
    (orthogonalDiagonalPairMap (n := n) leftMap rightMap)

/--
Integration against the orthogonal-diagonal joint law is exactly diagonal
Gaussian product stability after composing the test functions with the two
orthogonal coordinate changes.
-/
theorem integral_orthogonalDiagonalGaussianJoint_eq_diagonalProductStability
    (ρ : ℝ) (s : Fin n → ℝ)
    (leftMap rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ))
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2
        ∂(orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap))
      =
    diagonalGaussianProductStability n (fun i => ρ * s i)
      (fun x => f (leftMap x)) (fun y => g (rightMap y)) := by
  let T := orthogonalDiagonalPairMap (n := n) leftMap rightMap
  let H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xy => f xy.1 * g xy.2
  have hT : Measurable T :=
    measurable_orthogonalDiagonalPairMap (n := n) leftMap rightMap
  have hH : Measurable H := by
    exact (hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)
  calc
    (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2
        ∂(orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap))
        =
      ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), H xy
        ∂((diagonalBivariateGaussianPi n (fun i => ρ * s i)).map T) := by
          rfl
    _ =
      ∫ xy : Fin n → ℝ × ℝ, H (T xy)
        ∂(diagonalBivariateGaussianPi n (fun i => ρ * s i)) := by
          exact integral_map hT.aemeasurable hH.aestronglyMeasurable
    _ =
      diagonalGaussianProductStability n (fun i => ρ * s i)
        (fun x => f (leftMap x)) (fun y => g (rightMap y)) := by
          rfl

/--
The result of the SVD/orthogonalization step in the proof of Mossel's Corollary 5.2, as an
equality of joint laws: `joint` is the image of the diagonal Gaussian law with correlations
`ρ * s i` (`s i² ≤ 1`) under two Gaussian-measure-preserving coordinate changes.
-/
structure BorellOrthogonalDiagonalJointLaw
    (n : ℕ) (ρ : ℝ) (joint : Measure ((Fin n → ℝ) × (Fin n → ℝ))) where
  s : Fin n → ℝ
  coeff_sq_le : ∀ i, s i ^ 2 ≤ 1
  leftMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)
  rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)
  left_preserving : MeasurePreserving leftMap (gaussianPi n) (gaussianPi n)
  right_preserving : MeasurePreserving rightMap (gaussianPi n) (gaussianPi n)
  law_eq :
    joint = orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap

namespace BorellOrthogonalDiagonalJointLaw

/--
Convert a measure-level orthogonal-diagonal joint law into the per-function reduction data
`BorellOrthogonalDiagonalReduction` for the test functions `f`, `g`.
-/
def toReduction
    {ρ : ℝ} {joint : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    BorellOrthogonalDiagonalReduction n ρ f g
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint) where
  s := H.s
  coeff_sq_le := H.coeff_sq_le
  leftMap := H.leftMap
  rightMap := H.rightMap
  left_preserving := H.left_preserving
  right_preserving := H.right_preserving
  value_eq := by
    rcases H with
      ⟨s, coeff_sq_le, leftMap, rightMap, left_preserving, right_preserving, law_eq⟩
    dsimp at law_eq ⊢
    rw [law_eq]
    exact integral_orthogonalDiagonalGaussianJoint_eq_diagonalProductStability
      (n := n) ρ s leftMap rightMap f g hf_meas hg_meas

end BorellOrthogonalDiagonalJointLaw

/--
Strict-correlation joint-law form of Mossel's Corollary 5.2.

Once the SVD step has identified the original joint Gaussian law with an
orthogonal image of a diagonal law, the extended Borell bounds follow.
-/
theorem mossel_cor_bor_extended_from_orthogonalDiagonalJointLaw
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (joint : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν)
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint) :
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint)
        ≤ stabThrMax₂ ρ μ ν := by
  exact mossel_cor_bor_extended_from_orthogonalDiagonalReduction
    (n := n) ρ hρ f g μ ν
    (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint)
    hf_meas hg_meas hf_range hg_range hf_mean hg_mean
    (H.toReduction f g hf_meas hg_meas)

/--
Closed-interval joint-law form of Mossel's Corollary 5.2: for `0 ≤ ρ ≤ 1`, if `joint` is an
orthogonal image of a diagonal Gaussian law, then `E_joint[f(X) g(Y)]` lies between the Borell
threshold bounds `stabThrMin₂ ρ μ ν` and `stabThrMax₂ ρ μ ν`.
-/
theorem mossel_cor_bor_extended_closed_from_orthogonalDiagonalJointLaw
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (joint : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν)
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint) :
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint)
        ≤ stabThrMax₂ ρ μ ν := by
  exact mossel_cor_bor_extended_closed_from_orthogonalDiagonalReduction
    (n := n) ρ hρ f g μ ν
    (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint)
    hf_meas hg_meas hf_range hg_range hf_mean hg_mean
    (H.toReduction f g hf_meas hg_meas)

end

end Invariance.Mossel
