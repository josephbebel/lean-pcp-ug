import UniqueGames.ConstantRegime.Coordinates.Active.MomentBounds
import ForMathlib.MeasureTheory.NormSqLpThreeHalves

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.MomentCoeffLp

Coefficientwise `L^3` reductions for the corrected active label mass.

This file specializes the abstract `L^(3/2)` inequality from
`ForMathlib.MeasureTheory.NormSqLpThreeHalves` to the paper-coordinate active label
coefficients.

For a fixed outer point `x`, if each complex label coefficient has an `L^3` bound over the full
paper Gaussian space, then the corrected mass

`V(z) = longCodePaperCoordinateActiveLabelNormSqMass ... x z`

has the corresponding `L^(3/2)` bound.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem integral_activeLabelNormSqMass_rpow_threeHalves_le_of_labelCubeBounds
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hc_mem :
      ∀ a : LongCodePaperGaussianLabel q,
        MemLp
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z)
          3
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)))
    (C : ℝ)
    (m2 : LongCodePaperGaussianLabel q → ℝ)
    (hC : 0 ≤ C)
    (hm2 : ∀ a, 0 ≤ m2 a)
    (hcube :
      ∀ a : LongCodePaperGaussianLabel q,
        ∫ z, ‖longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := R) γ d k h a x z‖ ^ (3 : ℝ)
          ∂(Gaussian.gaussianPi (longCodePaperGaussianDim q R))
          ≤
        C * (m2 a) ^ (3 / 2 : ℝ)) :
    ∫ z,
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ)
      ∂(Gaussian.gaussianPi (longCodePaperGaussianDim q R))
      ≤
    C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
  simpa [longCodePaperCoordinateActiveLabelNormSqMass] using
    integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds
      (μ := Gaussian.gaussianPi (longCodePaperGaussianDim q R))
      (ι := LongCodePaperGaussianLabel q)
      (c := fun a z =>
        longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z)
      hc_mem C m2 hC hm2 hcube

theorem gaussianMean_activeLabelNormSqMass_rpow_threeHalves_le_of_labelCubeBounds
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hc_mem :
      ∀ a : LongCodePaperGaussianLabel q,
        MemLp
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z)
          3
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)))
    (C : ℝ)
    (m2 : LongCodePaperGaussianLabel q → ℝ)
    (hC : 0 ≤ C)
    (hm2 : ∀ a, 0 ≤ m2 a)
    (hcube :
      ∀ a : LongCodePaperGaussianLabel q,
        ∫ z, ‖longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := R) γ d k h a x z‖ ^ (3 : ℝ)
          ∂(Gaussian.gaussianPi (longCodePaperGaussianDim q R))
          ≤
        C * (m2 a) ^ (3 / 2 : ℝ)) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
      ≤
    C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
  simpa [Gaussian.gaussianMean] using
    integral_activeLabelNormSqMass_rpow_threeHalves_le_of_labelCubeBounds
      (q := q) (R := R) γ d k h x hc_mem C m2 hC hm2 hcube

end

end UniqueGames.ConstantRegime
