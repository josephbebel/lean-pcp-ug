import UniqueGames.ConstantRegime.Coordinates.Inactive.Reduction
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveScalarGap
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Weighted

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.WeightedScalarGap

Selected-`lam`, fixed-`γ = mooPaperWolffGamma q` weighted scalar-gap core.

This file defines a one-dimensional Gaussian profile for the selected corrected-mass
weight, its values at the full active-label variance and the baseline real-chain variance,
and their difference. The difference vanishes when the two variances agree, in particular
under the stated off-coordinate condition that both vanish. These identities do not give
a pointwise upper bound for the inactive corrected quadratic mass `|ζ''(B)| * V`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- The selected one-dimensional corrected-mass profile at mean `m` and variance `s`. -/
def longCodePaperCoordinateSelectedCorrectedMassScalarProfile
    {q : ℕ} [NeZero q] (η m s : ℝ) : ℝ :=
  Gaussian.gaussianMean 1
    (fun y =>
      |iteratedDeriv 2
          (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η))
          ((1 / (q : ℝ) + m) + Real.sqrt s * y 0)|)

/-- The "upper" selected corrected-mass variance on the inactive slice: the full active label
norm-square mass. -/
def longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceHi
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateActiveLabelNormSqMass
    (q := q) (R := R) γ d i h x
    (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)

/-- The "lower" selected corrected-mass variance on the inactive slice: the baseline real-chain
square mass. -/
def longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  ∑ u : LongCodePaperRealCoord q,
    (longCodePaperCoordinateDiscreteRealCoeff
      (q := q) (R := R) γ d i h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) u) ^ (2 : ℕ)

/-- Exact selected corrected-mass scalar-gap integrand on the inactive slice. -/
def longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand
    {q R : ℕ} [NeZero q]
    (η γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let m := B - 1 / (q : ℝ)
  let sHi :=
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceHi
      (q := q) (R := R) γ d i h x yr
  let sLo :=
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
      (q := q) (R := R) γ d i h x yr
  longCodePaperCoordinateSelectedCorrectedMassScalarProfile (q := q) η m sHi -
    longCodePaperCoordinateSelectedCorrectedMassScalarProfile (q := q) η m sLo

/-- Off-coordinate support compatibility condition for the selected weighted scalar-gap core. -/
def longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapOffCoordinateSupport
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : Prop :=
  longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceHi
      (q := q) (R := R) γ d i h x yr = 0 ∧
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
      (q := q) (R := R) γ d i h x yr = 0

lemma longCodePaperCoordinateSelectedCorrectedMassScalarProfile_zero
    {q : ℕ} [NeZero q] (η m : ℝ) :
    longCodePaperCoordinateSelectedCorrectedMassScalarProfile (q := q) η m 0 =
      |iteratedDeriv 2
          (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η))
          (1 / (q : ℝ) + m)| := by
  unfold longCodePaperCoordinateSelectedCorrectedMassScalarProfile
  rw [Real.sqrt_zero]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simp

lemma longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand_eq_zero_of_variance_eq
    {q R : ℕ} [NeZero q]
    (η γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ)
    (hvar :
      longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceHi
          (q := q) (R := R) γ d i h x yr
        =
      longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarVarianceLo
          (q := q) (R := R) γ d i h x yr) :
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand
        (q := q) (R := R) η γ d i h x yr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand
  rw [hvar]
  ring

lemma longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand_eq_zero_of_offCoordinateSupport
    {q R : ℕ} [NeZero q]
    (η γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ)
    (hoff :
      longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapOffCoordinateSupport
        (q := q) (R := R) γ d i h x yr) :
      longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand
        (q := q) (R := R) η γ d i h x yr
      =
    0 := by
  rcases hoff with ⟨hsHi, hsLo⟩
  exact
    longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand_eq_zero_of_variance_eq
      (q := q) (R := R) η γ d i h x yr (hsHi.trans hsLo.symm)

/-!
Known false attempted bridge:

the pointwise comparison

`longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
    ≤ longCodePaperCoordinateInactiveActiveSelectedCorrectedMassScalarGapIntegrand`

is intentionally omitted. The selected corrected-mass scalar profile does not pointwise dominate
`|ζ''(B)| * V` on the raw inactive slice. The replacement is the signed
averaged real-chain comparison in
`UniqueGames.ConstantRegime.RealChain.Endgame.SelectedWolffReduction`.
-/

end

end UniqueGames.ConstantRegime
