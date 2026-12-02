import UniqueGames.ConstantRegime.Coordinates.Active.MomentAveraged
import UniqueGames.ConstantRegime.Coordinates.Direct.Witness

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.CubicReduction

Reduction of the direct concrete cubic bound to the corrected active-label moment package.

The local pointwise bounds are in `UniqueGames.ConstantRegime.Coordinates.Active.MomentBounds`,
and the averaged `x,z` transport is in `UniqueGames.ConstantRegime.Coordinates.Active.MomentAveraged`.

The reduction requires three inputs:

* pointwise integrability of the Gaussian block cube;
* pointwise integrability of `V^(3/2)`;
* the scaled averaged `V^(3/2)` bound.

From those, the direct concrete combined cubic bound follows.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

def MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R, ∀ x : LongCodePoint q R,
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            |longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d i h x z| ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R))

def MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R, ∀ x : LongCodePoint q R,
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R))

def MooUniformQaryPaperCoordinateCombinedActiveMomentBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        (Real.sqrt q + 2) *
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  (longCodePaperCoordinateActiveLabelNormSqMass
                    (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateCombinedCubicReductionPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q ∧
    MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q ∧
    MooUniformQaryPaperCoordinateCombinedActiveMomentBound q

theorem mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_activeMomentPackage
    {q : ℕ} [NeZero q]
    (hpack : MooUniformQaryPaperCoordinateCombinedCubicReductionPackage q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q := by
  rcases hpack with ⟨hblock_int, hV_int, hmoment⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x z)) +
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant
        (q := q) (R := R) γ d i h x)
      ≤
    (Real.sqrt q + 2) *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))) := by
        exact
          avg_combinedPaperCoordinateCubicMajorants_le_sqrt_q_add_two_mul
            (q := q) (R := R) γ d i h
            (hblock_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i)
            (hV_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i)
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
        exact hmoment γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i

end

end UniqueGames.ConstantRegime
