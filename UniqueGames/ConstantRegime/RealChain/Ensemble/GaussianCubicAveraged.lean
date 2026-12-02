import UniqueGames.ConstantRegime.RealChain.Ensemble.Averaged

/-!
# UniqueGames.ConstantRegime.RealChain.Ensemble.GaussianCubicAveraged

Averaged consequences of the corrected real-Gaussian cubic pointwise bound.

The corrected active real-Gaussian block is pointwise controlled by the discrete cubic majorant
up to a factor of `2`. Integrability of the two majorants permits averaging the comparison
over the outer Gaussian coordinates and then over the discrete input.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem gaussianMean_longCodePaperRealGaussianCubicMajorant_le_two_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z => longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z)
      ≤
    2 *
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z) := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [← integral_const_mul]
  exact integral_mono
    (integrable_longCodePaperRealGaussianCubicMajorant γ d k h x)
    ((integrable_longCodePaperCoordinateDiscreteCubicMajorant γ d k h x).const_mul 2)
    (longCodePaperRealGaussianCubicMajorant_le_two_mul_discreteCubicMajorant γ d k h x)

theorem avg_gaussianMean_longCodePaperRealGaussianCubicMajorant_le_two_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z))
      ≤
    2 *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x z)) := by
  refine le_trans (Slice.avg_le_avg_of_mono (fun x _ => by
    exact gaussianMean_longCodePaperRealGaussianCubicMajorant_le_two_mul
      (q := q) (R := R) γ d k h x)) ?_
  exact le_of_eq (Probability.avg_const_mul
    (f := fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z))
    (c := 2))

theorem mooUniformQaryPaperCoordinateRealGaussianCubicBound_le_two_mul_of_discrete
    {q : ℕ} [NeZero q]
    (hdisc3 : MooUniformQaryPaperCoordinateRealDiscreteCubicBound q) :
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
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperRealGaussianCubicMajorant
                (q := q) (R := R) γ d i h x z))
            ≤
          2 * (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hgauss :=
    avg_gaussianMean_longCodePaperRealGaussianCubicMajorant_le_two_mul
      (q := q) (R := R) γ d i h
  have hdisc :=
    hdisc3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hdisc' :
      2 *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x z))
        ≤
      2 * ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left hdisc (by positivity)
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperRealGaussianCubicMajorant
          (q := q) (R := R) γ d i h x z))
      ≤
    2 *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x z)) := hgauss
    _ ≤
      2 * ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := hdisc'
    _ =
      2 * (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          ring

end

end UniqueGames.ConstantRegime
