import UniqueGames.ConstantRegime.RealChain.WeightedSecondMoment
import UniqueGames.ConstantRegime.RealChain.Endgame.HypercontractiveReduction

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.WeightedHypercontractive

Downstream cubic reductions from the **correct** weighted second-moment law.

The corrected real-basis chain has exact `L²` mass equal to the weighted low-degree influence
of `(T_{1-γ} Q)^{≤ d}`. This is enough for the final cubic bounds because weighted influence is
monotone in the weight parameter and therefore bounded by the ordinary low-degree influence.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryPaperRealChainDiscreteCubicBound_of_weightedSecondMoment_and_hypercontractive
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryPaperRealChainWeightedSecondMomentLaw q)
    (hHC : MooUniformQaryPaperRealChainDiscreteHypercontractive q) :
    MooUniformQaryPaperRealChainDiscreteCubicBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hhc :=
    hHC γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hL2eq :=
    hL2 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hle :=
    mooUniformQaryPaperRealChainWeightedSecondMomentLaw_le_influence
      (q := q) (R := R) (γ := γ) (by linarith) (by linarith) d h i
  have hweighted_nonneg :
      0 ≤ longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
    unfold longCodeLowDegreeWeightedInfluence
    refine Finset.sum_nonneg ?_
    intro β hβ
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    positivity
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y))
      ≤
    (8 * Real.sqrt q) ^ d *
      (Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ) := hhc
    _ =
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i) ^ (3 / 2 : ℝ) := by
        rw [hL2eq]
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hweighted_nonneg hle (by positivity))
          (by positivity)

theorem mooUniformQaryPaperRealChainGaussianCubicBound_of_weightedSecondMoment_and_hypercontractive
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryPaperRealChainWeightedSecondMomentLaw q)
    (hHC : MooUniformQaryPaperRealChainGaussianHypercontractive q) :
    MooUniformQaryPaperRealChainGaussianCubicBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hhc :=
    hHC γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hL2eq :=
    hL2 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hle :=
    mooUniformQaryPaperRealChainWeightedSecondMomentLaw_le_influence
      (q := q) (R := R) (γ := γ) (by linarith) (by linarith) d h i
  have hweighted_nonneg :
      0 ≤ longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
    unfold longCodeLowDegreeWeightedInfluence
    refine Finset.sum_nonneg ?_
    intro β hβ
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    positivity
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))
      ≤
    (8 * Real.sqrt q) ^ d *
      (Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ) := hhc
    _ =
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i) ^ (3 / 2 : ℝ) := by
        rw [hL2eq]
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hweighted_nonneg hle (by positivity))
          (by positivity)

end

end UniqueGames.ConstantRegime
