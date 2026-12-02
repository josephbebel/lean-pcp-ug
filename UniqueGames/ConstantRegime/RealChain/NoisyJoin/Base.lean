import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Reduction
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.MixedReduction

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.Base

Base-dimension (`R = 1`) consequences for the recursive noisy join proof.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem avg_gaussianMean_abs_longCodePaperRealChainPoly_le_sum_normSq_one
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (s : Finset (LongCodePoint q (0 + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (0 + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d) :
    let h :=
      longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c
    Probability.avg (fun x : LongCodePoint q (0 + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d h 0 x y| ^ (3 : ℕ)))
      ≤
    (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
  let k : Fin (0 + 1) := 0
  have hred :
      let h :=
        longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c
      Probability.avg (fun x : LongCodePoint q (0 + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d h k.1 x y| ^ (3 : ℕ)))
        ≤
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c
                xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ))) :=
    avg_gaussianMean_abs_longCodePaperRealChainPoly_le_avg_gaussianMean_activeScaledSqMass
      (q := q) (R := 0) hη hdisc k s hs c hc d hsdeg
  have hmix :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          Probability.avg (fun xt : LongCodePoint q 0 =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ)))
        ≤
      (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) :=
    gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_sum_normSq_zero
      (q := q) (η := η) hη k s hs c hc
  have htail :
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c
                xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ)))
        =
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ))) := by
    refine avg_congr ?_
    intro xt
    simpa using
      gaussianMean_longCodePointTailGaussian_eq_of_integrable
        (q := q) (R := 0) k
        (fun yt =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
            ^ (3 / 2 : ℝ))
        (integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
          (q := q) (R := 0) (η := η) hη k s hs c hc xt)
  have hcomm :
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ)))
        =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          Probability.avg (fun xt : LongCodePoint q 0 =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ))) := by
    rw [avg_gaussianMean_comm
      (n := longCodePaperRealGaussianDim q 0)
      (g := fun xt (yt : Fin (longCodePaperRealGaussianDim q 0) → ℝ) =>
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
          ^ (3 / 2 : ℝ))
      (hg_int := fun xt =>
        integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
          (q := q) (R := 0) (η := η) hη k s hs c hc xt)]
  have hred' :
      Probability.avg (fun x : LongCodePoint q (0 + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c) 0 x y| ^ (3 : ℕ)))
        ≤
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c
                xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ))) := by
    simpa [k] using hred
  calc
    Probability.avg (fun x : LongCodePoint q (0 + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c) 0 x y| ^ (3 : ℕ)))
        ≤
    Probability.avg (fun xt : LongCodePoint q 0 =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
        (fun y =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c
              xt (longCodePointTailGaussian (q := q) k y))) ^ (3 / 2 : ℝ))) := hred'
    _ = Probability.avg (fun xt : LongCodePoint q 0 =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
            (fun yt =>
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
                ^ (3 / 2 : ℝ))) := htail
    _ = Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            Probability.avg (fun xt : LongCodePoint q 0 =>
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
                ^ (3 / 2 : ℝ))) := hcomm
    _ ≤ (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := hmix

theorem avg_gaussianMean_abs_longCodePaperRealChainPoly_succ_le_sum_normSq_one
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (s : Finset (LongCodePoint q (0 + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (0 + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d) :
    let h :=
      longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c
    Probability.avg (fun x : LongCodePoint q (0 + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d h (0 + 1) x y|
            ^ (3 : ℕ)))
      ≤
    (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
  let k : Fin (0 + 1) := 0
  have hred :
      let h :=
        longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c
      Probability.avg (fun x : LongCodePoint q (0 + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d h (k.1 + 1) x y|
              ^ (3 : ℕ)))
        ≤
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ))) :=
    avg_gaussianMean_abs_longCodePaperRealChainPoly_succ_le_avg_gaussianMean_activeScaledSqMass
      (q := q) (R := 0) hη hgauss k s hs c hc d hsdeg
  have hmix :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          Probability.avg (fun xt : LongCodePoint q 0 =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ)))
        ≤
      (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) :=
    gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_sum_normSq_zero
      (q := q) (η := η) hη k s hs c hc
  have hcomm :
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ)))
        =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          Probability.avg (fun xt : LongCodePoint q 0 =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ))) := by
    rw [avg_gaussianMean_comm
      (n := longCodePaperRealGaussianDim q 0)
      (g := fun xt (yt : Fin (longCodePaperRealGaussianDim q 0) → ℝ) =>
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
          ^ (3 / 2 : ℝ))
      (hg_int := fun xt =>
        integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
          (q := q) (R := 0) (η := η) hη k s hs c hc xt)]
  have hred' :
      Probability.avg (fun x : LongCodePoint q (0 + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d
              (longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c) (0 + 1) x y|
              ^ (3 : ℕ)))
        ≤
      Probability.avg (fun xt : LongCodePoint q 0 =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
              ^ (3 / 2 : ℝ))) := by
    simpa [k] using hred
  calc
    Probability.avg (fun x : LongCodePoint q (0 + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c) (0 + 1) x y|
            ^ (3 : ℕ)))
        ≤
    Probability.avg (fun xt : LongCodePoint q 0 =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
            ^ (3 / 2 : ℝ))) := hred'
    _ = Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
          (fun yt =>
            Probability.avg (fun xt : LongCodePoint q 0 =>
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
                ^ (3 / 2 : ℝ))) := hcomm
    _ ≤ (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := hmix

end

end UniqueGames.ConstantRegime
