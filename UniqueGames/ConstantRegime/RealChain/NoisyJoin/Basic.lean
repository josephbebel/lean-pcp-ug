import UniqueGames.ConstantRegime.RealChain.NoisyJoin.LocalDecomposition
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Reduction
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.MixedReduction
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.TailRecursion
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Base
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.OuterSwap
import UniqueGames.ConstantRegime.RealChain.Gaussian.TailReduction
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.RealChain.Basis.Tensorized
import Gaussian.Measure.Range01.Shift

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.Basic

Recursive noisy-sequence join for the corrected real-basis replacement chain.

The one-step noisy local decomposition is formalized in
`UniqueGames.ConstantRegime.RealChain.NoisyJoin.LocalDecomposition`; the degree-`d` consequence is formalized in
`UniqueGames.ConstantRegime.RealChain.Basis.Tensorized`. This file proves the sequence-level
`join-hypercon` implication from the local affine discrete/Gaussian bounds to the noisy basis
inequality for symmetric coefficient families on the whole chain.

The Wolff endpoint specializes this recursive join theorem.
-/

namespace UniqueGames.ConstantRegime

open Gaussian

noncomputable section

/-- Rewrite the scaled chain-basis cubic average as the corresponding real chain polynomial cubic
average for a reconstructed symmetric coefficient family. -/
theorem avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_scaled_eq_poly
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (d k : ℕ)
    (s : Finset (LongCodePoint q R))
    (hsclosed : LongCodePointNegClosed s)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (c : LongCodePoint q R → ℂ)
    (hcsymm : LongCodePointConjSymmetric c) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              x y) ^ (3 : ℕ)))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R) (1 - η) d
            (longCodeSparseBasisSumR (q := q) (R := R) s c) k x y| ^ (3 : ℕ))) := by
  let h : LongCodeRealFunc q R :=
    longCodeSparseBasisSumR (q := q) (R := R) s c
  refine Probability.avg_eq_of_const ?_
  intro x
  refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
  funext y
  have hpoly :
      longCodePaperRealChainBasisSumC (q := q) (R := R) s k
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y
        =
      longCodePaperRealChainPolyC (q := q) (R := R) (1 - η) d h k x y := by
    symm
    simpa [h, sub_eq_add_neg] using
      longCodePaperRealChainPolyC_eq_sparseBasisSum
        (q := q) (R := R) s hsclosed c hcsymm (1 - η) d hsdeg k x y
  calc
    Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y) ^ (3 : ℕ)
      =
    Complex.abs (longCodePaperRealChainPolyC (q := q) (R := R) (1 - η) d h k x y) ^ (3 : ℕ) := by
        rw [hpoly]
    _ =
    |longCodePaperRealChainPoly (q := q) (R := R) (1 - η) d h k x y| ^ (3 : ℕ) := by
        rw [← abs_longCodePaperRealChainPoly_eq_cabs
          (q := q) (R := R) (γ := 1 - η) d h k x y]

/-- Dimension-by-dimension noisy join theorem in basis form. This keeps the induction hypothesis in
the exact shape needed by the tail-recursion reduction. -/
theorem mooUniformQaryPaperRealChainBasisHypercontractiveAt_of_localAffine_dim
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (hη0 : 0 < η)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (d : ℕ) (k : ℕ) (hk : k ≤ R)
    (s : Finset (LongCodePoint q R))
    (hsclosed : LongCodePointNegClosed s)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (c : LongCodePoint q R → ℂ)
    (hcsymm : LongCodePointConjSymmetric c) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              x y) ^ (3 : ℕ)))
      ≤
    (Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y))))
      ^ (3 / 2 : ℝ) := by
  have hη : η ≠ 0 := ne_of_gt hη0
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne R) with ⟨R0, rfl⟩
  revert d k hk s hsclosed hsdeg c hcsymm
  induction R0 with
  | zero =>
      intro d k hk s hsclosed hsdeg c hcsymm
      have hk' : k = 0 ∨ k = 1 := by
        omega
      have hnorm :
          Probability.avg (fun x : LongCodePoint q (0 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
              (fun y =>
                Complex.normSq
                  (longCodePaperRealChainBasisSumC (q := q) (R := 0 + 1) s k c x y)))
            =
          Finset.sum s (fun α => Complex.normSq (c α)) := by
        simpa using
          avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
            (q := q) (R := 0 + 1) s k hk c
      rw [hnorm]
      rcases hk' with rfl | rfl
      · calc
          Probability.avg (fun x : LongCodePoint q (0 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
              (fun y =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := 0 + 1) s 0
                    (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                    x y) ^ (3 : ℕ)))
            =
          Probability.avg (fun x : LongCodePoint q (0 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
              (fun y =>
                |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d
                  (longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c) 0 x y|
                  ^ (3 : ℕ))) := by
              simpa using
                avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_scaled_eq_poly
                  (q := q) (R := 0 + 1) (η := η) d 0 s hsclosed hsdeg c hcsymm
          _ ≤ (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
              simpa using
                avg_gaussianMean_abs_longCodePaperRealChainPoly_le_sum_normSq_one
                  (q := q) (η := η) hη hdisc s hsclosed c hcsymm d hsdeg
      · calc
          Probability.avg (fun x : LongCodePoint q (0 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
              (fun y =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := 0 + 1) s (0 + 1)
                    (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                    x y) ^ (3 : ℕ)))
            =
          Probability.avg (fun x : LongCodePoint q (0 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (0 + 1))
              (fun y =>
                |longCodePaperRealChainPoly (q := q) (R := 0 + 1) (1 - η) d
                  (longCodeSparseBasisSumR (q := q) (R := 0 + 1) s c) (0 + 1)
                  x y| ^ (3 : ℕ))) := by
              simpa using
                avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_scaled_eq_poly
                  (q := q) (R := 0 + 1) (η := η) d (0 + 1) s hsclosed hsdeg c hcsymm
          _ ≤ (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
              simpa using
                avg_gaussianMean_abs_longCodePaperRealChainPoly_succ_le_sum_normSq_one
                  (q := q) (η := η) hη hgauss s hsclosed c hcsymm d hsdeg
  | succ R1 ih =>
      intro d k hk s hsclosed hsdeg c hcsymm
      have hnorm :
          Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
              (fun y =>
                Complex.normSq
                  (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 2) s k c x y)))
            =
          Finset.sum s (fun α => Complex.normSq (c α)) := by
        simpa using
          avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
            (q := q) (R := R1 + 2) s k hk c
      rw [hnorm]
      by_cases hk0 : k = 0
      · subst hk0
        have hred :=
          avg_gaussianMean_abs_longCodePaperRealChainPoly_le_avg_gaussianMean_activeScaledSqMass
            (q := q) (R := R1 + 1) (η := η) hη hdisc ⟨0, by omega⟩ s hsclosed c hcsymm d hsdeg
        have hmid :=
          gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_activeMixedCube
            (q := q) (R := R1 + 1) (η := η) hη ⟨0, by omega⟩ s hsclosed c hcsymm
        have htail_eq :
            Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
                (fun y =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      ⟨0, by omega⟩ s c xt
                      (longCodePointTailGaussian (q := q) ⟨0, by omega⟩ y))) ^ (3 / 2 : ℝ))) =
            Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                (fun yt =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))) := by
          refine avg_congr ?_
          intro xt
          simpa using
            gaussianMean_longCodePointTailGaussian_eq_of_integrable
              (q := q) (R := R1 + 1) ⟨0, by omega⟩
              (fun yt =>
                (longCodePaperRealActiveScaledSqMass (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                    ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))
              (integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
                (q := q) (R := R1 + 1) (η := η) hη ⟨0, by omega⟩ s hsclosed c hcsymm xt)
        have hcomm :
            Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                (fun yt =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))) =
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
              (fun yt =>
                Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))) := by
          rw [avg_gaussianMean_comm
            (n := longCodePaperRealGaussianDim q (R1 + 1))
            (g := fun xt (yt : Fin (longCodePaperRealGaussianDim q (R1 + 1)) → ℝ) =>
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                  ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))
            (hg_int := fun xt =>
              integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
                (q := q) (R := R1 + 1) (η := η) hη ⟨0, by omega⟩ s hsclosed c hcsymm xt)]
        have htail :
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                    (fun yt =>
                      Complex.abs
                        (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                            ⟨0, by omega⟩ s)
                          0
                          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                            η ⟨0, by omega⟩ s c yk)
                          xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
              ≤
            Finset.sum s (fun α => Complex.normSq (c α)) := by
          exact
            gaussianMean_rpow_twoThird_avg_gaussianMean_abs_noisyTailBasisSum_le_sum_normSq_dim
              (q := q) (R := R1 + 1) (η := η)
              (hHC := by
                intro d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0
                simpa using ih d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0)
              d ⟨0, by omega⟩ s hsclosed hsdeg c hcsymm
        let F0 :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ :=
          fun yk =>
            (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                (fun yt =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                        ⟨0, by omega⟩ s)
                      0
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                        η ⟨0, by omega⟩ s c yk)
                      xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))
        let T0 : ℝ :=
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) F0
        have htail_pow :
            T0 ^ (3 / 2 : ℝ) ≤
              (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
          have hT0_nonneg : 0 ≤ T0 := by
            dsimp [T0, F0]
            exact gaussianMean_nonneg_of_nonneg (fun yk => by
              have havg_nonneg :
                  0 ≤
                    Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                        (fun yt =>
                          Complex.abs
                            (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                                ⟨0, by omega⟩ s)
                              0
                              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                                η ⟨0, by omega⟩ s c yk)
                              xt yt) ^ (3 : ℕ))) := by
                refine Probability.avg_nonneg ?_
                intro xt
                unfold Gaussian.gaussianMean _root_.gaussianMean
                exact MeasureTheory.integral_nonneg (fun yt => by positivity)
              exact Real.rpow_nonneg havg_nonneg _)
          have hT0 : T0 ≤ Finset.sum s (fun α => Complex.normSq (c α)) := by
            simpa [T0, F0] using htail
          exact Real.rpow_le_rpow hT0_nonneg hT0 (by positivity)
        have houter :
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk =>
                    (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                      Complex.abs
                        (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                            ⟨0, by omega⟩ s)
                          0
                          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                            η ⟨0, by omega⟩ s c yk)
                          xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ))
              ≤
            T0 ^ (3 / 2 : ℝ) := by
          simpa [longCodePaperRealChainNoisyTailBasisCubeAvg,
              longCodePaperRealChainNoisyTailBasisOuterSwapInner,
              longCodePaperRealChainNoisyTailBasisOuterSwapLhs,
              longCodePaperRealChainNoisyTailBasisOuterSwapRhs, T0, F0] using
            gaussianMean_outer_swap_noisyTailBasisSum
              (q := q) (R := R1 + 1) (η := η) hη ⟨0, by omega⟩ s hsclosed c hcsymm
        have hred' :
            Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
                (fun y =>
                  |longCodePaperRealChainPoly (q := q) (R := R1 + 2) (1 - η) d
                    (longCodeSparseBasisSumR (q := q) (R := R1 + 2) s c) 0 x y| ^ (3 : ℕ)))
              ≤
            Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
                (fun y =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      ⟨0, by omega⟩ s c xt
                      (longCodePointTailGaussian (q := q) ⟨0, by omega⟩ y))) ^ (3 / 2 : ℝ))) := by
          simpa using hred
        calc
          Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
              (fun y =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 2) s 0
                    (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                    x y) ^ (3 : ℕ)))
            =
          Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
              (fun y =>
                |longCodePaperRealChainPoly (q := q) (R := R1 + 2) (1 - η) d
                  (longCodeSparseBasisSumR (q := q) (R := R1 + 2) s c) 0 x y|
                  ^ (3 : ℕ))) := by
            simpa using
              avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_scaled_eq_poly
                (q := q) (R := R1 + 2) (η := η) d 0 s hsclosed hsdeg c hcsymm
          _ ≤
          Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
              (fun y =>
                (longCodePaperRealActiveScaledSqMass (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                    ⟨0, by omega⟩ s c xt
                    (longCodePointTailGaussian (q := q) ⟨0, by omega⟩ y))) ^ (3 / 2 : ℝ))) := hred'
          _ =
          Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
              (fun yt =>
                (longCodePaperRealActiveScaledSqMass (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                    ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))) := htail_eq
          _ =
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
            (fun yt =>
              Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                (longCodePaperRealActiveScaledSqMass (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                    ⟨0, by omega⟩ s c xt yt)) ^ (3 / 2 : ℝ))) := hcomm
          _ ≤
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
            (fun yt =>
              (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                    Complex.abs
                      (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                        (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                          ⟨0, by omega⟩ s)
                        0
                        (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                          η ⟨0, by omega⟩ s c yk)
                        xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)) := hmid
          _ ≤ T0 ^ (3 / 2 : ℝ) := houter
          _ ≤ (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := htail_pow
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hkpred : k - 1 ≤ R1 + 1 := by
          omega
        let kpred : Fin (R1 + 2) := ⟨k - 1, by omega⟩
        have hk_succ : k = kpred.1 + 1 := by
          have hk' : k = Nat.succ (k - 1) := by
            simpa using (Nat.succ_pred_eq_of_pos hkpos).symm
          simpa [kpred, Nat.succ_eq_add_one] using hk'
        rw [hk_succ]
        have hred :=
          avg_gaussianMean_abs_longCodePaperRealChainPoly_succ_le_avg_gaussianMean_activeScaledSqMass
            (q := q) (R := R1 + 1) (η := η) hη hgauss kpred
            s hsclosed c hcsymm d hsdeg
        have hmid :=
          gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_activeMixedCube
            (q := q) (R := R1 + 1) (η := η) hη kpred
            s hsclosed c hcsymm
        have htail :
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                    (fun yt =>
                      Complex.abs
                        (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                            kpred s)
                          kpred.1
                          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                            η kpred s c yk)
                          xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
              ≤
            Finset.sum s (fun α => Complex.normSq (c α)) := by
          exact
            gaussianMean_rpow_twoThird_avg_gaussianMean_abs_noisyTailBasisSum_le_sum_normSq_dim
              (q := q) (R := R1 + 1) (η := η)
              (hHC := by
                intro d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0
                simpa using ih d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0)
              d kpred s hsclosed hsdeg c hcsymm
        let F1 :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ :=
          fun yk =>
            (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                (fun yt =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                        kpred s)
                      kpred.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                        η kpred s c yk)
                      xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))
        let T1 : ℝ :=
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) F1
        have htail_pow :
            T1 ^ (3 / 2 : ℝ) ≤
              (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
          have hT1_nonneg : 0 ≤ T1 := by
            dsimp [T1, F1]
            exact gaussianMean_nonneg_of_nonneg (fun yk => by
              have havg_nonneg :
                  0 ≤
                    Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                        (fun yt =>
                          Complex.abs
                            (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                                kpred s)
                              kpred.1
                              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                                η kpred s c yk)
                              xt yt) ^ (3 : ℕ))) := by
                refine Probability.avg_nonneg ?_
                intro xt
                unfold Gaussian.gaussianMean _root_.gaussianMean
                exact MeasureTheory.integral_nonneg (fun yt => by positivity)
              exact Real.rpow_nonneg havg_nonneg _)
          have hT1 : T1 ≤ Finset.sum s (fun α => Complex.normSq (c α)) := by
            simpa [T1, F1] using htail
          exact Real.rpow_le_rpow hT1_nonneg hT1 (by positivity)
        have hcomm :
            Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                (fun yt =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      kpred s c xt yt)) ^ (3 / 2 : ℝ))) =
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
              (fun yt =>
                Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      kpred s c xt yt)) ^ (3 / 2 : ℝ))) := by
          rw [avg_gaussianMean_comm
            (n := longCodePaperRealGaussianDim q (R1 + 1))
            (g := fun xt (yt : Fin (longCodePaperRealGaussianDim q (R1 + 1)) → ℝ) =>
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                  kpred s c xt yt)) ^ (3 / 2 : ℝ))
            (hg_int := fun xt =>
              integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
                (q := q) (R := R1 + 1) (η := η) hη kpred s hsclosed c hcsymm xt)]
        have houter :
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk =>
                    (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                      Complex.abs
                        (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                            kpred s)
                          kpred.1
                          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                            η kpred s c yk)
                          xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ))
              ≤
            T1 ^ (3 / 2 : ℝ) := by
          simpa [longCodePaperRealChainNoisyTailBasisCubeAvg,
              longCodePaperRealChainNoisyTailBasisOuterSwapInner,
              longCodePaperRealChainNoisyTailBasisOuterSwapLhs,
              longCodePaperRealChainNoisyTailBasisOuterSwapRhs, T1, F1] using
            gaussianMean_outer_swap_noisyTailBasisSum
              (q := q) (R := R1 + 1) (η := η) hη kpred s hsclosed c hcsymm
        have hred' :
            Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
                (fun y =>
                  |longCodePaperRealChainPoly (q := q) (R := R1 + 2) (1 - η) d
                    (longCodeSparseBasisSumR (q := q) (R := R1 + 2) s c)
                    (kpred.1 + 1) x y| ^ (3 : ℕ)))
              ≤
            Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
                (fun yt =>
                  (longCodePaperRealActiveScaledSqMass (q := q) η
                    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                      kpred s c xt yt)) ^ (3 / 2 : ℝ))) := by
          simpa using hred
        calc
          Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
              (fun y =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 2) s (kpred.1 + 1)
                    (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                    x y) ^ (3 : ℕ)))
            =
          Probability.avg (fun x : LongCodePoint q (R1 + 2) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 2))
              (fun y =>
                |longCodePaperRealChainPoly (q := q) (R := R1 + 2) (1 - η) d
                  (longCodeSparseBasisSumR (q := q) (R := R1 + 2) s c)
                  (kpred.1 + 1) x y| ^ (3 : ℕ))) := by
            simpa using
              avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_scaled_eq_poly
                (q := q) (R := R1 + 2) (η := η) d (kpred.1 + 1) s hsclosed hsdeg c hcsymm
          _ ≤
          Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
              (fun yt =>
                (longCodePaperRealActiveScaledSqMass (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                    kpred s c xt yt)) ^ (3 / 2 : ℝ))) := hred'
          _ =
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
            (fun yt =>
              Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                (longCodePaperRealActiveScaledSqMass (q := q) η
                  (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R1 + 1) η
                    kpred s c xt yt)) ^ (3 / 2 : ℝ))) := hcomm
          _ ≤
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R1 + 1))
            (fun yt =>
              (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  (Probability.avg (fun xt : LongCodePoint q (R1 + 1) =>
                    Complex.abs
                      (longCodePaperRealChainBasisSumC (q := q) (R := R1 + 1)
                        (longCodePaperRealChainNoisyTailSupport (q := q) (R := R1 + 1)
                          kpred s)
                        kpred.1
                        (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R1 + 1)
                          η kpred s c yk)
                        xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)) := hmid
          _ ≤ T1 ^ (3 / 2 : ℝ) := houter
          _ ≤ (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := htail_pow

/-- Sequence-level noisy `(2,3,η)` join theorem for the corrected real-basis chain basis. -/
theorem mooUniformQaryPaperRealChainBasisHypercontractiveAt_of_localAffine
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη0 : 0 < η)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η) :
    MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm q η := by
  intro R _ d k hk s hsclosed hsdeg c hcsymm
  exact
    mooUniformQaryPaperRealChainBasisHypercontractiveAt_of_localAffine_dim
      (q := q) (R := R) hη0 hdisc hgauss d k hk s hsclosed hsdeg c hcsymm

theorem mooUniformQaryPaperRealChainStageHypercontractive_of_localAffine_join
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η) :
    MooUniformQaryPaperRealChainStageHypercontractive q := by
  exact
    mooUniformQaryPaperRealChainStageHypercontractive_of_basisHypercontractiveAtSymm
      (q := q) hη0 hη1 hηcube
      (mooUniformQaryPaperRealChainBasisHypercontractiveAt_of_localAffine
        (q := q) hη0 hdisc hgauss)

end

end UniqueGames.ConstantRegime
