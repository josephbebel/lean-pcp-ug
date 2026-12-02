import UniqueGames.ConstantRegime.RealChain.NoisyJoin.TailFamily
import UniqueGames.ConstantRegime.RealChain.Basis.Finiteness
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.MixedReduction
import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.TailRecursion

Pointwise recursive application of the symmetric noisy-basis theorem to the tail coefficient
family appearing in the noisy join proof.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem gaussianMean_avg_cube_noisyTailBasisSum_eq
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    let F : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun yt =>
      Probability.avg (fun xt : LongCodePoint q R =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ))
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt => ((F yt) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
      =
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) := by
  change
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        ((Probability.avg (fun xt : LongCodePoint q R =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
      =
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ)))
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          ((Probability.avg (fun xt : LongCodePoint q R =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
      =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        Probability.avg (fun xt : LongCodePoint q R =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yt
          have hA0 :
              0 ≤
                Probability.avg (fun xt : LongCodePoint q R =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ)) := by
            refine Probability.avg_nonneg ?_
            intro xt
            positivity
          rw [← Real.rpow_mul hA0]
          norm_num
    _ =
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) := by
          symm
          exact
            avg_gaussianMean_comm (n := longCodePaperRealGaussianDim q R)
              (g := fun xt yt =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := R)
                    (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                    xt yt) ^ (3 : ℕ))
              (hg_int := by
                intro xt
                simpa using
                  integrable_abs_cube_longCodePaperRealChainBasisSumC
                    (q := q) (R := R)
                    (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                    k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC
                      (q := q) (R := R) η k s c yk)
                    xt)

theorem gaussianMean_rpow_twoThird_gaussianMean_avg_cube_noisyTailBasisSum_eq
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    let F : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          ((Probability.avg (fun xt : LongCodePoint q R =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
    let G : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Probability.avg (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ)))
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (F yk) ^ (2 / 3 : ℝ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (G yk) ^ (2 / 3 : ℝ)) := by
  change
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            ((Probability.avg (fun xt : LongCodePoint q R =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Probability.avg (fun xt : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun yt =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ)))) ^ (2 / 3 : ℝ))
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro yk
  congr 1
  exact gaussianMean_avg_cube_noisyTailBasisSum_eq (q := q) (R := R) (η := η) k s c yk

theorem gaussianMean_activeMixedCube_eq_tailRecursionInput
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    let F : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          ((Probability.avg (fun xt : LongCodePoint q R =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
    let G : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Probability.avg (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ)))
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (F yk) ^ (2 / 3 : ℝ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (G yk) ^ (2 / 3 : ℝ)) := by
  exact
    gaussianMean_rpow_twoThird_gaussianMean_avg_cube_noisyTailBasisSum_eq
      (q := q) (R := R) (η := η) k s c

theorem avg_gaussianMean_abs_noisyTailBasisSum_le_of_hypercontractive_dim
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (hHC :
      ∀ d : ℕ, ∀ k0 : ℕ, ∀ hk0 : k0 ≤ R,
        ∀ s0 : Finset (LongCodePoint q R),
          (let _hbound := hk0; LongCodePointNegClosed s0) →
          (∀ β ∈ s0, longCodeDegree (q := q) β ≤ d) →
        ∀ c0 : LongCodePoint q R → ℂ,
          LongCodePointConjSymmetric c0 →
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R) s0 k0
                      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c0 β))
                      x y) ^ (3 : ℕ)))
              ≤
            (Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  Complex.normSq
                    (longCodePaperRealChainBasisSumC (q := q) (R := R) s0 k0 c0 x y))))
              ^ (3 / 2 : ℝ))
    (d : ℕ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ)))
      ≤
    (Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk)
              xt yt)))) ^ (3 / 2 : ℝ) := by
  let st : Finset (LongCodePoint q R) :=
    longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s
  let ct : LongCodePoint q R → ℂ :=
    longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk
  have hst : LongCodePointNegClosed st := by
    simpa [st] using
      longCodePaperRealChainNoisyTailSupport_negClosed (q := q) (R := R) k s hs
  have hstdeg : ∀ β ∈ st, longCodeDegree (q := q) β ≤ d := by
    intro β hβ
    simpa [st] using
      longCodePaperRealChainNoisyTailSupport_degree_le (q := q) (R := R) k s d hsdeg hβ
  have hct : LongCodePointConjSymmetric ct := by
    intro β
    simpa [ct] using
      longCodePaperRealChainGaussianTailCoeffC_neg_eq_conj
        (q := q) (R := R) k s hs c hc yk β
  have htail :=
    hHC d k.1 k.is_le st hst hstdeg ct hct
  have hcoeff :
      longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk
        =
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * ct β)) := by
    funext β
    simp [ct, longCodePaperRealChainNoisyGaussianTailCoeffC_eq]
  have hleft :
      (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R) st k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ)))
        =
      (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R) st k.1
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * ct β))
                xt yt) ^ (3 : ℕ))) := by
    funext xt
    refine Gaussian.gaussianMean_eq_of_pointwise ?_
    intro yt
    simp [hcoeff]
  rw [hleft]
  simpa [st, ct] using htail

theorem avg_gaussianMean_abs_noisyTailBasisSum_le_of_hypercontractive
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (hHC : MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm q η)
    (d : ℕ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ)))
      ≤
    (Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk)
              xt yt)))) ^ (3 / 2 : ℝ) := by
  exact
    avg_gaussianMean_abs_noisyTailBasisSum_le_of_hypercontractive_dim
      (q := q) (R := R) (η := η)
      (hHC := by
        intro d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0
        exact hHC d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0)
      d k s hs hsdeg c hc yk

theorem gaussianMean_rpow_twoThird_avg_gaussianMean_abs_noisyTailBasisSum_le_sum_normSq_dim
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (hHC :
      ∀ d0 : ℕ, ∀ k0 : ℕ, ∀ hk0 : k0 ≤ R,
        ∀ s0 : Finset (LongCodePoint q R),
          (let _hbound := hk0; LongCodePointNegClosed s0) →
          (∀ β ∈ s0, longCodeDegree (q := q) β ≤ d0) →
        ∀ c0 : LongCodePoint q R → ℂ,
          LongCodePointConjSymmetric c0 →
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R) s0 k0
                      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c0 β))
                      x y) ^ (3 : ℕ)))
              ≤
            (Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  Complex.normSq
                    (longCodePaperRealChainBasisSumC (q := q) (R := R) s0 k0 c0 x y))))
              ^ (3 / 2 : ℝ))
    (d : ℕ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    let A : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Probability.avg (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ)))
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (A yk) ^ (2 / 3 : ℝ))
      ≤
    Finset.sum s (fun α => Complex.normSq (c α)) := by
  let A : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ)))
  let B : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
    Probability.avg (fun xt : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk)
              xt yt)))
  have hAB :
      ∀ yk, (A yk) ^ (2 / 3 : ℝ) ≤ B yk := by
    intro yk
    have htail :=
      avg_gaussianMean_abs_noisyTailBasisSum_le_of_hypercontractive_dim
        (q := q) (R := R) (η := η) hHC d k s hs hsdeg c hc yk
    have hnonnegA :
        0 ≤ A yk := by
      unfold A
      refine Probability.avg_nonneg ?_
      intro xt
      unfold Gaussian.gaussianMean gaussianMean
      exact MeasureTheory.integral_nonneg (fun yt => by positivity)
    have hnonnegB :
        0 ≤ B yk := by
      unfold B
      refine Probability.avg_nonneg ?_
      intro xt
      unfold Gaussian.gaussianMean gaussianMean
      exact MeasureTheory.integral_nonneg (fun yt => Complex.normSq_nonneg _)
    calc
      (A yk) ^ (2 / 3 : ℝ) ≤ ((B yk) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
        exact Real.rpow_le_rpow hnonnegA htail (by positivity)
      _ = B yk := by
        have hpow : ((B yk) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = (B yk) ^ (1 : ℝ) := by
          rw [← Real.rpow_mul hnonnegB]
          congr 1
          norm_num
        rw [hpow, Real.rpow_one]
  have hA_meas :
      Measurable A := by
    unfold A Probability.avg
    have hsum_meas :
        Measurable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun yt =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ))) := by
      classical
      refine Finset.measurable_sum (s := (Finset.univ : Finset (LongCodePoint q R))) ?_
      intro xt hxt
      have hcube_sm :
          MeasureTheory.StronglyMeasurable
            (Function.uncurry
              (fun (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
                  (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := R)
                    (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                    xt yt) ^ (3 : ℕ))) := by
        exact
          Measurable.stronglyMeasurable
            (measurable_uncurry_noisyTailCube_mixed (q := q) (R := R) (η := η) k s c xt)
      simpa [Gaussian.gaussianMean, Function.uncurry] using hcube_sm.integral_prod_right'.measurable
    simpa [A, Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum_meas.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  have hA23_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          (A yk) ^ (2 / 3 : ℝ))
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    exact
      ((Real.continuous_rpow_const (show 0 ≤ (2 / 3 : ℝ) by positivity)).measurable.comp
        hA_meas).aestronglyMeasurable
  have hB_int :
      MeasureTheory.Integrable B (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    refine
      (integrable_sum_normSq_longCodePaperRealChainGaussianTailCoeffC
        (q := q) (R := R) k s c).congr ?_
    filter_upwards with yk
    have hB_eq_support := by
      show B yk =
        Finset.sum
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          (fun β =>
            Complex.normSq
              (longCodePaperRealChainGaussianTailCoeffC
                (q := q) (R := R) k s c yk β))
      exact
        avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
          (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          k.1 k.is_le
          (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk)
    have hB_eq_full := by
      show
        Finset.sum
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          (fun β =>
            Complex.normSq
              (longCodePaperRealChainGaussianTailCoeffC
                (q := q) (R := R) k s c yk β))
          =
        Finset.univ.sum
          (fun β : LongCodePoint q R =>
            Complex.normSq
              (longCodePaperRealChainGaussianTailCoeffC
                (q := q) (R := R) k s c yk β))
      symm
      exact
        sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_support
          (q := q) (R := R) k s c yk
    exact hB_eq_full.symm.trans hB_eq_support.symm
  have hA23_int :
      MeasureTheory.Integrable
        (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          (A yk) ^ (2 / 3 : ℝ))
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    refine MeasureTheory.Integrable.mono' hB_int hA23_meas ?_
    filter_upwards with yk
    have hnonnegA :
        0 ≤ A yk := by
      unfold A
      refine Probability.avg_nonneg ?_
      intro xt
      unfold Gaussian.gaussianMean gaussianMean
      exact MeasureTheory.integral_nonneg (fun yt => by positivity)
    have hnonnegA23 : 0 ≤ (A yk) ^ (2 / 3 : ℝ) := by
      exact Real.rpow_nonneg hnonnegA _
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonnegA23] using hAB yk
  have hmono :
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk => (A yk) ^ (2 / 3 : ℝ))
      ≤
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) B := by
    exact
      gaussianMean_mono_of_integrable
        (n := longCodePaperRealActiveGaussianDim q)
        hA23_int hB_int hAB
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (A yk) ^ (2 / 3 : ℝ))
        ≤
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) B := hmono
    _ =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        ∑ β : LongCodePoint q R,
          Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          have hB_eq_support := by
            show B yk =
              Finset.sum
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                (fun β =>
                  Complex.normSq
                    (longCodePaperRealChainGaussianTailCoeffC
                      (q := q) (R := R) k s c yk β))
            exact
              avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
                (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                k.1 k.is_le
                (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk)
          have hB_eq_full := by
            show
              Finset.sum
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                (fun β =>
                  Complex.normSq
                    (longCodePaperRealChainGaussianTailCoeffC
                      (q := q) (R := R) k s c yk β))
                =
              Finset.univ.sum
                (fun β : LongCodePoint q R =>
                  Complex.normSq
                    (longCodePaperRealChainGaussianTailCoeffC
                      (q := q) (R := R) k s c yk β))
            symm
            exact
              sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_support
                (q := q) (R := R) k s c yk
          exact hB_eq_support.trans hB_eq_full
    _ = Finset.sum s (fun α => Complex.normSq (c α)) := by
          exact
            gaussianMean_sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_sum_normSq_real
              (q := q) (R := R) k s c

theorem gaussianMean_rpow_twoThird_avg_gaussianMean_abs_noisyTailBasisSum_le_sum_normSq
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (hHC : MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm q η)
    (d : ℕ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    let A : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Probability.avg (fun xt : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                xt yt) ^ (3 : ℕ)))
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk => (A yk) ^ (2 / 3 : ℝ))
      ≤
    Finset.sum s (fun α => Complex.normSq (c α)) := by
  exact
    gaussianMean_rpow_twoThird_avg_gaussianMean_abs_noisyTailBasisSum_le_sum_normSq_dim
      (q := q) (R := R) (η := η)
      (hHC := by
        intro d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0
        exact hHC d0 k0 hk0 s0 hs0 hsdeg0 c0 hc0)
      d k s hs hsdeg c hc

end

end UniqueGames.ConstantRegime
