import UniqueGames.ConstantRegime.RealChain.NoisyJoin.TailRecursion
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Reduction
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Local
import UniqueGames.ConstantRegime.RealChain.Gaussian.TailReduction
import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction
import UniqueGames.ConstantRegime.RealChain.Basis.Finiteness
import UniqueGames.LongCodeMOO.Gaussian.LinearIntegrable
import UniqueGames.ConstantRegime.Coordinates.Join23Real

/-!
# ConstantRegime.LongCodeMOO.PaperChain.NoisyJoinOuter

Outer Gaussian/Gaussian mixed-norm step for the recursive noisy join proof.

This packages the last analytic composition used in both positive-dimension branches of
`LongCodeMOOPaperRealChainNoisyJoin.lean`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

lemma integrable_tailGaussian_of_integrable_rpow_threeHalves
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hint : Integrable (fun y : Fin n → ℝ => (f y) ^ (3 / 2 : ℝ)) (Gaussian.gaussianPi n)) :
    Integrable f (Gaussian.gaussianPi n) := by
  have hnorm :
      Integrable (fun y : Fin n → ℝ => ‖f y‖ ^ (3 / 2 : ℝ)) (Gaussian.gaussianPi n) := by
    have habs :
        Integrable (fun y : Fin n → ℝ => |f y| ^ (3 / 2 : ℝ)) (Gaussian.gaussianPi n) := by
      refine hint.congr ?_
      filter_upwards with y
      simp [abs_of_nonneg (hf_nonneg y)]
    simpa [Real.norm_eq_abs] using habs
  have h :=
    MeasureTheory.integrable_norm_rpow_of_le
      (μ := Gaussian.gaussianPi n)
      (f := f)
      hf_meas.aestronglyMeasurable
      (p := (1 : ℝ)) (q := (3 / 2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
      hnorm
  have hnorm1 : Integrable (fun y : Fin n → ℝ => ‖f y‖) (Gaussian.gaussianPi n) := by
    simpa [Real.rpow_one] using h
  exact (MeasureTheory.integrable_norm_iff hf_meas.aestronglyMeasurable).mp hnorm1

lemma splitAssemble_measurePreserving
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    MeasurePreserving
      (fun w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
          (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          w.2 ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
          (fun u => w.1 ((localPaperRealActiveGaussianEquiv q) u))
          yr)
      ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
  have hfun :
      (fun w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
          (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          w.2 ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
          (fun u => w.1 ((localPaperRealActiveGaussianEquiv q) u))
          yr)
        =
      longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k := by
    funext w
    rcases w with ⟨yk, yt⟩
    simpa using
      (longCodePaperRealTailSplitMeasurableEquiv_apply
        (q := q) (R := R) k yk yt).symm
  rw [hfun]
  exact
    longCodePaperRealTailSplitMeasurableEquiv_measurePreserving
      (q := q) (R := R) k

lemma measurable_longCodePaperRealChainNoisyGaussianTailCoeffC_apply
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (β : LongCodePoint q R) :
    Measurable
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk β) := by
  let g :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) := fun yk =>
    longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k
      (yk, fun _ => (0 : ℝ))
  have hg : Measurable g := by
    have hpair :
        Measurable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            (yk, fun _ : Fin (longCodePaperRealGaussianDim q R) => (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    exact (longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k).measurable.comp hpair
  unfold longCodePaperRealChainNoisyGaussianTailCoeffC
  refine Finset.measurable_sum _ ?_
  intro b hb
  by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
  · have hfactor :
        Measurable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b 0) k (g yk)) := by
      exact
        (measurable_longCodePaperRealGaussianFactor
          (q := q) (R := R + 1) (longCodePointInsertAt (q := q) k b 0) k).comp hg
    have hfactor' :
        Measurable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b 0) k
              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))) := by
      simpa [g, longCodePaperRealTailSplitMeasurableEquiv_apply] using hfactor
    have hscalar :
        Measurable (fun _ : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          ((η ^ longCodeDegree β : ℝ) : ℂ) *
            c (longCodePointInsertAt (q := q) k b β)) := measurable_const
    convert hscalar.mul hfactor' using 1
    funext yk
    simp [hmem]
  · simp [hmem]

lemma measurable_uncurry_noisyTailCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R) :
    Measurable
      (Function.uncurry
        (fun (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
            (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ))) := by
  classical
  refine (((continuous_norm).measurable.comp ?_)).pow_const 3
  unfold longCodePaperRealChainBasisSumC
  refine Finset.measurable_sum _ ?_
  intro β hβ
  exact
    ((measurable_longCodePaperRealChainNoisyGaussianTailCoeffC_apply
        (q := q) (R := R) (η := η) k s c β).comp measurable_fst).mul
      ((measurable_longCodePaperRealChainBasisC
          (q := q) (R := R) k.1 β xt).comp measurable_snd)

lemma integrable_active_tailBasisSum_cube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Integrable
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
  simpa using
    integrable_active_noisyTailBasisSum_cube
      (q := q) (R := R) hη k s hs c hc xt yt

lemma integrable_uncurry_noisyTailCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R) :
    Integrable
      (Function.uncurry
        (fun (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
            (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ)))
      ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) := by
  have hbase :=
    integrable_uncurry_noisyTailUnscaledCube
      (q := q) (R := R) (η := η) hη k s hs c hc xt
  refine hbase.congr ?_
  filter_upwards with w
  rcases w with ⟨yk, yt⟩
  let A := longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
  let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
    yt ((longCodePaperRealGaussianEquiv q R)
      (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
  let y :=
    longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
      (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
      yr
  have hAsymm : ∀ b, A (-b) = Complex.conj (A b) := by
    intro b
    simpa [A] using
      longCodePaperRealChainNoisyTailCoeffC_neg_eq_conj
        (q := q) (R := R) η k s hs c hc xt yt b
  have hAsymm' :
      ∀ b,
        longCodePaperRealActiveUnscaled (q := q) η A (-b)
          =
        Complex.conj (longCodePaperRealActiveUnscaled (q := q) η A b) := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      simpa [longCodePaperRealActiveUnscaled] using hAsymm 0
    · have hneg0 : -b ≠ 0 := by
        simpa using hb0
      simp [longCodePaperRealActiveUnscaled, hb0, hneg0, hAsymm b, Complex.conj_mul,
        Complex.conj_ofReal, mul_comm]
  have habs :
      Complex.abs
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
        =
      |Complex.re
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)| := by
    simpa [A] using
      abs_sum_mul_longCodePaperRealGaussianFactor_eq_abs_re_of_symm
        (q := q) (R := R + 1) (longCodePaperRealActiveUnscaled (q := q) η A) hAsymm' k y
  have htail :=
    abs_sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_abs_tailBasisSum_splitAssemble
      (q := q) (R := R) hη k s c (longCodePointInsertAt (q := q) k 0 xt) yt yk
  have hcalc :
      |Complex.re
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)| ^ (3 : ℕ)
        =
      Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt) ^ (3 : ℕ) := by
    calc
      |Complex.re
        (∑ b : LongCodeValue q,
          longCodePaperRealActiveUnscaled (q := q) η A b *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)| ^ (3 : ℕ)
          =
        Complex.abs
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y) ^ (3 : ℕ) := by
              rw [habs]
      _ =
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ) := by
              simpa [A, y, yr, longCodePointTail_insertAt,
                longCodePaperRealChainBasisSumC_noisyGaussianTailCoeff_eq_support] using
                congrArg (fun t : ℝ => t ^ (3 : ℕ)) htail
  simpa [Function.uncurry, A, yr, y] using hcalc

/-- Cubic tail-basis average used in the outer Gaussian swap step. -/
def longCodePaperRealChainNoisyTailBasisCubeAvg
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
  fun yk yt =>
    Probability.avg (fun xt : LongCodePoint q R =>
      Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt) ^ (3 : ℕ))

/-- Left-hand side of the outer Gaussian swap inequality. -/
def longCodePaperRealChainNoisyTailBasisOuterSwapLhs
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) : ℝ :=
  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
    (fun yt =>
      (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          (longCodePaperRealChainNoisyTailBasisCubeAvg
            (q := q) (R := R) (η := η) k s c yk yt) ^ (2 / 3 : ℝ))) ^
        (3 / 2 : ℝ))

/-- Right-hand side of the outer Gaussian swap inequality. -/
def longCodePaperRealChainNoisyTailBasisOuterSwapInner
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) : ℝ :=
  Probability.avg (fun xt : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
            k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC
              (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ)))

/-- Right-hand side of the outer Gaussian swap inequality. -/
def longCodePaperRealChainNoisyTailBasisOuterSwapRhs
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) : ℝ :=
  (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
    (fun yk =>
      (longCodePaperRealChainNoisyTailBasisOuterSwapInner
        (q := q) (R := R) (η := η) k s c yk) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)

/-- Outer Gaussian/Gaussian swap in the exact concrete tail-basis shape used in the recursive
noisy join proof. -/
theorem gaussianMean_outer_swap_noisyTailBasisSum
    {q R : ℕ} [NeZero q] [NeZero R] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    longCodePaperRealChainNoisyTailBasisOuterSwapLhs
        (q := q) (R := R) (η := η) k s c
      ≤
    longCodePaperRealChainNoisyTailBasisOuterSwapRhs
        (q := q) (R := R) (η := η) k s c := by
  let G :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
    longCodePaperRealChainNoisyTailBasisCubeAvg (q := q) (R := R) (η := η) k s c
  let g :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
    fun yk yt => (G yk yt) ^ (2 / 3 : ℝ)
  have hG_nonneg : ∀ yk yt, 0 ≤ G yk yt := by
    intro yk yt
    unfold G longCodePaperRealChainNoisyTailBasisCubeAvg
    refine Probability.avg_nonneg ?_
    intro xt
    positivity
  have hg_nonneg : ∀ yk yt, 0 ≤ g yk yt := by
    intro yk yt
    exact Real.rpow_nonneg (hG_nonneg yk yt) _
  have hG_meas : Measurable (Function.uncurry G) := by
    classical
    have hsum :
        Measurable
          (Function.uncurry fun
            (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
            (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
              ∑ xt : LongCodePoint q R,
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := R)
                    (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                    k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                    xt yt) ^ (3 : ℕ)) := by
      refine Finset.measurable_sum _ ?_
      intro xt hxt
      exact measurable_uncurry_noisyTailCube (q := q) (R := R) (η := η) k s c xt
    unfold G longCodePaperRealChainNoisyTailBasisCubeAvg Probability.avg Function.uncurry
    have hconst :
        Measurable
          (fun _ :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
            ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)) := measurable_const
    change
      Measurable
        (fun a :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
          Function.uncurry
              (fun
                (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
                (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
                ∑ xt : LongCodePoint q R,
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                      k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC
                        (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ)) a *
            ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹))
    exact hsum.mul hconst
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable ((fun x : ℝ => x ^ (2 / 3 : ℝ)) ∘ Function.uncurry G)
    exact
      (Real.continuous_rpow_const (show 0 ≤ (2 / 3 : ℝ) by positivity)).measurable.comp
        hG_meas
  have hG_tail_int :
      ∀ yk,
        Integrable
          (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ => G yk yt)
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    intro yk
    unfold G longCodePaperRealChainNoisyTailBasisCubeAvg Probability.avg
    have hsum :
        Integrable
          (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      simpa using
        integrable_abs_cube_longCodePaperRealChainBasisSumC
          (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  have hsec32_int :
      ∀ yk,
        Integrable
          (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ => (g yk yt) ^ (3 / 2 : ℝ))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    intro yk
    have hpow :
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ => (g yk yt) ^ (3 / 2 : ℝ))
          =
        fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ => G yk yt := by
      funext yt
      have hmul : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) := by norm_num
      dsimp [g]
      calc
        (G yk yt ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
            = G yk yt ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                rw [← Real.rpow_mul (hG_nonneg yk yt)]
        _ = G yk yt ^ (1 : ℝ) := by rw [hmul]
        _ = G yk yt := by rw [Real.rpow_one]
    rw [hpow]
    exact hG_tail_int yk
  have hG_active_int :
      ∀ yt,
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => G yk yt)
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    intro yt
    unfold G longCodePaperRealChainNoisyTailBasisCubeAvg Probability.avg
    have hsum :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      exact
        integrable_active_tailBasisSum_cube
          (q := q) (R := R) (η := η) hη k s hs c hc xt yt
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  have hsec_int :
      ∀ yt,
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => g yk yt)
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    intro yt
    exact
      integrable_tailGaussian_of_integrable_rpow_threeHalves
        (f := fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => g yk yt)
        (hf_meas := by
          have hsec := hg_meas.comp (measurableEmbedding_prod_mk_right yt).measurable
          change Measurable (Function.uncurry g ∘ fun yk => (yk, yt))
          exact hsec)
        (hf_nonneg := by intro yk; exact hg_nonneg yk yt)
        (hint := by
          have hpow :
              (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => (g yk yt) ^ (3 / 2 : ℝ))
                =
              fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => G yk yt := by
            funext yk
            have hmul : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) := by norm_num
            dsimp [g]
            calc
              (G yk yt ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
                  = G yk yt ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                      rw [← Real.rpow_mul (hG_nonneg yk yt)]
              _ = G yk yt ^ (1 : ℝ) := by rw [hmul]
              _ = G yk yt := by rw [Real.rpow_one]
          rw [hpow]
          exact hG_active_int yt)
  have hleft_dom :
      ∀ yt,
        (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk => g yk yt)) ^ (3 / 2 : ℝ)
          ≤
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk => G yk yt) := by
    intro yt
    simpa [g] using
      gaussianMean_rpow_threeHalves_gaussianMean_rpow_twoThird_le_gaussianMean
        (longCodePaperRealActiveGaussianDim q)
        (fun yk => G yk yt)
        (hG_active_int yt)
        (fun yk => hG_nonneg yk yt)
  have hleft_dom_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => G yk yt))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    have hsum :
        Integrable
          (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                      k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ)))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      have hprod :=
        integrable_uncurry_noisyTailCube (q := q) (R := R) (η := η) hη k s hs c hc xt
      simpa [Gaussian.gaussianMean, Function.uncurry] using hprod.integral_prod_right
    have havg :
        Integrable
          (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            Probability.avg (fun xt : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                      k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ))))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      simpa [Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
    convert havg using 1
    ext yt
    symm
    exact
      avg_gaussianMean_comm (n := longCodePaperRealActiveGaussianDim q)
        (g := fun xt (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))
        (fun xt =>
          integrable_active_tailBasisSum_cube
            (q := q) (R := R) (η := η) hη k s hs c hc xt yt)
  have hleft_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => g yk yt)) ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    refine Integrable.mono' hleft_dom_int ?_ ?_
    ·
      have hswap_meas :
          Measurable
            (fun z :
                (Fin (longCodePaperRealGaussianDim q R) → ℝ) ×
                  (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) =>
              g z.2 z.1) := by
        change Measurable (Function.uncurry g ∘ Prod.swap)
        exact hg_meas.comp measurable_swap
      have hsec :
          Measurable
            (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk => g yk yt)) ^ (3 / 2 : ℝ)) := by
        have h0 :
            Measurable
              (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => g yk yt)) := by
          unfold Gaussian.gaussianMean
          exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
            hswap_meas.stronglyMeasurable).measurable
        exact ((Real.continuous_rpow_const (show 0 ≤ (3 / 2 : ℝ) by positivity)).measurable.comp h0)
      exact hsec.aestronglyMeasurable
    · filter_upwards with yt
      have hnonnegL :
          0 ≤
            (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk => g yk yt)) ^ (3 / 2 : ℝ) := by
        have hmean_nonneg :
            0 ≤
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk => g yk yt) := by
          unfold Gaussian.gaussianMean
          exact MeasureTheory.integral_nonneg (fun yk => hg_nonneg yk yt)
        exact Real.rpow_nonneg hmean_nonneg _
      have hnonnegR :
          0 ≤
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => G yk yt) := by
        unfold Gaussian.gaussianMean
        exact MeasureTheory.integral_nonneg (fun yk => hG_nonneg yk yt)
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonnegL, abs_of_nonneg hnonnegR] using hleft_dom yt
  have hright_base_int :
      Integrable
        (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun yt => G yk yt))
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    have hsum :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun yt =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                      k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ)))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      have hprod :=
        integrable_uncurry_noisyTailCube (q := q) (R := R) (η := η) hη k s hs c hc xt
      simpa [Gaussian.gaussianMean, Function.uncurry] using hprod.integral_prod_left
    have havg :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            Probability.avg (fun xt : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun yt =>
                  Complex.abs
                    (longCodePaperRealChainBasisSumC (q := q) (R := R)
                      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                      k.1
                      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                      xt yt) ^ (3 : ℕ))))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      simpa [Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
    convert havg using 1
    ext yk
    symm
    exact
      avg_gaussianMean_comm (n := longCodePaperRealGaussianDim q R)
        (g := fun xt (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))
        (fun xt =>
          integrable_abs_cube_longCodePaperRealChainBasisSumC
            (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
            k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt)
  have hright_nonneg :
      ∀ yk,
        0 ≤ Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun yt => G yk yt) := by
    intro yk
    unfold Gaussian.gaussianMean
    exact MeasureTheory.integral_nonneg (fun yt => hG_nonneg yk yt)
  have hright_int :
      Integrable
        (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun yt => (g yk yt) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    let H : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun yt => (g yk yt) ^ (3 / 2 : ℝ))
    have hH_eq :
        H =
        fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun yt => G yk yt) := by
      funext yk
      refine Gaussian.gaussianMean_eq_of_pointwise ?_
      intro yt
      have hmul : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) := by norm_num
      dsimp [H, g]
      calc
        (G yk yt ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
            = G yk yt ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                rw [← Real.rpow_mul (hG_nonneg yk yt)]
        _ = G yk yt ^ (1 : ℝ) := by rw [hmul]
        _ = G yk yt := by rw [Real.rpow_one]
    have hH_int : Integrable H (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      rw [hH_eq]
      exact hright_base_int
    have hH_nonneg : ∀ yk, 0 ≤ H yk := by
      intro yk
      rw [hH_eq]
      exact hright_nonneg yk
    have hpow :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ‖H yk‖ ^ (1 : ℝ))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      simpa [Real.rpow_one] using hH_int.norm
    have hmeas0 :
        AEStronglyMeasurable H
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      exact hH_int.aestronglyMeasurable
    have hpow23 :=
      MeasureTheory.integrable_norm_rpow_of_le
        (μ := Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q))
        (f := H)
        hmeas0
        (p := (2 / 3 : ℝ)) (q := (1 : ℝ))
        (by positivity) (by positivity) (by norm_num)
        hpow
    simpa [H, Real.norm_eq_abs, abs_of_nonneg, hH_nonneg]
      using hpow23
  have hswap :=
    gaussianMean_outer_swap_real
      (m := longCodePaperRealActiveGaussianDim q)
      (n := longCodePaperRealGaussianDim q R)
      (g := g)
      hg_meas hg_nonneg hsec_int hsec32_int hleft_int hright_int
  have houter_nonneg :
      0 ≤
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun yt =>
            (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk => g yk yt)) ^ (3 / 2 : ℝ)) := by
    unfold Gaussian.gaussianMean
    refine MeasureTheory.integral_nonneg ?_
    intro yt
    have hmean_nonneg :
        0 ≤
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => g yk yt) := by
      unfold Gaussian.gaussianMean
      exact MeasureTheory.integral_nonneg (fun yk => hg_nonneg yk yt)
    exact Real.rpow_nonneg hmean_nonneg _
  calc
    longCodePaperRealChainNoisyTailBasisOuterSwapLhs
        (q := q) (R := R) (η := η) k s c
        =
      ((Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun yt =>
          (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => g yk yt)) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
          symm
          rw [show longCodePaperRealChainNoisyTailBasisOuterSwapLhs
            (q := q) (R := R) (η := η) k s c =
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => g yk yt)) ^ (3 / 2 : ℝ)) by
            rfl]
          calc
            ((Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => g yk yt)) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
                =
            (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => g yk yt)) ^ (3 / 2 : ℝ))) ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                    rw [← Real.rpow_mul houter_nonneg]
            _ =
            (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => g yk yt)) ^ (3 / 2 : ℝ))) ^ (1 : ℝ) := by
                    have hmul : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) := by norm_num
                    rw [hmul]
            _ =
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun yt =>
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                  (fun yk => g yk yt)) ^ (3 / 2 : ℝ)) := by
                    rw [Real.rpow_one]
    _ ≤
      (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun yt => (g yk yt) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) := by
          have hpow :=
            Real.rpow_le_rpow
              (x := (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun yt =>
                  (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                    (fun yk => g yk yt)) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))
              (y := Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun yt => (g yk yt) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)))
              (z := (3 / 2 : ℝ))
              (Real.rpow_nonneg houter_nonneg _)
              hswap
              (by positivity)
          simpa using hpow
    _ =
      longCodePaperRealChainNoisyTailBasisOuterSwapRhs
        (q := q) (R := R) (η := η) k s c := by
          unfold longCodePaperRealChainNoisyTailBasisOuterSwapRhs
            longCodePaperRealChainNoisyTailBasisOuterSwapInner
          refine congrArg (fun t : ℝ => t ^ (3 / 2 : ℝ)) ?_
          change
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun yt =>
                      ((Probability.avg (fun xt : LongCodePoint q R =>
                        Complex.abs
                          (longCodePaperRealChainBasisSumC (q := q) (R := R)
                            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                            k.1
                            (longCodePaperRealChainNoisyGaussianTailCoeffC
                              (q := q) (R := R) η k s c yk)
                            xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)))
                    ^ (2 / 3 : ℝ))
              =
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                (Probability.avg (fun xt : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun yt =>
                      Complex.abs
                        (longCodePaperRealChainBasisSumC (q := q) (R := R)
                          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                          k.1
                          (longCodePaperRealChainNoisyGaussianTailCoeffC
                            (q := q) (R := R) η k s c yk)
                          xt yt) ^ (3 : ℕ)))) ^ (2 / 3 : ℝ))
          exact
            gaussianMean_activeMixedCube_eq_tailRecursionInput
              (q := q) (R := R) (η := η) k s c

end

end UniqueGames.ConstantRegime
