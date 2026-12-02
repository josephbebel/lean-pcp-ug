import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Local
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Reduction
import UniqueGames.ConstantRegime.RealChain.Basis.Finiteness
import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.MixedReduction

Pointwise mixed-norm reductions for the noisy join proof.

These lemmas package the finite/active-Gaussian `L^3(L^2) <= L^2(L^3)` step for the noisy tail
basis sum, with the tail Gaussian parameter held fixed. They provide the inner mixed-norm
component of the noisy join argument; the outer Gaussian swap is established in
`UniqueGames.ConstantRegime.RealChain.NoisyJoin.OuterSwap` by
`gaussianMean_outer_swap_noisyTailBasisSum`.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma longCodePoint_zero_eq_default
    {q : ℕ} [NeZero q] (x : LongCodePoint q 0) :
    x = default := by
  ext i
  exact Fin.elim0 i

@[simp] lemma longCodeSupport_zero_point
    {q : ℕ} [NeZero q] (x : LongCodePoint q 0) :
    longCodeSupport (q := q) x = ∅ := by
  simp [longCodeSupport]

@[simp] lemma longCodeDegree_zero_point
    {q : ℕ} [NeZero q] (x : LongCodePoint q 0) :
    longCodeDegree (q := q) (R := 0) x = 0 := by
  simp [longCodeDegree, longCodeSupport_zero_point]

lemma integrable_activeGaussian_of_integrable_rpow_threeHalves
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

lemma sq_rpow_threeHalves_eq_cube
    (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = x ^ (3 : ℕ) := by
  have h2 : (x ^ (2 : ℕ) : ℝ) = x ^ (2 : ℝ) := by
    simp
  have h3 : x ^ (3 : ℝ) = (x ^ (3 : ℕ) : ℝ) := by
    simp
  calc
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = (x ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [h2]
    _ = x ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ (3 : ℝ) := by congr 1; norm_num
    _ = x ^ (3 : ℕ) := by
      rw [h3]

lemma measurable_longCodePaperRealChainNoisyGaussianTailCoeffC_apply_mixed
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

lemma measurable_uncurry_noisyTailCube_mixed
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
    ((measurable_longCodePaperRealChainNoisyGaussianTailCoeffC_apply_mixed
        (q := q) (R := R) (η := η) k s c β).comp measurable_fst).mul
      ((measurable_longCodePaperRealChainBasisC
          (q := q) (R := R) k.1 β xt).comp measurable_snd)

lemma integrable_uncurry_noisyTailCube_mixed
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

theorem avg_activeScaledSqMass_rpow_threeHalves_le_activeMixedCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Probability.avg (fun xt : LongCodePoint q R =>
      (longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
        ^ (3 / 2 : ℝ))
      ≤
    (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Probability.avg (fun xt : LongCodePoint q R =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
      ^ (3 / 2 : ℝ) := by
  let g :
      LongCodePoint q R →
        (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ :=
    fun xt yk =>
      Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt)
  have hg_meas : ∀ xt, Measurable (g xt) := by
    intro xt
    simpa [g] using
      measurable_active_noisyTailBasisSum_abs
        (q := q) (R := R) (η := η) hη k s hs c hc xt yt
  have hg0 : ∀ xt yk, 0 ≤ g xt yk := by
    intro xt yk
    exact Complex.abs.nonneg _
  have hg_cube_int :
      ∀ xt, Integrable (fun yk => (g xt yk) ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    intro xt
    simpa [g] using
      integrable_active_noisyTailBasisSum_cube
        (q := q) (R := R) (η := η) hη k s hs c hc xt yt
  have hg_sq_int :
      ∀ xt, Integrable (fun yk => (g xt yk) ^ (2 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    intro xt
    have hsq32 :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ((g xt yk) ^ (2 : ℕ)) ^ (3 / 2 : ℝ))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      refine (hg_cube_int xt).congr ?_
      filter_upwards with yk
      exact (sq_rpow_threeHalves_eq_cube (g xt yk) (hg0 xt yk)).symm
    exact integrable_activeGaussian_of_integrable_rpow_threeHalves
      (f := fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => (g xt yk) ^ (2 : ℕ))
      ((hg_meas xt).pow_const 2)
      (fun yk => sq_nonneg _)
      hsq32
  calc
    Probability.avg (fun xt : LongCodePoint q R =>
      (longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
        ^ (3 / 2 : ℝ))
        =
    Probability.avg (fun xt : LongCodePoint q R =>
      (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk => (g xt yk) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)) := by
          refine Probability.avg_eq_of_const ?_
          intro xt
          congr 1
          symm
          simpa [g] using
            gaussianMean_sq_abs_tailBasisSum_eq_activeScaledSqMass
              (q := q) (R := R) hη k s hs c hc
              (longCodePointInsertAt (q := q) k 0 xt) yt
    _ ≤
    (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Probability.avg (fun xt : LongCodePoint q R => (g xt yk) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
      ^ (3 / 2 : ℝ) := by
          exact
            avg_rpow_threeHalves_gaussianMean_sq_le_gaussianMean_rpow_twoThird_avg_cube
              (n := longCodePaperRealActiveGaussianDim q)
              (g := g) hg_meas hg0 hg_sq_int hg_cube_int
    _ =
    (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Probability.avg (fun xt : LongCodePoint q R =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
      ^ (3 / 2 : ℝ) := by
          rfl

lemma integrable_noisyTail_activeAvgCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    Integrable
      (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            Probability.avg (fun xt : LongCodePoint q R =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))))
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
      integrable_uncurry_noisyTailCube_mixed
        (q := q) (R := R) (η := η) hη k s hs c hc xt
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
  exact
    (avg_gaussianMean_comm
      (n := longCodePaperRealActiveGaussianDim q)
      (g := fun xt (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
            k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ))
      (hg_int := fun xt =>
        integrable_active_noisyTailBasisSum_cube
          (q := q) (R := R) (η := η) hη k s hs c hc xt yt)).symm

lemma integrable_noisyTail_activeMixedCube_rpow_threeHalves
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    Integrable
      (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            (Probability.avg (fun xt : LongCodePoint q R =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
        ^ (3 / 2 : ℝ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let G :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun yk yt =>
    Probability.avg (fun xt : LongCodePoint q R =>
      Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt) ^ (3 : ℕ))
  let g :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun yk yt =>
    (G yk yt) ^ (2 / 3 : ℝ)
  have hG_nonneg : ∀ yk yt, 0 ≤ G yk yt := by
    intro yk yt
    unfold G Probability.avg
    refine div_nonneg (Finset.sum_nonneg ?_) (by positivity)
    intro xt hxt
    positivity
  have hG_meas :
      Measurable
        (Function.uncurry G) := by
    classical
    unfold G Probability.avg Function.uncurry
    have hsum :
        Measurable
          (fun z :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
            ∑ xt : LongCodePoint q R,
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c z.1)
                  xt z.2) ^ (3 : ℕ)) := by
      refine Finset.measurable_sum _ ?_
      intro xt hxt
      exact measurable_uncurry_noisyTailCube_mixed (q := q) (R := R) (η := η) k s c xt
    have hconst :
        Measurable
          (fun _ :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
            ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)) := measurable_const
    convert hsum.mul hconst using 1
    funext z
    simp [div_eq_mul_inv]
  have hG_prod_int :
      Integrable (Function.uncurry G)
        ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) := by
    unfold G Probability.avg Function.uncurry
    have hsum :
        Integrable
          (fun z :
            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
            ∑ xt : LongCodePoint q R,
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c z.1)
                  xt z.2) ^ (3 : ℕ))
          ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
            (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      exact
        integrable_uncurry_noisyTailCube_mixed
          (q := q) (R := R) (η := η) hη k s hs c hc xt
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  have hG_active_int :
      ∀ yt,
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => G yk yt)
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    intro yt
    unfold G Probability.avg
    have hsum :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      exact
        integrable_active_noisyTailBasisSum_cube
          (q := q) (R := R) (η := η) hη k s hs c hc xt yt
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable ((fun x : ℝ => x ^ (2 / 3 : ℝ)) ∘ Function.uncurry G)
    exact
      (Real.continuous_rpow_const (show 0 ≤ (2 / 3 : ℝ) by positivity)).measurable.comp
        hG_meas
  have hsec_int :
      ∀ yt,
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => g yk yt)
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    intro yt
    exact
      integrable_activeGaussian_of_integrable_rpow_threeHalves
        (f := fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => g yk yt)
        (hf_meas := by
          have hsec := hg_meas.comp (measurableEmbedding_prod_mk_right yt).measurable
          change Measurable (Function.uncurry g ∘ fun yk => (yk, yt))
          exact hsec)
        (hf_nonneg := by
          intro yk
          exact Real.rpow_nonneg (hG_nonneg yk yt) _)
        (hint := by
          have hpow :
              (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
                (g yk yt) ^ (3 / 2 : ℝ))
                =
              fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ => G yk yt := by
            funext yk
            calc
              ((G yk yt) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
                  = (G yk yt) ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                      rw [← Real.rpow_mul (hG_nonneg yk yt)]
              _ = (G yk yt) ^ (1 : ℝ) := by congr 1; norm_num
              _ = G yk yt := by rw [Real.rpow_one]
          rw [hpow]
          exact hG_active_int yt)
  have hright_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => G yk yt))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact
      integrable_noisyTail_activeAvgCube
        (q := q) (R := R) (η := η) hη k s hs c hc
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
  have hg_prod_int :
      Integrable (Function.uncurry g)
        ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) := by
    refine integrable_of_integrable_rpow_threeHalves
      (f := Function.uncurry g) hg_meas.aestronglyMeasurable ?_
    have hpow :
        (fun z =>
          |Function.uncurry g z| ^ (3 / 2 : ℝ))
          =
        Function.uncurry G := by
      funext z
      rcases z with ⟨yk, yt⟩
      simp [Function.uncurry, g, abs_of_nonneg (Real.rpow_nonneg (hG_nonneg yk yt) _)]
      calc
        ((G yk yt) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
            = (G yk yt) ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                rw [← Real.rpow_mul (hG_nonneg yk yt)]
        _ = (G yk yt) ^ (1 : ℝ) := by congr 1; norm_num
        _ = G yk yt := by rw [Real.rpow_one]
    rw [hpow]
    exact hG_prod_int
  have hleft_int :
      Integrable
        (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => g yk yt))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    simpa [Gaussian.gaussianMean, Function.uncurry] using hg_prod_int.integral_prod_right
  refine Integrable.mono' hright_int ?_ ?_
  · exact
      ((hleft_int.aestronglyMeasurable.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable)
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
        exact MeasureTheory.integral_nonneg (fun yk => Real.rpow_nonneg (hG_nonneg yk yt) _)
      exact Real.rpow_nonneg hmean_nonneg _
    have hnonnegR :
        0 ≤
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk => G yk yt) := by
      unfold Gaussian.gaussianMean
      exact MeasureTheory.integral_nonneg (fun yk => hG_nonneg yk yt)
    change
      |(Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk => g yk yt)) ^ (3 / 2 : ℝ)|
        ≤
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk => G yk yt)
    simpa [abs_of_nonneg hnonnegL, abs_of_nonneg hnonnegR] using hleft_dom yt

theorem gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_activeMixedCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        Probability.avg (fun xt : LongCodePoint q R =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
            ^ (3 / 2 : ℝ)))
      ≤
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            (Probability.avg (fun xt : LongCodePoint q R =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
        ^ (3 / 2 : ℝ)) := by
  refine gaussianMean_mono_of_integrable
    (n := longCodePaperRealGaussianDim q R)
    ?_ ?_ ?_
  · unfold Probability.avg
    have hsum :
        Integrable
          (fun yt : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ∑ xt : LongCodePoint q R,
              (longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt))
                ^ (3 / 2 : ℝ))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro xt hxt
      exact
        integrable_noisyTail_activeScaledSqMass_rpow_threeHalves
          (q := q) (R := R) (η := η) hη k s hs c hc xt
    simpa [Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  · exact
      integrable_noisyTail_activeMixedCube_rpow_threeHalves
        (q := q) (R := R) (η := η) hη k s hs c hc
  · intro yt
    exact
      avg_activeScaledSqMass_rpow_threeHalves_le_activeMixedCube
        (q := q) (R := R) (η := η) hη k s hs c hc yt

theorem activeMixedCube_rpow_threeHalves_le_activeAvgCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Probability.avg (fun xt : LongCodePoint q R =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
      ^ (3 / 2 : ℝ)
      ≤
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        Probability.avg (fun xt : LongCodePoint q R =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              xt yt) ^ (3 : ℕ))) := by
  let F :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ := fun yk =>
    Probability.avg (fun xt : LongCodePoint q R =>
      Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
          k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt) ^ (3 : ℕ))
  have hF_int :
      Integrable F (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
    unfold F Probability.avg
    have hsum :
        Integrable
          (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
            ∑ xt : LongCodePoint q R,
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC
                    (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
      refine MeasureTheory.integrable_finsetSum _ fun xt _ => ?_
      simpa using
        integrable_active_noisyTailBasisSum_cube
          (q := q) (R := R) (η := η) hη k s hs c hc
          xt yt
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsum.const_mul ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)
  have hF_nonneg : ∀ yk, 0 ≤ F yk := by
    intro yk
    refine Probability.avg_nonneg ?_
    intro xt
    positivity
  simpa [F] using
    gaussianMean_rpow_threeHalves_gaussianMean_rpow_twoThird_le_gaussianMean
      (longCodePaperRealActiveGaussianDim q) F hF_int hF_nonneg

theorem gaussianMean_activeMixedCube_rpow_threeHalves_le_gaussianMean_activeAvgCube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            (Probability.avg (fun xt : LongCodePoint q R =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
          ^ (3 / 2 : ℝ))
      ≤
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            Probability.avg (fun xt : LongCodePoint q R =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                  xt yt) ^ (3 : ℕ)))) := by
  refine gaussianMean_mono_of_integrable
    (n := longCodePaperRealGaussianDim q R)
    ?_ ?_ ?_
  · exact
      integrable_noisyTail_activeMixedCube_rpow_threeHalves
        (q := q) (R := R) (η := η) hη k s hs c hc
  · exact
      integrable_noisyTail_activeAvgCube
        (q := q) (R := R) (η := η) hη k s hs c hc
  · intro yt
    exact
      activeMixedCube_rpow_threeHalves_le_activeAvgCube
        (q := q) (R := R) (η := η) hη k s hs c hc yt

lemma avg_noisyTailBasisCube_rpow_twoThird_eq_sum_normSq_zero
    {q : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (0 + 1))
    (s : Finset (LongCodePoint q (0 + 1)))
    (c : LongCodePoint q (0 + 1) → ℂ)
    (yt : Fin (longCodePaperRealGaussianDim q 0) → ℝ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    (Probability.avg (fun xt : LongCodePoint q 0 =>
      Complex.abs
        (longCodePaperRealChainBasisSumC (q := q) (R := 0)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) k s)
          k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := 0) η k s c yk)
          xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)
      =
    ∑ β : LongCodePoint q 0,
      Complex.normSq
        (longCodePaperRealChainGaussianTailCoeffC
          (q := q) (R := 0) k s c yk β) := by
  have hk : k = 0 := by
    ext
    omega
  subst hk
  have hsum :
      longCodePaperRealChainBasisSumC (q := q) (R := 0)
        (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) 0 s) 0
        (longCodePaperRealChainNoisyGaussianTailCoeffC
          (q := q) (R := 0) η 0 s c yk)
        (default : LongCodePoint q 0) yt
        =
      longCodePaperRealChainGaussianTailCoeffC
        (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0) := by
    have hcoeff := longCodePaperRealChainNoisyGaussianTailCoeffC_eq
      (q := q) (R := 0) η 0 s c yk (default : LongCodePoint q 0)
    simp at hcoeff
    by_cases hmem : (default : LongCodePoint q 0) ∈
        longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) 0 s
    · have hsupport : longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) 0 s =
          {(default : LongCodePoint q 0)} := by
        ext β
        have hβ : β = (fun _ : Fin 0 => default) := by
          ext i
          exact Fin.elim0 i
        have h0 : (default : LongCodePoint q 0) = (fun _ : Fin 0 => default) := by
          ext i
          exact Fin.elim0 i
        simpa [hβ, h0] using hmem
      rw [hsupport]
      simpa [longCodePaperRealChainBasisSumC, longCodePaperRealChainBasisC] using hcoeff
    · have hsupport : longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) 0 s = ∅ := by
        ext β
        have hβ : β = (fun _ : Fin 0 => default) := by
          ext i
          exact Fin.elim0 i
        have h0 : (default : LongCodePoint q 0) = (fun _ : Fin 0 => default) := by
          ext i
          exact Fin.elim0 i
        simpa [hβ, h0] using hmem
      have hzero := longCodePaperRealChainGaussianTailCoeffC_zero_of_not_mem_support
        (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0) hmem
      rw [hsupport, hzero]
      simp [longCodePaperRealChainBasisSumC]
  have hz :
      ((Complex.abs
            (longCodePaperRealChainGaussianTailCoeffC
              (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0))) ^ (3 : ℕ)) ^
          (2 / 3 : ℝ)
        =
      Complex.normSq
        (longCodePaperRealChainGaussianTailCoeffC
          (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0)) := by
    have habs :
        0 ≤ Complex.abs
          (longCodePaperRealChainGaussianTailCoeffC
            (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0)) :=
      Complex.abs.nonneg _
    calc
      ((Complex.abs
            (longCodePaperRealChainGaussianTailCoeffC
              (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0))) ^ (3 : ℕ)) ^
          (2 / 3 : ℝ)
          =
        ((Complex.abs
            (longCodePaperRealChainGaussianTailCoeffC
              (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0))) ^ (3 : ℝ)) ^
          (2 / 3 : ℝ) := by
              congr 1
              symm
              exact Real.rpow_natCast _ 3
      _ = (Complex.abs (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := 0) 0 s c yk
            (default : LongCodePoint q 0))) ^ ((3 : ℝ) * (2 / 3 : ℝ)) := by
            rw [Real.rpow_mul habs]
      _ = (Complex.abs (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := 0) 0 s c yk
            (default : LongCodePoint q 0))) ^ (2 : ℝ) := by
            congr 1
            norm_num
      _ = (Complex.abs (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := 0) 0 s c yk
            (default : LongCodePoint q 0))) ^ (2 : ℕ) := by
            norm_num [Real.rpow_natCast]
      _ = Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC
              (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0)) := by
          simpa [Complex.normSq, sq] using
            (Complex.sq_abs
              (longCodePaperRealChainGaussianTailCoeffC
                (q := q) (R := 0) 0 s c yk (default : LongCodePoint q 0)))
  let eval : LongCodePoint q 0 → ℂ := fun xt =>
    longCodePaperRealChainBasisSumC (q := q) (R := 0)
      (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) 0 s) 0
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := 0) η 0 s c yk) xt yt
  let coeff : LongCodePoint q 0 → ℂ :=
    longCodePaperRealChainGaussianTailCoeffC (q := q) (R := 0) 0 s c yk
  change (Probability.avg (fun xt => Complex.abs (eval xt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ) =
    ∑ β, Complex.normSq (coeff β)
  have hfun : (fun xt => Complex.abs (eval xt) ^ (3 : ℕ)) =
      fun _ : LongCodePoint q 0 => Complex.abs (eval default) ^ (3 : ℕ) := by
    funext xt
    rw [longCodePoint_zero_eq_default xt]
  have heval : eval default = coeff default := hsum
  rw [hfun, Probability.avg_const, heval]
  have huniv : (Finset.univ : Finset (LongCodePoint q 0)) = {default} := by
    ext xt
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact longCodePoint_zero_eq_default xt
  rw [huniv, Finset.sum_singleton]
  exact hz

theorem gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_sum_normSq_zero
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (0 + 1))
    (s : Finset (LongCodePoint q (0 + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (0 + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
      (fun yt =>
        Probability.avg (fun xt : LongCodePoint q 0 =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
            ^ (3 / 2 : ℝ)))
      ≤
    (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
  have hcollapse :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk =>
              (Probability.avg (fun xt : LongCodePoint q 0 =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := 0)
                    (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) k s)
                    k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := 0) η k s c yk)
                    xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
            ^ (3 / 2 : ℝ)) =
      (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
    calc
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun yk =>
              (Probability.avg (fun xt : LongCodePoint q 0 =>
                Complex.abs
                  (longCodePaperRealChainBasisSumC (q := q) (R := 0)
                    (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) k s)
                    k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := 0) η k s c yk)
                    xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
            ^ (3 / 2 : ℝ))
          =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun _ =>
          (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ)) := by
            refine Gaussian.gaussianMean_eq_of_pointwise ?_
            intro yt
            congr 1
            calc
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  (Probability.avg (fun xt : LongCodePoint q 0 =>
                    Complex.abs
                      (longCodePaperRealChainBasisSumC (q := q) (R := 0)
                        (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) k s)
                        k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC
                          (q := q) (R := 0) η k s c yk)
                        xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))
                  =
              Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
                (fun yk =>
                  ∑ β : LongCodePoint q 0,
                    Complex.normSq
                      (longCodePaperRealChainGaussianTailCoeffC
                        (q := q) (R := 0) k s c yk β)) := by
                    refine Gaussian.gaussianMean_eq_of_pointwise ?_
                    intro yk
                    simpa using
                      avg_noisyTailBasisCube_rpow_twoThird_eq_sum_normSq_zero
                        (q := q) (η := η) k s c yt yk
              _ = Finset.sum s (fun α => Complex.normSq (c α)) := by
                    simpa using
                      gaussianMean_sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_sum_normSq_real
                        (q := q) (R := 0) k s c
      _ = (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := by
          simp
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
      (fun yt =>
        Probability.avg (fun xt : LongCodePoint q 0 =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := 0) η k s c xt yt))
            ^ (3 / 2 : ℝ)))
        ≤
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q 0)
        (fun yt =>
          (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            (Probability.avg (fun xt : LongCodePoint q 0 =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := 0)
                  (longCodePaperRealChainNoisyTailSupport (q := q) (R := 0) k s)
                  k.1
                  (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := 0) η k s c yk)
                  xt yt) ^ (3 : ℕ))) ^ (2 / 3 : ℝ)))
          ^ (3 / 2 : ℝ)) := by
            exact
              gaussianMean_avg_activeScaledSqMass_rpow_threeHalves_le_activeMixedCube
                (q := q) (R := 0) (η := η) hη k s hs c hc
    _ = (Finset.sum s (fun α => Complex.normSq (c α))) ^ (3 / 2 : ℝ) := hcollapse

end

end UniqueGames.ConstantRegime
