import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.GaussianThirdMoment

/-!
# One-coordinate block third moments

Under one-coordinate support, the Gaussian and smoothed discrete third
moments satisfy the joint coefficient budget used by the Taylor remainder
argument. The degree-zero case follows because every influence vanishes.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The joint third-moment bound for a function with at most one
support coordinate in each nonzero low-degree Fourier mode. -/
theorem longCode_blockThirdMoments_le_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ j k : Fin R, β j ≠ 0 → j ≠ k → β k = 0) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z => |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z| ^ 3) +
      Probability.avg (fun x : LongCodePoint q R =>
        |(longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x).re| ^ 3) ≤
      2 * (8 * Real.sqrt q : ℝ) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
  refine (add_le_add
    (gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three_le_two_mul_influence_rpow_threeHalves
      (q := q) (R := R) d i h hsupp)
    (avg_abs_re_smoothedLowDegreeLastCoordBlockC_pow_three_le_sqrt_q_mul_influence_rpow_threeHalves
      (q := q) (R := R) hγ0 hγ1 d i h hsupp)).trans ?_
  rw [← add_mul]
  by_cases hd : d = 0
  · subst d
    simp [longCodeLowDegreeInfluence_zero, Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
  · have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hsqrt : 1 ≤ Real.sqrt (q : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
    have hpow : 8 * Real.sqrt q ≤ (8 * Real.sqrt q : ℝ) ^ d :=
      le_self_pow₀ (by linarith) hd
    have hcoef : 2 + Real.sqrt q ≤ 2 * (8 * Real.sqrt q : ℝ) ^ d := by linarith
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg
      (longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d i h) _)

/-- For a cutoff of at most one, every function satisfies the joint bound. -/
theorem longCode_blockThirdMoments_le_of_degree_le_one
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {d : ℕ} (hd : d ≤ 1) (i : Fin R) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z => |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z| ^ 3) +
      Probability.avg (fun x : LongCodePoint q R =>
        |(longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x).re| ^ 3) ≤
      2 * (8 * Real.sqrt q : ℝ) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
  apply longCode_blockThirdMoments_le_of_lowDegreeOneCoordSupport hγ0 hγ1 d i h
  intro β _ hβ j k hj hjk
  have hcard : (longCodeSupport (q := q) β).card ≤ 1 := hβ.trans hd
  have hmem : j ∈ longCodeSupport (q := q) β := by simpa [longCodeSupport] using hj
  by_contra hk
  have hmem' : k ∈ longCodeSupport (q := q) β := by simpa [longCodeSupport] using hk
  exact hjk (Finset.card_le_one_iff.mp hcard hmem hmem')

end

end UniqueGames.ConstantRegime
