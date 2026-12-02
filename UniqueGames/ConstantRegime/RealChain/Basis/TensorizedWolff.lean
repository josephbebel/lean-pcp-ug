import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.Basic
import UniqueGames.ConstantRegime.RealChain.Basis.Tensorized

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff

Specialization of the corrected real-basis chain route to the exact paper one-coordinate
`(2,3,\eta)` constants.

The local inputs are:

* the discrete real-basis one-coordinate affine theorem on `LongCodeValue q`;
* the matching Gaussian one-coordinate affine theorem on the active real Gaussian coordinates.

The join / tensorization theorem turns these local affine bounds into
`MooUniformQaryPaperRealChainStageHypercontractive`. The Wolff specialization uses
`η = 1 / (2 * q^(1/6))`, with `(η⁻¹)^3 = 8 * sqrt q`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

def mooPaperWolffEta (q : ℕ) : ℝ :=
  1 / (2 * q ^ (1 / 6 : ℝ))

lemma mooPaperWolffEta_pos (q : ℕ) [NeZero q] :
    0 < mooPaperWolffEta q := by
  unfold mooPaperWolffEta
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpow : 0 < (q : ℝ) ^ (1 / 6 : ℝ) := by
    exact Real.rpow_pos_of_pos hq _
  have hden : 0 < 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
    positivity
  exact one_div_pos.mpr hden

lemma mooPaperWolffEta_le_one (q : ℕ) [NeZero q] :
    mooPaperWolffEta q ≤ 1 := by
  unfold mooPaperWolffEta
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpow : 1 ≤ (q : ℝ) ^ (1 / 6 : ℝ) := by
    exact Real.one_le_rpow hq1 (by positivity)
  have hden : 1 ≤ 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
    nlinarith
  have hden_pos : 0 < 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
    have hq : 0 < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hqpow : 0 < (q : ℝ) ^ (1 / 6 : ℝ) := by
      exact Real.rpow_pos_of_pos hq _
    positivity
  have haux : (1 : ℝ) / 1 ≤ 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
    simpa using hden
  exact (one_div_le hden_pos (show (0 : ℝ) < 1 by positivity)).2 haux

lemma mooPaperWolffEta_le_inv_sqrt_two (q : ℕ) [NeZero q] :
    mooPaperWolffEta q ≤ 1 / Real.sqrt 2 := by
  have hle_half : mooPaperWolffEta q ≤ 1 / 2 := by
    unfold mooPaperWolffEta
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 6 : ℝ) := by
      exact Real.one_le_rpow hq1 (by positivity)
    have hden : 2 ≤ 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
      nlinarith
    exact one_div_le_one_div_of_le (show (0 : ℝ) < 2 by positivity) hden
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
  have hsqrt2_pos : 0 < Real.sqrt 2 := by
    positivity
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    exact
      (one_div_le_one_div (show (0 : ℝ) < 2 by positivity) hsqrt2_pos).2
        hsqrt2_le_two
  exact hle_half.trans hhalf_le

lemma mooPaperWolffEta_inv_cube (q : ℕ) [NeZero q] :
    ((mooPaperWolffEta q)⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q := by
  have hq0 : (0 : ℝ) ≤ q := by
    exact_mod_cast Nat.zero_le q
  have hinv : ((mooPaperWolffEta q)⁻¹ : ℝ) = 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by
    unfold mooPaperWolffEta
    rw [one_div]
    simp
  have hqpow : ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℝ) = Real.sqrt q := by
    calc
      ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℝ)
          = (q : ℝ) ^ ((1 / 6 : ℝ) * (3 : ℝ)) := by
              rw [← Real.rpow_mul hq0 (1 / 6 : ℝ) (3 : ℝ)]
      _ = (q : ℝ) ^ (1 / 2 : ℝ) := by
            norm_num
      _ = Real.sqrt q := by
            rw [Real.sqrt_eq_rpow]
  calc
    ((mooPaperWolffEta q)⁻¹ : ℝ) ^ (3 : ℕ)
        = (2 * (q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by
            rw [hinv]
    _ = (2 : ℝ) ^ (3 : ℕ) * (((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ)) := by
          rw [mul_pow]
    _ = 8 * Real.sqrt q := by
          rw [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
          rw [← Real.rpow_natCast]
          exact congrArg (fun t => 8 * t) hqpow

/-- Exact paper-style join / tensorization frontier for the corrected real-basis chain. -/
theorem mooUniformQaryPaperRealChainStageHypercontractive_of_localAffine
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η) :
    MooUniformQaryPaperRealChainStageHypercontractive q := by
  exact
    mooUniformQaryPaperRealChainStageHypercontractive_of_localAffine_join
      (q := q) hη0 hη1 hηcube hdisc hgauss

theorem mooUniformQaryPaperRealChainStageHypercontractive_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealChainStageHypercontractive q := by
  refine mooUniformQaryPaperRealChainStageHypercontractive_of_localAffine
    (hη0 := mooPaperWolffEta_pos q)
    (hη1 := mooPaperWolffEta_le_one q)
    (hηcube := mooPaperWolffEta_inv_cube q)
    ?_ ?_
  · simpa [mooPaperWolffEta] using
      (mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff q)
  · exact
      mooGaussianPaperRealCoordLocalAffineHypercontractive_of_le_inv_sqrt_two
        (q := q)
        (hη0 := (mooPaperWolffEta_pos q).le)
        (hηle := mooPaperWolffEta_le_inv_sqrt_two q)

theorem mooUniformQaryPaperRealChainDiscreteHypercontractive_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealChainDiscreteHypercontractive q := by
  exact
    mooUniformQaryPaperRealChainDiscreteHypercontractive_of_stage
      (q := q)
      (mooUniformQaryPaperRealChainStageHypercontractive_wolff q)

theorem mooUniformQaryPaperRealChainGaussianHypercontractive_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealChainGaussianHypercontractive q := by
  exact
    mooUniformQaryPaperRealChainGaussianHypercontractive_of_stage
      (q := q)
      (mooUniformQaryPaperRealChainStageHypercontractive_wolff q)

end

end UniqueGames.ConstantRegime
