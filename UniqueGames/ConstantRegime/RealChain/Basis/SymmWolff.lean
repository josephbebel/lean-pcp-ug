import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.SymmWolff

Direct Wolff-stage cubic bound for symmetric corrected real-chain basis sums.

The tensorized real-chain development already proves the noisy `(2,3,η)` theorem on the
negation/conjugation-symmetric coefficient class. This file records the corresponding direct
`(8 * sqrt q)^d` consequence for an arbitrary symmetric basis sum, without routing through a
reconstructed real function.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

theorem mooUniformQaryPaperRealChainBasisHypercontractiveAtSymm_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm q (mooPaperWolffEta q) := by
  refine
    mooUniformQaryPaperRealChainBasisHypercontractiveAt_of_localAffine
      (q := q)
      (hη0 := mooPaperWolffEta_pos q)
      ?_ ?_
  · simpa [mooPaperWolffEta] using
      (mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff q)
  · exact
      mooGaussianPaperRealCoordLocalAffineHypercontractive_of_le_inv_sqrt_two
        (q := q)
        (hη0 := (mooPaperWolffEta_pos q).le)
        (hηle := mooPaperWolffEta_le_inv_sqrt_two q)

theorem avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_le_wolff_of_symm
    {q R : ℕ} [NeZero q] [NeZero R]
    (d : ℕ)
    (k : ℕ)
    (hk : k ≤ R)
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) ^ (3 : ℕ)))
      ≤
    (8 * Real.sqrt q) ^ d *
      (Finset.sum s (fun β => Complex.normSq (c β))) ^ (3 / 2 : ℝ) := by
  let η : ℝ := mooPaperWolffEta q
  let moment3 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k a x y) ^ (3 : ℕ)))
  let moment2 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k a x y)))
  let a : LongCodePoint q R → ℂ := fun i =>
    ((((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ) * c i)
  have hη0 : 0 < η := mooPaperWolffEta_pos q
  have hη1 : η ≤ 1 := mooPaperWolffEta_le_one q
  have hHC :
      MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm q η :=
    mooUniformQaryPaperRealChainBasisHypercontractiveAtSymm_wolff q
  have ha_symm : LongCodePointConjSymmetric a := by
    intro β
    dsimp [a, η]
    rw [hc β, longCodeDegree_neg]
    simp [Complex.conj_mul, Complex.conj_ofReal, mul_comm]
  have hscale :
      (fun i =>
        (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i)) = c := by
    funext i
    dsimp [a, η]
    have hpow_ne : (mooPaperWolffEta q ^ longCodeDegree (q := q) i : ℝ) ≠ 0 := by
      exact pow_ne_zero _ (ne_of_gt (mooPaperWolffEta_pos q))
    have hmulR :
        (mooPaperWolffEta q ^ longCodeDegree (q := q) i : ℝ) *
          (mooPaperWolffEta q ^ longCodeDegree (q := q) i)⁻¹ = 1 := by
      field_simp [hpow_ne]
    have hmulC :
        (((mooPaperWolffEta q ^ longCodeDegree (q := q) i : ℝ) : ℂ) *
          (((mooPaperWolffEta q ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hmulR
    calc
      (((mooPaperWolffEta q ^ longCodeDegree (q := q) i : ℝ) : ℂ) *
          ((((mooPaperWolffEta q ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ) * c i))
          =
        ((((mooPaperWolffEta q ^ longCodeDegree (q := q) i : ℝ) : ℂ) *
          (((mooPaperWolffEta q ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ)) * c i) := by
            ring
      _ = 1 * c i := by rw [hmulC]
      _ = c i := by simp
  have hnoise :
      moment3 (fun i => (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i))
        ≤
      (moment2 a) ^ (3 / 2 : ℝ) := by
    simpa [moment3, moment2, η, mul_assoc, mul_left_comm, mul_comm] using
      hHC d k hk s hs hsdeg a ha_symm
  have hdiag :
      ∀ b : LongCodePoint q R → ℂ,
        moment2 b = Finset.sum s (fun i => Complex.normSq (b i)) := by
    intro b
    exact avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
      (q := q) (R := R) s k hk b
  have hηinv_ge_one : 1 ≤ (η⁻¹ : ℝ) := by
    exact (one_le_inv₀ hη0).2 hη1
  have hterm_bound :
      ∀ i ∈ s,
        Complex.normSq (a i)
          ≤
        ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i) := by
    intro i hi
    have hdeg_le : longCodeDegree (q := q) i ≤ d := hsdeg i hi
    have hsquare_le :
        (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) ^ (2 : ℕ))
          ≤
        ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
      calc
        (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) ^ (2 : ℕ))
            = ((η⁻¹ : ℝ) ^ (2 * longCodeDegree (q := q) i : ℕ)) := by
                rw [inv_pow, ← pow_mul, Nat.mul_comm, ← inv_pow]
        _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
              exact pow_le_pow_right₀ hηinv_ge_one (Nat.mul_le_mul_left 2 hdeg_le)
    calc
      Complex.normSq (a i)
          = (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) ^ (2 : ℕ)) *
              Complex.normSq (c i) := by
                dsimp [a]
                rw [Complex.normSq_mul, Complex.normSq_ofReal]
                ring
      _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i) := by
            exact mul_le_mul_of_nonneg_right hsquare_le (Complex.normSq_nonneg _)
  have hmoment2_nonneg : 0 ≤ moment2 c := by
    rw [hdiag c]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hmoment2_a_le :
      moment2 a
        ≤
      ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by
    rw [hdiag a]
    calc
      Finset.sum s (fun i => Complex.normSq (a i))
          ≤
        Finset.sum s (fun i => ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i)) := by
            exact Finset.sum_le_sum fun i hi => hterm_bound i hi
      _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Finset.sum s (fun i => Complex.normSq (c i)) := by
            rw [Finset.mul_sum]
      _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by rw [hdiag c]
  have hmoment2_a_nonneg : 0 ≤ moment2 a := by
    rw [hdiag a]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hpow_eval :
      ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
        =
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
    have hηinv_nonneg : 0 ≤ (η⁻¹ : ℝ) := inv_nonneg.2 (le_of_lt hη0)
    calc
      ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
          =
        (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
              rw [Real.mul_rpow (pow_nonneg hηinv_nonneg _) hmoment2_nonneg]
      _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
            congr 1
            calc
              (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ))
                  =
                ((η⁻¹ : ℝ) ^ ((2 * d : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
                    rw [← Real.rpow_natCast]
              _ = (η⁻¹ : ℝ) ^ (((2 * d : ℕ) : ℝ) * (3 / 2 : ℝ)) := by
                    rw [← Real.rpow_mul hηinv_nonneg]
              _ = (η⁻¹ : ℝ) ^ ((3 * d : ℕ) : ℝ) := by
                    congr 1
                    norm_num [Nat.cast_mul]
                    ring
              _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) := by
                    rw [Real.rpow_natCast]
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) ^ (3 : ℕ)))
      = moment3 c := by
          rfl
    _ = moment3 (fun i => (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i)) := by
          rw [hscale]
    _ ≤ (moment2 a) ^ (3 / 2 : ℝ) := hnoise
    _ ≤ ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ)) := by
          exact Real.rpow_le_rpow hmoment2_a_nonneg hmoment2_a_le (by positivity)
    _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := hpow_eval
    _ = (8 * Real.sqrt q) ^ d * (moment2 c) ^ (3 / 2 : ℝ) := by
          congr 1
          calc
            (η⁻¹ : ℝ) ^ (3 * d : ℕ) = ((η⁻¹ : ℝ) ^ (3 : ℕ)) ^ d := by
              rw [pow_mul]
            _ = (8 * Real.sqrt q) ^ d := by
              rw [mooPaperWolffEta_inv_cube]
    _ = (8 * Real.sqrt q) ^ d *
          (Finset.sum s (fun β => Complex.normSq (c β))) ^ (3 / 2 : ℝ) := by
          rw [hdiag c]

end

end UniqueGames.ConstantRegime
