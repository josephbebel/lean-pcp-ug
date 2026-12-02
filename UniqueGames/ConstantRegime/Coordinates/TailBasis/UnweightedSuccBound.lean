import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedTensorizedReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedBlockReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedSuccBound

Successor-step grouped noisy bound from the tensorized cubic estimate.

The theorem `mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At_of_blockNoisyAt`
packages the grouped noisy estimate together with the stronger bookkeeping inequality
`(sqrt q + 2) * C ≤ η⁻³`.  This file gives the grouped noisy bound without that additional
absorption hypothesis.

This file records exactly that successor-step estimate:

* degree `0` gives zero grouped mass;
* degree `d + 1` gives the grouped block bound with constant `η^(-3 d)`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem avg_longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass_rpow_threeHalves_eq_zero
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η 0 k c x) ^ (3 / 2 : ℝ))
      =
    0 := by
  have hzero_point :
      ∀ x : LongCodePoint q (R + 1),
        longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η 0 k c x = 0 := by
    intro x
    have hs :
        longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) 0 = ∅ := by
      ext β
      simp [longCodePaperCoordinateTailDegreeSupport]
    rw [longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass, hs]
    simp
  simp [Probability.avg, hzero_point]

theorem avg_longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass_rpow_threeHalves_le_of_blockNoisyAt_succ
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hNoisy :
      MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt q η)
    {R : ℕ}
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η (d + 1) k c x) ^ (3 / 2 : ℝ))
      ≤
    ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
      (∑ β : LongCodePoint q R,
        if longCodeDegree (q := q) β < d + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
  let s : Finset (LongCodePoint q R) :=
    longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) (d + 1)
  let tailDeg : LongCodePoint q R → ℕ := fun β =>
    longCodeDegree
      (q := q)
      (longCodePaperCoordinateTailBasisDiscretePoint
        (q := q) (R := R) k.1 β)
  let moment3 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        (longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
          (q := q) (R := R) s k a x) ^ (3 / 2 : ℝ))
  let moment2 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    ∑ β : LongCodePoint q R,
      if β ∈ s then Complex.normSq (a β) else 0
  let cNoisy : LongCodePoint q R → ℂ := fun β =>
    (((η ^ tailDeg β : ℝ) : ℂ) * c β)
  have hnoise :
      ∀ a0 : LongCodePoint q R → ℂ,
        moment3 (fun β => (((η ^ tailDeg β : ℝ) : ℂ) * a0 β))
          ≤
        (moment2 a0) ^ (3 / 2 : ℝ) := by
    intro a0
    unfold moment3 moment2
    simpa [s, tailDeg] using hNoisy (d + 1) k a0
  have hdiag :
      ∀ a0 : LongCodePoint q R → ℂ,
        moment2 a0 = Finset.sum s (fun β => Complex.normSq (a0 β)) := by
    intro a0
    simp [moment2, s]
  have hsdeg :
      ∀ β ∈ s, tailDeg β ≤ d := by
    intro β hβ
    exact
      le_trans
        (longCodeDegree_tailBasisDiscretePoint_le_longCodeDegree
          (q := q) (R := R) k.1 β)
        (Nat.lt_succ_iff.mp ((Finset.mem_filter.mp hβ).2))
  have hmain :=
    Invariance.MOO.cubicMoment_le_of_noisy23 s tailDeg d
      moment3 moment2 η hη0 hη1 hnoise hdiag cNoisy hsdeg
  have hmoment2_shrink :
      moment2 cNoisy
        ≤
      ∑ β : LongCodePoint q R,
        if β ∈ s then Complex.normSq (c β) else 0 := by
    unfold moment2 cNoisy
    refine Finset.sum_le_sum ?_
    intro β hβ
    split_ifs with hmem
    · have hdeg_le : tailDeg β ≤ d := hsdeg β hmem
      have hpow_le_one : η ^ tailDeg β ≤ 1 := by
        exact (pow_le_one₀ (n := tailDeg β) hη0.le hη1)
      have hsq_le_one :
          ((η ^ tailDeg β) ^ (2 : ℕ)) ≤ 1 := by
        have hpow_nonneg : 0 ≤ η ^ tailDeg β := pow_nonneg hη0.le _
        nlinarith
      calc
        Complex.normSq (cNoisy β)
            = ((η ^ tailDeg β) ^ (2 : ℕ)) * Complex.normSq (c β) := by
                unfold cNoisy
                rw [Complex.normSq_mul, Complex.normSq_ofReal]
                ring
        _ ≤ 1 * Complex.normSq (c β) := by
              exact mul_le_mul_of_nonneg_right hsq_le_one (Complex.normSq_nonneg _)
        _ = Complex.normSq (c β) := by ring
    · simp
  have hmoment2_noisy_nonneg : 0 ≤ moment2 cNoisy := by
    unfold moment2 cNoisy
    exact Finset.sum_nonneg fun β _ => by
      split_ifs with hmem
      · exact Complex.normSq_nonneg _
      · simp
  calc
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η (d + 1) k c x) ^ (3 / 2 : ℝ))
      =
    moment3 cNoisy := by
        unfold moment3 cNoisy s tailDeg
        refine congrArg Probability.avg ?_
        funext x
        rw [longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport_eq_tailNoisyBlockMass]
    _ ≤
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 cNoisy) ^ (3 / 2 : ℝ) := hmain
    _ ≤
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
        (∑ β : LongCodePoint q R,
          if β ∈ s then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hmoment2_noisy_nonneg hmoment2_shrink (by positivity))
            (by positivity)
    _ =
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
        (∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β ≤ d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
          simp [s, longCodePaperCoordinateTailDegreeSupport]
    _ =
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
        (∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
          simp

theorem avg_longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass_rpow_threeHalves_le_of_headSupportSingleBlockCubeNoisyAt_succ
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hSingle :
      MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt q η)
    {R : ℕ}
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η (d + 1) k c x) ^ (3 / 2 : ℝ))
      ≤
    ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
      (∑ β : LongCodePoint q R,
        if longCodeDegree (q := q) β < d + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
  exact
    avg_longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass_rpow_threeHalves_le_of_blockNoisyAt_succ
      (q := q) (η := η) hη0 hη1
      (mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt_of_headSupportSingleBlockCubeNoisyAt
        (q := q) (η := η) hSingle)
      d k c

end

end UniqueGames.ConstantRegime
