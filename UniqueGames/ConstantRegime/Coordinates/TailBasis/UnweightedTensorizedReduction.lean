import Invariance.MOO.PropHyperconCoeff
import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedComparison

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedTensorizedReduction

Reduce the unweighted grouped noisy theorem to the local noisy `(2,3)` input on the
raw grouped block mass.

As in `Invariance.MOO.PropHyperconCoeff`, isolating the tail-degree
noise on the coefficients gives the degree-`d` consequence from the local bound.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Raw grouped `ℓ²` block mass on an arbitrary finite tail support, with no extra noise inserted
into the coefficients. -/
def longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) : ℝ :=
  Finset.sum
    (s.image
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
    (fun S =>
      Complex.normSq
        (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
          (q := q) (R := R) s k a S x))

theorem longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport_nonneg
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    0 ≤ longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
      (q := q) (R := R) s k a x := by
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
  exact Finset.sum_nonneg fun S _ => Complex.normSq_nonneg _

theorem longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport_eq_tailNoisyBlockMass
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
        (q := q) (R := R)
        (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
        k
        (fun β =>
          ((((η ^
                longCodeDegree
                  (q := q)
                  (longCodePaperCoordinateTailBasisDiscretePoint
                    (q := q) (R := R) k.1 β)) : ℝ) : ℂ) * c β))
        x
      =
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x := by
  rfl

/-- Local noisy `(2,3)` premise for the unweighted grouped theorem.

For the raw grouped block mass, this premise inserts
the tail-degree noise on coefficients and bounds the resulting cubic moment by the diagonal `L²`
mass.  The degree-`d` consequence is then formal via `cubicMoment_le_of_noisy23`. -/
def MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      let s := longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d
      let tailDeg : LongCodePoint q R → ℕ := fun β =>
        longCodeDegree
          (q := q)
          (longCodePaperCoordinateTailBasisDiscretePoint
            (q := q) (R := R) k.1 β)
      ∀ a : LongCodePoint q R → ℂ,
        Probability.avg
          (fun x : LongCodePoint q (R + 1) =>
            (longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
              (q := q) (R := R) s k
              (fun β => (((η ^ tailDeg β : ℝ) : ℂ) * a β))
              x) ^ (3 / 2 : ℝ))
          ≤
        (∑ β : LongCodePoint q R,
          if β ∈ s then Complex.normSq (a β) else 0) ^ (3 / 2 : ℝ)

theorem
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At_of_blockNoisyAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : Real.sqrt q + 2 ≤ (η⁻¹ : ℝ) ^ (3 : ℕ))
    (hNoisy :
      MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt q η) :
    MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At q η := by
  intro R d k
  by_cases hd0 : d = 0
  · subst d
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp
    · intro c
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
      have hzero :
          Probability.avg
            (fun x : LongCodePoint q (R + 1) =>
              (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
                (q := q) (R := R) η 0 k c x) ^ (3 / 2 : ℝ))
            =
          0 := by
        simp [Probability.avg, hzero_point]
      rw [hzero]
      simp
  · rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨d0, rfl⟩
    refine ⟨(η⁻¹ : ℝ) ^ (3 * d0 : ℕ), by positivity, ?_, ?_⟩
    · calc
        (Real.sqrt q + 2) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ))
          ≤
        ((η⁻¹ : ℝ) ^ (3 : ℕ)) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) := by
            exact mul_le_mul_of_nonneg_right hηcube (by positivity)
        _ = (η⁻¹ : ℝ) ^ (3 + 3 * d0 : ℕ) := by
            rw [← pow_add]
        _ = (η⁻¹ : ℝ) ^ (3 * (d0 + 1) : ℕ) := by
            congr 1
            omega
    · intro c
      let s : Finset (LongCodePoint q R) :=
        longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) (d0 + 1)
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
        simpa [s, tailDeg] using hNoisy (d0 + 1) k a0
      have hdiag :
          ∀ a0 : LongCodePoint q R → ℂ,
            moment2 a0 = Finset.sum s (fun β => Complex.normSq (a0 β)) := by
        intro a0
        simp [moment2, s]
      have hsdeg :
          ∀ β ∈ s, tailDeg β ≤ d0 := by
        intro β hβ
        exact
          le_trans
            (longCodeDegree_tailBasisDiscretePoint_le_longCodeDegree
              (q := q) (R := R) k.1 β)
            (Nat.lt_succ_iff.mp ((Finset.mem_filter.mp hβ).2))
      have hmain :=
        Invariance.MOO.cubicMoment_le_of_noisy23 s tailDeg d0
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
        · have hdeg_le : tailDeg β ≤ d0 := hsdeg β hmem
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
              (q := q) (R := R) η (d0 + 1) k c x) ^ (3 / 2 : ℝ))
            =
        moment3 cNoisy := by
            unfold moment3 cNoisy s tailDeg
            refine congrArg Probability.avg ?_
            funext x
            rw [longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport_eq_tailNoisyBlockMass]
        _ ≤
          ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) * (moment2 cNoisy) ^ (3 / 2 : ℝ) := hmain
        _ ≤
          ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) *
            (∑ β : LongCodePoint q R,
              if β ∈ s then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hmoment2_noisy_nonneg hmoment2_shrink (by positivity))
                (by positivity)
        _ =
          ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) *
            (∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β ≤ d0 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
              simp [s, longCodePaperCoordinateTailDegreeSupport]
        _ =
          ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) *
            (∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
              simp

end

end UniqueGames.ConstantRegime
