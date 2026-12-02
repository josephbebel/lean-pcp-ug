import UniqueGames.ConstantRegime.Coordinates.TailBasis.GroupedComparison
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedComparison

Unweighted block-mass reduction avoiding the refuted weighted grouped comparison premise.

The obstruction to
`MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt`
shows that the head-support weight `η ^ |S|` cannot stay inside the grouped `L²` quantity.
The reduction uses:

* a head-Gaussian comparison theorem from the full cube moment to the **unweighted**
  block `ℓ²` mass;
* a discrete grouped noisy theorem controlling that unweighted block mass.

This file packages that replacement surface and proves the exact bridge back to the existing
scaled cube theorem.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- The exact grouped head-support block `ℓ²` mass with only the tail noisy factor inside the
blocks.  This is the unweighted quantity suggested by the grouped-comparison obstruction. -/
def longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) : ℝ :=
  Finset.sum
    ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
    (fun S =>
      Complex.normSq
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
          (q := q) (R := R) η d k c S x))

/-- The older grouped `L²` mass with the head-support factor `η ^ |S|` still inside the sum. -/
def longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) : ℝ :=
  Finset.sum
    ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
    (fun S =>
      ((η ^ S.card) ^ (2 : ℕ)) *
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x))

theorem longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass_nonneg
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    0 ≤ longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x := by
  unfold longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
  exact Finset.sum_nonneg fun S _ => Complex.normSq_nonneg _

theorem longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass_nonneg
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    0 ≤ longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
      (q := q) (R := R) η d k c x := by
  unfold longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
  exact Finset.sum_nonneg fun S _ => by
    have hpow_nonneg : 0 ≤ (η ^ S.card) ^ (2 : ℕ) := by
      simpa [pow_two] using sq_nonneg (η ^ S.card)
    exact mul_nonneg hpow_nonneg (Complex.normSq_nonneg _)

theorem gaussianMeanC_normSq_longCodePaperCoordinateTailBasisNoisySumC_eq_weightedBlockMass
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        Complex.normSq
          (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β))
            x z))
      =
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
      (q := q) (R := R) η d k c x := by
  simpa [longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass] using
    gaussianMeanC_normSq_longCodePaperCoordinateTailBasisNoisySumC_eq_sum_weighted_normSq_tailNoisyBlocks
      (q := q) (R := R) η d k c x

theorem longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass_le_blockMass
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
        (q := q) (R := R) η d k c x
      ≤
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x := by
  unfold longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
  refine Finset.sum_le_sum ?_
  intro S hS
  have hpow_le_one : η ^ S.card ≤ 1 := by
    simpa only using (pow_le_one₀ (n := S.card) hη0 hη1)
  have hsq_le_one : ((η ^ S.card) ^ (2 : ℕ)) ≤ 1 := by
    have hpow_nonneg : 0 ≤ η ^ S.card := pow_nonneg hη0 _
    nlinarith
  calc
    ((η ^ S.card) ^ (2 : ℕ)) *
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)
      ≤
    1 *
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by
          exact mul_le_mul_of_nonneg_right hsq_le_one (Complex.normSq_nonneg _)
    _ =
    Complex.normSq
      (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
        (q := q) (R := R) η d k c S x) := by
          ring

theorem longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass_rpow_threeHalves_le
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass
        (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ)
      ≤
    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
        (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
  refine Real.rpow_le_rpow ?_ ?_ (by positivity)
  · exact longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass_nonneg
      (q := q) (R := R) η d k c x
  · exact longCodePaperCoordinateTailBasisHeadSupportTailNoisyWeightedBlockMass_le_blockMass
      (q := q) (R := R) hη0 hη1 d k c x

/-- Honest head-Gaussian comparison surface suggested by the obstruction:
the head-support noise stays on the Gaussian side, while the grouped `L²` quantity over `x`
is the unweighted block mass. -/
def MooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      ∀ c : LongCodePoint q R → ℂ,
        MemLp
          (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              p.1 p.2)
          3
          μ
        ∧
        ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          ≤
        (Real.sqrt q + 2) *
          Probability.avg
          (fun x : LongCodePoint q (R + 1) =>
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
              (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ))

/-- Honest discrete grouped noisy surface suggested by the obstruction: the grouped quantity is the
unweighted block mass, with the head-support noise accounted for later on the Gaussian side. -/
def MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      ∃ C : ℝ,
        0 ≤ C ∧
        (Real.sqrt q + 2) * C ≤ (η⁻¹ : ℝ) ^ (3 * d : ℕ) ∧
        ∀ c : LongCodePoint q R → ℂ,
          Probability.avg
            (fun x : LongCodePoint q (R + 1) =>
              (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
                (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ))
            ≤
          C *
            (∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ)

/-- Wolff specialization of the unweighted grouped noisy surface. -/
def MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At q (mooPaperWolffEta q)

theorem
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt_of_headGaussianComparisonAt_and_unweightedHeadSupportNoisy23At
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hcomp : MooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt q η)
    (hgroup : MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At q η) :
    MooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt q η := by
  intro R d k
  dsimp
  intro c
  let mass : ℝ :=
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0
  let grouped : LongCodePoint q (R + 1) → ℝ := fun x =>
    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ)
  rcases hcomp (d := d) k c with ⟨hmem, hcomp_bound⟩
  rcases hgroup (d := d) k with ⟨C, hC, hCbound, hgroup_bound⟩
  refine ⟨hmem, ?_⟩
  have hmass_nonneg : 0 ≤ mass := by
    unfold mass
    exact Finset.sum_nonneg fun β _ => by
      split_ifs <;> simp [Complex.normSq_nonneg]
  have hgroup_c : Probability.avg grouped ≤ C * mass ^ (3 / 2 : ℝ) := by
    simpa [grouped, mass] using hgroup_bound c
  calc
    ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
        ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            p.1 p.2‖ ^ (3 : ℝ)
      ∂((Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))).prod
          (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))))
      ≤
    (Real.sqrt q + 2) * Probability.avg grouped := by
        simpa [grouped] using hcomp_bound
    _ ≤ (Real.sqrt q + 2) * (C * mass ^ (3 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hgroup_c (by positivity)
    _ = ((Real.sqrt q + 2) * C) * mass ^ (3 / 2 : ℝ) := by
      ring
    _ ≤ ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * mass ^ (3 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hCbound (Real.rpow_nonneg hmass_nonneg _)
    _ =
    (η⁻¹ : ℝ) ^ (3 * d : ℕ) *
      (∑ β : LongCodePoint q R,
        if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
        rfl

theorem
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundWolff_of_headGaussianComparisonAt_and_unweightedHeadSupportNoisyWolff
    {q : ℕ} [NeZero q]
    (hcomp :
      MooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt
        q
        (mooPaperWolffEta q))
    (hgroup : MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff q) :
    MooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt q (mooPaperWolffEta q) := by
  exact
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt_of_headGaussianComparisonAt_and_unweightedHeadSupportNoisy23At
      (q := q) (η := mooPaperWolffEta q) hcomp hgroup

end

end UniqueGames.ConstantRegime
