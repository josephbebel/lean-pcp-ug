import UniqueGames.ConstantRegime.Coordinates.TailBasis.Hypercontractive
import UniqueGames.ConstantRegime.Coordinates.TailBasis.NoisyHeadSupportBlocks
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.GroupedComparison

Conditional reduction of the product-space cubic bound through grouped head-support mass.

The abstract bound
`MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q η`
asks directly for the full product-space `L³` bound on the mixed tail-basis sum.
The grouped-block quantity is indexed by fixed `x`, with no Gaussian variables left.

The reduction requires:

* a comparison theorem from the product-space cube moment to the grouped head-support quantity;
* the grouped noisy `L² → L³` theorem on that quantity;
* together these imply the abstract paper-coordinate noisy theorem.

The comparison premise is false at `q = 2` and `η = mooPaperWolffEta 2`, as proved by
`not_MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt_two_wolff` in
`TailBasisGroupedComparisonCounterexample`. The implications here therefore do not supply
the Wolff bound through this premise.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Exact comparison from the product-space cube moment to the grouped head-support block quantity.

This is the comparison premise used with the grouped noisy bound to derive the abstract
tail-basis noisy statement; it is refuted at `q = 2`, `η = mooPaperWolffEta 2`. -/
def MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt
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
          Probability.avg (fun x : LongCodePoint q (R + 1) =>
            (Finset.sum
              ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
                (fun β =>
                  longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
              (fun S =>
                ((η ^ S.card) ^ (2 : ℕ)) *
                  Complex.normSq
                    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                      (q := q) (R := R) η d k c S x))) ^ (3 / 2 : ℝ))

/-- Exact scaled noisy cube theorem obtained from the grouped comparison and grouped noisy block
bound. This is the honest product-space statement immediately below the generic degree-scaling
reduction. -/
def MooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt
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
        (η⁻¹ : ℝ) ^ (3 * d : ℕ) *
          (∑ β : LongCodePoint q R,
            if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ)

theorem
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt_of_groupedComparisonAt_and_groupedHeadSupportNoisy23At
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hcomp : MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt q η)
    (hgroup : MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisy23At q η) :
    MooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt q η := by
  intro R d k
  dsimp
  intro c
  let mass : ℝ :=
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0
  let grouped : LongCodePoint q (R + 1) → ℝ := fun x =>
    (Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        ((η ^ S.card) ^ (2 : ℕ)) *
          Complex.normSq
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
              (q := q) (R := R) η d k c S x))) ^ (3 / 2 : ℝ)
  rcases hcomp (d := d) k c with ⟨hmem, hcomp_bound⟩
  rcases hgroup d k with ⟨C, hC, hCbound, hgroup_bound⟩
  refine ⟨hmem, ?_⟩
  have hmass_nonneg : 0 ≤ mass := by
    unfold mass
    exact Finset.sum_nonneg fun β _ => by
      split_ifs <;> simp [Complex.normSq_nonneg]
  have hcomp_c :
      ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
          ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              p.1 p.2‖ ^ (3 : ℝ)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))).prod
            (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))))
        ≤
      (Real.sqrt q + 2) * Probability.avg grouped := by
    simpa [grouped] using hcomp_bound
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
    (Real.sqrt q + 2) * Probability.avg grouped := hcomp_c
    _ ≤ (Real.sqrt q + 2) * (C * mass ^ (3 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hgroup_c (by positivity)
    _ = ((Real.sqrt q + 2) * C) * mass ^ (3 / 2 : ℝ) := by
          ring
    _ ≤ (η⁻¹ : ℝ) ^ (3 * d : ℕ) * mass ^ (3 / 2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hCbound (Real.rpow_nonneg hmass_nonneg _)
    _ = (η⁻¹ : ℝ) ^ (3 * d : ℕ) *
        (∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
          rfl

theorem
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundWolff_of_groupedComparisonAt_and_groupedHeadSupportNoisyWolff
    {q : ℕ} [NeZero q]
    (hcomp :
      MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportComparisonAt
        q
        (mooPaperWolffEta q))
    (hgroup : MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisyWolff q) :
    MooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt q (mooPaperWolffEta q) := by
  exact
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt_of_groupedComparisonAt_and_groupedHeadSupportNoisy23At
      (q := q) (η := mooPaperWolffEta q) hcomp hgroup

end

end UniqueGames.ConstantRegime
