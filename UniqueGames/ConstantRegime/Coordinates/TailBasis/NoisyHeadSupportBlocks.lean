import UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadSupportBlocks
import UniqueGames.ConstantRegime.Coordinates.TailBasis.DegreeSplit
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.NoisyHeadSupportBlocks

Exact noisy head-support block decomposition for the paper-coordinate tail basis.

The grouped-block cubic frontier needs the noisy coefficient weight `η ^ longCodeDegree β`
to split into:

* a head-support contribution `η ^ |S|`, where `S` is the head Gaussian support;
* a tail contribution depending only on the discrete tail degree.

This file makes that decomposition explicit on the exact block sums already isolated in
`LongCodeMOOPaperCoordinateTailBasisHeadSupportBlocks.lean`.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The exact grouped block sum with only the tail-degree noisy factor left inside the block.

The head-support noisy factor is pulled out later using the exact degree split. -/
def longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R))
    (x : LongCodePoint q (R + 1)) : ℂ :=
  longCodePaperCoordinateTailBasisHeadSupportBlockSumC
    (q := q) (R := R)
    (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
    k
    (fun β =>
      ((((η ^
            longCodeDegree
              (q := q)
              (longCodePaperCoordinateTailBasisDiscretePoint
                (q := q) (R := R) k.1 β)) : ℝ) : ℂ) * c β))
    S
    x

theorem longCodePaperCoordinateTailBasisHeadSupportBlockSumC_noisyCoeff_eq_headWeight_mul_tailNoisy
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R))
    (x : LongCodePoint q (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportBlockSumC
        (q := q) (R := R)
        (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
        k
        (fun β => ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β))
        S
        x
      =
    (((η ^ S.card : ℝ) : ℂ)) *
      longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
        (q := q) (R := R) η d k c S x := by
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockSumC
    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
  calc
    ∑ β ∈
        (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).filter
          (fun β =>
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S),
        ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β) *
          longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
            (longCodePointTail (q := q) k x)
      =
    ∑ β ∈
        (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).filter
          (fun β =>
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S),
        (((η ^ S.card : ℝ) : ℂ)) *
          (((((η ^
                longCodeDegree
                  (q := q)
                  (longCodePaperCoordinateTailBasisDiscretePoint
                    (q := q) (R := R) k.1 β)) : ℝ) : ℂ) * c β) *
            longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          rcases Finset.mem_filter.mp hβ with ⟨_, hβS⟩
          let tailDeg : ℕ :=
            longCodeDegree
              (q := q)
              (longCodePaperCoordinateTailBasisDiscretePoint
                (q := q) (R := R) k.1 β)
          have hcard :
              (longCodePaperCoordinateHeadGaussianSupport
                  (q := q) (R := R) k.1 β).card = S.card := by
            rw [hβS]
          have hpowR :
              η ^ longCodeDegree (q := q) β =
                η ^ S.card * η ^ tailDeg := by
            simpa [tailDeg, hcard] using
              pow_longCodeDegree_eq_headSupport_card_mul_tailDegree
                (q := q) (R := R) η k.1 β
          have hpowC :
              (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ))
                =
              (((η ^ S.card : ℝ) : ℂ) * (((η ^ tailDeg : ℝ) : ℂ))) := by
            exact_mod_cast hpowR
          rw [hpowC]
          ring
    _ =
    (((η ^ S.card : ℝ) : ℂ)) *
      ∑ β ∈
          (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).filter
            (fun β =>
              longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S),
          ((((η ^
                longCodeDegree
                  (q := q)
                  (longCodePaperCoordinateTailBasisDiscretePoint
                    (q := q) (R := R) k.1 β)) : ℝ) : ℂ) * c β) *
            longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) := by
          rw [Finset.mul_sum]

theorem gaussianMeanC_normSq_longCodePaperCoordinateTailBasisNoisySumC_eq_sum_weighted_normSq_tailNoisyBlocks
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β))
            x z) : ℂ))
      =
    Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        Complex.ofReal
          (((η ^ S.card) ^ (2 : ℕ)) *
            Complex.normSq
              (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x))) := by
  calc
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          (Complex.normSq
            (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
              (fun β => ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β))
              x z) : ℂ))
      =
    Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R)
            (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
            k
            (fun β => ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β))
            S
            x) : ℂ)) := by
          simpa [longCodePaperCoordinateTailBasisSumC] using
            gaussianMeanC_normSq_longCodePaperCoordinateTailBasisSumC_eq_sum_normSq_blocks
              (q := q) (R := R) d k
              (fun β => ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ)) * c β))
              x
    _ =
    Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        Complex.ofReal
          (((η ^ S.card) ^ (2 : ℕ)) *
            Complex.normSq
              (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                (q := q) (R := R) η d k c S x))) := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          rw [longCodePaperCoordinateTailBasisHeadSupportBlockSumC_noisyCoeff_eq_headWeight_mul_tailNoisy
            (q := q) (R := R) η d k c S x]
          have hnorm :
              Complex.normSq
                  ((((η ^ S.card : ℝ) : ℂ)) *
                    longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                      (q := q) (R := R) η d k c S x)
                =
              ((η ^ S.card) ^ (2 : ℕ)) *
                Complex.normSq
                  (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                    (q := q) (R := R) η d k c S x) := by
            rw [Complex.normSq_mul, Complex.normSq_ofReal]
            ring
          rw [hnorm]

/-- Exact grouped-block noisy cubic frontier on the paper-coordinate side.

This is the honest remaining cubic surface after:

* Gaussian elimination,
* block grouping by head support, and
* exact splitting of `η ^ longCodeDegree β` into head-support and tail-degree factors.
-/
def MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisy23At
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      ∃ C : ℝ,
        0 ≤ C ∧
        (Real.sqrt q + 2) * C ≤ (η⁻¹ : ℝ) ^ (3 * d : ℕ) ∧
        ∀ c : LongCodePoint q R → ℂ,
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
            ≤
          C *
            (∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ)

/-- The Wolff-specialized grouped-block cubic frontier. -/
def MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisyWolff
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisy23At q (mooPaperWolffEta q)

end

end UniqueGames.ConstantRegime
