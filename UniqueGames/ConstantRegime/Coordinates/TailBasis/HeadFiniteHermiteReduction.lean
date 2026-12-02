import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedComparison
import UniqueGames.LongCodeMOO.Gaussian.Witness
import Gaussian.Linear.MultilinearParseval

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadFiniteHermiteReduction

Head-Gaussian finite-Hermite reduction for the unweighted cubic replacement surface.

The cubic reduction keeps the head noise `η ^ |S|` on the Gaussian side.  This file proves two
identifications for applying Gaussian `L² → L³` finite-Hermite estimates:

* a head-support Gaussian monomial is a normalized Hermite monomial for a `0/1` multi-index;
* the fixed-`x` noisy tail-basis sum groups fiberwise by head support into a finite Hermite sum
  whose coefficients are the exact tail-noisy block sums.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- The pure head Gaussian monomial attached to a support set. -/
def longCodePaperCoordinateHeadSupportGaussianMonomial
    {q R : ℕ} [NeZero q]
    (S : Finset (longCodePaperGaussianIndex q R))
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.prod (S.image (longCodePaperGaussianEquiv q R)) (fun i => (z i : ℂ))

lemma multiDegree_setIndex_eq_card
    {n : ℕ}
    (S : Finset (Fin n)) :
    multiDegree (n := n) (setIndex (n := n) S) = S.card := by
  classical
  unfold multiDegree
  simp_rw [setIndex]
  rw [Finset.sum_boole]
  simp

lemma hermiteNormalizedMulti_setIndex_eq_prod
    {n : ℕ}
    (S : Finset (Fin n))
    (z : Fin n → ℝ) :
    hermiteNormalizedMulti (n := n) (setIndex (n := n) S) z =
      ∏ i ∈ S, z i := by
  have hden :
      (∏ i : Fin n, Real.sqrt (((setIndex (n := n) S) i).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i hi
    by_cases hiS : i ∈ S <;> simp [setIndex, hiS]
  rw [hermiteNormalizedMulti, hermiteMulti_setIndex]
  rw [hden]
  simp

theorem longCodePaperCoordinateHeadGaussianMonomial_eq_supportGaussianMonomial
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z =
      longCodePaperCoordinateHeadSupportGaussianMonomial
        (q := q) (R := R)
        (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β)
        z := by
  simp [longCodePaperCoordinateHeadSupportGaussianMonomial,
    longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image]

theorem longCodePaperCoordinateHeadGaussianMonomial_eq_of_headSupport_eq
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    {β : LongCodePoint q R}
    {S : Finset (longCodePaperGaussianIndex q R)}
    (hβS : longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β = S)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z =
      longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S z := by
  rw [longCodePaperCoordinateHeadGaussianMonomial_eq_supportGaussianMonomial, hβS]

theorem longCodePaperCoordinateHeadSupportGaussianMonomial_eq_hermiteNormalizedMulti_setIndex
    {q R : ℕ} [NeZero q]
    (S : Finset (longCodePaperGaussianIndex q R))
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S z =
      ((hermiteNormalizedMulti
          (n := longCodePaperGaussianDim q R)
          (setIndex (n := longCodePaperGaussianDim q R)
            (S.image (longCodePaperGaussianEquiv q R)))
          z : ℝ) : ℂ) := by
  simp [longCodePaperCoordinateHeadSupportGaussianMonomial,
    hermiteNormalizedMulti_setIndex_eq_prod]

theorem multiDegree_setIndex_headSupportImage_eq_card
    {q R : ℕ} [NeZero q]
    (S : Finset (longCodePaperGaussianIndex q R)) :
    multiDegree
        (n := longCodePaperGaussianDim q R)
        (setIndex (n := longCodePaperGaussianDim q R)
          (S.image (longCodePaperGaussianEquiv q R)))
      =
    S.card := by
  rw [multiDegree_setIndex_eq_card]
  exact Finset.card_image_of_injective _ (longCodePaperGaussianEquiv q R).injective

theorem longCodePaperCoordinateTailBasisFiniteSumC_eq_sum_headSupportGaussianMonomial_mul_blocks
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateTailBasisFiniteSumC
        (q := q) (R := R) s k c x z
      =
    Finset.sum
      (s.image (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        longCodePaperCoordinateHeadSupportGaussianMonomial
            (q := q) (R := R) S
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k c S x) := by
  let f : LongCodePoint q R → Finset (longCodePaperGaussianIndex q R) :=
    fun β => longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
  let tailz : Fin (longCodePaperGaussianDim q R) → ℝ :=
    longCodePaperGaussianTail (q := q) (R := R) k z
  unfold longCodePaperCoordinateTailBasisFiniteSumC
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := s.image f) (g := f)
    (fun β hβ => Finset.mem_image_of_mem f hβ)]
  refine Finset.sum_congr rfl ?_
  intro S hS
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockSumC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hβS : f β = S := (Finset.mem_filter.mp hβ).2
  rw [longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd]
  rw [longCodePaperCoordinateHeadGaussianMonomial_eq_of_headSupport_eq
    (q := q) (R := R) k.1 (β := β) hβS tailz]
  ring

theorem longCodePaperCoordinateTailBasisSumC_noisyCoeff_eq_sum_headSupportGaussianMonomial_mul_tailNoisyBlocks
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateTailBasisSumC
        (q := q) (R := R) d k
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
        x z
      =
    Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
        (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (((η ^ S.card : ℝ) : ℂ)) *
          longCodePaperCoordinateHeadSupportGaussianMonomial
            (q := q) (R := R) S
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by
  let s : Finset (LongCodePoint q R) :=
    longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d
  calc
    longCodePaperCoordinateTailBasisSumC
        (q := q) (R := R) d k
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
        x z
      =
    longCodePaperCoordinateTailBasisFiniteSumC
      (q := q) (R := R) s k
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
      x z := by
        simpa [s] using
          longCodePaperCoordinateTailBasisSumC_eq_finiteSumC_degreeSupport
            (q := q) (R := R) d k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            x z
    _ =
    Finset.sum
      (s.image (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        longCodePaperCoordinateHeadSupportGaussianMonomial
            (q := q) (R := R) S
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            S x) := by
        simpa [s] using
          longCodePaperCoordinateTailBasisFiniteSumC_eq_sum_headSupportGaussianMonomial_mul_blocks
            (q := q) (R := R) s k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            x z
    _ =
    Finset.sum
      (s.image (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (((η ^ S.card : ℝ) : ℂ)) *
          longCodePaperCoordinateHeadSupportGaussianMonomial
            (q := q) (R := R) S
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x) := by
        refine Finset.sum_congr rfl ?_
        intro S hS
        rw [longCodePaperCoordinateTailBasisHeadSupportBlockSumC_noisyCoeff_eq_headWeight_mul_tailNoisy
          (q := q) (R := R) η d k c S x]
        ring
    _ = _ := by rfl
