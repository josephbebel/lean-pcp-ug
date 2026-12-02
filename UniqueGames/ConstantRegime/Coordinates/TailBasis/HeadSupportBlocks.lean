import UniqueGames.ConstantRegime.Coordinates.TailBasis.DegreeFilteredReduction
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadSupportBlocks

Group the paper-coordinate tail basis by head Gaussian support.

The fixed-`x` Gaussian elimination step already shows that only equal-head-support
cross terms survive.  This file packages that surviving quantity as an explicit sum
of squared norms of discrete block sums, one block for each head support.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

def longCodePaperCoordinateTailBasisHeadSupportBlockSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R))
    (x : LongCodePoint q (R + 1)) : ℂ :=
  Finset.sum
    (s.filter
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S))
    (fun β =>
      c β *
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x))

lemma sum_image_indicator_eq_ite
    {α σ γ : Type*}
    [DecidableEq α] [DecidableEq σ]
    [AddCommMonoid γ]
    (s : Finset α)
    (f : α → σ)
    {a a' : α}
    (ha : a ∈ s)
    (z : γ) :
    Finset.sum (s.image f) (fun t => if f a = t ∧ f a' = t then z else 0)
      =
    if f a = f a' then z else 0 := by
  by_cases hEq : f a = f a'
  · rw [ite_eq_left hEq]
    have hmem : f a ∈ s.image f := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    refine ((Finset.sum_eq_single_of_mem
      (s := s.image f)
      (a := f a)
      (f := fun t => if f a = t ∧ f a' = t then z else 0)
      hmem ?_)).trans ?_
    intro t ht ht_ne
    have hne : f a ≠ t := by
      intro hat
      exact ht_ne hat.symm
    simp [hne]
    simp [hEq]
  · rw [ite_eq_right hEq]
    refine Finset.sum_eq_zero ?_
    intro t ht
    by_cases hat : f a = t
    · have hnat : ¬ f a' = t := by
        intro ha't
        apply hEq
        exact hat.trans ha't.symm
      simp [hat, hnat]
    · simp [hat]

theorem sum_headSupportDoubleSum_eq_sum_normSq_blocks
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Finset.sum s (fun β =>
      Finset.sum s (fun β' =>
        conj (c β) * c β' *
          (if longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β'
                =
                longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
            then
              longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β'
                  (longCodePointTail (q := q) k x) *
                conj
                  (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
                    (longCodePointTail (q := q) k x))
            else
              0)))
      =
    Finset.sum
      (s.image (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k c S x) : ℂ)) := by
  let f : LongCodePoint q R → Finset (longCodePaperGaussianIndex q R) :=
    fun β => longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
  let d : LongCodePoint q R → ℂ := fun β =>
    longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
      (longCodePointTail (q := q) k x)
  let w : LongCodePoint q R → LongCodePoint q R → ℂ := fun β β' =>
    conj (c β) * c β' * (d β' * conj (d β))
  let blocks : Finset (Finset (longCodePaperGaussianIndex q R)) :=
    s.image f
  have hnorm :
      ∀ S,
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k c S x) : ℂ)
          =
        Finset.sum (s.filter (fun β => f β = S)) (fun β =>
          Finset.sum (s.filter (fun β' => f β' = S)) (fun β' => w β β')) := by
    intro S
    unfold longCodePaperCoordinateTailBasisHeadSupportBlockSumC
    dsimp [f, d, w]
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    rw [map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro β' hβ'
    ring_nf
  have hblocks_expand :
      Finset.sum blocks (fun S =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k c S x) : ℂ))
        =
      Finset.sum blocks (fun S =>
        Finset.sum s (fun β =>
          Finset.sum s (fun β' => if f β = S ∧ f β' = S then w β β' else 0))) := by
    refine Finset.sum_congr rfl ?_
    intro S hS
    rw [hnorm S, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    rw [Finset.sum_filter]
    by_cases hβS : f β = S
    · simp [hβS]
    · simp [hβS]
  have hblocks_reorder :
      Finset.sum blocks (fun S =>
        Finset.sum s (fun β =>
          Finset.sum s (fun β' => if f β = S ∧ f β' = S then w β β' else 0)))
        =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          Finset.sum blocks (fun S => if f β = S ∧ f β' = S then w β β' else 0))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    rw [Finset.sum_comm]
  calc
    Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          conj (c β) * c β' *
            (if longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β'
                  =
                  longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
              then
                longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β'
                    (longCodePointTail (q := q) k x) *
                  conj
                    (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
                      (longCodePointTail (q := q) k x))
              else
                0)))
      =
    Finset.sum s (fun β =>
      Finset.sum s (fun β' =>
        if f β = f β' then w β β' else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        refine Finset.sum_congr rfl ?_
        intro β' hβ'
        by_cases hEq : f β = f β'
        · have hEq' : f β' = f β := hEq.symm
          rw [ite_eq_left hEq', ite_eq_left hEq]
        · have hEq' : ¬ f β' = f β := by
            intro h
            exact hEq h.symm
          rw [ite_eq_right hEq', ite_eq_right hEq]
          simp
    _ =
    Finset.sum s (fun β =>
      Finset.sum s (fun β' =>
        Finset.sum blocks (fun S => if f β = S ∧ f β' = S then w β β' else 0))) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        refine Finset.sum_congr rfl ?_
        intro β' hβ'
        rw [show blocks = s.image f by rfl]
        rw [sum_image_indicator_eq_ite (s := s) (f := f) hβ (w β β')]
    _ =
    Finset.sum blocks (fun S =>
      (Complex.normSq
        (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
          (q := q) (R := R) s k c S x) : ℂ)) := by
        rw [← hblocks_reorder, ← hblocks_expand]

theorem gaussianMeanC_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_sum_normSq_blocks
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z) : ℂ))
      =
    Finset.sum
      (s.image (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k c S x) : ℂ)) := by
  rw [gaussianMeanC_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_headSupportDoubleSum]
  exact sum_headSupportDoubleSum_eq_sum_normSq_blocks (q := q) (R := R) s k c x

theorem gaussianMeanC_normSq_longCodePaperCoordinateTailBasisSumC_eq_sum_normSq_blocks
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c x z) : ℂ))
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
            k c S x) : ℂ)) := by
  let s : Finset (LongCodePoint q R) :=
    longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d
  calc
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          (Complex.normSq
            (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c x z) : ℂ))
      =
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z) : ℂ)) := by
        apply gaussianMeanC_eq_of_pointwise
        intro z
        simp [s, longCodePaperCoordinateTailBasisSumC_eq_finiteSumC_degreeSupport]
    _ =
    Finset.sum
      (s.image (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k c S x) : ℂ)) := by
        exact
          gaussianMeanC_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_sum_normSq_blocks
            (q := q) (R := R) s k c x
    _ =
    Finset.sum
      ((longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d).image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
      (fun S =>
        (Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R)
            (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
            k c S x) : ℂ)) := by
        simp [s]

end

end UniqueGames.ConstantRegime
