import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadSupportReduction
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.DegreeFilteredReduction

Specialization of the fixed-`x` head-support reduction to the actual downstream
degree-filtered tail-basis sum `longCodePaperCoordinateTailBasisSumC`.

For this degree-filtered object, Gaussian averaging of the squared norm gives an
explicit degree-filtered double sum grouped by equal head Gaussian support.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

def longCodePaperCoordinateTailDegreeSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) : Finset (LongCodePoint q R) :=
  Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β < d)

theorem longCodePaperCoordinateTailBasisSumC_eq_finiteSumC_degreeSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c x z
      =
    longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R)
      (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d) k c x z := by
  unfold longCodePaperCoordinateTailBasisSumC longCodePaperCoordinateTailDegreeSupport
  rw [show
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if longCodeDegree (q := q) β < d then
          c β *
            longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)
        else
          0)
      =
      longCodePaperCoordinateTailBasisFiniteSumC
        (q := q) (R := R)
        (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β < d))
        k c x z by
        rw [longCodePaperCoordinateTailBasisFiniteSumC, Finset.sum_filter]]

theorem gaussianMeanC_normSq_longCodePaperCoordinateTailBasisSumC_eq_headSupportDoubleSum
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
      (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
      (fun β =>
        Finset.sum
          (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
          (fun β' =>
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
                  0))) := by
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
              0))) := by
        exact
          gaussianMeanC_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_headSupportDoubleSum
            (q := q) (R := R) s k c x
    _ =
    Finset.sum
      (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
      (fun β =>
        Finset.sum
          (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d)
          (fun β' =>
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
                  0))) := by
        simp [s]

end

end UniqueGames.ConstantRegime
