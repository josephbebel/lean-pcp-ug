import UniqueGames.ConstantRegime.Coordinates.TailBasis.Parseval
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadSupportReduction

Fixed-`x` Gaussian reduction for the paper-coordinate tail basis.

For a mixed tail-basis sum, averaging over the Gaussian variables kills exactly the cross terms
whose head Gaussian supports disagree.  What survives is an explicit grouped discrete double sum.

After the Gaussian average, the squared-norm expression is a discrete double sum on the tail
characters, grouped by equal head support.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

theorem gaussianMeanC_longCodePaperCoordinateTailBasisC_mul_conj_eq_headSupport_ite
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R)
    (x : LongCodePoint q R) :
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
          conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z))
      =
    if longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β'
        =
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
      then
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
          conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
      else
        0 := by
  let Sβ' := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β'
  let Sβ := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
  let c :=
    longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
      conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
  have hpoint :
      ∀ z,
        longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
          conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z)
        =
        c *
          (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
            conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z)) := by
    intro z
    rw [longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd,
      longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd]
    simp [c]
    ring
  calc
    gaussianMeanC (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
            conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z))
      =
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        c *
          (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
            conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z))) := by
        apply gaussianMeanC_eq_of_pointwise
        exact hpoint
    _ =
    c * gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
          conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z)) := by
        rw [gaussianMeanC_const_mul]
    _ =
    c *
      (if Sβ' = Sβ then 1 else 0) := by
        simp [Sβ', Sβ,
          gaussianMeanC_longCodePaperCoordinateHeadGaussianMonomial_mul_conj_eq_ite]
    _ =
    if Sβ' = Sβ then
      longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
        conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
    else
      0 := by
        by_cases hS : Sβ' = Sβ <;> simp [c, hS]

theorem gaussianMeanC_longCodePaperCoordinateTailBasisLift_mul_conj_eq_headSupport_ite
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β β' : LongCodePoint q R)
    (x : LongCodePoint q (R + 1)) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x)
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          conj
            (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)))
      =
    if longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β'
        =
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
      then
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x) *
          conj
            (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x))
      else
        0 := by
  calc
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z) *
            conj
              (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
                (longCodePointTail (q := q) k x)
                (longCodePaperGaussianTail (q := q) (R := R) k z)))
      =
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x) z *
          conj
            (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) z)) := by
        exact gaussianMeanC_longCodePaperCoordinateTailBasisLift_mul_conj_eq
          (q := q) (R := R) k β β' x
    _ =
    if longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β'
          =
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
      then
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x) *
          conj
            (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x))
      else
        0 := by
        exact gaussianMeanC_longCodePaperCoordinateTailBasisC_mul_conj_eq_headSupport_ite
          (q := q) (R := R) k.1 β β' (longCodePointTail (q := q) k x)

theorem gaussianMeanC_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_headSupportDoubleSum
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
  let B : LongCodePoint q R →
      (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) → ℂ :=
    fun β z =>
      longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x)
        (longCodePaperGaussianTail (q := q) (R := R) k z)
  calc
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          (Complex.normSq
            (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z) : ℂ))
      =
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        (Complex.normSq
          (Finset.sum s (fun β => c β * B β z)) : ℂ)) := by
        apply gaussianMeanC_eq_of_pointwise
        intro z
        simp [longCodePaperCoordinateTailBasisFiniteSumC, B]
    _ =
    Finset.sum s (fun β =>
      Finset.sum s (fun β' =>
        conj (c β) * c β' *
          gaussianMeanC (longCodePaperGaussianDim q (R + 1))
            (fun z => B β' z * conj (B β z)))) := by
        have hpoint :
            ∀ z,
              (Complex.normSq (Finset.sum s (fun β => c β * B β z)) : ℂ)
                =
              Finset.sum s (fun β =>
                Finset.sum s (fun β' =>
                  conj (c β) * c β' * (B β' z * conj (B β z)))) := by
          intro z
          rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro β hβ
          rw [map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro β' hβ'
          ring_nf
        rw [gaussianMeanC_eq_of_pointwise hpoint]
        unfold gaussianMeanC
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl ?_
          intro β hβ
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro β' hβ'
            simpa [mul_assoc] using
              (MeasureTheory.integral_const_mul
                (r := conj (c β) * c β')
                (f := fun z => B β' z * conj (B β z)))
          · intro β' hβ'
            exact
              (integrable_longCodePaperCoordinateTailBasisLift_mul_conj
                (q := q) (R := R) k β β' x).const_mul
                (conj (c β) * c β')
        · intro β hβ
          refine MeasureTheory.integrable_finsetSum _ ?_
          intro β' hβ'
          exact
            (integrable_longCodePaperCoordinateTailBasisLift_mul_conj
              (q := q) (R := R) k β β' x).const_mul
              (conj (c β) * c β')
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
        refine Finset.sum_congr rfl ?_
        intro β hβ
        refine Finset.sum_congr rfl ?_
        intro β' hβ'
        congr 1
        simpa [B] using
          gaussianMeanC_longCodePaperCoordinateTailBasisLift_mul_conj_eq_headSupport_ite
            (q := q) (R := R) k β β' x

end

end UniqueGames.ConstantRegime
