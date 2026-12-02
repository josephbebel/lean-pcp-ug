import UniqueGames.ConstantRegime.RealChain.Basis.SumCore
import Gaussian.Measure.MeanComplex
import ForMathlib.Analysis.Complex.ConjAbsCompat

/-!
# Parseval for mixed discrete and Gaussian basis sums

Every finite linear combination of mixed basis functions has squared norm
equal to the sum of its squared coefficients at each stage of the replacement chain.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

theorem avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : ℕ) (hk : k ≤ R)
    (c : LongCodePoint q R → ℂ) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)))
      =
    Finset.sum s (fun β => Complex.normSq (c β)) := by
  have hcomplex :
      avgC (fun x : LongCodePoint q R =>
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            (Complex.normSq
              (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) : ℂ)))
        =
      ↑(Finset.sum s (fun β => Complex.normSq (c β))) := by
    let B : LongCodePoint q R → LongCodePoint q R →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ :=
      fun x β y => longCodePaperRealChainBasisC (q := q) (R := R) k β x y
    have hnorm :
        avgC (fun x : LongCodePoint q R =>
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (Complex.normSq
                (Finset.sum s (fun β => c β * B x β y)) : ℂ)))
          =
        Finset.sum s (fun β =>
          Finset.sum s (fun β' =>
            Complex.conj (c β) * c β' *
              avgC (fun x : LongCodePoint q R =>
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y => B x β' y * Complex.conj (B x β y))))) := by
      have hexpand :
          ∀ x : LongCodePoint q R,
            gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y =>
                (Complex.normSq
                  (Finset.sum s (fun β => c β * B x β y)) : ℂ))
              =
            Finset.sum s (fun β =>
              Finset.sum s (fun β' =>
                Complex.conj (c β) * c β' *
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y => B x β' y * Complex.conj (B x β y)))) := by
        intro x
        have hpoint :
            ∀ y,
              (Complex.normSq
                (Finset.sum s (fun β => c β * B x β y)) : ℂ)
                =
              Finset.sum s (fun β =>
                Finset.sum s (fun β' =>
                  Complex.conj (c β) * c β' *
                    (B x β' y * Complex.conj (B x β y)))) := by
          intro y
          rw [Complex.normSq_eq_conj_mul_self]
          rw [map_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro β hβ
          rw [map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro β' hβ'
          ring_nf
        rw [Gaussian.gaussianMeanC_eq_of_pointwise hpoint]
        unfold Gaussian.gaussianMeanC
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl ?_
          intro β hβ
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro β' hβ'
            simpa [mul_assoc] using
              (MeasureTheory.integral_const_mul
                (μ := Measure.pi fun x => gaussianReal 0 1)
                (r := Complex.conj (c β) * c β')
                (f := fun y => B x β' y * Complex.conj (B x β y)))
          · intro β' hβ'
            simpa [B, Gaussian.gaussianPi] using
              (integrable_longCodePaperRealChainBasisC_mul_conj
                (q := q) (R := R) k β' β x).const_mul (Complex.conj (c β) * c β')
        · intro β hβ
          refine MeasureTheory.integrable_finsetSum _ ?_
          intro β' hβ'
          simpa [B, Gaussian.gaussianPi] using
            (integrable_longCodePaperRealChainBasisC_mul_conj
              (q := q) (R := R) k β' β x).const_mul (Complex.conj (c β) * c β')
      calc
        avgC (fun x : LongCodePoint q R =>
            gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y =>
                (Complex.normSq
                  (Finset.sum s (fun β => c β * B x β y)) : ℂ)))
          =
        avgC (fun x : LongCodePoint q R =>
          Finset.sum s (fun β =>
            Finset.sum s (fun β' =>
              Complex.conj (c β) * c β' *
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y => B x β' y * Complex.conj (B x β y))))) := by
          exact Gaussian.avgC_eq_of_const hexpand
        _ =
        Finset.sum s (fun β =>
          Finset.sum s (fun β' =>
            Complex.conj (c β) * c β' *
              avgC (fun x : LongCodePoint q R =>
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y => B x β' y * Complex.conj (B x β y))))) := by
          unfold Gaussian.avgC
          rw [Finset.sum_comm
            (s := (Finset.univ : Finset (LongCodePoint q R)))
            (t := s)
            (f := fun x β =>
              Finset.sum s (fun β' =>
                Complex.conj (c β) * c β' *
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y => B x β' y * Complex.conj (B x β y))))]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro β hβ
          rw [Finset.sum_comm
            (s := (Finset.univ : Finset (LongCodePoint q R)))
            (t := s)
            (f := fun x β' =>
              Complex.conj (c β) * c β' *
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y => B x β' y * Complex.conj (B x β y)))]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro β' hβ'
          rw [div_eq_mul_inv, ← Finset.mul_sum]
          ring
    calc
      avgC (fun x : LongCodePoint q R =>
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (Complex.normSq
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) : ℂ)))
        =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          Complex.conj (c β) * c β' *
            avgC (fun x : LongCodePoint q R =>
              gaussianMeanC (longCodePaperRealGaussianDim q R)
                (fun y => B x β' y * Complex.conj (B x β y))))) := by
        exact hnorm
      _ =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          Complex.conj (c β) * c β' * (if β' = β then 1 else 0))) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        refine Finset.sum_congr rfl ?_
        intro β' hβ'
        apply congrArg (fun z : ℂ => Complex.conj (c β) * c β' * z)
        exact
          (avg_gaussianMean_longCodePaperRealChainBasisC_mul_conj_eq_ite
            (q := q) (R := R) k hk β' β)
      _ =
      Finset.sum s (fun β => ((Complex.normSq (c β) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hinner :
            Finset.sum s (fun β' =>
              Complex.conj (c β) * c β' * (if β' = β then 1 else 0))
              =
            ((Complex.normSq (c β) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single β]
          · simp [Complex.normSq_eq_conj_mul_self]
          · intro β' hβ' hne
            simp [hne]
          · intro hnot
            exact (hnot hβ).elim
        simpa using hinner
      _ = ↑(Finset.sum s (fun β => Complex.normSq (c β))) := by simp
  have havg :
      avgC (fun x : LongCodePoint q R =>
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            (Complex.normSq
              (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) : ℂ)))
        =
      ((Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Complex.normSq
              (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y))) : ℝ) : ℂ) := by
    calc
      avgC (fun x : LongCodePoint q R =>
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (Complex.normSq
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) : ℂ)))
          =
        avgC (fun x : LongCodePoint q R =>
          (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.normSq
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)) : ℂ)) := by
          apply Gaussian.avgC_eq_of_const
          intro x
          rw [Gaussian.gaussianMeanC_ofReal]
      _ = ((Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.normSq
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y))) : ℝ) : ℂ) := by
          simp [Gaussian.avgC, Probability.avg, div_eq_mul_inv, mul_comm]
  apply Complex.ofReal_injective
  exact havg.symm.trans hcomplex

end

end UniqueGames.ConstantRegime
