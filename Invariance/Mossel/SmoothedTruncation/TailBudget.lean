import Invariance.Mossel.Multilinear.LowHighDegree
import Invariance.Mossel.TensorPrefix.Reindex
import Invariance.Mossel.SmoothedTruncation.TailAssembly

/-!
# High-degree coefficient tails and the tail error terms

This file bounds the tail error terms of Mossel's Theorem 4.2 (`truncSecondMomentTailBudget` and
`truncProdSecondMomentTailBudget`, defined in `Invariance.Mossel.SmoothedTruncation.TailAssembly`)
by the high-degree variance of a multilinear coefficient model. The main point is Parseval: when
the degree-`> d` part of a model is evaluated on an orthonormal ensemble over a product space, its
second moment equals the high-degree variance `∑_{|σ| > d} c_σ²`.

## Main results

* `VectorMultilinearCoefficientModel.truncProdTailBudget_tensorPrefixEval_highDegreePart_le`:
  the `truncProd` tail term is at most `k · √Var_{>d}`.
* `truncSecondMomentTailBudget_tensorPrefixEval_low_high_le_of_lowSecondMoment`:
  if each low-degree coordinate has second moment at most `1`, the `trunc` tail term is at most
  `k · (√Var_{>d} + Var_{>d})`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

theorem meanCoeff_highDegreePart_eq_zero
    (Q : MultilinearCoefficientModel (n + 1) m) (d : ℕ) :
    (Q.highDegreePart d).meanCoeff = 0 := by
  simp [meanCoeff, highDegreePart, Q.degree_zeroMultiIndex]

theorem secondMomentCoeff_highDegreePart_eq_highDegreeVariance
    (Q : MultilinearCoefficientModel (n + 1) m) (d : ℕ) :
    (Q.highDegreePart d).secondMomentCoeff = Q.highDegreeVariance d := by
  rw [(Q.highDegreePart d).secondMomentCoeff_eq_meanCoeff_sq_add_variance]
  rw [meanCoeff_highDegreePart_eq_zero]
  rw [variance_highDegreePart_eq]
  norm_num

theorem secondMoment_tensorPrefixEval_highDegreePart_eq_highDegreeVariance
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        ((Q.highDegreePart d).tensorPrefixEval P E)
      = Q.highDegreeVariance d := by
  rw [secondMoment_tensorPrefixEval_eq_secondMomentCoeff]
  exact Q.secondMomentCoeff_highDegreePart_eq_highDegreeVariance d

theorem secondMoment_tensorPrefixEval_highDegreePart_le_highDegreeVariance
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        ((Q.highDegreePart d).tensorPrefixEval P E)
      ≤ Q.highDegreeVariance d := by
  rw [secondMoment_tensorPrefixEval_highDegreePart_eq_highDegreeVariance]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/--
Evaluation of a `k`-vector of multilinear coefficient models on the product of the orthonormal
ensembles `E 0, …, E n` (coordinate `i` drawn from `P i`): coordinate `j` is the evaluation of
`Q.coord j`.
-/
def tensorPrefixEval
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    NonemptyTensorPowerType Ω n → Fin k → ℝ :=
  fun x j => (Q.coord j).tensorPrefixEval P E x

theorem tensorPrefixEval_coord
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (x : NonemptyTensorPowerType Ω n) (j : Fin k) :
    Q.tensorPrefixEval P E x j = (Q.coord j).tensorPrefixEval P E x := rfl

theorem coord_highDegreeVariance_le_highDegreeVariance
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (d : ℕ) (j : Fin k) :
    (Q.coord j).highDegreeVariance d ≤ Q.highDegreeVariance d := by
  unfold highDegreeVariance
  exact Finset.single_le_sum
    (fun j' _hj' => (Q.coord j').highDegreeVariance_nonneg d)
    (Finset.mem_univ j)

theorem secondMoment_tensorPrefixEval_highDegreePart_coord_eq_highDegreeVariance
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (fun x : NonemptyTensorPowerType Ω n =>
          (Q.highDegreePart d).tensorPrefixEval P E x j)
      = (Q.coord j).highDegreeVariance d := by
  change (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
      (((Q.coord j).highDegreePart d).tensorPrefixEval P E)
    = (Q.coord j).highDegreeVariance d
  exact
    (Q.coord j).secondMoment_tensorPrefixEval_highDegreePart_eq_highDegreeVariance
      P E d

theorem secondMoment_tensorPrefixEval_highDegreePart_coord_le_highDegreeVariance
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (fun x : NonemptyTensorPowerType Ω n =>
          (Q.highDegreePart d).tensorPrefixEval P E x j)
      ≤ Q.highDegreeVariance d := by
  rw [secondMoment_tensorPrefixEval_highDegreePart_coord_eq_highDegreeVariance]
  exact Q.coord_highDegreeVariance_le_highDegreeVariance d j

theorem truncProdTailBudget_tensorPrefixEval_highDegreePart_eq
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) :
    FiniteProbabilityMass.truncProdSecondMomentTailBudget
        (FiniteProbabilityMass.tensorPrefixMass P n)
        ((Q.highDegreePart d).tensorPrefixEval P E)
      =
    ∑ j : Fin k, Real.sqrt ((Q.coord j).highDegreeVariance d) := by
  unfold FiniteProbabilityMass.truncProdSecondMomentTailBudget
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [secondMoment_tensorPrefixEval_highDegreePart_coord_eq_highDegreeVariance]

/-- The `truncProd` tail term of the evaluated degree-`> d` part is at most `k · √Var_{>d}(Q)`. -/
theorem truncProdTailBudget_tensorPrefixEval_highDegreePart_le
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) :
    FiniteProbabilityMass.truncProdSecondMomentTailBudget
        (FiniteProbabilityMass.tensorPrefixMass P n)
        ((Q.highDegreePart d).tensorPrefixEval P E)
      ≤
    (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := by
  rw [truncProdTailBudget_tensorPrefixEval_highDegreePart_eq]
  calc
    (∑ j : Fin k, Real.sqrt ((Q.coord j).highDegreeVariance d))
        ≤ ∑ _j : Fin k, Real.sqrt (Q.highDegreeVariance d) := by
          exact Finset.sum_le_sum fun j _hj =>
            Real.sqrt_le_sqrt (Q.coord_highDegreeVariance_le_highDegreeVariance d j)
    _ = (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem truncSecondMomentTailBudget_tensorPrefixEval_low_high_eq
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) :
    FiniteProbabilityMass.truncSecondMomentTailBudget
        (FiniteProbabilityMass.tensorPrefixMass P n)
        ((Q.lowDegreePart d).tensorPrefixEval P E)
        ((Q.highDegreePart d).tensorPrefixEval P E)
      =
    ∑ j : Fin k,
      (Real.sqrt
            ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
              (fun x : NonemptyTensorPowerType Ω n =>
                (Q.lowDegreePart d).tensorPrefixEval P E x j)) *
          Real.sqrt ((Q.coord j).highDegreeVariance d) +
        (Q.coord j).highDegreeVariance d) := by
  unfold FiniteProbabilityMass.truncSecondMomentTailBudget
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [secondMoment_tensorPrefixEval_highDegreePart_coord_eq_highDegreeVariance]

/--
If every coordinate of the evaluated degree-`≤ d` part has second moment at most `1`, the `trunc`
tail term of the split `low + high` is at most `k · (√Var_{>d}(Q) + Var_{>d}(Q))`.
-/
theorem truncSecondMomentTailBudget_tensorPrefixEval_low_high_le_of_lowSecondMoment
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ)
    (hlow : ∀ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
          (fun x : NonemptyTensorPowerType Ω n =>
            (Q.lowDegreePart d).tensorPrefixEval P E x j)
        ≤ 1) :
    FiniteProbabilityMass.truncSecondMomentTailBudget
        (FiniteProbabilityMass.tensorPrefixMass P n)
        ((Q.lowDegreePart d).tensorPrefixEval P E)
        ((Q.highDegreePart d).tensorPrefixEval P E)
      ≤
    (k : ℝ) *
      (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
  rw [truncSecondMomentTailBudget_tensorPrefixEval_low_high_eq]
  calc
    (∑ j : Fin k,
      (Real.sqrt
            ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
              (fun x : NonemptyTensorPowerType Ω n =>
                (Q.lowDegreePart d).tensorPrefixEval P E x j)) *
          Real.sqrt ((Q.coord j).highDegreeVariance d) +
        (Q.coord j).highDegreeVariance d))
        ≤
      ∑ j : Fin k,
        (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
        exact Finset.sum_le_sum fun j _hj => by
          have hlow_sqrt :
              Real.sqrt
                  ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
                    (fun x : NonemptyTensorPowerType Ω n =>
                      (Q.lowDegreePart d).tensorPrefixEval P E x j))
                ≤ 1 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (hlow j)
          have htail_sqrt :
              Real.sqrt ((Q.coord j).highDegreeVariance d)
                ≤ Real.sqrt (Q.highDegreeVariance d) :=
            Real.sqrt_le_sqrt
              (Q.coord_highDegreeVariance_le_highDegreeVariance d j)
          have htail :
              (Q.coord j).highDegreeVariance d ≤ Q.highDegreeVariance d :=
            Q.coord_highDegreeVariance_le_highDegreeVariance d j
          have hsqrt_nonneg :
              0 ≤ Real.sqrt ((Q.coord j).highDegreeVariance d) :=
            Real.sqrt_nonneg _
          calc
            Real.sqrt
                  ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
                    (fun x : NonemptyTensorPowerType Ω n =>
                      (Q.lowDegreePart d).tensorPrefixEval P E x j)) *
                Real.sqrt ((Q.coord j).highDegreeVariance d) +
              (Q.coord j).highDegreeVariance d
                ≤ 1 * Real.sqrt ((Q.coord j).highDegreeVariance d) +
                    (Q.coord j).highDegreeVariance d := by
                  nlinarith [mul_le_mul_of_nonneg_right hlow_sqrt hsqrt_nonneg]
            _ ≤ 1 * Real.sqrt (Q.highDegreeVariance d) +
                Q.highDegreeVariance d := by
                  nlinarith [htail_sqrt, htail]
            _ = Real.sqrt (Q.highDegreeVariance d) +
                Q.highDegreeVariance d := by
                  ring
    _ = (k : ℝ) *
        (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
