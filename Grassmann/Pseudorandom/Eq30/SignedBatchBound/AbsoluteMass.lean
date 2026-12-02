import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.Diagonal.SignedBatch

/-!
# The first equation-(30) triangle inequality

After the exact static-batch and eleven-role reindex, the paper takes one
absolute value around each four-coefficient amplitude.  The retained fourth
static frequency stays signed inside that amplitude.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The paper's nonnegative coefficient mass immediately after the first
triangle inequality in equation (30).  In particular, the absolute value is
outside `signedPaperFrequencyAmplitude`, not inside its fourth-static sum. -/
noncomputable def MainTheorem.Eq30.absoluteBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              |MainTheorem.Eq30.signedPaperFrequencyAmplitude
                data hnormal B F rows
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ)
                paper|)))))

/-- The exact signed batch diagonal is bounded by the paper's first
coefficient-level absolute mass. -/
theorem MainTheorem.Eq30.abs_signedBatchDiagonal_le_absoluteBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    |MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows| ≤
      MainTheorem.Eq30.absoluteBatchMass data hnormal B F rows := by
  classical
  unfold MainTheorem.Eq30.signedBatchDiagonal
    MainTheorem.Eq30.absoluteBatchMass
  refine (Probability.abs_avg_le_avg_abs _).trans (Probability.avg_le_avg fun outer => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun gammaBarValues => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun psiValues => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun deltaP => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun deltaQ => ?_)
  exact Finset.abs_sum_le_sum_abs (G := ℝ) _ _

end Grassmann.Pseudorandom
