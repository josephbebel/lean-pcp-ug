import Probability.Average.Basic
import Probability.Average.Fubini
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.Step1JointRDiagonal

/-!
# The complete Step-1 common-R diagonal aggregate

This leaf reindexes the full static carrier and applies the fixed-summand
common-R theorem without taking an absolute value or removing any paper role.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

namespace MainTheorem.Eq30

local instance step1JointRDiagonalAggregateDecidableEq
    {K R : Type*} [DecidableEq K] [DecidableEq R] :
    DecidableEq (K ⊕ R) :=
  instDecidableEqSum

/-- The complete aggregate after the M4 fold and common-R diagonal. -/
noncomputable def step1JointRDiagonalAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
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
  Probability.avg (fun outerRest : step1KernelOuterRest data V =>
    Probability.avg (fun g : Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V =>
      Probability.avg (fun gammaBarValues : StaticGammaBar data V =>
        Probability.avg (fun psiValues : StaticPsi data V =>
          Probability.avg (fun deltaP : StaticDelta data V =>
            Probability.avg (fun deltaQ : StaticDelta data V =>
              ∑ paper : Eq29.PaperFrequency.Product V
                  data.source.sharedA2.n1 data.source.sharedA2.n2
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.sharedA2.n5 data.source.sharedA2.n6
                  data.source.a7Rank data.source.a7ComplementCount
                  data.source.delta1Count,
                ∑ fourthStatic : Basis26.FourthRow.StaticIndex
                    data.source.sharedA2 data.source.finePartition → V,
                  step1JointRDiagonalProduct data hnormal B F rows
                    g outerRest gammaBarValues psiValues deltaP deltaQ
                    paper fourthStatic))))))

/-- Reindexing the outer carrier and applying the fixed-summand theorem gives
the complete signed joint-R diagonal aggregate. -/
theorem step1KernelRefinedPaperAggregate_eq_jointRDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr₁ : data.paperRRowsMap (rows 0) =
      LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data))
    (hr₂ : data.paperRRowsMap (rows 1) =
      LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data))
    (hr₃ : data.paperRRowsMap (rows 2) =
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data)) :
    step1KernelRefinedPaperAggregate data hnormal B F rows =
      step1JointRDiagonalAggregate data hnormal B F rows := by
  classical
  unfold step1KernelRefinedPaperAggregate
    step1KernelRefinedPaperFrequencyAmplitude
    step1JointRDiagonalAggregate
  let body (outer : StaticOuter data V) :=
    Probability.avg (fun gammaBarValues : StaticGammaBar data V =>
      Probability.avg (fun psiValues : StaticPsi data V =>
        Probability.avg (fun deltaP : StaticDelta data V =>
          Probability.avg (fun deltaQ : StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              ∑ fourthStatic : Basis26.FourthRow.StaticIndex
                  data.source.sharedA2 data.source.finePartition → V,
                step1KernelRefinedPaperCoefficientProduct
                  data hnormal B F rows
                    (staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)
                    paper fourthStatic))))
  change Probability.avg body = _
  have houter :
      Probability.avg body =
        Probability.avg (fun pair :
            HVertex (step1KernelBackgroundIndex data) V ×
              step1KernelOuterRest data V =>
          body ((step1KernelOuterEquiv data).symm pair)) := by
    simpa using avg_comp_equiv (step1KernelOuterEquiv data)
      (fun pair : HVertex (step1KernelBackgroundIndex data) V ×
          step1KernelOuterRest data V =>
        body ((step1KernelOuterEquiv data).symm pair))
  rw [houter]
  refine (Probability.avg_prod_eq_avg_avg
    (fun background : HVertex (step1KernelBackgroundIndex data) V =>
      fun outerRest : step1KernelOuterRest data V =>
        body ((step1KernelOuterEquiv data).symm
          (background, outerRest)))).trans ?_
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext outerRest
  have hbackground :
      Probability.avg (fun background : HVertex (step1KernelBackgroundIndex data) V =>
        body ((step1KernelOuterEquiv data).symm
          (background, outerRest))) =
        Probability.avg (fun pair :
            (Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V) ×
              (data.RRowsIndex → V) =>
          body ((step1KernelOuterEquiv data).symm
            (Sum.elim pair.1 pair.2, outerRest))) := by
    exact (avg_comp_equiv
      (Equiv.sumArrowEquivProdArrow
        (Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
        data.RRowsIndex V).symm
      (fun background : HVertex (step1KernelBackgroundIndex data) V =>
        body ((step1KernelOuterEquiv data).symm
          (background, outerRest)))).symm
  rw [hbackground]
  refine (Probability.avg_prod_eq_avg_avg
    (fun g : Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V =>
      fun r : data.RRowsIndex → V =>
        body ((step1KernelOuterEquiv data).symm
          (Sum.elim g r, outerRest)))).trans ?_
  unfold body
  apply congrArg Probability.avg
  funext g
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext gammaBarValues
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext psiValues
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext deltaP
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext deltaQ
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro paper _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro fourthStatic _
  exact avg_r_step1KernelRefinedPaperCoefficientProduct_eq_jointRDiagonal
    data hnormal B hB F rows hr₁ hr₂ hr₃ g outerRest gammaBarValues
      psiValues deltaP deltaQ paper fourthStatic

end MainTheorem.Eq30

end Grassmann.Pseudorandom
