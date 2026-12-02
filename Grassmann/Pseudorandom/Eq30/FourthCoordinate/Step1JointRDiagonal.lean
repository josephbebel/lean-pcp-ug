import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.FourthKernelFourwiseFold
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.Step1KernelCharacter

/-!
# The Step-1 common-R diagonal

This leaf combines the retained M4 fourwise fold with the genuine first-three
common-R partial Fourier diagonal.  It keeps the equation-(29) coefficient
product intact until the M4 kernel character and all three row factors share
the same physical R assignment.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

namespace MainTheorem.Eq30

local instance step1JointRDiagonalDecidableEq
    {K R : Type*} [DecidableEq K] [DecidableEq R] :
    DecidableEq (K ⊕ R) :=
  instDecidableEqSum

/-- One fixed outer-rest summand after the M4 fourwise fold and the complete
common-R diagonal. -/
noncomputable def step1JointRDiagonalProduct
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
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (outerRest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) : ℝ :=
  let staticZero := staticAssignmentOfBatches data V
    ((step1KernelOuterEquiv data).symm
      (Sum.elim g (0 : data.RRowsIndex → V), outerRest))
    gammaBarValues psiValues deltaP deltaQ
  let source := translatedSource data hnormal fourthStatic paper
  let target := data.source.completeFourthFrequency source
  hCharacter B
        (fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
            (Sum.inl staticCoordinate))
        staticZero *
      fourierCoeff B
        (fun quotientAssignment : HVertex
            (Basis26.FourthRow.CoefficientSplitIndex
              data.source.sharedA2 data.source.finePartition) V =>
          fourthQuotientFourwiseZoom data hnormal F
            (Sum.elim quotientAssignment g))
        target *
    (∑ r₃ : data.RRowsIndex → V,
      ∑ r₂ : data.RRowsIndex → V,
        ∑ r₁ : data.RRowsIndex → V,
          fourierCoeff B
                (restrictedPaperRowFactor data F
                  (step1PaperRows data rows 0)
                  (firstLiveRSourceMap data) staticZero)
                (Sum.elim source.1.1 r₁) *
              fourierCoeff B
                (restrictedPaperRowFactor data F
                  (step1PaperRows data rows 1)
                  (secondLiveRSourceMap data hnormal) staticZero)
                (Sum.elim source.1.2.1 r₂) *
            fourierCoeff B
              (restrictedPaperRowFactor data F
                (step1PaperRows data rows 2)
                (thirdLiveRSourceMap data hnormal) staticZero)
              (Sum.elim source.1.2.2.1 r₃) *
          (if ∀ i,
              r₁ i + r₂ i + r₃ i +
                dualFrequencyAction
                  (fourthKernelFixedRRowsSourceMap data hnormal) target i = 0
            then 1 else 0))

/-- Folding M4 and then averaging the common R background gives exactly the
joint first-three R-frequency diagonal for one genuine equation-(29)
summand. -/
theorem avg_r_step1KernelRefinedPaperCoefficientProduct_eq_jointRDiagonal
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
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (outerRest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun r : data.RRowsIndex → V =>
      step1KernelRefinedPaperCoefficientProduct data hnormal B F rows
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g r, outerRest))
          gammaBarValues psiValues deltaP deltaQ)
        paper fourthStatic) =
      step1JointRDiagonalProduct data hnormal B F rows g outerRest
        gammaBarValues psiValues deltaP deltaQ paper fourthStatic := by
  classical
  unfold step1KernelRefinedPaperCoefficientProduct
  dsimp only
  simp_rw [step1KernelRefinedFourthCoefficient_staticAssignment_eq_fourwiseSum]
  let staticZero := staticAssignmentOfBatches data V
    ((step1KernelOuterEquiv data).symm
      (Sum.elim g (0 : data.RRowsIndex → V), outerRest))
    gammaBarValues psiValues deltaP deltaQ
  let source := translatedSource data hnormal fourthStatic paper
  let target := data.source.completeFourthFrequency source
  let quotientCharacter := hCharacter B
    (fun staticCoordinate =>
      dualFrequencyAction data.step1FourthSemanticSourceMap target
        (Sum.inl staticCoordinate))
    staticZero
  let fourthPartial := fourierCoeff B
    (fun quotientAssignment : HVertex
        (Basis26.FourthRow.CoefficientSplitIndex
          data.source.sharedA2 data.source.finePartition) V =>
      fourthQuotientFourwiseZoom data hnormal F
        (Sum.elim quotientAssignment g))
    target
  have hstep₁ : data.paperRRowsMap (step1PaperRows data rows 0) =
      LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data) := by
    rw [data.paperRRowsMap_step1PaperRows]
    exact hr₁
  have hstep₂ : data.paperRRowsMap (step1PaperRows data rows 1) =
      LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data) := by
    rw [data.paperRRowsMap_step1PaperRows]
    exact hr₂
  have hstep₃ : data.paperRRowsMap (step1PaperRows data rows 2) =
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data) := by
    rw [data.paperRRowsMap_step1PaperRows]
    exact hr₃
  calc
    _ = Probability.avg (fun r : data.RRowsIndex → V =>
        quotientCharacter * fourthPartial *
          (fourierCoeff B
                (restrictedPaperRowFactor data F
                  (step1PaperRows data rows 0)
                  (Basis26.FirstRow.sourceMap data)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g r, outerRest))
                    gammaBarValues psiValues deltaP deltaQ))
                source.1.1 *
            fourierCoeff B
                (restrictedPaperRowFactor data F
                  (step1PaperRows data rows 1)
                  (Basis26.SecondRow.sourceMap data hnormal)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g r, outerRest))
                    gammaBarValues psiValues deltaP deltaQ))
                source.1.2.1 *
            fourierCoeff B
              (restrictedPaperRowFactor data F
                (step1PaperRows data rows 2)
                (Basis26.ThirdRow.sourceMap data hnormal)
                (staticAssignmentOfBatches data V
                  ((step1KernelOuterEquiv data).symm
                    (Sum.elim g r, outerRest))
                  gammaBarValues psiValues deltaP deltaQ))
              source.1.2.2.1 *
            hCharacter B
              (dualFrequencyAction
                (fourthKernelFixedRRowsSourceMap data hnormal) target) r)) := by
        apply Probability.avg_eq_of_const
        intro r
        rw [Equiv.apply_symm_apply]
        rw [sum_fourwise_fourthCoefficient_mul_kernelCharacter_eq_partial
          data hnormal B hB F target g r]
        rw [hCharacter_step1FourthQuotient_static_split_rRows
          data B target g r outerRest gammaBarValues psiValues deltaP deltaQ]
        dsimp only [quotientCharacter, fourthPartial, staticZero]
        ring
    _ = quotientCharacter * fourthPartial *
        Probability.avg (fun r : data.RRowsIndex → V =>
          fourierCoeff B
                (restrictedPaperRowFactor data F
                  (step1PaperRows data rows 0)
                  (Basis26.FirstRow.sourceMap data)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g r, outerRest))
                    gammaBarValues psiValues deltaP deltaQ))
                source.1.1 *
            fourierCoeff B
                (restrictedPaperRowFactor data F
                  (step1PaperRows data rows 1)
                  (Basis26.SecondRow.sourceMap data hnormal)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g r, outerRest))
                    gammaBarValues psiValues deltaP deltaQ))
                source.1.2.1 *
            fourierCoeff B
              (restrictedPaperRowFactor data F
                (step1PaperRows data rows 2)
                (Basis26.ThirdRow.sourceMap data hnormal)
                (staticAssignmentOfBatches data V
                  ((step1KernelOuterEquiv data).symm
                    (Sum.elim g r, outerRest))
                  gammaBarValues psiValues deltaP deltaQ))
              source.1.2.2.1 *
            hCharacter B
              (dualFrequencyAction
                (fourthKernelFixedRRowsSourceMap data hnormal) target) r) := by
        rw [Probability.avg_mul_left]
    _ = _ := by
      rw [avg_firstThreeRestrictedFactors_mul_rCharacter_eq_jointDiagonal
        data hnormal B hB F
        (step1PaperRows data rows 0)
        (step1PaperRows data rows 1)
        (step1PaperRows data rows 2)
        hstep₁ hstep₂ hstep₃ g outerRest gammaBarValues psiValues
        deltaP deltaQ source.1.1 source.1.2.1 source.1.2.2.1
        (dualFrequencyAction
          (fourthKernelFixedRRowsSourceMap data hnormal) target)]
      unfold step1JointRDiagonalProduct
      dsimp only [source, target, staticZero, quotientCharacter, fourthPartial]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
