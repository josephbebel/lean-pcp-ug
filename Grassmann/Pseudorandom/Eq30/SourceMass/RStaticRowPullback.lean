import Grassmann.Pseudorandom.Eq30.TermTwo.ProjectedKRRows
import Grassmann.Pseudorandom.Eq30.StaticBatch.Character

/-!
# The literal common-R static assignment and row pullbacks

This file splits the Step-1 outer assignment into its fourwise/rest part and
its genuine common-`R` part.  It then transports that literal `R` assignment
through the first three equation-(26) paper rows, without expanding a Fourier
coefficient or imposing a support condition.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

local instance rStaticRowPullbackDecidableEq
    {K R : Type*} [DecidableEq K] [DecidableEq R] :
    DecidableEq (K ⊕ R) :=
  instDecidableEqSum

theorem step1KernelCoreAssignmentEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (first second : CleanKStaticCoreAssignment V
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A)) :
    step1KernelCoreAssignmentEquiv data (first + second) =
      step1KernelCoreAssignmentEquiv data first +
        step1KernelCoreAssignmentEquiv data second := by
  apply Prod.ext
  · funext coordinate
    simp [step1KernelCoreAssignmentEquiv, step1KernelCoreIndexEquiv,
      Equiv.arrowCongr_apply]
  · funext coordinate
    simp [step1KernelCoreAssignmentEquiv, step1KernelCoreIndexEquiv,
      Equiv.arrowCongr_apply]

theorem step1KernelOuterEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (first second : StaticOuter data V) :
    step1KernelOuterEquiv data (first + second) =
      step1KernelOuterEquiv data first +
        step1KernelOuterEquiv data second := by
  rcases first with ⟨⟨coreFirst, omegaPFirst⟩, omegaQFirst⟩
  rcases second with ⟨⟨coreSecond, omegaPSecond⟩, omegaQSecond⟩
  simp only [Prod.mk_add_mk]
  unfold step1KernelOuterEquiv
  simp [step1KernelCoreAssignmentEquiv_add]

theorem step1KernelOuter_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V) :
    (step1KernelOuterEquiv data).symm (Sum.elim g r, rest) =
      (step1KernelOuterEquiv data).symm
          (Sum.elim g (0 : data.RRowsIndex → V), rest) +
        (step1KernelOuterEquiv data).symm
          (Sum.elim
            (0 : Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
            r,
          (0 : step1KernelOuterRest data V)) := by
  have hmap := step1KernelOuterEquiv_add data
    ((step1KernelOuterEquiv data).symm
      (Sum.elim g (0 : data.RRowsIndex → V), rest))
    ((step1KernelOuterEquiv data).symm
      (Sum.elim
        (0 : Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
        r,
        (0 : step1KernelOuterRest data V)))
  apply (step1KernelOuterEquiv data).injective
  rw [(step1KernelOuterEquiv data).apply_symm_apply, hmap]
  rw [(step1KernelOuterEquiv data).apply_symm_apply,
    (step1KernelOuterEquiv data).apply_symm_apply]
  apply Prod.ext
  · funext coordinate
    rcases coordinate with coordinate | coordinate <;> simp
  · simp

theorem step1KernelStatic_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V) :
    staticAssignmentOfBatches data V
        ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
        gammaBarValues psiValues deltaP deltaQ =
      staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g (0 : data.RRowsIndex → V), rest))
          gammaBarValues psiValues deltaP deltaQ +
        staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim
              (0 : Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
              r,
              (0 : step1KernelOuterRest data V)))
          0 0 0 0 := by
  rw [← staticAssignmentOfBatches_add]
  rw [← step1KernelOuter_split_rRows]
  simp

noncomputable def step1RStaticAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (r : data.RRowsIndex → V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  staticAssignmentOfBatches data V
    ((step1KernelOuterEquiv data).symm
      (Sum.elim
        (0 : Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
        r,
        (0 : step1KernelOuterRest data V)))
    0 0 0 0

theorem step1RStaticAssignment_eq_funLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (r : data.RRowsIndex → V) :
    step1RStaticAssignment data r =
      tupleLinearMapAction
        (LinearMap.funLeft F2 F2 (data.rRowsStaticIndex)) r := by
  funext coordinate
  rcases coordinate with
    (((((((((gCoordinate | rCoordinate) | vCoordinate) | deltaCoordinate) |
      omega1Coordinate) | omega2Coordinate) | gammaCoordinate) |
      gammaBarCoordinate) | wCoordinate) | psiCoordinate)
  · change 0 = _
    symm
    apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
    rintro ⟨j, h⟩
    cases h
  · change r rCoordinate = _
    exact (tupleLinearMapAction_funLeft_apply_of_injective
      data.rRowsStaticIndex data.rRowsStaticIndex_injective r rCoordinate).symm
  · change 0 = _
    symm
    apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
    rintro ⟨j, h⟩
    cases h
  · rcases deltaCoordinate with deltaCoordinate | deltaCoordinate
    · have hleft :
        step1RStaticAssignment data r
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
              (Sum.inl (Sum.inr (Sum.inl deltaCoordinate)))))))) = 0 := by
        rfl
      rw [hleft]
      symm
      apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
      rintro ⟨j, h⟩
      cases h
    · have hleft :
          step1RStaticAssignment data r
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inl (Sum.inr (Sum.inr deltaCoordinate)))))))) = 0 := by
        rfl
      rw [hleft]
      symm
      apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
      rintro ⟨j, h⟩
      cases h
  · rcases omega1Coordinate with omega1Coordinate | omega1Coordinate
    · have hleft :
        step1RStaticAssignment data r
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
              (Sum.inr (Sum.inl omega1Coordinate))))))) = 0 := by
        rfl
      rw [hleft]
      symm
      apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
      rintro ⟨j, h⟩
      cases h
    · have hleft :
          step1RStaticAssignment data r
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inr (Sum.inr omega1Coordinate))))))) = 0 := by
        rfl
      rw [hleft]
      symm
      apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
      rintro ⟨j, h⟩
      cases h
  · rcases omega2Coordinate with omega2Coordinate | omega2Coordinate
    · have hleft :
        step1RStaticAssignment data r
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl
              (Sum.inr (Sum.inl omega2Coordinate)))))) = 0 := by
        rfl
      rw [hleft]
      symm
      apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
      rintro ⟨j, h⟩
      cases h
    · have hleft :
          step1RStaticAssignment data r
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inr (Sum.inr omega2Coordinate)))))) = 0 := by
        rfl
      rw [hleft]
      symm
      apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
      rintro ⟨j, h⟩
      cases h
  · change 0 = _
    symm
    apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
    rintro ⟨j, h⟩
    cases h
  · change 0 = _
    symm
    apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
    rintro ⟨j, h⟩
    cases h
  · change 0 = _
    symm
    apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
    rintro ⟨j, h⟩
    cases h
  · change 0 = _
    symm
    apply tupleLinearMapAction_funLeft_eq_zero_of_not_range
    rintro ⟨j, h⟩
    cases h

theorem tuple_paperStaticMap_step1R
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (r : data.RRowsIndex → V) :
    tupleLinearMapAction (data.paperStaticMap C)
        (step1RStaticAssignment data r) =
      tupleLinearMapAction (data.paperRRowsMap C) r := by
  rw [step1RStaticAssignment_eq_funLeft]
  rw [tupleLinearMapAction_comp]
  rfl

theorem tupleLinearMapAction_sumInlCoordinateMap
    {K R V : Type*} [Fintype K] [DecidableEq K]
    [Fintype R] [AddCommGroup V] [Module F2 V]
    (k : K → V) (r : R → V) :
    tupleLinearMapAction (sumInlCoordinateMap K R) (Sum.elim k r) = k := by
  funext coordinate
  unfold tupleLinearMapAction frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
  simp [Pi.single_apply]

theorem tupleLinearMapAction_sumInrCoordinateMap
    {K R V : Type*} [Fintype K]
    [Fintype R] [DecidableEq R] [AddCommGroup V] [Module F2 V]
    (k : K → V) (r : R → V) :
    tupleLinearMapAction (sumInrCoordinateMap K R) (Sum.elim k r) = r := by
  funext coordinate
  unfold tupleLinearMapAction frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
  simp [Pi.single_apply]

theorem tupleLinearMapAction_coeff_add
    {K I V : Type*} [DecidableEq K] [Fintype I]
    [AddCommGroup V] [Module F2 V]
    (first second : (K → F2) →ₗ[F2] (I → F2)) (x : I → V) :
    tupleLinearMapAction (first + second) x =
      tupleLinearMapAction first x + tupleLinearMapAction second x := by
  funext coordinate
  unfold tupleLinearMapAction frequencyCombination
  rw [LinearMap.add_apply]
  simp only [Pi.add_apply, Fintype.linearCombination_apply, add_smul,
    Finset.sum_add_distrib]

theorem restrictedPaperRowFactor_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {K : Type*} [Fintype K] [DecidableEq K]
    {V : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (K → F2))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (k : K → V) :
    restrictedPaperRowFactor data F C sourceMap
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
          gammaBarValues psiValues deltaP deltaQ)
        k =
      restrictedPaperRowFactor data F C
        ((sumInlCoordinateMap K data.RRowsIndex).comp sourceMap +
          (sumInrCoordinateMap K data.RRowsIndex).comp
            (data.paperRRowsMap C))
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g (0 : data.RRowsIndex → V), rest))
          gammaBarValues psiValues deltaP deltaQ)
        (Sum.elim k r) := by
  unfold restrictedPaperRowFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  funext physical
  rw [step1KernelStatic_split_rRows]
  rw [tupleLinearMapAction_add]
  simp only [Pi.add_apply]
  have hR :
      tupleLinearMapAction (data.paperStaticMap C)
          (staticAssignmentOfBatches data V
            ((step1KernelOuterEquiv data).symm
              (Sum.elim
                (0 : Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
                r,
                (0 : step1KernelOuterRest data V)))
            0 0 0 0) physical =
        tupleLinearMapAction (data.paperRRowsMap C) r physical := by
    exact congrFun (tuple_paperStaticMap_step1R data C r) physical
  rw [hR]
  rw [tupleLinearMapAction_coeff_add]
  simp only [Pi.add_apply]
  rw [← tupleLinearMapAction_comp, ← tupleLinearMapAction_comp]
  rw [tupleLinearMapAction_sumInlCoordinateMap,
    tupleLinearMapAction_sumInrCoordinateMap]
  abel

theorem firstLiveRSourceMap_eq_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data)) :
    firstLiveRSourceMap data =
      (sumInlCoordinateMap
        (Eq29.ClearedK1Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count)
        data.RRowsIndex).comp (Basis26.FirstRow.sourceMap data) +
      (sumInrCoordinateMap
        (Eq29.ClearedK1Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count)
        data.RRowsIndex).comp (data.paperRRowsMap C) := by
  rw [hr]
  apply LinearMap.ext
  intro source
  funext coordinate
  rcases coordinate with k | r <;>
    simp [firstLiveRSourceMap, Basis26.FirstRow.sourceMap,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.funLeft_apply]

theorem secondLiveRSourceMap_eq_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data)) :
    secondLiveRSourceMap data hnormal =
      (sumInlCoordinateMap
        (Eq29.ClearedK2Index data.source.sharedA2.n1
          data.source.sharedA2.n3 data.source.sharedA2.n5
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count)
        data.RRowsIndex).comp
          (Basis26.SecondRow.sourceMap data hnormal) +
      (sumInrCoordinateMap
        (Eq29.ClearedK2Index data.source.sharedA2.n1
          data.source.sharedA2.n3 data.source.sharedA2.n5
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count)
        data.RRowsIndex).comp (data.paperRRowsMap C) := by
  rw [hr]
  apply LinearMap.ext
  intro source
  funext coordinate
  rcases coordinate with k | r <;>
    simp [secondLiveRSourceMap, Basis26.SecondRow.sourceMap,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.funLeft_apply]

theorem thirdLiveRSourceMap_eq_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data)) :
    thirdLiveRSourceMap data hnormal =
      (sumInlCoordinateMap
        (Eq29.ClearedK3Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count)
        data.RRowsIndex).comp
          (Basis26.ThirdRow.sourceMap data hnormal) +
      (sumInrCoordinateMap
        (Eq29.ClearedK3Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count)
        data.RRowsIndex).comp (data.paperRRowsMap C) := by
  rw [hr]
  apply LinearMap.ext
  intro source
  funext coordinate
  rcases coordinate with k | r <;>
    simp [thirdLiveRSourceMap, Basis26.ThirdRow.sourceMap,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.funLeft_apply]

theorem firstRestrictedPaperRowFactor_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (k : Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) :
    restrictedPaperRowFactor data F C (Basis26.FirstRow.sourceMap data)
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
          gammaBarValues psiValues deltaP deltaQ)
        k =
      restrictedPaperRowFactor data F C (firstLiveRSourceMap data)
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g (0 : data.RRowsIndex → V), rest))
          gammaBarValues psiValues deltaP deltaQ)
        (Sum.elim k r) := by
  classical
  rw [firstLiveRSourceMap_eq_split data C hr]
  exact restrictedPaperRowFactor_split_rRows data F C
    (Basis26.FirstRow.sourceMap data) g r rest gammaBarValues psiValues
      deltaP deltaQ k

theorem secondRestrictedPaperRowFactor_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (k : Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) :
    restrictedPaperRowFactor data F C
        (Basis26.SecondRow.sourceMap data hnormal)
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
          gammaBarValues psiValues deltaP deltaQ)
        k =
      restrictedPaperRowFactor data F C
        (secondLiveRSourceMap data hnormal)
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g (0 : data.RRowsIndex → V), rest))
          gammaBarValues psiValues deltaP deltaQ)
        (Sum.elim k r) := by
  classical
  rw [secondLiveRSourceMap_eq_split data hnormal C hr]
  exact restrictedPaperRowFactor_split_rRows data F C
    (Basis26.SecondRow.sourceMap data hnormal) g r rest gammaBarValues
      psiValues deltaP deltaQ k

theorem thirdRestrictedPaperRowFactor_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (k : Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) :
    restrictedPaperRowFactor data F C
        (Basis26.ThirdRow.sourceMap data hnormal)
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
          gammaBarValues psiValues deltaP deltaQ)
        k =
      restrictedPaperRowFactor data F C
        (thirdLiveRSourceMap data hnormal)
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g (0 : data.RRowsIndex → V), rest))
          gammaBarValues psiValues deltaP deltaQ)
        (Sum.elim k r) := by
  classical
  rw [thirdLiveRSourceMap_eq_split data hnormal C hr]
  exact restrictedPaperRowFactor_split_rRows data F C
    (Basis26.ThirdRow.sourceMap data hnormal) g r rest gammaBarValues
      psiValues deltaP deltaQ k

end MainTheorem.Eq30

end Grassmann.Pseudorandom
