import Grassmann.Pseudorandom.Eq30.FourthRange.Readout

/-!
# Fourth-source A₇ atoms at the `Z0` pivots

Here `A₇ = {z_k : k ∈ Ψ₇}` is the seventh family of basis (19), split by §5.5 Step 2 into a range
part `A₇a` and a kernel part `A₇b`; the `Z0` pivots are the live coordinates `z_{Ψ₇a}` of `A₇a`,
and the fourth-row live map sends a form-(18) coefficient vector of `rowspan(M₄)` to its live
coordinates (those Fourier-expanded in (29)). An atom is one basis vector of the fourth-row
coefficient basis.

At the `Z0` pivot coordinates of the fourth-row live map, the A₇ range coefficient lifts form an
identity matrix (`Basis26.Source.fourthCoefficientLiveMap_a7Range_apply_a7RangeZ`) and the A₇
kernel coefficient lifts vanish (`fourthCoefficientLiveMap_a7Kernel_apply_a7RangeZ`). The A₁₁
correction (from the Step 3 change of coordinates, which re-splits `A₁₁`) and the `σ(·)` terms
are part of the lifts, and the first result of the file shows that the full residual after the
Step 3 change vanishes at the A₇ domain-range coordinates. The block names are those of basis
(26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The full residual of an A₇ lift after the Step 3 (`A₁₁`) change of coordinates vanishes at
every A₇ domain-range coordinate. -/
theorem Basis26.Source.fourthA7ResidualMap_apply_a7Range
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.z7Submodule)
    (range : Fin source.a7Rank) :
    Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
        source.finePartition hnormal hUsup z
        (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
  unfold Basis26.FourthRow.fullA7ResidualMap
    Basis26.FourthRow.a7A11CorrectionMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply]
  have hstep1Z :
      Basis26.FourthRow.a7Step1ZCorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup z
          (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    unfold Basis26.FourthRow.a7Step1ZCorrectionCoordinates
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.postStep1Basis26CoordinateEquiv A hnormal hUsup
          source.finePartition (Basis26.fullQAxisMap A U _))
        (Sum.inr (Sum.inl (Sum.inl range))) = 0
    rw [source.sharedA2.postStep1Basis26CoordinateEquiv_apply_qAxis
      A hnormal hUsup]
    unfold FinePartition.SevenBlockData.a7QFullCoordinateMap
    simp only [LinearMap.comp_apply]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨qHead, hqHead⟩
    rcases qHead with deltaZero | nonDelta <;>
      simp [FinePartition.SevenBlockData.a7QHeadTargetIndex,
        FinePartition.SevenBlockData.a7QNonDeltaRestIndex] at hqHead
  have hstep1P :
      Basis26.FourthRow.a7Step1PCorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup z
          (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    unfold Basis26.FourthRow.a7Step1PCorrectionCoordinates
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup source.sharedA2 source.finePartition]
    exact source.sharedA2.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero
      source.finePartition _ _
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex])
  simp only [Finsupp.add_apply, hstep1Z, hstep1P, add_zero]
  have hleft :
      source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7ResidualMap A source.sharedA2
              source.finePartition hnormal hUsup z))
          (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    cases hj
  have hcorrection :
      source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
              A source.finePartition
              (Basis26.FourthRow.a7AmbientLift A source.sharedA2
                source.finePartition z)))
          (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    have h := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (Basis26.FourthRow.a7AmbientLift A source.sharedA2
        source.finePartition z)
      (Sum.inr (cleanKPQ_Z0Index range))
    unfold Basis26.Source.a7LiveCoordinate at h
    change source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition
            (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
              source.finePartition
              (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
                A source.finePartition
                (Basis26.FourthRow.a7AmbientLift A source.sharedA2
                  source.finePartition z)))))
        (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) = 0 at h
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ,
      source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range] at h
    exact h
  exact (congrArg₂ (fun u v : F2 => u + v) hleft hcorrection).trans
    (add_zero 0)

/-- The A₇ range coefficient lift of `a7RangeVector row` has live-map value `1` at the `Z0`
pivot `range = row` and `0` at the other `Z0` pivots. -/
theorem Basis26.Source.fourthCoefficientLiveMap_a7Range_apply_a7RangeZ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (row range : Fin source.a7Rank) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7RangeVector source.finePartition row))
        (Sum.inr (cleanKPQ_Z0Index range)) =
      if row = range then 1 else 0 := by
  classical
  rw [source.fourthCoefficientLiveMap_apply_a7RangeZ A hnormal hUsup]
  let domainRange :
      source.sharedA2.a7DomainIndex source.finePartition :=
    @Sum.inl
      (Fin (source.sharedA2.a7RangeRank source.finePartition))
      (Fin (source.sharedA2.a7KernelRank source.finePartition)) range
  let coefficientRange :
      source.sharedA2.a7CoefficientIndex source.finePartition :=
    @Sum.inl
      (source.sharedA2.a7DomainIndex source.finePartition)
      (source.sharedA2.a7CodomainIndex source.finePartition) domainRange
  let target :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7SimultaneousCoefficientRestIndex
        source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientRange
  let rawTarget :
      source.sharedA2.fullA7CoefficientIndex source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7CoefficientRestIndex source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientRange
  change
    (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.a7AmbientLift A source.sharedA2
        source.finePartition
        (source.sharedA2.a7RangeVector source.finePartition row))) rawTarget =
      if row = range then 1 else 0
  calc
    _ = source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition
            (Basis26.FourthRow.a7AmbientLift A source.sharedA2
              source.finePartition
              (source.sharedA2.a7RangeVector source.finePartition row)))
          target := by
      exact
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range
          source.finePartition _ range).symm
    _ = ((Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
              source.finePartition hnormal hUsup
              (source.sharedA2.a7RangeVector source.finePartition row) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.a7GraphSplitMap A source.sharedA2
                source.finePartition
                (source.sharedA2.a7RangeVector source.finePartition row)) :
          source.sharedA2.fullA7SimultaneousCoefficientIndex
            source.finePartition →₀ F2) target) := by
      exact congrArg (fun coordinates => coordinates target)
        (Basis26.FourthRow.fullBasisCoordinates_a7 A source.sharedA2
          source.finePartition hnormal hUsup
          (source.sharedA2.a7RangeVector source.finePartition row))
    _ = _ := by
      rw [Finsupp.add_apply]
      have hresidual :
          Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
              source.finePartition hnormal hUsup
              (source.sharedA2.a7RangeVector source.finePartition row)
              target = 0 := by
        dsimp only [target]
        exact source.fourthA7ResidualMap_apply_a7Range
          A hnormal hUsup _ range
      have hgraph :
          (Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a7GraphSplitMap A source.sharedA2
              source.finePartition
              (source.sharedA2.a7RangeVector source.finePartition row)))
              target =
            if row = range then 1 else 0 := by
        dsimp only [target]
        rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        exact Basis26.FourthRow.a7GraphSplitMap_rangeCoordinate
          A source.sharedA2 source.finePartition row range
      exact (congrArg₂ (fun u v : F2 => u + v) hresidual hgraph).trans
        (zero_add _)

/-- An A₇ kernel coefficient lift has zero live-map value at every `Z0` pivot. -/
theorem Basis26.Source.fourthCoefficientLiveMap_a7Kernel_apply_a7RangeZ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (psi : Fin source.a7KernelCount) (range : Fin source.a7Rank) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi))
        (Sum.inr (cleanKPQ_Z0Index range)) = 0 := by
  classical
  rw [source.fourthCoefficientLiveMap_apply_a7RangeZ A hnormal hUsup]
  let domainRange :
      source.sharedA2.a7DomainIndex source.finePartition :=
    @Sum.inl
      (Fin (source.sharedA2.a7RangeRank source.finePartition))
      (Fin (source.sharedA2.a7KernelRank source.finePartition)) range
  let coefficientRange :
      source.sharedA2.a7CoefficientIndex source.finePartition :=
    @Sum.inl
      (source.sharedA2.a7DomainIndex source.finePartition)
      (source.sharedA2.a7CodomainIndex source.finePartition) domainRange
  let target :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7SimultaneousCoefficientRestIndex
        source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientRange
  let rawTarget :
      source.sharedA2.fullA7CoefficientIndex source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7CoefficientRestIndex source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientRange
  change
    (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.a7AmbientLift A source.sharedA2
        source.finePartition
        (source.sharedA2.a7KernelVector source.finePartition psi))) rawTarget = 0
  calc
    _ = source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition
            (Basis26.FourthRow.a7AmbientLift A source.sharedA2
              source.finePartition
              (source.sharedA2.a7KernelVector source.finePartition psi)))
          target := by
      exact
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range
          source.finePartition _ range).symm
    _ = ((Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
              source.finePartition hnormal hUsup
              (source.sharedA2.a7KernelVector source.finePartition psi) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.a7GraphSplitMap A source.sharedA2
                source.finePartition
                (source.sharedA2.a7KernelVector source.finePartition psi)) :
          source.sharedA2.fullA7SimultaneousCoefficientIndex
            source.finePartition →₀ F2) target) := by
      exact congrArg (fun coordinates => coordinates target)
        (Basis26.FourthRow.fullBasisCoordinates_a7 A source.sharedA2
          source.finePartition hnormal hUsup
          (source.sharedA2.a7KernelVector source.finePartition psi))
    _ = 0 := by
      rw [Finsupp.add_apply]
      have hresidual :
          Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
              source.finePartition hnormal hUsup
              (source.sharedA2.a7KernelVector source.finePartition psi)
              target = 0 := by
        dsimp only [target]
        exact source.fourthA7ResidualMap_apply_a7Range
          A hnormal hUsup _ range
      have hgraph :
          (Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a7GraphSplitMap A source.sharedA2
              source.finePartition
              (source.sharedA2.a7KernelVector source.finePartition psi)))
              target = 0 := by
        dsimp only [target]
        rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        exact Basis26.FourthRow.a7GraphSplitMap_kernel_rangeCoordinate
          A source.sharedA2 source.finePartition psi range
      exact (congrArg₂ (fun u v : F2 => u + v) hresidual hgraph).trans
        (add_zero 0)

end Grassmann.Pseudorandom
