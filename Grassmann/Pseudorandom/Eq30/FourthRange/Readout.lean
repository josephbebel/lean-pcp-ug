import Grassmann.Pseudorandom.Eq30.FourthRange.A7RangeCoordinates
import Grassmann.Pseudorandom.Eq30.FourthSource.HeadRecovery
import Grassmann.Pseudorandom.Section7.BlockCoordinates

/-!
# The fourth-row live map at the `Z0` coordinates

`Z0` is the live block of `z_{Ψ₇a}` coordinates: `Ψ₇a` indexes `A₇a`, the range part of the family
`A₇ = {z_k : k ∈ Ψ₇}` of basis (19) after the split of §5.5 Step 2. The `Z0` live coordinate of the
fourth row (`M₄`) is the simultaneous A₇ domain-range coordinate of basis (26) (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006), where
"simultaneous" means that the Step 2 change of the `p_{Δ₀}` basis is repeated on `q_{Δ₀}`. This
file proves this index identity
(`simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ`, `fourthCoefficientLiveMap_apply_a7RangeZ`)
and shows that the fourth coefficient map, including its A₁₁ correction (from the Step 3 change of
coordinates), vanishes at `Z0` on the fourth-row kernel `fourthA2Kernel`, the form-(18)
coefficient vectors of `rowspan(M₄)` with zero Lemma A.2 projection
(`fourthCoefficientLiveMap_a7RangeZ_eq_zero_of_kernel`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `Z0` coordinate with index `range` of the static/live coordinates is the simultaneous
A₇-range coordinate with the same index. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (x : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition →₀ F2)
    (range : Fin source.a7Rank) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
        (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) =
      x (Sum.inr (Sum.inl (Sum.inl range))) := by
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
  let simultaneousRange :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7SimultaneousCoefficientRestIndex
        source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientRange
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
      (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) =
    x simultaneousRange
  let zRange : source.sharedA2.simultaneousResidualIndex A
      source.finePartition :=
    Sum.inl (Sum.inr domainRange)
  have hzOriginal :
      source.simultaneousOriginalResidualIndex A zRange =
        Sum.inl (Sum.inl simultaneousRange) := by
    unfold Basis26.Source.simultaneousOriginalResidualIndex
    rw [Equiv.symm_apply_eq]
    rfl
  have hz :
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalResidualIndex A zRange) =
        Sum.inr (Sum.inr (cleanKPQ_Z0Index range)) := by
    calc
      _ = source.simultaneousRoutedResidualIndex A zRange :=
        source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A zRange
      _ = _ := by rfl
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) =
        Sum.inl (Sum.inl simultaneousRange) := by
    rw [← hzOriginal]
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    exact hz.symm
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl) x)
        ((Function.Embedding.inl.trans Function.Embedding.inl)
          simultaneousRange) =
      x simultaneousRange
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]

/-- The fourth coefficient live map at a `Z0` coordinate is the final basis-(26) coordinate at
the corresponding A₇-range index. -/
theorem Basis26.Source.fourthCoefficientLiveMap_apply_a7RangeZ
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
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (range : Fin source.a7Rank) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inr (cleanKPQ_Z0Index range)) =
      (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
        source.finePartition coefficient.1)
        (Sum.inr (Sum.inl (Sum.inl range))) := by
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) = _
  rw [source.simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ]
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range]

/-- Every coefficient in the fourth-row kernel `fourthA2Kernel` has zero `Z0` coordinates under
the fourth coefficient live map, which includes the nilpotent A₁₁ correction. -/
theorem Basis26.Source.fourthCoefficientLiveMap_a7RangeZ_eq_zero_of_kernel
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
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (hkernel :
      coefficient ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (range : Fin source.a7Rank) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inr (cleanKPQ_Z0Index range)) = 0 := by
  -- The `p` clause of §5.5 Step 1 moves a coefficient of the fourth-row kernel
  -- by a pure-left vector; the Lemma A.2 projection is blind to that move, so both
  -- remaining clauses still fix the sheared coefficient, and the `A₇` range
  -- slot cannot see the pure-left summand either.
  have ha2 :
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) = 0 := by
    rw [FinePartition.Step1.a2Projection_step1AmbientShear]
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      (U := U) A coefficient hkernel
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) =
        FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    exact ha2
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) =
        FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact ha2
  rw [source.fourthCoefficientLiveMap_apply_a7RangeZ A hnormal hUsup]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, hstep1,
    LinearEquiv.trans_apply, hstep1Z,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  change
    source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1 +
          FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
            A source.finePartition
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              coefficient.1))
        (Sum.inr (Sum.inl (Sum.inl range))) = 0
  rw [map_add, Finsupp.add_apply]
  let kernel :
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ⟨coefficient, hkernel⟩
  have hpureLeft :
      ∀ v : FinePartition.FourthRowRank.PureLeftCoeff A,
        source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)
            (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    intro v
    rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup source.sharedA2 source.finePartition v]
    exact FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap_apply_eq_zero
      source.sharedA2 source.finePartition v _
      (by intro u; simp [Basis26.PureLeft.a7Index])
  have hpre :
      source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1)
          (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    rw [FinePartition.Step1.step1AmbientShear_apply, map_add, Finsupp.add_apply,
      source.sharedA2.fullA7CoordinateEquiv_apply_fourthKernel_a7Range
        A hnormal hUsup source.finePartition kernel range,
      hpureLeft, add_zero]
  have hcorrection :
      source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
            A source.finePartition
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              coefficient.1))
          (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
    have h := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (FinePartition.Step1.step1AmbientShear A source.finePartition
        coefficient.1)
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
                (FinePartition.Step1.step1AmbientShear A source.finePartition
                  coefficient.1)))))
        (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) = 0 at h
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ,
      source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range] at h
    exact h
  rw [hpre, hcorrection, add_zero]

end Grassmann.Pseudorandom
