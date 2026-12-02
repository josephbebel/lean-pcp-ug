import Grassmann.Pseudorandom.Eq30.FourthPsi.Functional

/-!
# The fourth-source `Psi7b` readout is a coordinate

Here `Psi7b` indexes `A₇b`, the kernel part of the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19)
after the split of §5.5 Step 2; its coordinates are static in basis (26). The ambient `Psi7b`
functional and the corresponding sheared fourth-coefficient coordinate (after the Step 2
range/kernel change of coordinates) agree on the whole fourth coefficient space, the form-(18)
coefficient vectors of `rowspan(M₄)` (`Basis26.Source.a7PsiCoordinate_eq_shearedCoordinate`).
Consequently the fourth-source readout `fourthSourcePsiReadout` of a frequency `f` on the split
coefficient index is the value of `f` at the corresponding `Psi7b` static coordinate
(`Basis26.Source.fourthSourcePsiReadout_eq_coordinate`). This is used for the fourth row (the
matrix `M₄`) of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- On every fourth coefficient, the ambient `Psi7b` functional is the
corresponding coordinate after the A₇ range/kernel shear. -/
theorem Basis26.Source.a7PsiCoordinate_eq_shearedCoordinate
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
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi coefficient.1 =
      Basis26.FourthRow.shearedCoordinateEquiv
          source.sharedA2 source.finePartition
          ((Basis26.FourthCoefficientBasis.fourthCoefficientBasis
            A source.sharedA2 source.finePartition).repr coefficient)
        (Sum.inl (Sum.inr (Sum.inr psi))) := by
  let ambient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis →ₗ[F2] F2 :=
    (source.a7PsiCoordinate A hnormal hUsup psi).comp
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis).subtype
  let a7Psi : source.sharedA2.a7DomainIndex source.finePartition := by
    change Fin (source.sharedA2.a7RangeRank source.finePartition) ⊕
      Fin source.a7KernelCount
    exact Sum.inr psi
  let target :
      Basis26.FourthRow.ShearedCoefficientIndex
        source.sharedA2 source.finePartition :=
    Sum.inl (Sum.inr a7Psi)
  let sheared :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis →ₗ[F2] F2 :=
    (Finsupp.lapply target).comp
      ((Basis26.FourthRow.shearedCoordinateEquiv
        source.sharedA2 source.finePartition).toLinearMap.comp
        (Basis26.FourthCoefficientBasis.fourthCoefficientBasis
          A source.sharedA2 source.finePartition).repr.toLinearMap)
  change ambient coefficient = sheared coefficient
  suffices ambient = sheared by
    rw [this]
  apply (Basis26.FourthCoefficientBasis.fourthCoefficientBasis
    A source.sharedA2 source.finePartition).ext
  intro j
  rcases j with a2 | kernel
  · unfold ambient sheared
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.lapply_apply]
    rw [(Basis26.FourthCoefficientBasis.fourthCoefficientBasis
      A source.sharedA2 source.finePartition).repr_self]
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_a2]
    simpa [target, a7Psi, FinePartition.SevenBlockData.a7DomainIndex] using
      source.a7PsiCoordinate_a2CoefficientLift
        A hnormal hUsup a2 psi
  · unfold ambient sheared
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.lapply_apply]
    rw [(Basis26.FourthCoefficientBasis.fourthCoefficientBasis
      A source.sharedA2 source.finePartition).repr_self]
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel]
    have hambient :
        source.a7PsiCoordinate A hnormal hUsup psi
            (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace
              A source.finePartition kernel).1 = 0 := by
      simpa only [
        Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace] using
        source.a7PsiCoordinate_fourthA2Kernel A hnormal hUsup
          (Basis26.FourthKernelBasis.fourthKernelBasis
            A source.finePartition kernel) psi
    change source.a7PsiCoordinate A hnormal hUsup psi
        (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace
          A source.finePartition kernel).1 = _
    rw [hambient]
    simp [target,
      Basis26.FourthRow.shearedCoordinateEquiv]

/-- The fourth-source `Psi7b` readout of `f` is `f` at the corresponding static `Psi7b`
coordinate. -/
theorem Basis26.Source.fourthSourcePsiReadout_eq_coordinate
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
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (psi : Fin source.a7KernelCount) :
    source.fourthSourcePsiReadout A hnormal hUsup psi f =
      f (Sum.inr (Sum.inl psi)) := by
  let b := Basis26.FourthRow.liveStaticCoefficientBasis
    source.sharedA2 source.finePartition
  let shearedBasis := Basis26.FourthRow.shearedCoefficientBasis
    source.sharedA2 source.finePartition
  let e := Basis26.FourthRow.basisSplitEquiv
    source.sharedA2 source.finePartition
  let a7Psi : source.sharedA2.a7DomainIndex source.finePartition := by
    change Fin (source.sharedA2.a7RangeRank source.finePartition) ⊕
      Fin source.a7KernelCount
    exact Sum.inr psi
  let shearedPsi : Basis26.FourthRow.ShearedCoefficientIndex
      source.sharedA2 source.finePartition :=
    Sum.inl (Sum.inr a7Psi)
  let coefficient := b.equivFun.symm f
  have hrepr (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      b.repr coefficient j = f j :=
    congrFun (b.equivFun.apply_symm_apply f) j
  unfold Basis26.Source.fourthSourcePsiReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change source.thirdQuotientPsiReadout A hnormal hUsup psi
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm coefficient).1 = _
  unfold Basis26.Source.thirdQuotientPsiReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [Basis26.FourthRow.tripleQuotientEquivCoefficient_repr]
  rw [source.a7PsiCoordinate_eq_shearedCoordinate A hnormal hUsup]
  have hreindex :
      b.repr coefficient =
        Finsupp.mapDomain e (shearedBasis.repr coefficient) := by
    dsimp only [b]
    unfold Basis26.FourthRow.liveStaticCoefficientBasis
    rw [Module.Basis.repr_reindex]
    rw [Finsupp.equivMapDomain_eq_mapDomain]
  have hstatic := congrArg
    (fun coordinates =>
      coordinates (Sum.inr (Sum.inl psi))) hreindex
  rw [hrepr] at hstatic
  have hePsi : e shearedPsi = Sum.inr (Sum.inl psi) := by
    rfl
  change
    Basis26.FourthRow.shearedCoordinateEquiv
          source.sharedA2 source.finePartition
          ((Basis26.FourthCoefficientBasis.fourthCoefficientBasis
            A source.sharedA2 source.finePartition).repr coefficient)
        shearedPsi =
      f (Sum.inr (Sum.inl psi))
  rw [hstatic]
  change _ =
    Finsupp.mapDomain e (shearedBasis.repr coefficient)
      (Sum.inr (Sum.inl psi))
  rw [← hePsi]
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  rfl

end Grassmann.Pseudorandom
