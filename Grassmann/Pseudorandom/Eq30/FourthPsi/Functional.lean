import Grassmann.Pseudorandom.Eq30.FourthPsi.A2Coordinates

/-!
# The `Psi7b` functional on the fourth coefficient source

This file is part of the treatment of `M₄` in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the `Psi7b` coordinates are static
coordinates of `M₄` in basis (26), averaged in the Cauchy–Schwarz step of equation (30). Here
`Psi7b` indexes `A₇b`, the kernel part of the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19) after
§5.5 Step 2 splits it along the map `f : z_{Ψ₇} → p_{Δ₀}`; an "A₇-kernel coordinate" is a
`Psi7b` coordinate. The fourth coefficient source is the space of form-(18) coefficient vectors
of `rowspan(M₄)`, and an "A2 lift" is a vector of it lifting one generator of the seven Lemma A.2
blocks `A₁ … A₇`.

The file identifies the ambient `Psi7b` functional `Basis26.Source.a7PsiCoordinate` with the
A₇-kernel coordinate of the fourth coefficient source. The functional vanishes on
`fourthA2Kernel`, the fourth-row coefficient vectors with zero Lemma A.2 projection
(`a7PsiCoordinate_fourthA2Kernel`), and on every A2 lift from the first six blocks `A₁ … A₆`
(`a7PsiCoordinate_a2Head_eq_zero`); it equals the kernel coordinate of the full A₇ coefficient
vector (`a7PsiCoordinate_eq_fullA7KernelCoordinate`); and on a chosen A2 lift it is the A₇-kernel
coordinate produced by the fourth coefficient shear `Basis26.FourthRow.shearedCoordinateEquiv`,
the Step 2 range/kernel change of coordinates (`a7PsiCoordinate_a2CoefficientLift`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `Psi7b` functional vanishes on `fourthA2Kernel`, the fourth-row coefficients left after
the seven Lemma A.2 blocks are removed. -/
theorem Basis26.Source.a7PsiCoordinate_fourthA2Kernel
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
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi x.1 = 0 := by
  unfold Basis26.Source.a7PsiCoordinate
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel
    A hnormal hUsup source.finePartition x]
  let oldPsi :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    Sum.inr (Sum.inl (Sum.inr psi))
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (Sum.inr psi)) =
        Sum.inl (Sum.inl oldPsi) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    rfl
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]
  let FirstKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let FourwiseKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  have hindex :
      ((Function.Embedding.inl.trans Function.Embedding.inl :
          source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition ↪
            ((source.sharedA2.fullA7SimultaneousCoefficientIndex
                source.finePartition ⊕ FirstKernel) ⊕ FourwiseKernel))
          oldPsi) =
        Sum.inl (Sum.inl oldPsi) := rfl
  rw [← hindex]
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  change
    source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.a7MatchedCoordinateEquiv source.finePartition
          (Finsupp.mapDomain Sum.inl
            (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
              A source.finePartition
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection
                A U x.1)))) oldPsi = 0
  let core :=
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
      A source.finePartition
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection
        A U x.1)
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
          A source.sharedA2 source.finePartition →₀ F2 :=
    Finsupp.mapDomain Sum.inl core
  let separated := Finsupp.domLCongr (R := F2) (M := F2)
    (source.sharedA2.separateA7CoefficientIndexEquiv source.finePartition)
    matched
  have hright :
      (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).2 = 0 := by
    ext pair
    rcases pair with z7 | delta0
    · simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      change Sum.inl k = Sum.inr (Sum.inr z7) at hk
      cases hk
    · have hdelta :=
        FinePartition.A8.deltaZeroProjection_kernel
          A source.finePartition x
      have hdeltaAt := congrArg
        (fun f : source.finePartition.delta0 →₀ F2 => f delta0) hdelta
      simp only [Finsupp.zero_apply] at hdeltaAt
      let j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex
          source.finePartition :=
        (FinePartition.Wiring.fiveBlockHeadEquiv
          source.finePartition.delta0 source.finePartition.delta1
          source.finePartition.deltaTail source.finePartition.omega1
          source.finePartition.omega2).symm (Sum.inl delta0)
      have hp :=
        source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate
          A hnormal hUsup source.finePartition x.1 j
      have hkernel :=
        source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel
          A hnormal hUsup source.finePartition x
      rw [hkernel] at hp
      have hpCore :
          core (Sum.inr (Sum.inl (Sum.inl j))) =
            source.finePartition.pBasis.repr
                (NormalForm.BlockCount.corePProj A U x.1)
              (source.finePartition.partition.symm j) := by
        simpa [core,
          FinePartition.SevenBlockData.fullA2FineMatchedPIndex,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective] using hp
      change
        source.finePartition.pBasis.repr
            (NormalForm.BlockCount.corePProj A U x.1)
          (source.finePartition.partition.symm
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0))))) = 0
        at hdeltaAt
      have hpZero :
          source.finePartition.pBasis.repr
                (NormalForm.BlockCount.corePProj A U x.1)
              (source.finePartition.partition.symm j) = 0 := by
        simpa [j, FinePartition.Wiring.fiveBlockHeadEquiv,
          FinePartition.A8.corePRead] using hdeltaAt
      simpa [separated, matched, j,
        FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective] using hpCore.trans hpZero
  have hmatched :
      source.sharedA2.a7MatchedCoordinateEquiv source.finePartition matched =
        Finsupp.mapDomain Sum.inl
          (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).1 := by
    let pairChange :=
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
        (source.sharedA2.a7CoefficientCoordinateEquiv source.finePartition)
    change Basis26.isolateAndRefineRightFinsuppEquiv
        (source.sharedA2.separateA7CoefficientIndexEquiv
          source.finePartition) pairChange matched = _
    rw [Basis26.isolateAndRefineRightFinsuppEquiv_apply_of_right_zero
      (hzero := hright)]
  change
    source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.a7MatchedCoordinateEquiv source.finePartition
          matched) oldPsi = 0
  rw [hmatched]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv_apply_mapDomain_left]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨rest, hrest⟩
  change Sum.inl rest = oldPsi at hrest
  simp [oldPsi] at hrest

/-- The ambient `Psi7b` functional is the kernel coordinate of the full A₇ coefficient vector
`fullA7CoordinateEquiv x`. -/
theorem Basis26.Source.a7PsiCoordinate_eq_fullA7KernelCoordinate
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A U →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi x =
      source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x
        (Sum.inr (Sum.inl (Sum.inr psi))) := by
  let domainPsi : source.sharedA2.a7DomainIndex source.finePartition :=
    @Sum.inr
      (Fin (source.sharedA2.a7RangeRank source.finePartition))
      (Fin (source.sharedA2.a7KernelRank source.finePartition)) psi
  let coefficientPsi :
      source.sharedA2.a7CoefficientIndex source.finePartition :=
    @Sum.inl
      (source.sharedA2.a7DomainIndex source.finePartition)
      (source.sharedA2.a7CodomainIndex source.finePartition) domainPsi
  let fullPsi :
      source.sharedA2.fullA7CoefficientIndex source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7CoefficientRestIndex source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientPsi
  change source.a7PsiCoordinate A hnormal hUsup psi x =
    source.sharedA2.fullA7CoordinateEquiv
      A hnormal hUsup source.finePartition x fullPsi
  unfold Basis26.Source.a7PsiCoordinate
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  let oldPsi :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    @Sum.inr
      (source.sharedA2.a7SimultaneousCoefficientRestIndex
        source.finePartition)
      (source.sharedA2.a7CoefficientIndex source.finePartition)
      coefficientPsi
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (Sum.inr psi)) =
        Sum.inl (Sum.inl oldPsi) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    rfl
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]
  let FirstKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let FourwiseKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  have hindex :
      ((Function.Embedding.inl.trans Function.Embedding.inl :
          source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition ↪
            ((source.sharedA2.fullA7SimultaneousCoefficientIndex
                source.finePartition ⊕ FirstKernel) ⊕ FourwiseKernel))
          oldPsi) =
        Sum.inl (Sum.inl oldPsi) := rfl
  rw [← hindex]
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  unfold FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv
  unfold Basis26.refineLeftFinsuppEquiv
  simp only [LinearEquiv.trans_apply]
  change
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
        (_, (Finsupp.sumFinsuppLEquivProdFinsupp F2
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition x)).2) oldPsi =
      source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x
        fullPsi
  change
    (Finsupp.sumFinsuppLEquivProdFinsupp F2
      (source.sharedA2.fullA7CoordinateEquiv
        A hnormal hUsup source.finePartition x)).2
        coefficientPsi =
      source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x
        fullPsi
  rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]

/-- Every A2 lift of a generator of the first six blocks `A₁ … A₆` has zero ambient `Psi7b`
coordinate. -/
theorem Basis26.Source.a7PsiCoordinate_a2Head_eq_zero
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
    (head : Basis26.FourthRow.HeadIndex source.sharedA2)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (source.sharedA2.a2CoefficientLift source.finePartition
          (Basis26.FourthRow.headA2Index A source.sharedA2 head)).1 = 0 := by
  rw [source.a7PsiCoordinate_eq_fullA7KernelCoordinate
    A hnormal hUsup]
  have hcoordinates :=
    Basis26.FourthRow.fullA7SimultaneousCoordinates_a2Head
      A source.sharedA2 source.finePartition hnormal hUsup head
  let oldPsi :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    Sum.inr (Sum.inl (Sum.inr psi))
  have heval := congrArg (fun coordinates => coordinates oldPsi) hcoordinates
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_kernel
    source.finePartition] at heval
  simp only [Finsupp.add_apply] at heval
  rw [Basis26.FourthRow.a2SigmaCoordinates_apply_psi,
    Basis26.FourthRow.a2SigmaYTailCoordinates_apply_psi
      A hnormal hUsup] at heval
  have hclean :
      (Finsupp.mapDomain
          (fun c => Sum.inl (Sum.inl (Sum.inr c)))
          (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head)) oldPsi = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨c, hc⟩
    change Sum.inl (Sum.inl (Sum.inr c)) = oldPsi at hc
    simp [oldPsi] at hc
  simpa [oldPsi, hclean] using heval

/-- On a chosen A2 coefficient lift, the ambient `Psi7b` functional is the
same A₇-kernel coordinate produced by the fourth coefficient shear. -/
theorem Basis26.Source.a7PsiCoordinate_a2CoefficientLift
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
    (j : source.sharedA2.a2Index)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (source.sharedA2.a2CoefficientLift source.finePartition j).1 =
      Basis26.FourthRow.shearedCoordinateEquiv
          source.sharedA2 source.finePartition
          (Finsupp.single (Sum.inl j) 1)
        (Sum.inl (Sum.inr (Sum.inr psi))) := by
  let e := Basis26.FourthRow.a2IndexEquivHead
    (n1 := source.sharedA2.n1) (n2 := source.sharedA2.n2)
    (n3 := source.sharedA2.n3) (n4 := source.sharedA2.n4)
    (n5 := source.sharedA2.n5) (n6 := source.sharedA2.n6)
    (n7 := source.sharedA2.n7)
  generalize hsplit : e j = split
  rcases split with head | seventh
  · have hj : j =
        Basis26.FourthRow.headA2Index A source.sharedA2 head := by
      calc
        j = e.symm (e j) := (e.symm_apply_apply j).symm
        _ = e.symm (Sum.inl head) := congrArg e.symm hsplit
        _ = _ := rfl
    subst j
    rw [source.a7PsiCoordinate_a2Head_eq_zero
      A hnormal hUsup]
    rw [Basis26.FourthRow.shearedCoordinateEquiv_single_head_psi]
  · have hj : j = Sum.inr (Sum.inr seventh) := by
      calc
        j = e.symm (e j) := (e.symm_apply_apply j).symm
        _ = e.symm (Sum.inr seventh) := congrArg e.symm hsplit
        _ = Sum.inr (Sum.inr seventh) := rfl
    subst j
    rw [source.a7PsiCoordinate_eq_fullA7KernelCoordinate
      A hnormal hUsup]
    rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
      LinearEquiv.trans_apply]
    rw [Basis26.FourthRow.fullA2FineMatchedCoordinateEquiv_a2CoefficientLift
      A hnormal hUsup source.sharedA2 source.finePartition]
    exact Basis26.FourthRow.a2Seventh_psiCoordinate_eq
      A hnormal hUsup source.sharedA2 source.finePartition seventh psi

end Grassmann.Pseudorandom
