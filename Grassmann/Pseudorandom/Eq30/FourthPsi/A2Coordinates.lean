import Grassmann.Pseudorandom.Eq30.FourthPsi.Readout
import Grassmann.Pseudorandom.Basis26.FourthRow.HeadSigma

/-!
# The `Ψ7b` (A7-kernel) coordinates of the fourth-row A2 sources

The ambient basis and the fourth-row coefficient source of basis (26) in Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), use the same
A7-kernel coordinate, written `Ψ7b`: the `z_{Ψ₇b}` coordinate, where `A₇b = {z_k + σ(…) : k ∈ Ψ₇b}`
is the part of the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19) spanning the kernel of the Step-2
map `f : z_{Ψ₇} → p_{Δ₀}` of §5.5. The *A2 sources* are the basis vectors of the seven blocks
`A₁, …, A₇` of Lemma A.2, as inputs of the fourth-row (`M₄`) coefficient map; the *head* blocks
are `A₁, …, A₆` and the seventh block is `A₇`. The file belongs to the treatment of the fourth
row's `Psi7b` batch `z_{Ψ₇b}` in equation (30) (§7). It computes that coordinate on the A2 sources:
a head (first-six-block) A2 atom has zero A7-kernel coordinate after the fourth coefficient shear
(`Basis26.FourthRow.shearedCoordinateEquiv_single_head_psi`), as do the core sigma term and the
`σ(y_{Φ₁,Φ₅})` tail (`a2SigmaCoordinates_apply_psi`, `a2SigmaYTailCoordinates_apply_psi`), and
for a seventh-block source the coordinate agrees in the ambient and fourth-source coordinate
systems (`Basis26.FourthRow.a2Seventh_psiCoordinate_eq`). The corresponding statement for the
first six blocks taken together is in `Grassmann.Pseudorandom.Basis26.FourthRow.HeadSigma`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- On a vector `(z, 0)` supported on the seventh block, the A7 coefficient coordinates are the
A7 domain (range/kernel) coordinates of `z`. -/
theorem FinePartition.SevenBlockData.a7CoefficientCoordinates_domain
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (z : Fin S.n7 →₀ F2) :
    S.a7CoefficientCoordinateEquiv H (z, 0) =
      Finsupp.mapDomain Sum.inl (S.a7DomainCoordinateEquiv H z) := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  let v := S.z7CoordinateBasis.repr.symm z
  have hz : S.z7CoordinateBasis.repr v = z :=
    S.z7CoordinateBasis.repr.apply_symm_apply z
  have hdomain := S.a7DomainCoordinateEquiv_repr H v
  have hdomain' :
      S.a7DomainCoordinateEquiv H z =
        (S.a7DomainSplitBasis H).repr v := by
    exact (congrArg (S.a7DomainCoordinateEquiv H) hz.symm).trans hdomain
  have hpure :=
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureDomain
      S.z7CoordinateBasis (S.a7CoefficientGraphMap H)
      (S.a7DomainSplitBasis H)
      (S.a7DomainSplitBasis_apply_range H)
      (S.a7DomainSplitBasis_apply_kernel H) z
  change S.a7CoefficientCoordinateEquiv H (z, 0) =
    Finsupp.mapDomain Sum.inl ((S.a7DomainSplitBasis H).repr v) at hpure
  exact hpure.trans (congrArg (Finsupp.mapDomain Sum.inl) hdomain'.symm)

/-- The kernel-side domain coordinate of the A7 coefficient shear depends only on the
seventh-block vector, not on the paired `Delta0` (`p_{Δ₀}`) component. -/
theorem FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_kernel
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (z : Fin S.n7 →₀ F2) (delta : H.delta0 →₀ F2)
    (psi : Fin (S.a7KernelRank H)) :
    S.a7CoefficientCoordinateEquiv H (z, delta)
        (Sum.inl (Sum.inr psi)) =
      S.a7DomainCoordinateEquiv H z (Sum.inr psi) := by
  let domainPsi : S.a7DomainIndex H :=
    @Sum.inr (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) psi
  let coefficientPsi : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainPsi
  change S.a7CoefficientCoordinateEquiv H (z, delta) coefficientPsi =
    S.a7DomainCoordinateEquiv H z domainPsi
  have hsplit : (z, delta) = (z, 0) + (0, delta) := by
    ext <;> simp
  rw [hsplit, map_add, Finsupp.add_apply]
  rw [S.a7CoefficientCoordinates_domain H]
  rw [S.a7CoefficientCoordinates_delta0 H]
  have hleft :
      (Finsupp.mapDomain
          (fun k => (Sum.inl k : S.a7CoefficientIndex H))
          (S.a7DomainCoordinateEquiv H z))
          coefficientPsi =
        S.a7DomainCoordinateEquiv H z domainPsi := by
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  have hright :
      S.a7Delta0Coordinates H delta
          coefficientPsi = 0 := by
    unfold FinePartition.SevenBlockData.a7Delta0Coordinates
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    change
      (@Sum.inr (S.a7DomainIndex H) (S.a7CodomainIndex H) j) =
        (@Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainPsi)
      at hj
    exact Sum.inr_ne_inl hj
  change
    (Finsupp.mapDomain
        (fun k => (Sum.inl k : S.a7CoefficientIndex H))
        (S.a7DomainCoordinateEquiv H z))
          coefficientPsi +
      S.a7Delta0Coordinates H delta
          coefficientPsi =
        S.a7DomainCoordinateEquiv H z domainPsi
  rw [hleft, hright, add_zero]

/-- A source atom from one of the first six Lemma A.2 blocks `A₁, …, A₆` has zero A7-kernel
(`Ψ₇b`) coordinate after the fourth coefficient shear `Basis26.FourthRow.shearedCoordinateEquiv`.
-/
theorem Basis26.FourthRow.shearedCoordinateEquiv_single_head_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (head : Basis26.FourthRow.HeadIndex S)
    (psi : Fin (S.a7KernelRank H)) :
    Basis26.FourthRow.shearedCoordinateEquiv S H
        (Finsupp.single
          (Sum.inl (Basis26.FourthRow.headA2Index A S head)) 1)
        (Sum.inl (Sum.inr (Sum.inr psi))) = 0 := by
  unfold Basis26.FourthRow.shearedCoordinateEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  have houter :
      (Finsupp.single
          (Sum.inl (Basis26.FourthRow.headA2Index A S head)) 1 :
        Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H →₀ F2) =
        Finsupp.mapDomain Sum.inl
          (Finsupp.single
            (Basis26.FourthRow.headA2Index A S head) 1) := by
    rw [Finsupp.mapDomain_single]
  rw [houter]
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  rw [Finsupp.domLCongr_single]
  have hindex :
      Basis26.FourthRow.a2IndexEquivHead
          (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
          (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)
          (Basis26.FourthRow.headA2Index A S head) =
        Sum.inl head := by
    rw [Basis26.FourthRow.headA2Index]
    exact
      (Basis26.FourthRow.a2IndexEquivHead
        (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
        (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)).apply_symm_apply
          (Sum.inl head)
  rw [hindex]
  have hhead :
      (Finsupp.single (Sum.inl head) 1 :
        (Basis26.FourthRow.HeadIndex S ⊕ Fin S.n7) →₀ F2) =
        Finsupp.mapDomain Sum.inl (Finsupp.single head 1) := by
    rw [Finsupp.mapDomain_single]
  rw [hhead]
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  simp

/-- The simultaneous A7 refinement leaves every A7-kernel coordinate
unchanged. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_kernel
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (coordinates : S.fullA7CoefficientIndex H →₀ F2)
    (psi : Fin (S.a7KernelRank H)) :
    S.fullA7SimultaneousCoordinateEquiv H coordinates
        (Sum.inr (Sum.inl (Sum.inr psi))) =
      coordinates (Sum.inr (Sum.inl (Sum.inr psi))) := by
  let domainPsi : S.a7DomainIndex H :=
    @Sum.inr (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) psi
  let coefficientPsi : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainPsi
  let fullPsi : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientPsi
  let simultaneousPsi : S.fullA7SimultaneousCoefficientIndex H :=
    @Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
      (S.a7CoefficientIndex H) coefficientPsi
  change S.fullA7SimultaneousCoordinateEquiv H coordinates simultaneousPsi =
    coordinates fullPsi
  unfold FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv
    Basis26.refineLeftFinsuppEquiv
  simp only [LinearEquiv.trans_apply]
  change
    (Finsupp.sumFinsuppLEquivProdFinsupp F2 coordinates).2
        coefficientPsi =
      coordinates fullPsi
  rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]

/-- The form-(18) core sigma term of an A2 source has zero A7-kernel coordinate. -/
theorem Basis26.FourthRow.a2SigmaCoordinates_apply_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index) (psi : Fin (S.a7KernelRank H)) :
    Basis26.FourthRow.a2SigmaCoordinates A S H j
        (Sum.inr (Sum.inl (Sum.inr psi))) = 0 := by
  let domainPsi : S.a7DomainIndex H :=
    @Sum.inr (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) psi
  let coefficientPsi : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainPsi
  let fullPsi : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientPsi
  let simultaneousPsi : S.fullA7SimultaneousCoefficientIndex H :=
    @Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
      (S.a7CoefficientIndex H) coefficientPsi
  let matchedCoordinates :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inl
      (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
        A H (Basis26.FourthRow.a2CoreSigma A S H j))
  let separated :=
    (Finsupp.domLCongr (M := F2) (R := F2)
      (S.separateA7CoefficientIndexEquiv H))
      matchedCoordinates
  let outerSplit := Finsupp.sumFinsuppLEquivProdFinsupp F2 separated
  let a7Input := Finsupp.sumFinsuppLEquivProdFinsupp F2 outerSplit.2
  change S.fullA7SimultaneousCoordinateEquiv H
      (S.a7MatchedCoordinateEquiv H matchedCoordinates) simultaneousPsi = 0
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_kernel H]
  change S.a7MatchedCoordinateEquiv H matchedCoordinates fullPsi = 0
  unfold FinePartition.SevenBlockData.a7MatchedCoordinateEquiv
  change S.a7CoefficientCoordinateEquiv H a7Input coefficientPsi = 0
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_kernel]
  have hzero :
      S.a7DomainCoordinateEquiv H 0 domainPsi = 0 := by
    rw [map_zero]
    rfl
  rw [← hzero]
  apply congrArg (fun z => S.a7DomainCoordinateEquiv H z domainPsi)
  ext k
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨index, hindex⟩
  change Sum.inl index = Sum.inr (Sum.inr k) at hindex
  cases hindex

/-- **The `σ(y_{Φ₁,Φ₅})` tail has zero A7-kernel coordinate.** The tail is a pure `y` vector
while `Ψ₇` is a `z` coordinate, so the family-disjointness argument for the core sigma term
applies. (Its clean-coordinate readout `a2SigmaYTailCoordinates_apply_clean` is in general
nonzero.) -/
theorem Basis26.FourthRow.a2SigmaYTailCoordinates_apply_psi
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index) (psi : Fin (S.a7KernelRank H)) :
    Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup j
        (Sum.inr (Sum.inl (Sum.inr psi))) = 0 := by
  let domainPsi : S.a7DomainIndex H :=
    @Sum.inr (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) psi
  let coefficientPsi : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainPsi
  let fullPsi : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientPsi
  let simultaneousPsi : S.fullA7SimultaneousCoefficientIndex H :=
    @Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
      (S.a7CoefficientIndex H) coefficientPsi
  let tailCoordinates :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inr
      (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j)
  let separated :=
    (Finsupp.domLCongr (M := F2) (R := F2)
      (S.separateA7CoefficientIndexEquiv H))
      tailCoordinates
  let outerSplit := Finsupp.sumFinsuppLEquivProdFinsupp F2 separated
  let a7Input := Finsupp.sumFinsuppLEquivProdFinsupp F2 outerSplit.2
  change S.fullA7SimultaneousCoordinateEquiv H
      (S.a7MatchedCoordinateEquiv H tailCoordinates) simultaneousPsi = 0
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_kernel H]
  change S.a7MatchedCoordinateEquiv H tailCoordinates fullPsi = 0
  unfold FinePartition.SevenBlockData.a7MatchedCoordinateEquiv
  change S.a7CoefficientCoordinateEquiv H a7Input coefficientPsi = 0
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_kernel]
  have hzero :
      S.a7DomainCoordinateEquiv H 0 domainPsi = 0 := by
    rw [map_zero]
    rfl
  rw [← hzero]
  apply congrArg (fun z => S.a7DomainCoordinateEquiv H z domainPsi)
  ext k
  show
    (Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j))
      ((Sum.inr (Sum.inr k)) :
        FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H) =
      (0 : Fin S.n7 →₀ F2) k
  rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
  exact Basis26.FourthRow.a2SigmaYTail_apply_seventh A hnormal hUsup S j k

/-- The A7-kernel (`Ψ₇b`) coordinate calculated from the seventh Lemma A.2 block `A₇` agrees in
the ambient and fourth-source coordinate systems. -/
theorem Basis26.FourthRow.a2Seventh_psiCoordinate_eq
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : Fin S.n7) (psi : Fin (S.a7KernelRank H)) :
    S.a7MatchedCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
              (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
                A H (Basis26.FourthRow.a2CoreSigma A S H
                  (Sum.inr (Sum.inr j)))) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.cleanA2Row S (Sum.inr (Sum.inr j)) +
                Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S
                  (Sum.inr (Sum.inr j))))
        (Sum.inr (Sum.inl (Sum.inr psi))) =
      Basis26.FourthRow.shearedCoordinateEquiv S H
          (Finsupp.single (Sum.inl (Sum.inr (Sum.inr j))) 1)
        (Sum.inl (Sum.inr (Sum.inr psi))) := by
  let domainPsi : S.a7DomainIndex H :=
    @Sum.inr (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) psi
  let coefficientPsi : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainPsi
  let fullPsi : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientPsi
  let shearedPsi : Basis26.FourthRow.ShearedCoefficientIndex S H :=
    @Sum.inl
      (Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H)
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H)
      (@Sum.inr (Basis26.FourthRow.HeadIndex S) (S.a7DomainIndex H)
        domainPsi)
  let combinedCoordinates :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inl
        (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
          A H (Basis26.FourthRow.a2CoreSigma A S H
            (Sum.inr (Sum.inr j)))) +
      Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.cleanA2Row S (Sum.inr (Sum.inr j)) +
          Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S
            (Sum.inr (Sum.inr j)))
  let separated :=
    (Finsupp.domLCongr (M := F2) (R := F2)
      (S.separateA7CoefficientIndexEquiv H)) combinedCoordinates
  let outerSplit := Finsupp.sumFinsuppLEquivProdFinsupp F2 separated
  let a7Input := Finsupp.sumFinsuppLEquivProdFinsupp F2 outerSplit.2
  change
    S.a7MatchedCoordinateEquiv H combinedCoordinates fullPsi =
      Basis26.FourthRow.shearedCoordinateEquiv S H
          (Finsupp.single (Sum.inl (Sum.inr (Sum.inr j))) 1)
        shearedPsi
  simp [Basis26.FourthRow.shearedCoordinateEquiv,
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv]
  dsimp [fullPsi, coefficientPsi, shearedPsi]
  change S.a7CoefficientCoordinateEquiv H a7Input coefficientPsi =
    S.a7DomainCoordinateEquiv H _ domainPsi
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_kernel]
  apply congrArg
    (fun z => S.a7DomainCoordinateEquiv H z domainPsi)
  dsimp [a7Input, outerSplit, separated, combinedCoordinates]
  ext k
  simp [FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
    Basis26.FourthRow.a2IndexEquivHead]
  have hzero :
      (Finsupp.mapDomain
          (fun index =>
            (Sum.inl index :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
                A S H))
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
            A H
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection
              A U (S.a2CoefficientLift H (Sum.inr (Sum.inr j))).1)))
        (Sum.inr (Sum.inr k) :
          FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
            A S H) = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨index, hindex⟩
    cases hindex
  unfold Basis26.FourthRow.a2CoreSigma
  rw [hzero]
  simp [Basis26.FourthRow.cleanA2Row, Basis26.FourthRow.a2SigmaYTail]
  by_cases hjk : j = k
  · subst k
    simp
  · simp [hjk]

end Grassmann.Pseudorandom
