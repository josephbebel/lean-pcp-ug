import Grassmann.Pseudorandom.Eq29.Routing.MatchedAYZ

/-!
# Images of the `A` variables under the ambient renaming

For the equation-(29) ambient renaming `eq29AmbientRenamingOfSplitsWithRouting` of §5.5 of
Khot–Minzer–Safra (ECCC TR18-006), each form-(18) variable classified as an `Aⱼ` variable
(`j = 1, …, 4`) by the named-block relabeling is sent to the corresponding `Aⱼ` copy
coordinate `cleanKAYZ_AjIndex` among the cleaned `K` coordinates of `CleanKAmbientSplitIndex`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- If the named-block relabeling classifies the form-(18) variable `x` as the `A₁` variable
`a`, the ambient renaming sends `x` to the `A₁` copy coordinate `cleanKAYZ_A1Index a`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_A1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_A1Index (sigma2 := m.toSigma.sigma2) (sigma3 := m.toSigma.sigma3)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_ayz
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
    v deltaTail omega1 omega2 gamma gammaBar w psi7b
    m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
      eDelta0 delta1Equiv hgamma hv hw)
    (NormalForm.BlockCount.matchedAYZCopies_withIntersections
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
      (Sum.inl (Sum.inl x)))
    (cleanKAYZ_A1Index (sigma2 := m.n2) (sigma3 := m.n3) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) a)
    (Eq29.AmbientRenaming.matchedAYZ_apply_A1 A m x a hx)

/-- If the named-block relabeling classifies the form-(18) variable `x` as an `A₂` variable,
the ambient renaming sends `x` to the corresponding `A₂` copy coordinate `cleanKAYZ_A2Index`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_A2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma2)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inl (Sum.inl (Sum.inr a)))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_A2Index (sigma1 := m.toSigma.sigma1) (sigma3 := m.toSigma.sigma3)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_ayz
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
    v deltaTail omega1 omega2 gamma gammaBar w psi7b
    m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
      eDelta0 delta1Equiv hgamma hv hw)
    (NormalForm.BlockCount.matchedAYZCopies_withIntersections
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
      (Sum.inl (Sum.inl x)))
    (cleanKAYZ_A2Index (sigma1 := m.n1) (sigma3 := m.n3) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) a)
    (Eq29.AmbientRenaming.matchedAYZ_apply_A2 A m x a hx)

/-- If the named-block relabeling classifies the form-(18) variable `x` as an `A₃` variable,
the ambient renaming sends `x` to the corresponding `A₃` copy coordinate `cleanKAYZ_A3Index`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_A3
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma3)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inl (Sum.inr a))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_A3Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_ayz
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
    v deltaTail omega1 omega2 gamma gammaBar w psi7b
    m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
      eDelta0 delta1Equiv hgamma hv hw)
    (NormalForm.BlockCount.matchedAYZCopies_withIntersections
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
      (Sum.inl (Sum.inl x)))
    (cleanKAYZ_A3Index (sigma1 := m.n1) (sigma2 := m.n2) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) a)
    (Eq29.AmbientRenaming.matchedAYZ_apply_A3 A m x a hx)

/-- If the named-block relabeling classifies the form-(18) variable `x` as an `A₄` variable,
the ambient renaming sends `x` to the corresponding `A₄` copy coordinate `cleanKAYZ_A4Index`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_A4
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma4)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inr a)) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_A4Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
          (sigma3 := m.toSigma.sigma3) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_ayz
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
    v deltaTail omega1 omega2 gamma gammaBar w psi7b
    m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
      eDelta0 delta1Equiv hgamma hv hw)
    (NormalForm.BlockCount.matchedAYZCopies_withIntersections
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
      (Sum.inl (Sum.inl x)))
    (cleanKAYZ_A4Index (sigma1 := m.n1) (sigma2 := m.n2) (sigma3 := m.n3)
      (phi5 := m.n5) (phi6 := m.n6) a)
    (Eq29.AmbientRenaming.matchedAYZ_apply_A4 A m x a hx)


end

end Grassmann.Pseudorandom
