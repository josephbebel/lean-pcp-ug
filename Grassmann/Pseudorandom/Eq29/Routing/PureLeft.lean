import Grassmann.Pseudorandom.Eq29.FirstRow.Routing

/-!
# The eq. (29) renaming on pure-left variables

The eq. (29) ambient renaming `Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting`
(Khot–Minzer–Safra §5.5) sends a form-(18) pure-left variable to a static coordinate: the `Γ`
or `Γ̄` coordinate selected by the split `Eq29.ResidualSplits.pureLeftGammaSplit`.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The eq. (29) ambient renaming sends the pure-left variable indexed by `pl` to the static
coordinate `cleanKStaticGammaIndex` or `cleanKStaticGammaBarIndex`, according to whether
`pureLeftGammaSplit` sends `pl` to the `Γ` or the `Γ̄` block. -/
theorem Eq29.FirstRowRouting.eq29AmbientRenaming_apply_pureLeft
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
    (delta1 deltaTail omega1 omega2 gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
        hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
            A U pl))) =
      match Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma pl with
      | Sum.inl gammaIndex =>
          Sum.inl (cleanKStaticGammaIndex
            (NormalForm.BlockCounts.fourwiseIntersectionCount A)
            (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
            v deltaTail omega1 omega2 gamma gammaBar w psi7b gammaIndex)
      | Sum.inr gammaBarIndex =>
          Sum.inl (cleanKStaticGammaBarIndex
            (NormalForm.BlockCounts.fourwiseIntersectionCount A)
            (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
            v deltaTail omega1 omega2 gamma gammaBar w psi7b gammaBarIndex) := by
  let split := Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma
  cases hsplit : split pl with
  | inl gammaIndex =>
      have hpl : pl = split.symm (Sum.inl gammaIndex) := by
        apply split.injective
        rw [split.apply_symm_apply]
        exact hsplit
      subst pl
      simp only [split]
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar
        delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
        _ _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv
            A U m.toSigma m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U
            m.toSigma m.toPhi m.toPsi _))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gamma
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a
          psi7b d0Right hZ7Domain eDelta0 delta1Equiv hgamma hv hw gammaIndex)
  | inr gammaBarIndex =>
      have hpl : pl = split.symm (Sum.inr gammaBarIndex) := by
        apply split.injective
        rw [split.apply_symm_apply]
        exact hsplit
      subst pl
      simp only [split]
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar
        delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
        _ _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv
            A U m.toSigma m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U
            m.toSigma m.toPhi m.toPsi _))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gammaBar
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a
          psi7b d0Right hZ7Domain eDelta0 delta1Equiv hgamma hv hw
          gammaBarIndex)

end

end Grassmann.Pseudorandom
