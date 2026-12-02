import Grassmann.Pseudorandom.Eq29.Renaming.PRouting

/-!
# Images of the mixed-right `Q` variables under the ambient renaming

For the equation-(29) ambient renaming `eq29AmbientRenamingOfSplitsWithRouting` of §5.5 of
Khot–Minzer–Safra (ECCC TR18-006), a form-(18) variable in the mixed-right part of the
`v`-block classified as `Δ₀' = Ψ₇a`, `Δ₀'' = d0Right` or `Δ₁` is sent to the `Q0`, `Q0''` or `Q1`
copy coordinate of `CleanKAmbientSplitIndex`. The file also proves
`blockRenaming_apply_static_of_residual`: a source that the residual bijection sends to a static
coordinate is sent there by the whole renaming.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- If the named-block relabeling classifies the form-(18) variable `x` as the `i0`-th
mixed-right `Δ₀' = Ψ₇a` variable, the ambient renaming sends `x` to the `Q0` copy coordinate
`cleanKPQ_Q0Index i0`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Q0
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
    (i0 : Fin psi7a)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
          (Sum.inr (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inl i0))))))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inr (cleanKPQ_Q0Index i0)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_pq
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
    _
    (cleanKPQ_Q0Index i0)
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6) x _ hx)
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Q0 A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0
      delta1Equiv hgamma hv hw i0)

/-- If the named-block relabeling classifies the form-(18) variable `x` as the `i0`-th
mixed-right `Δ₀'' = d0Right` variable, the ambient renaming sends `x` to the `Q0''` copy
coordinate `cleanKPQ_Q0ppIndex i0`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Q0pp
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
    (i0 : Fin d0Right)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
          (Sum.inr (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inr i0))))))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inr (cleanKPQ_Q0ppIndex i0)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_pq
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
    _
    (cleanKPQ_Q0ppIndex i0)
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6) x _ hx)
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Q0pp A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0
      delta1Equiv hgamma hv hw i0)

/-- If the named-block relabeling classifies the form-(18) variable `x` as the `i0`-th
mixed-right `Δ₁` variable, the ambient renaming sends `x` to the `Q1` copy coordinate
`cleanKPQ_Q1Index i0`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Q1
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
    (i0 : Fin delta1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
          (Sum.inr (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                d0Right eDelta0 delta1Equiv).symm
              (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))))))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inr (cleanKPQ_Q1Index i0)) := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_pq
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
    _
    (cleanKPQ_Q1Index i0)
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6) x _ hx)
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Q1 A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0
      delta1Equiv hgamma hv hw i0)

/-- **Static coordinates of the ambient renaming.** If the `A, Y, Z` extraction
`matchedAYZCopies_withIntersections` sends the source `src` to a residual source `Sum.inl s`,
and the residual bijection sends `s` to a static coordinate `Sum.inl stat`, then the ambient
renaming sends `src` to `Sum.inl stat`. This handles every `M₁` source that is not sent to a
`K₁` coordinate. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual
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
    (src : Eq29.AmbientSourceIndex A U)
    (s : Eq29.ResidualSourceIndex A m.n7)
    (stat :
      CleanKAmbientStaticIndex
        (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b)
    (ht :
      NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
        src = Sum.inl s)
    (hs :
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
        eDelta0 delta1Equiv hgamma hv hw s = Sum.inl stat) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        src =
      Sum.inl stat := by
  rw [Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply]
  exact Eq29.AmbientRenaming.blockRenamingComposite_tail_static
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
      src)
    s stat ht hs


end

end Grassmann.Pseudorandom
