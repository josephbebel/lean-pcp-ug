import Grassmann.Pseudorandom.Eq29.Renaming.ARouting

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `Y`-block routing of the eq. (29) renaming

The eq. (29) ambient renaming `Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting`
of Khot–Minzer–Safra (§5.5) is the `blockRenaming` of `Basis26.RoutingData`. This file
computes it on the form-(18) variables classified as `Y₁`, `Y₂`, `Y₅`, `Y₆` by
`NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv`: each lands in the
corresponding `Y` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Y{j}Index …))` of
`CleanKAmbientSplitIndex`. The proofs combine `eq29AmbientRenamingOfSplitsWithRouting_apply`,
`matchedAYZ_apply_Y{j}` and `blockRenamingComposite_tail_ayz`. The file also proves the
analogous tail lemmas for residual values sent to `P,Q` copies
(`blockRenamingComposite_tail_pq`) and to static coordinates
(`blockRenamingComposite_tail_static`). The `Y` results give the `Y`-components of the
`m1Routing` field of `Basis26.RoutingData`. -/

/-- **Tail of the eq. (29) renaming composite on `P,Q` copies.**
Analogue of `Eq29.AmbientRenaming.blockRenamingComposite_tail_ayz`: if a residual source value
`s : SI` on the `Sum.inl` side of `SI ⊕ CleanKAYZCopiesIndex` is sent by `eres` to a `P,Q` copy
value `Sum.inr p`, the remaining factors (`sumCongr eres refl`, then `staticPqAyzSwap`, then
`cleanKAmbientCopiesToSplitEquiv` and `replicatedEquiv.symm`) send it to the
`Sum.inr (Sum.inr p)` slot of `CleanKAmbientSplitIndex`.

As in the `A,Y,Z` version, `SI` is abstract so that the lemma can be applied in term mode. -/
theorem Eq29.AmbientRenaming.blockRenamingComposite_tail_pq
    {SI : Type*}
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (eres : SI ≃ (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b ⊕ CleanKPQCopiesIndex psi7a d0Right delta1))
    (t : SI ⊕ CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (s : SI)
    (p : CleanKPQCopiesIndex psi7a d0Right delta1)
    (ht : t = Sum.inl s)
    (hs : eres s = Sum.inr p) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm
      (cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Eq29.staticPqAyzSwap _ _ _
          ((Equiv.sumCongr eres
              (Equiv.refl (CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)))
            t))) =
      Sum.inr (Sum.inr p) := by
  subst ht
  rw [Equiv.sumCongr_apply, Sum.map_inl, hs,
    Eq29.staticPqAyzSwap_apply_pq, Eq29.copiesSplitTail_pq]

/-- **Tail of the eq. (29) renaming composite on static coordinates.**
If a residual source value `s : SI` on the `Sum.inl` side is sent by `eres` to a static value
`Sum.inl stat`, the remaining factors send it to the static slot `Sum.inl stat` of
`CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenamingComposite_tail_static
    {SI : Type*}
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (eres : SI ≃ (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b ⊕ CleanKPQCopiesIndex psi7a d0Right delta1))
    (t : SI ⊕ CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (s : SI)
    (stat : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b)
    (ht : t = Sum.inl s)
    (hs : eres s = Sum.inl stat) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm
      (cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Eq29.staticPqAyzSwap _ _ _
          ((Equiv.sumCongr eres
              (Equiv.refl (CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)))
            t))) =
      Sum.inl stat := by
  subst ht
  rw [Equiv.sumCongr_apply, Sum.map_inl, hs,
    Eq29.staticPqAyzSwap_apply_static, Eq29.copiesSplitTail_static]

/-- The eq. (29) renaming sends a form-(18) variable classified as `Y₁` by `namedBlockEquiv` to
the `Y₁` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Y1Index y))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Y1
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
    (y : Fin m.toSigma.sigma1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl y)))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Y1Index (sigma2 := m.toSigma.sigma2) (sigma3 := m.toSigma.sigma3)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) y)) := by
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
    (cleanKAYZ_Y1Index (sigma2 := m.n2) (sigma3 := m.n3) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) y)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Y1 A m x y hx)

/-- The eq. (29) renaming sends a form-(18) variable classified as `Y₂` by `namedBlockEquiv` to
the `Y₂` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Y2Index y))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Y2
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
    (y : Fin m.toSigma.sigma2)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr y)))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Y2Index (sigma1 := m.toSigma.sigma1) (sigma3 := m.toSigma.sigma3)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) y)) := by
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
    (cleanKAYZ_Y2Index (sigma1 := m.n1) (sigma3 := m.n3) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) y)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Y2 A m x y hx)

/-- The eq. (29) renaming sends a form-(18) variable classified as `Y₅` by `namedBlockEquiv` to
the `Y₅` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Y5Index y))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Y5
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
    (y : Fin m.toPhi.phi5)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr y))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Y5Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
          (sigma3 := m.toSigma.sigma3) (sigma4 := m.toSigma.sigma4) (phi6 := m.toPhi.phi6) y)) := by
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
    (cleanKAYZ_Y5Index (sigma1 := m.n1) (sigma2 := m.n2) (sigma3 := m.n3)
      (sigma4 := m.n4) (phi6 := m.n6) y)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Y5 A m x y hx)

/-- The eq. (29) renaming sends a form-(18) variable classified as `Y₆` by `namedBlockEquiv` to
the `Y₆` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Y6Index y))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Y6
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
    (y : Fin m.toPhi.phi6)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inr y)))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Y6Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
          (sigma3 := m.toSigma.sigma3) (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) y)) := by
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
    (cleanKAYZ_Y6Index (sigma1 := m.n1) (sigma2 := m.n2) (sigma3 := m.n3)
      (sigma4 := m.n4) (phi5 := m.n5) y)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Y6 A m x y hx)


end

end Grassmann.Pseudorandom
