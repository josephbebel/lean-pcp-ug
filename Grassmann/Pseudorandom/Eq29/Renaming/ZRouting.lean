import Grassmann.Pseudorandom.Eq29.Renaming.YRouting

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `Z`-block routing of the eq. (29) renaming

Values of the eq. (29) ambient renaming
`Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting` (Khot–Minzer–Safra §5.5) on the
`Z`-classified form-(18) variables: `Z₁`, `Z₃`, `Z₅` land in their `A,Y,Z` copy slots of
`CleanKAmbientSplitIndex`; a `Z₇` variable lands in the `P,Q` copy slot `cleanKPQ_Z0Index` if
it lies in the `Ψ₇a` half of `hZ7Domain`, and in a static coordinate if it lies in the `Ψ₇b`
half. The file also computes the matched-copies factor
`NormalForm.BlockCount.matchedAYZCopies_withIntersections` on the `V`-block and on the two
intersection blocks, which it sends to the residual side.
-/

/-- The eq. (29) renaming sends a form-(18) variable classified as `Z₁` by `namedBlockEquiv` to
the `Z₁` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Z1Index z))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Z1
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
    (z : Fin m.toSigma.sigma1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl z)))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Z1Index (sigma2 := m.toSigma.sigma2) (sigma3 := m.toSigma.sigma3)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) z)) := by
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
    (cleanKAYZ_Z1Index (sigma2 := m.n2) (sigma3 := m.n3) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) z)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Z1 A m x z hx)

/-- The eq. (29) renaming sends a form-(18) variable classified as `Z₃` by `namedBlockEquiv` to
the `Z₃` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Z3Index z))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Z3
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
    (z : Fin m.toSigma.sigma3)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr z)))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Z3Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
          (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) z)) := by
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
    (cleanKAYZ_Z3Index (sigma1 := m.n1) (sigma2 := m.n2) (sigma4 := m.n4)
      (phi5 := m.n5) (phi6 := m.n6) z)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Z3 A m x z hx)

/-- The eq. (29) renaming sends a form-(18) variable classified as `Z₅` by `namedBlockEquiv` to
the `Z₅` copy slot `Sum.inr (Sum.inl (cleanKAYZ_Z5Index z))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Z5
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
    (z : Fin m.toPhi.phi5)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr z))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inl
        (cleanKAYZ_Z5Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
          (sigma3 := m.toSigma.sigma3) (sigma4 := m.toSigma.sigma4) (phi6 := m.toPhi.phi6) z)) := by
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
    (cleanKAYZ_Z5Index (sigma1 := m.n1) (sigma2 := m.n2) (sigma3 := m.n3)
      (sigma4 := m.n4) (phi6 := m.n6) z)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Z5 A m x z hx)

/-- The eq. (29) renaming sends a `Z₇` variable lying in the `Ψ₇a` half of the split `hZ7Domain`
to the `P,Q` copy slot `Sum.inr (Sum.inr (cleanKPQ_Z0Index i0))` of `CleanKAmbientSplitIndex`. -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_Z0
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
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (hZ7Domain.symm (Sum.inl i0)))))) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl x)) =
      Sum.inr (Sum.inr (cleanKPQ_Z0Index i0)) := by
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
    (cleanKPQ_Z0Index i0)
    (Eq29.AmbientRenaming.matchedAYZ_apply_Z7 A m x (hZ7Domain.symm (Sum.inl i0)) hx)
    (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Z0 A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0
      delta1Equiv hgamma hv hw i0)

/-- The eq. (29) renaming sends a `Z₇` variable lying in the `Ψ₇b` half of the split `hZ7Domain`
to some static coordinate `Sum.inl stat` of `CleanKAmbientSplitIndex` (an existence
statement). -/
theorem Eq29.AmbientRenaming.blockRenaming_apply_static_psi7b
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
    (i0 : Fin psi7b)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (hZ7Domain.symm (Sum.inr i0)))))) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
          deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
          d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
          rfl rfl rfl rfl rfl rfl
          (Sum.inl (Sum.inl x)) =
        Sum.inl stat := by
  obtain ⟨stat, hs⟩ :=
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_psi7b
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  refine ⟨stat, ?_⟩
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
      (Sum.inl (Sum.inl x)))
    _
    stat
    (Eq29.AmbientRenaming.matchedAYZ_apply_Z7 A m x (hZ7Domain.symm (Sum.inr i0)) hx)
    hs

/--
A form-(18) variable `x` that the named-block relabeling sends into the `V`-block
(`namedBlockEquiv x = Sum.inr (Sum.inl v)`) is not an `A,Y,Z` copy:
`NormalForm.BlockCount.matchedAYZCopies_withIntersections` sends it to the residual `V` slot
`Sum.inl (Sum.inl (Sum.inl v))`, on which the residual
equivalence `Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting` acts next. This is
the first step of the routing of the `P`-classified variables; compare
`matchedAYZCopies_withIntersections_apply_Yblock`. -/
theorem Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (x : X) (v : V)
    (h : namedBlockEquiv x = Sum.inr (Sum.inl v)) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv matchedCopies
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inl (Sum.inl (Sum.inl v)) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

/-- `NormalForm.BlockCount.matchedAYZCopies_withIntersections` sends the first-three-intersection
block `Sum.inl (Sum.inr f3)` to the residual slot `Sum.inl (Sum.inr (Sum.inl f3))`. -/
theorem Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F3
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (f3 : F3) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv matchedCopies
        (Sum.inl (Sum.inr f3) : (X ⊕ F3) ⊕ F4) =
      Sum.inl (Sum.inr (Sum.inl f3)) :=
  rfl

/-- `NormalForm.BlockCount.matchedAYZCopies_withIntersections` sends the fourwise-intersection
block `Sum.inr f4` to the residual slot `Sum.inl (Sum.inr (Sum.inr f4))`. -/
theorem Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F4
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (f4 : F4) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv matchedCopies
        (Sum.inr f4 : (X ⊕ F3) ⊕ F4) =
      Sum.inl (Sum.inr (Sum.inr f4)) :=
  rfl


end

end Grassmann.Pseudorandom
