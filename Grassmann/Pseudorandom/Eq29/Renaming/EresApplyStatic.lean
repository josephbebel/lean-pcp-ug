import Grassmann.Pseudorandom.Eq29.Renaming.EresApplyMixed

/-!
# The residual bijection on the static blocks

The residual bijection `Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting` of the
equation-(29) ambient renaming (Khot–Minzer–Safra, ECCC TR18-006, §5.5) sends the following
source positions to static coordinates `Sum.inl stat`: the interactive core `v`, the pure-left
blocks `u_Γ`, `u_Γ̄`, the mixed-left and mixed-right blocks `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, the
pure-right block `w`, and the two intersection blocks `r(1)` and `g`. The lemmas state only that
some static coordinate is hit (`∃ stat, … = Sum.inl stat`); the exact coordinates for the
first-row blocks are computed in `Eq29.FirstRowRouting`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- The residual bijection sends each interactive-core (`v`) position of the `v`-block to a
static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_vcore
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (vv : NormalForm.BlockBridge.VIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm (Sum.inl vv)))) =
        Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_vcore _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ vv)

/-- The residual bijection sends each pure-left (`u_Γ` or `u_Γ̄`) position of the `v`-block to a
static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_pureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (pl : NormalForm.BlockBridge.PureLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inr pl)))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_pureLeft _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ pl)

/-- The residual bijection sends each mixed-left `Δ_{[2:m]}` position of the `v`-block to a
static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_deltaTail
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin deltaTail) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0))))))))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_deltaTail _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each mixed-left `Ω₁` position of the `v`-block to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_omega1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin omega1) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inr i0)))))))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_omega1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each mixed-left `Ω₂` position of the `v`-block to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_omega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin omega2) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inr i0))))))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_omega2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each mixed-right `Δ_{[2:m]}` position of the `v`-block to a
static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_qDeltaTail
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin deltaTail) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0))))))))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_qDeltaTail _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each mixed-right `Ω₁` position of the `v`-block to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_qOmega1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin omega1) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inr i0)))))))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_qOmega1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each mixed-right `Ω₂` position of the `v`-block to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_qOmega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin omega2) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inr i0))))))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_qOmega2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each pure-right (`w`) position of the `v`-block to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_pureRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (pr : NormalForm.BlockBridge.PureRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inr pr)))))) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_pureRight _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ pr)

/-- The residual bijection sends each first-three-intersection (`r(1)`) position to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_rRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin (NormalForm.BlockCounts.firstThreeIntersectionCount A)) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inr (Sum.inl i0)) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_rRows _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)

/-- The residual bijection sends each fourwise-intersection (`g`) position to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_g
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin (NormalForm.BlockCounts.fourwiseIntersectionCount A)) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inr (Sum.inr i0)) = Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_g _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)


end

end Grassmann.Pseudorandom
