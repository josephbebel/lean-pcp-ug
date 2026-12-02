import Grassmann.Pseudorandom.Eq29.Renaming.NamedBlockEquivApply

/-!
# Row classification of the named source blocks

For the equation-(29) ambient renaming of §5.5 of Khot–Minzer–Safra (ECCC TR18-006), this file
shows which named source blocks are variables of the first, second or third row
(`Eq29.sourceIsM1`, `Eq29.sourceIsM2`, `Eq29.sourceIsM3`): mixed-left and `Y`-tail sources are in
`M₁`; core, mixed-right, pure-right and `Z`-tail sources are in `M₂`; mixed-left and
mixed-right sources are in `M₃`. It then proves `eq29AmbientRenaming_m1Routing`, which provides
the `M₁` sources of the seven `K₁` blocks together with a `FirstRowBlockRouting` for the ambient
renaming `eq29AmbientRenamingOfSplitsWithRouting`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- **Mixed-left sources are in `M₁`.** The form-(18) variable obtained from a mixed-left
`p` position of the `v`-block through `namedBlockEquiv.symm` is a first-row variable: its
position in `CoreTailFullVariableIndex` is a `p/u` leaf, on which
`NormalForm.FirstThree.coreTailFullVariableIsFirstRow` holds. These are the sources of the
`P0`, `P0''`, `P1` blocks. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM1_of_mixedLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (mlRaw : NormalForm.BlockBridge.MixedLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM1 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl mlRaw))))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl mlRaw)))))) =
        Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mlRaw)))) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U σ φ ψ mlRaw).symm
  rw [hEq]
  exact trivial

/-- **`Y`-tail sources are in `M₁`.** The form-(18) variable obtained from a `Y`-tail position
through `namedBlockEquiv.symm` is a first-row variable: its position in
`CoreTailFullVariableIndex` is a `y` leaf, on which
`NormalForm.FirstThree.coreTailFullVariableIsFirstRow` holds. These are the sources of the
`Y1`, `Y2`, `Y5`, `Y6` blocks. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM1_of_yblock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (y : (((Fin φ.phi1 ⊕ Fin φ.phi2) ⊕ Fin φ.phi5) ⊕ Fin φ.phi6)) :
    Eq29.sourceIsM1 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inr (Sum.inl y)))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inr (Sum.inl y))) =
        Sum.inr (Sum.inr (Sum.inl (φ.equiv.symm y))) :=
    (Equiv.symm_apply_eq _).mpr
      ((Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock A U σ φ ψ (φ.equiv.symm y)).trans
        (congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t)))
          (φ.equiv.apply_symm_apply y))).symm
  rw [hEq]
  exact trivial

/-- Each interactive-core (`v`) source is a second-row (`M₂`) variable. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM2_of_vcore
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (vRaw : NormalForm.BlockBridge.VIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM2 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inl vRaw))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inl vRaw)))) =
        Sum.inr (Sum.inl (Sum.inl vRaw)) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore A U σ φ ψ vRaw).symm
  rw [hEq]
  exact trivial

/-- Each mixed-right `q` source is a second-row (`M₂`) variable. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM2_of_mixedRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (mrRaw : NormalForm.BlockBridge.MixedRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM2 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl mrRaw))))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl mrRaw)))))) =
        Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mrRaw)))) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U σ φ ψ mrRaw).symm
  rw [hEq]
  exact trivial

/-- Each pure-right (`w`) source is a second-row (`M₂`) variable. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM2_of_pureRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (prRaw : NormalForm.BlockBridge.PureRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM2 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inr prRaw))))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inr prRaw)))))) =
        Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr prRaw)))) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureRight A U σ φ ψ prRaw).symm
  rw [hEq]
  exact trivial

/-- Each `Z`-tail source is a second-row (`M₂`) variable. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM2_of_zblock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (z : ((Fin ψ.psi1 ⊕ Fin ψ.psi3) ⊕ Fin ψ.psi5) ⊕ Fin ψ.psi7) :
    Eq29.sourceIsM2 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inr (Sum.inr z)))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inr (Sum.inr z))) =
        Sum.inr (Sum.inr (Sum.inr (ψ.equiv.symm z))) :=
    (Equiv.symm_apply_eq _).mpr
      ((Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U σ φ ψ (ψ.equiv.symm z)).trans
        (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
          (ψ.equiv.apply_symm_apply z))).symm
  rw [hEq]
  exact trivial

/-- Each mixed-left `p` source is a third-row (`M₃`) variable. These are the sources of the
`P0`, `P0''`, `P1` halves of the matched `p + q` coordinates. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM3_of_mixedLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (mlRaw : NormalForm.BlockBridge.MixedLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM3 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl mlRaw))))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl mlRaw)))))) =
        Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mlRaw)))) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U σ φ ψ mlRaw).symm
  rw [hEq]
  exact trivial

/-- Each mixed-right `q` source is a third-row (`M₃`) variable. These are the sources of the
`Q0`, `Q0''`, `Q1` halves of the matched `p + q` coordinates. -/
theorem Eq29.AmbientRenaming.ambientSourceIsM3_of_mixedRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (mrRaw : NormalForm.BlockBridge.MixedRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM3 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl mrRaw))))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl mrRaw)))))) =
        Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mrRaw)))) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U σ φ ψ mrRaw).symm
  rw [hEq]
  exact trivial

/--
**First-row routing of the ambient renaming.** There are source maps `sP0`, `sP0pp`, `sP1`,
`sY1`, `sY2`, `sY5`, `sY6` into `Eq29.AmbientSourceIndex A U`, all taking values in `M₁`, such
that the ambient renaming `eq29AmbientRenamingOfSplitsWithRouting` satisfies
`FirstRowBlockRouting` for them: each is sent to the corresponding `K₁` block.

The sources are `Y = namedBlockEquiv.symm ∘ (Y-block injection)` and
`P = namedBlockEquiv.symm ∘ vBlockBasisIndexEquiv.symm ∘ eMixSplitRouted.symm ∘
(P-block injection)`; the routing facts are `blockRenaming_apply_Y{1,2,5,6}` and
`blockRenaming_apply_P{0,0pp,1}`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_m1Routing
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
    (hw : w = NormalForm.BlockCounts.pureRightCount A) :
    ∃ (sP0 : Fin psi7a → Eq29.AmbientSourceIndex A U)
      (sP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U)
      (sP1 : Fin delta1 → Eq29.AmbientSourceIndex A U)
      (sY1 : Fin m.n1 → Eq29.AmbientSourceIndex A U)
      (sY2 : Fin m.n2 → Eq29.AmbientSourceIndex A U)
      (sY5 : Fin m.n5 → Eq29.AmbientSourceIndex A U)
      (sY6 : Fin m.n6 → Eq29.AmbientSourceIndex A U),
      (∀ i, Eq29.sourceIsM1 A U (sP0 i)) ∧
      (∀ i, Eq29.sourceIsM1 A U (sP0pp i)) ∧
      (∀ i, Eq29.sourceIsM1 A U (sP1 i)) ∧
      (∀ i, Eq29.sourceIsM1 A U (sY1 i)) ∧
      (∀ i, Eq29.sourceIsM1 A U (sY2 i)) ∧
      (∀ i, Eq29.sourceIsM1 A U (sY5 i)) ∧
      (∀ i, Eq29.sourceIsM1 A U (sY6 i)) ∧
      FirstRowBlockRouting
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1
        (Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
          deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
          d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
          rfl rfl rfl rfl rfl rfl)
        sP0 sP0pp sP1 sY1 sY2 sY5 sY6 := by
  refine
    ⟨fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inl i))))))))))),
      fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inr i))))))))))),
      fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))))))))))),
      fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))))),
      fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))),
      fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i))))))),
      fun i => Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
              m.toSigma m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))),
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_mixedLeft A U
        m.toSigma m.toPhi m.toPsi _,
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_mixedLeft A U
        m.toSigma m.toPhi m.toPsi _,
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_mixedLeft A U
        m.toSigma m.toPhi m.toPsi _,
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_yblock A U
        m.toSigma m.toPhi m.toPsi _,
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_yblock A U
        m.toSigma m.toPhi m.toPsi _,
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_yblock A U
        m.toSigma m.toPhi m.toPsi _,
      fun _ => Eq29.AmbientRenaming.ambientSourceIsM1_of_yblock A U
        m.toSigma m.toPhi m.toPsi _,
      ?_⟩
  refine
    { routeP0 := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_P0 A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _)
      routeP0pp := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_P0pp A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _)
      routeP1 := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_P1 A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _)
      routeY1 := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_Y1 A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _)
      routeY2 := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_Y2 A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _)
      routeY5 := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_Y5 A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _)
      routeY6 := fun i =>
        Eq29.AmbientRenaming.blockRenaming_apply_Y6 A hPairDis m D delta1 deltaTail omega1
          omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
          eDelta0 hv hw _ i (Equiv.apply_symm_apply _ _) }


end

end Grassmann.Pseudorandom
