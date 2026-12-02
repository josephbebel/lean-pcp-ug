import Grassmann.Pseudorandom.Eq29.Renaming.SourceClassification

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `M₁` sources: the mixed-left case

The eq. (29) ambient renaming of Khot–Minzer–Safra (§5.5) sends every form-(18) source of the
first row `M₁` either to a static coordinate or to a `K₁` coordinate `eq29ClearedK1Target k`
(`Eq29.AmbientRenaming.ambientRenamingM1SourceCase`). This file proves it for the mixed-left `p`
sources (`eq29AmbientRenaming_apply_m1_mixedLeft_source_cases`): the `Δ₀'`, `Δ₀''`, `Δ₁` parts go
to the `K₁` coordinates `P0`, `P0''`, `P1`, and the `Δ_{[2:m]}`, `Ω₁`, `Ω₂` parts to static
coordinates. It also defines the sources `mixedLeftSource` and `ySource` used in the case
analysis.
-/

/--
The proposition that the eq. (29) ambient renaming sends the source `src` either to a static
coordinate `Sum.inl stat` or to `Sum.inr (eq29ClearedK1Target k)` for some `k`, that is, to one
of the seven `K₁` blocks `Y₁, Y₂, Y₅, Y₆, P0, P0'', P1`. It is the conclusion of the `M₁`
source-case theorem `eq29AmbientRenaming_apply_m1_source_cases`.
-/
def Eq29.AmbientRenaming.ambientRenamingM1SourceCase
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
    (src : Eq29.AmbientSourceIndex A U) : Prop :=
  let e :=
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
      rfl rfl rfl rfl rfl rfl
  (∃ stat, e src = Sum.inl stat) ∨
    (∃ k, e src =
      Sum.inr (eq29ClearedK1Target (sigma3 := m.n3) (sigma4 := m.n4) k))

/-- The eq. (29) ambient source given by the mixed-left `p` variable at position `slot` of the
split `eMixSplitRouted` (`(Δ₀' ⊕ Δ₀'') ⊕ (((Δ₁ ⊕ Δ_{[2:m]}) ⊕ Ω₁) ⊕ Ω₂)`). -/
def Eq29.AmbientRenaming.mixedLeftSource
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 psi7a d0Right : ℕ)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (slot : (Fin psi7a ⊕ Fin d0Right) ⊕
      (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)) :
    Eq29.AmbientSourceIndex A U :=
  Sum.inl (Sum.inl
    (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl
      ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv).symm slot)))))))

/-- The eq. (29) ambient source given by the `Y`-tail variable at position `slot` of the
`Φ`-partition `m.toPhi` (`((Y₁ ⊕ Y₂) ⊕ Y₅) ⊕ Y₆`). -/
def Eq29.AmbientRenaming.ySource
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (slot : ((Fin m.n1 ⊕ Fin m.n2) ⊕ Fin m.n5) ⊕ Fin m.n6) :
    Eq29.AmbientSourceIndex A U :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (m.toPhi.equiv.symm slot)))))

/-- The mixed-left `Δ₀' = Ψ₇a` source at `i0` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `P0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_P0_source_case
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
    (i0 : Fin psi7a) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedLeftSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inl (Sum.inl i0))) := by
  exact Or.inr ⟨eq29ClearedK1_P0 i0,
    Eq29.AmbientRenaming.blockRenaming_apply_P0 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ i0
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inl i0))))⟩

/-- The mixed-left `Δ₀''` source at `i0` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `P0''`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_P0pp_source_case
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
    (i0 : Fin d0Right) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedLeftSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inl (Sum.inr i0))) := by
  exact Or.inr ⟨eq29ClearedK1_P0pp i0,
    Eq29.AmbientRenaming.blockRenaming_apply_P0pp A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ i0
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inr i0))))⟩

/-- The mixed-left `Δ₁` source at `i0` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `P1`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_P1_source_case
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
    (i0 : Fin delta1) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedLeftSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv
        (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))) := by
  exact Or.inr ⟨eq29ClearedK1_P1 i0,
    Eq29.AmbientRenaming.blockRenaming_apply_P1 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ i0
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm
          (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))))⟩

/-- The mixed-left `Δ_{[2:m]}` source at `i0` satisfies `ambientRenamingM1SourceCase`: it is sent to
a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_deltaTail_source_case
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
    (i0 : Fin deltaTail) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedLeftSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv
        (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0))))) := by
  refine Or.inl ?_
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_deltaTail
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
    d0Right hZ7Domain eDelta0 hv hw _ _ stat
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
    (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
      m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm
          (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0)))))))
    hs⟩

/-- The mixed-left `Ω₁` source at `i0` satisfies `ambientRenamingM1SourceCase`: it is sent to
a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_omega1_source_case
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
    (i0 : Fin omega1) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedLeftSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inr (Sum.inl (Sum.inr i0)))) := by
  refine Or.inl ?_
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_omega1
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
    d0Right hZ7Domain eDelta0 hv hw _ _ stat
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
    (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
      m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inr (Sum.inl (Sum.inr i0))))))
    hs⟩

/-- The mixed-left `Ω₂` source at `i0` satisfies `ambientRenamingM1SourceCase`: it is sent to
a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_omega2_source_case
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
    (i0 : Fin omega2) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedLeftSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inr (Sum.inr i0))) := by
  refine Or.inl ?_
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_omega2
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
    d0Right hZ7Domain eDelta0 hv hw _ _ stat
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
    (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
      m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inr (Sum.inr i0)))))
    hs⟩

set_option maxHeartbeats 1000000 in
/--
The mixed-left case of the `M₁` source-case theorem
`Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_source_cases`: every mixed-left source
`mlRaw` satisfies `ambientRenamingM1SourceCase`. The proof splits `mlRaw` into its six
sub-blocks `Δ₀', Δ₀'', Δ₁, Δ_{[2:m]}, Ω₁, Ω₂` and applies the lemmas above.

`maxHeartbeats` is raised because at the default the `isDefEq` checks in this six-way case split
against the `ambientRenamingM1SourceCase` target time out. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_source_cases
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
    (mlRaw : NormalForm.BlockBridge.MixedLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Sum.inl (Sum.inl
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mlRaw))))))) := by
  obtain ⟨mlSlot, rfl⟩ : ∃ y, mlRaw =
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv).symm y :=
    ⟨Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv mlRaw,
      ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
          d0Right eDelta0 delta1Equiv).symm_apply_apply mlRaw).symm⟩
  rcases mlSlot with (i0 | i0) | ((i0 | i0) | i0) | i0
  · -- Δ₀' = Ψ₇a → P0.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_P0_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · -- Δ₀'' = d0Right → P0''.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_P0pp_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · -- Δ₁ → P1.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_P1_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · -- Δ_{[2:m]} → static.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_deltaTail_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · -- Ω₁ → static.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_omega1_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · -- Ω₂ → static.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_omega2_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0


end

end Grassmann.Pseudorandom
