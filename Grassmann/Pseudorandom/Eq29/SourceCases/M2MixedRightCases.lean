import Grassmann.Pseudorandom.Eq29.SourceCases.M1YCases

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `M₂` sources: the mixed-right case

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), where the inputs of `M₂x` in (26) are split into static inputs
`J₂` and the Fourier-expanded inputs `K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`. The
eq. (29) ambient renaming sends every form-(18) source of `M₂` either to a static coordinate or
to a `K₂` coordinate `eq29ClearedK2Target k` (`Eq29.AmbientRenaming.ambientRenamingM2SourceCase`).
This file proves it for the mixed-right `q` sources
(`eq29AmbientRenaming_apply_m2_mixedRight_source_cases`): the `Δ₀'`, `Δ₀''`, `Δ₁` parts go to
the `K₂` coordinates `Q0 = q_{Δ₀'}`, `Q0'' = q_{Δ₀''}`, `Q1 = q_{Δ₁}`, and the `Δ_{[2:m]}`,
`Ω₁`, `Ω₂` parts (the Lemma A.3 index sets) to static coordinates.
-/

/-- The proposition that the eq. (29) ambient renaming sends the source `src` either to a static
coordinate `Sum.inl stat` or to `Sum.inr (eq29ClearedK2Target k)` for some `k`, that is, to one
of the seven `K₂` blocks `Z₁, Z₃, Z₅, Q0, Z0, Q0'', Q1` (the coordinates `z_{Ψ₁}`, `z_{Ψ₃}`,
`z_{Ψ₅}`, `q_{Δ₀'}`, `z_{Ψ₇a}`, `q_{Δ₀''}`, `q_{Δ₁}`). It is the conclusion of the `M₂`
source-case theorem. -/
def Eq29.AmbientRenaming.ambientRenamingM2SourceCase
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
      Sum.inr (eq29ClearedK2Target (sigma2 := m.n2) (sigma4 := m.n4) k))

/-- The eq. (29) ambient source given by the mixed-right `q` variable at position `slot` of the
split `eMixSplitRouted` (`(Δ₀' ⊕ Δ₀'') ⊕ (((Δ₁ ⊕ Δ_{[2:m]}) ⊕ Ω₁) ⊕ Ω₂)`). -/
def Eq29.AmbientRenaming.mixedRightSource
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
    (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv).symm slot)))))))

/-- The mixed-right `Δ₀' = Ψ₇a` source at `i0` satisfies `ambientRenamingM2SourceCase`: it is
sent to the `K₂` coordinate `Q0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_Q0_source_case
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
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedRightSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inl (Sum.inl i0))) := by
  exact Or.inr ⟨eq29ClearedK2_Q0 i0,
    Eq29.AmbientRenaming.blockRenaming_apply_Q0 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ i0
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inl i0))))⟩

/-- The mixed-right `Δ₀''` source at `i0` satisfies `ambientRenamingM2SourceCase`: it is sent to
the `K₂` coordinate `Q0''`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_Q0pp_source_case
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
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedRightSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inl (Sum.inr i0))) := by
  exact Or.inr ⟨eq29ClearedK2_Q0pp i0,
    Eq29.AmbientRenaming.blockRenaming_apply_Q0pp A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ i0
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inr i0))))⟩

/-- The mixed-right `Δ₁` source at `i0` satisfies `ambientRenamingM2SourceCase`: it is sent to
the `K₂` coordinate `Q1`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_Q1_source_case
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
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedRightSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv
        (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))) := by
  exact Or.inr ⟨eq29ClearedK2_Q1 i0,
    Eq29.AmbientRenaming.blockRenaming_apply_Q1 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ i0
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm
          (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))))⟩

/-- The mixed-right `Δ_{[2:m]}` source at `i0` satisfies `ambientRenamingM2SourceCase`: it is
sent to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_deltaTail_source_case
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
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedRightSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv
        (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0))))) := by
  refine Or.inl ?_
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_qDeltaTail
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
    d0Right hZ7Domain eDelta0 hv hw _ _ stat
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
        m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm
          (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0)))))))
    hs⟩

/-- The mixed-right `Ω₁` source at `i0` satisfies `ambientRenamingM2SourceCase`: it is sent to
a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_omega1_source_case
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
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedRightSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inr (Sum.inl (Sum.inr i0)))) := by
  refine Or.inl ?_
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_qOmega1
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
    d0Right hZ7Domain eDelta0 hv hw _ _ stat
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
        m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inr (Sum.inl (Sum.inr i0))))))
    hs⟩

/-- The mixed-right `Ω₂` source at `i0` satisfies `ambientRenamingM2SourceCase`: it is sent to
a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_omega2_source_case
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
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.mixedRightSource A U D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv (Sum.inr (Sum.inr i0))) := by
  refine Or.inl ?_
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_qOmega2
      A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0
  exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
    d0Right hZ7Domain eDelta0 hv hw _ _ stat
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
        m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
        ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
            d0Right eDelta0 delta1Equiv).symm (Sum.inr (Sum.inr i0)))))
    hs⟩

set_option maxHeartbeats 1000000 in
/-- The mixed-right case of the `M₂` source-case theorem: every mixed-right source `mrRaw`
satisfies `ambientRenamingM2SourceCase`, by the six cases `Δ₀', Δ₀'', Δ₁, Δ_{[2:m]}, Ω₁, Ω₂`
above.

`maxHeartbeats` is raised because at the default the `isDefEq` checks in this six-way case split
time out. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_source_cases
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
    (mrRaw : NormalForm.BlockBridge.MixedRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Sum.inl (Sum.inl
        (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mrRaw))))))) := by
  obtain ⟨mrSlot, rfl⟩ : ∃ y, mrRaw =
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv).symm y :=
    ⟨Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv mrRaw,
      ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
          d0Right eDelta0 delta1Equiv).symm_apply_apply mrRaw).symm⟩
  rcases mrSlot with (i0 | i0) | ((i0 | i0) | i0) | i0
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_Q0_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_Q0pp_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_Q1_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_deltaTail_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_omega1_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_omega2_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw i0


end

end Grassmann.Pseudorandom
