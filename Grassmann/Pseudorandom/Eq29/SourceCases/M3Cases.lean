import Grassmann.Pseudorandom.Eq29.SourceCases.M2ZCases

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `M₃` sources

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), where the inputs of `M₃x` in (26) are split into static inputs
`J₃` and the Fourier-expanded inputs `K₃ = (a, (p+q)_{Δ₀∪Δ₁})`. The third-row source-case
theorem `Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_source_cases`: the eq. (29) ambient
renaming sends every source of `M₃` either to a static coordinate or to a copy coordinate
satisfying `Eq29.liveIsM3`, namely the `a` copies `A1, …, A4` (the coordinates
`a_{Σ₁}, …, a_{Σ₄}`) and the `P0/Q0/P0''/Q0''/P1/Q1` copies (`p` and `q` on `Δ₀'`, `Δ₀''`,
`Δ₁`). The `a`, mixed-left (`p`) and mixed-right (`q`) cases are separate theorems in this
file.
-/

/-- The proposition that the eq. (29) ambient renaming sends the source `src` either to a static
coordinate `Sum.inl stat` or to a copy coordinate `Sum.inr live` with `Eq29.liveIsM3 … live`.
It is the conclusion of the `M₃` source-case theorem. -/
def Eq29.AmbientRenaming.ambientRenamingM3SourceCase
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
    (∃ live, e src = Sum.inr live ∧
      Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right
        delta1 live)

set_option maxHeartbeats 5000000 in
/-- The `a` case of the `M₃` source-case theorem: every `a`-pivot source satisfies
`ambientRenamingM3SourceCase`, since it is sent to one of the copies `A1, A2, A3, A4`.

`maxHeartbeats` is raised to 5000000 for the four-way case split. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_a_source_cases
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
    (aRaw : NormalForm.BlockBridge.AIndex (Module.Basis.ofVectorSpaceIndex F2 U)) :
    Eq29.AmbientRenaming.ambientRenamingM3SourceCase A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw (Sum.inl (Sum.inl (Sum.inl aRaw))) := by
  obtain ⟨aSlot, rfl⟩ : ∃ y, aRaw = m.toSigma.equiv.symm y :=
    ⟨m.toSigma.equiv aRaw, (m.toSigma.equiv.symm_apply_apply aRaw).symm⟩
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_ablock A U m.toSigma
    m.toPhi m.toPsi (m.toSigma.equiv.symm aSlot)
  rw [Equiv.apply_symm_apply] at himg
  rcases aSlot with ((a | a) | a) | a
  · exact Or.inr ⟨Sum.inl (cleanKAYZ_A1Index (sigma2 := m.n2) (sigma3 := m.n3)
        (sigma4 := m.n4) (phi5 := m.n5) (phi6 := m.n6) a),
      Eq29.AmbientRenaming.blockRenaming_apply_A1 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ a himg,
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inl (cleanKAYZ_A1Index a))
        unfold Eq29.liveIsM3
        exact Or.inl ⟨a, rfl⟩⟩
  · exact Or.inr ⟨Sum.inl (cleanKAYZ_A2Index (sigma1 := m.n1) (sigma3 := m.n3)
        (sigma4 := m.n4) (phi5 := m.n5) (phi6 := m.n6) a),
      Eq29.AmbientRenaming.blockRenaming_apply_A2 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ a himg,
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inl (cleanKAYZ_A2Index a))
        unfold Eq29.liveIsM3
        right
        exact Or.inl ⟨a, rfl⟩⟩
  · exact Or.inr ⟨Sum.inl (cleanKAYZ_A3Index (sigma1 := m.n1) (sigma2 := m.n2)
        (sigma4 := m.n4) (phi5 := m.n5) (phi6 := m.n6) a),
      Eq29.AmbientRenaming.blockRenaming_apply_A3 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ a himg,
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inl (cleanKAYZ_A3Index a))
        unfold Eq29.liveIsM3
        right
        right
        exact Or.inl ⟨a, rfl⟩⟩
  · exact Or.inr ⟨Sum.inl (cleanKAYZ_A4Index (sigma1 := m.n1) (sigma2 := m.n2)
        (sigma3 := m.n3) (phi5 := m.n5) (phi6 := m.n6) a),
      Eq29.AmbientRenaming.blockRenaming_apply_A4 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ a himg,
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inl (cleanKAYZ_A4Index a))
        unfold Eq29.liveIsM3
        right
        right
        right
        exact Or.inl ⟨a, rfl⟩⟩

set_option maxHeartbeats 2000000 in
/-- The mixed-left case of the `M₃` source-case theorem: every mixed-left source satisfies
`ambientRenamingM3SourceCase`. The `Δ₀'`, `Δ₀''`, `Δ₁` parts go to the copies `P0`, `P0''`,
`P1`, and the `Δ_{[2:m]}`, `Ω₁`, `Ω₂` parts to static coordinates.

`maxHeartbeats` is raised because at the default the `isDefEq` checks in this six-way case split
time out. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_mixedLeft_source_cases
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
    Eq29.AmbientRenaming.ambientRenamingM3SourceCase A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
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
  · exact Or.inr ⟨Sum.inr (cleanKPQ_P0Index (d0Right := d0Right)
        (delta1 := delta1) i0),
      Eq29.AmbientRenaming.blockRenaming_apply_P0 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ i0
        (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
              d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inl i0)))),
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inr (cleanKPQ_P0Index i0))
        unfold Eq29.liveIsM3
        right
        right
        right
        right
        exact Or.inl ⟨i0, rfl⟩⟩
  · exact Or.inr ⟨Sum.inr (cleanKPQ_P0ppIndex (psi7a := psi7a)
        (delta1 := delta1) i0),
      Eq29.AmbientRenaming.blockRenaming_apply_P0pp A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ i0
        (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
              d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inr i0)))),
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inr (cleanKPQ_P0ppIndex i0))
        unfold Eq29.liveIsM3
        right
        right
        right
        right
        right
        right
        exact Or.inl ⟨i0, rfl⟩⟩
  · exact Or.inr ⟨Sum.inr (cleanKPQ_P1Index (psi7a := psi7a)
        (d0Right := d0Right) i0),
      Eq29.AmbientRenaming.blockRenaming_apply_P1 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ i0
        (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi m.toPsi
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
              d0Right eDelta0 delta1Equiv).symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0)))))),
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inr (cleanKPQ_P1Index i0))
        unfold Eq29.liveIsM3
        right
        right
        right
        right
        right
        right
        right
        right
        exact Or.inl ⟨i0, rfl⟩⟩
  · refine Or.inl ?_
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
  · refine Or.inl ?_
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
  · refine Or.inl ?_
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

set_option maxHeartbeats 2000000 in
/-- The mixed-right case of the `M₃` source-case theorem: every mixed-right source satisfies
`ambientRenamingM3SourceCase`. The `Δ₀'`, `Δ₀''`, `Δ₁` parts go to the copies `Q0`, `Q0''`,
`Q1`, and the `Δ_{[2:m]}`, `Ω₁`, `Ω₂` parts to static coordinates.

`maxHeartbeats` is raised because at the default this six-way case split times out (at
`isDefEq` and `whnf`). -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_mixedRight_source_cases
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
    Eq29.AmbientRenaming.ambientRenamingM3SourceCase A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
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
  · exact Or.inr ⟨Sum.inr (cleanKPQ_Q0Index (d0Right := d0Right)
        (delta1 := delta1) i0),
      Eq29.AmbientRenaming.blockRenaming_apply_Q0 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ i0
        (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
              d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inl i0)))),
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inr (cleanKPQ_Q0Index i0))
        unfold Eq29.liveIsM3
        right
        right
        right
        right
        right
        exact Or.inl ⟨i0, rfl⟩⟩
  · exact Or.inr ⟨Sum.inr (cleanKPQ_Q0ppIndex (psi7a := psi7a)
        (delta1 := delta1) i0),
      Eq29.AmbientRenaming.blockRenaming_apply_Q0pp A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ i0
        (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
              d0Right eDelta0 delta1Equiv).symm (Sum.inl (Sum.inr i0)))),
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inr (cleanKPQ_Q0ppIndex i0))
        unfold Eq29.liveIsM3
        right
        right
        right
        right
        right
        right
        right
        exact Or.inl ⟨i0, rfl⟩⟩
  · exact Or.inr ⟨Sum.inr (cleanKPQ_Q1Index (psi7a := psi7a)
        (d0Right := d0Right) i0),
      Eq29.AmbientRenaming.blockRenaming_apply_Q1 A hPairDis m D delta1 deltaTail omega1
        omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
        eDelta0 hv hw _ i0
        (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi m.toPsi
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
              d0Right eDelta0 delta1Equiv).symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0)))))),
      by
        change Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1 (Sum.inr (cleanKPQ_Q1Index i0))
        unfold Eq29.liveIsM3
        right
        right
        right
        right
        right
        right
        right
        right
        right
        exact ⟨i0, rfl⟩⟩
  · refine Or.inl ?_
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
  · refine Or.inl ?_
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
  · refine Or.inl ?_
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

set_option maxHeartbeats 5000000 in
/--
**`M₃` sources go to static or `M₃` copy coordinates.**

The eq. (29) ambient renaming sends every source `src` with `Eq29.sourceIsM3 A U src` either to
a static coordinate or to a copy coordinate satisfying `Eq29.liveIsM3`: the `a` copies
`A1/A2/A3/A4` and the `P0/Q0/P0''/Q0''/P1/Q1` copies. This is the third-row analogue of
the `M₁`/`M₂` source-case theorems, stated with the predicate `Eq29.liveIsM3` instead of a `K₃`
target map.

`maxHeartbeats` is raised to 5000000 for the full case split.
-/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_source_cases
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
    (hM3 : Eq29.sourceIsM3 A U src) :
    Eq29.AmbientRenaming.ambientRenamingM3SourceCase A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw src := by
  rcases src with (x | r) | g
  · rcases x with aRaw | ((vRaw | ((mlRaw | plRaw) | (mrRaw | prRaw))) | (yRaw | zRaw))
    · -- `a`: the matched copies A1/A2/A3/A4.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_a_source_cases A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
        psi7b d0Right hZ7Domain eDelta0 hv hw aRaw
    · -- `v`-core: not in `M₃`.
      exact absurd hM3 not_false
    · -- mixed-left `p`: P0/P0''/P1 copies, Δtail/Ω static.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_mixedLeft_source_cases A
        hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw mlRaw
    · -- pure-left `u` → static.
      refine Or.inl ?_
      obtain ⟨stat, hs⟩ :=
        Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_pureLeft
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw plRaw
      exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right hZ7Domain eDelta0 hv hw _ _ stat
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
            m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi m.toPsi
            plRaw))
        hs⟩
    · -- mixed-right `q`: Q0/Q0''/Q1 copies, Δtail/Ω static.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_mixedRight_source_cases A
        hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw mrRaw
    · -- pure-right `w` → static.
      refine Or.inl ?_
      obtain ⟨stat, hs⟩ :=
        Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_pureRight
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw prRaw
      exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right hZ7Domain eDelta0 hv hw _ _ stat
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
            m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureRight A U m.toSigma m.toPhi m.toPsi
            prRaw))
        hs⟩
    · -- `y`-tail: not in `M₃`.
      exact absurd hM3 not_false
    · -- `z`-tail: not in `M₃`.
      exact absurd hM3 not_false
  · -- first-three intersection `r` → static.
    refine Or.inl ?_
    obtain ⟨stat, hs⟩ :=
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_rRows
        A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw r
    exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw _ _ stat
      (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F3
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
          m.toPsi) _ r) hs⟩
  · -- fourwise intersection `g` → static.
    refine Or.inl ?_
    obtain ⟨stat, hs⟩ :=
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_g
        A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw g
    exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw _ _ stat
      (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F4
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
          m.toPsi) _ g) hs⟩


end

end Grassmann.Pseudorandom
