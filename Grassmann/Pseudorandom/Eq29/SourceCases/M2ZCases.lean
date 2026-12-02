import Grassmann.Pseudorandom.Eq29.SourceCases.M2MixedRightCases

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `M₂` sources: the `Z`-tail case and the full case analysis

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The *`Z`-tail* is the block of form-(18) variables `z`, split by
the Lemma A.2 index sets as `Z₁, Z₃, Z₅, Z₇` (the variables `z_{Ψ₁}`, `z_{Ψ₃}`, `z_{Ψ₅}`,
`z_{Ψ₇}`); §5.5 Step 2 splits `Ψ₇ = Ψ₇a ∪ Ψ₇b`. This file proves the `Z`-tail case of the `M₂`
source-case theorem (`Z₁, Z₃, Z₅` and the `Ψ₇a` part of `Z₇` go to `K₂` coordinates, the
`Ψ₇b` part of `Z₇` to static coordinates), and the theorem itself,
`Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_source_cases`: the eq. (29) ambient
renaming sends every source of `M₂` to a static coordinate or to a `K₂` coordinate, i.e. one of
the inputs `K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})` of `λ₂`.
-/

/-- The eq. (29) ambient source given by the `Z`-tail variable at position `slot` of the
`Ψ`-partition `m.toPsi` (`((Z₁ ⊕ Z₃) ⊕ Z₅) ⊕ Z₇`). -/
def Eq29.AmbientRenaming.zSource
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
    (slot : ((Fin m.n1 ⊕ Fin m.n3) ⊕ Fin m.n5) ⊕ Fin m.n7) :
    Eq29.AmbientSourceIndex A U :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (m.toPsi.equiv.symm slot)))))

/-- `namedBlockEquiv` sends the `Z`-tail variable `ψ.equiv.symm z` to the `Z`-block entry
`Sum.inr (Sum.inr (Sum.inr z))`. -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock_slot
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
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inr (Sum.inr (ψ.equiv.symm z)))) =
      Sum.inr (Sum.inr (Sum.inr z)) := by
  exact
    (Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U σ φ ψ (ψ.equiv.symm z)).trans
      (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
        (ψ.equiv.apply_symm_apply z))

/-- The `Z₁` source satisfies `ambientRenamingM2SourceCase`: it is sent to
the `K₂` coordinate `Z1`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z1_source_case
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
    (z : Fin m.n1) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.zSource A m (Sum.inl (Sum.inl (Sum.inl z)))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inl (Sum.inl (Sum.inl z)))
  exact Or.inr ⟨eq29ClearedK2_Z1 z,
    Eq29.AmbientRenaming.blockRenaming_apply_Z1 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ z himg⟩

/-- The `Z₃` source satisfies `ambientRenamingM2SourceCase`: it is sent to
the `K₂` coordinate `Z3`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z3_source_case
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
    (z : Fin m.n3) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.zSource A m (Sum.inl (Sum.inl (Sum.inr z)))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inl (Sum.inl (Sum.inr z)))
  exact Or.inr ⟨eq29ClearedK2_Z3 z,
    Eq29.AmbientRenaming.blockRenaming_apply_Z3 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ z himg⟩

/-- The `Z₅` source satisfies `ambientRenamingM2SourceCase`: it is sent to
the `K₂` coordinate `Z5`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z5_source_case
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
    (z : Fin m.n5) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.zSource A m (Sum.inl (Sum.inr z))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inl (Sum.inr z))
  exact Or.inr ⟨eq29ClearedK2_Z5 z,
    Eq29.AmbientRenaming.blockRenaming_apply_Z5 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ z himg⟩

/-- A `Z₇` source in the `Ψ₇a` part satisfies `ambientRenamingM2SourceCase`: it is sent to
the `K₂` coordinate `Z0 = z_{Ψ₇a}`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z0_source_case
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
    (z0 : Fin psi7a) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.zSource A m (Sum.inr (hZ7Domain.symm (Sum.inl z0)))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inr (hZ7Domain.symm (Sum.inl z0)))
  exact Or.inr ⟨eq29ClearedK2_Z0 z0,
    Eq29.AmbientRenaming.blockRenaming_apply_Z0 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ z0 himg⟩

/-- A `Z₇` source in the `Ψ₇b` part satisfies `ambientRenamingM2SourceCase`: it is sent to
a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_zStatic_source_case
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
    (zStatic : Fin psi7b) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.zSource A m (Sum.inr (hZ7Domain.symm (Sum.inr zStatic)))) := by
  refine Or.inl ?_
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inr (hZ7Domain.symm (Sum.inr zStatic)))
  obtain ⟨stat, hs⟩ :=
    Eq29.AmbientRenaming.blockRenaming_apply_static_psi7b A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw _ zStatic himg
  exact ⟨stat, hs⟩

set_option maxHeartbeats 1000000 in
/-- The `Z`-tail case of the `M₂` source-case theorem: every `Z`-tail source satisfies
`ambientRenamingM2SourceCase`, by the five cases `Z1/Z3/Z5/Z0/zStatic` above.

`maxHeartbeats` is raised because at the default this five-way case split times out at
`whnf`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z_source_cases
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
    (zRaw : NormalForm.BlockBridge.ZIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr zRaw))))) := by
  obtain ⟨zSlot, rfl⟩ : ∃ z, zRaw = m.toPsi.equiv.symm z :=
    ⟨m.toPsi.equiv zRaw, (m.toPsi.equiv.symm_apply_apply zRaw).symm⟩
  rcases zSlot with ((z | z) | z) | z7
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z1_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw z
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z3_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw z
  · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z5_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw z
  · obtain ⟨z7Slot, rfl⟩ : ∃ y, z7 = hZ7Domain.symm y :=
      ⟨hZ7Domain z7, (hZ7Domain.symm_apply_apply z7).symm⟩
    rcases z7Slot with z0 | zStatic
    · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z0_source_case
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw z0
    · exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_zStatic_source_case
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw zStatic

set_option maxHeartbeats 1000000 in
/--
**`M₂` sources go to static or `K₂` coordinates.**

The eq. (29) ambient renaming sends every source `src` with `Eq29.sourceIsM2 A U src` either to
a static coordinate or to one of the seven `K₂` blocks `Z1/Z3/Z5/Q0/Z0/Q0''/Q1`
(`Sum.inr (eq29ClearedK2Target k)`). This is the second-row analogue of
`Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_source_cases`; the proof is by cases on the
block of `src`, using the mixed-right and `Z`-tail cases above.

`maxHeartbeats` is raised because at the default the full case split times out. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_source_cases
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
    (hM2 : Eq29.sourceIsM2 A U src) :
    Eq29.AmbientRenaming.ambientRenamingM2SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw src := by
  rcases src with (x | r) | g
  · rcases x with a | ((vRaw | ((mlRaw | plRaw) | (mrRaw | prRaw))) | (yRaw | zRaw))
    · exact absurd hM2 not_false
    · -- `v`-core → static.
      refine Or.inl ?_
      obtain ⟨stat, hs⟩ :=
        Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_vcore
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw vRaw
      exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right hZ7Domain eDelta0 hv hw _ _ stat
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
            m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore A U m.toSigma m.toPhi m.toPsi vRaw))
        hs⟩
    · -- mixed-left `p`: not in `M₂`.
      exact absurd hM2 not_false
    · -- pure-left `u`: not in `M₂`.
      exact absurd hM2 not_false
    · -- mixed-right `q`.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_mixedRight_source_cases
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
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
    · -- `y`-tail: not in `M₂`.
      exact absurd hM2 not_false
    · -- `z`-tail.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_z_source_cases
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw zRaw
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
