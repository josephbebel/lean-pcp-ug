import Grassmann.Pseudorandom.Eq29.SourceCases.M3Cases

/-!
# Which cleaned `K` coordinates the row sources reach

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): the inputs of (26) are split into `(J_s, K_s)`, and the *cleaned `K`
variables* (`CleanKVariableIndex`, the *live* coordinates) are the `K_s` inputs with their
`σ(·)` terms removed. For the ambient renaming `e = eq29AmbientRenamingOfSplitsWithRouting`,
this file shows that if a live coordinate `Sum.inr live` pulls back under `e` to a source
variable of `M₁` (resp. `M₂`, `M₃`), then `live` is a `K₁` target `eq29ClearedK1Target k`
(resp. a `K₂` target `eq29ClearedK2Target k`, an `M₃` coordinate in the sense of
`Eq29.liveIsM3`). The live blocks are named by variable and index set: `Y1 = y_{Φ₁}`,
`A1 = a_{Σ₁}`, …, `P0 = p_{Δ₀'}`, `P0'' = p_{Δ₀''}`, `P1 = p_{Δ₁}`, and similarly `Q0`, `Q0''`,
`Q1` for `q`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
**`M₁` sources reach only `K₁` targets.** Let `e` be the ambient renaming
`Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting …`. If the source coordinate
`e.symm (Sum.inr live)` lies in `M₁` (`Eq29.sourceIsM1`), then `live` is one of the seven `K₁`
target coordinates `eq29ClearedK1Target k` (the blocks `Y1, Y2, Y5, Y6, P0, P0'', P1`).

This supplies the `m1LiveSupport` field of `Basis26.RoutingData`. The proof applies the case
split `Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_source_cases`: every `M₁` source is sent
either to a static coordinate `Sum.inl …`, which is impossible here since
`e (e.symm (Sum.inr live)) = Sum.inr live`, or to a `K₁` target, which then equals `live`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_live_is_K1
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
    (live :
      CleanKVariableIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1)
    (hM1 :
      Eq29.sourceIsM1 A U
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
            d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
            rfl rfl rfl rfl rfl rfl).symm (Sum.inr live))) :
    ∃ k,
      eq29ClearedK1Target (sigma3 := m.n3) (sigma4 := m.n4) k = live := by
  have hmap :
      Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
          deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
          d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
          rfl rfl rfl rfl rfl rfl
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
            d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
            rfl rfl rfl rfl rfl rfl).symm (Sum.inr live)) = Sum.inr live :=
    Equiv.apply_symm_apply _ _
  rcases Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_source_cases A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
      hZ7Domain eDelta0 hv hw _ hM1 with ⟨stat, hstat⟩ | ⟨k, hk⟩
  · -- A static image contradicts `e (e.symm (Sum.inr live)) = Sum.inr live`.
    rw [hstat] at hmap
    exact absurd hmap (by simp)
  · -- A `K₁` image gives `eq29ClearedK1Target k = live` by injectivity of `Sum.inr`.
    rw [hk] at hmap
    exact ⟨k, (Sum.inr.inj hmap)⟩

/--
**`M₂` sources reach only `K₂` targets.** If the coordinate `Sum.inr live` of the ambient
renaming pulls back to a source in `M₂` (`Eq29.sourceIsM2`), then `live` is a `K₂` target
`eq29ClearedK2Target k`.
-/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_live_is_K2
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
    (live :
      CleanKVariableIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1)
    (hM2 :
      Eq29.sourceIsM2 A U
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
            d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
            rfl rfl rfl rfl rfl rfl).symm (Sum.inr live))) :
    ∃ k,
      eq29ClearedK2Target (sigma2 := m.n2) (sigma4 := m.n4) k = live := by
  have hmap :
      Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
          deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
          d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
          rfl rfl rfl rfl rfl rfl
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
            d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
            rfl rfl rfl rfl rfl rfl).symm (Sum.inr live)) = Sum.inr live :=
    Equiv.apply_symm_apply _ _
  rcases Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m2_source_cases A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
      hZ7Domain eDelta0 hv hw _ hM2 with ⟨stat, hstat⟩ | ⟨k, hk⟩
  · rw [hstat] at hmap
    exact absurd hmap (by simp)
  · rw [hk] at hmap
    exact ⟨k, (Sum.inr.inj hmap)⟩

/--
**`M₃` sources reach only `M₃` coordinates.** If the coordinate `Sum.inr live` of the ambient
renaming pulls back to a source in `M₃` (`Eq29.sourceIsM3`), then `live` is one of the `M₃`
coordinates of `Eq29.liveIsM3`: an `a` copy `A1, …, A4` (`a_{Σ₁}, …, a_{Σ₄}`) or a
`P0, Q0, P0'', Q0'', P1, Q1` copy.
-/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_live_is_M3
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
    (live :
      CleanKVariableIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1)
    (hM3 :
      Eq29.sourceIsM3 A U
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
            d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
            rfl rfl rfl rfl rfl rfl).symm (Sum.inr live))) :
    Eq29.liveIsM3 m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right
      delta1 live := by
  have hmap :
      Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
          deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
          d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
          rfl rfl rfl rfl rfl rfl
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
            d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
            rfl rfl rfl rfl rfl rfl).symm (Sum.inr live)) = Sum.inr live
      := Equiv.apply_symm_apply _ _
  rcases Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_source_cases A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
      hZ7Domain eDelta0 hv hw _ hM3 with
    ⟨stat, hstat⟩ | ⟨live', hliveMap, hlive⟩
  · rw [hstat] at hmap
    exact absurd hmap (by simp)
  · rw [hliveMap] at hmap
    have hEq : live' = live := Sum.inr.inj hmap
    rw [hEq] at hlive
    exact hlive
end

end Grassmann.Pseudorandom
