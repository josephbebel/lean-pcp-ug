import Grassmann.Pseudorandom.Eq29.Renaming.ResidualEquiv
import Grassmann.Pseudorandom.Eq30.StaticPQ.Shear

/-!
# Static `P`/`Q` coordinates of the eq. (29) residual renaming

The eq. (29) residual renaming of Khot–Minzer–Safra (§5.5) sends the mixed-complement sources
in the `Δtail`, `Ω₁`, `Ω₂` sub-blocks of the `P` and `Q` copies to static coordinates. This file
identifies the six named static coordinates (`cleanKStaticPrivatePIndex`,
`cleanKStaticPrivateQIndex`) they are sent to; the eq. (30) `P/Q` shear needs these coordinates,
not only the fact that the images are static.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The position, in the mixed block
`(Fin psi7a ⊕ Fin d0Right) ⊕ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)` shared by
the `P` and `Q` copies, of a static `Δtail`, `Ω₁` or `Ω₂` coordinate. -/
def Eq29.StaticPQWiring.privateStaticFineSlot
    (psi7a d0Right delta1 deltaTail omega1 omega2 : ℕ) :
    CleanKStaticPrivatePQIndex deltaTail omega1 omega2 →
      (Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)
  | Sum.inl (Sum.inl i) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))
  | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl (Sum.inr i))
  | Sum.inr i => Sum.inr (Sum.inr i)

/-- The residual reshuffle sends the mixed-left source at position `privateStaticFineSlot slot`
to the static `P` coordinate `cleanKStaticPrivatePIndex … slot`. -/
theorem Eq29.StaticPQWiring.eq29ResidualRouting_abstract_privateP
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl
            (eMix.symm
              (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1
                deltaTail omega1 omega2 slot)))))))) =
      Sum.inl
        (cleanKStaticPrivatePIndex g (rRows + 0 + 0 + 0) v deltaTail omega1 omega2
          gamma gammaBar w psi7b slot) := by
  rcases slot with (i0 | i0) | i0 <;>
    simp only [Eq29.StaticPQWiring.privateStaticFineSlot, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply,
      cleanKStaticPrivatePIndex] <;>
    rfl

/-- The residual reshuffle sends the mixed-right source at position `privateStaticFineSlot slot`
to the static `Q` coordinate `cleanKStaticPrivateQIndex … slot`. -/
theorem Eq29.StaticPQWiring.eq29ResidualRouting_abstract_privateQ
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl
            (eMix.symm
              (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1
                deltaTail omega1 omega2 slot)))))))) =
      Sum.inl
        (cleanKStaticPrivateQIndex g (rRows + 0 + 0 + 0) v deltaTail omega1 omega2
          gamma gammaBar w psi7b slot) := by
  rcases slot with (i0 | i0) | i0 <;>
    simp only [Eq29.StaticPQWiring.privateStaticFineSlot, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply,
      cleanKStaticPrivateQIndex] <;>
    rfl

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the mixed-left
`Δtail` source `i0` to the static coordinate `cleanKStaticDeltaTailPIndex … i0`. -/
theorem Eq29.StaticPQWiring.eq29AmbientResidual_apply_deltaTailP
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
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
      d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin deltaTail) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1
                  omega2 psi7a d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0))))))))))) =
      Sum.inl
        (cleanKStaticDeltaTailPIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  change _ =
    Sum.inl
      (cleanKStaticPrivatePIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b
        (Sum.inl (Sum.inl i0)))
  exact
    Eq29.StaticPQWiring.eq29ResidualRouting_abstract_privateP
      (NormalForm.BlockCounts.fourwiseIntersectionCount A)
      (NormalForm.BlockCounts.firstThreeIntersectionCount A)
      v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A)
      (Eq29.ResidualSplits.coreIntersectionSplit A v hv)
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
        psi7a d0Right eDelta0 delta1Equiv)
      (Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma)
      ((Fintype.equivFin _).trans (finCongr (by
        rw [hw, NormalForm.BlockCounts.pureRightCount, Nat.card_eq_fintype_card])))
      hZ7Domain
      (Sum.inl (Sum.inl i0))

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the mixed-left
source at position `privateStaticFineSlot slot` to the static `P` coordinate
`cleanKStaticPrivatePIndex … slot`. -/
theorem Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateP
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
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
      d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1
                  omega2 psi7a d0Right eDelta0 delta1Equiv).symm
                (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1
                  deltaTail omega1 omega2 slot)))))))) =
      Sum.inl
        (cleanKStaticPrivatePIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b slot) := by
  exact
    Eq29.StaticPQWiring.eq29ResidualRouting_abstract_privateP
      (NormalForm.BlockCounts.fourwiseIntersectionCount A)
      (NormalForm.BlockCounts.firstThreeIntersectionCount A)
      v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A)
      (Eq29.ResidualSplits.coreIntersectionSplit A v hv)
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
        psi7a d0Right eDelta0 delta1Equiv)
      (Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma)
      ((Fintype.equivFin _).trans (finCongr (by
        rw [hw, NormalForm.BlockCounts.pureRightCount, Nat.card_eq_fintype_card])))
      hZ7Domain slot

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the mixed-right
source at position `privateStaticFineSlot slot` to the static `Q` coordinate
`cleanKStaticPrivateQIndex … slot`. -/
theorem Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateQ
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
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
      d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1
                  omega2 psi7a d0Right eDelta0 delta1Equiv).symm
                (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1
                  deltaTail omega1 omega2 slot)))))))) =
      Sum.inl
        (cleanKStaticPrivateQIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b slot) := by
  exact
    Eq29.StaticPQWiring.eq29ResidualRouting_abstract_privateQ
      (NormalForm.BlockCounts.fourwiseIntersectionCount A)
      (NormalForm.BlockCounts.firstThreeIntersectionCount A)
      v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A)
      (Eq29.ResidualSplits.coreIntersectionSplit A v hv)
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
        psi7a d0Right eDelta0 delta1Equiv)
      (Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma)
      ((Fintype.equivFin _).trans (finCongr (by
        rw [hw, NormalForm.BlockCounts.pureRightCount, Nat.card_eq_fintype_card])))
      hZ7Domain slot

end

end Grassmann.Pseudorandom
