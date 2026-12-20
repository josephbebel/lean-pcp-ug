import Grassmann.Pseudorandom.Eq29.Renaming.SourceClassification
import Grassmann.Pseudorandom.Eq29.FirstRow.Coordinates
import Grassmann.Pseudorandom.Eq29.ResidualSplits
import Grassmann.Pseudorandom.Eq29.Routing.StaticPQWiring

/-!
# First-row coordinates of the residual renaming

The ambient coordinates of the Section 7 normal form of Khot–Minzer–Safra (ECCC TR18-006)
split into the *static* summand `CleanKAmbientStaticIndex` (generated rows, tail rows, the
`Γ`, `Γ̄` blocks, `w`, `ψ₇ᵇ`) and the summand of cleaned `K` variables. This file computes
where the residual atom equivalence `Eq29.routedResidualAtomEquiv` sends each source block
that feeds the first input row of the equation-(26) display:

* eight lemmas `eq29ResidualRouting_abstract_exact_*` evaluate the abstract composite on the
  fourwise intersection `g`, the first-three intersection `r(1)`, the interactive core `v`,
  the mixed-left blocks `Δtail`, `Ω₁`, `Ω₂`, and the pure-left blocks `Γ`, `Γ̄`;
* five lemmas `eq29AmbientResidualEquiv_apply_exact_*` specialize them to
  `Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting`;
* `eq29AmbientRenaming_semanticFirstRow_isM1` shows that every coordinate of the first-row
  display `firstInputRowCleanKTarget` pulls back to a source coordinate lying in `M₁`
  (`Eq29.sourceIsM1`).
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The abstract residual composite sends the `i0`-th fourwise-intersection source to the
static coordinate `cleanKStaticGIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_g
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
    (i0 : Fin g) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inr (Sum.inr i0)) =
      Sum.inl (cleanKStaticGIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
        omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.coe_refl, id_eq]
  rfl

/-- The abstract residual composite sends the `i0`-th first-three-intersection source to the
static `r(1)` coordinate `cleanKStaticRRowsIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_rRows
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
    (i0 : Fin rRows) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inr (Sum.inl i0)) =
      Sum.inl (cleanKStaticRRowsIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
        omega2 gamma gammaBar w psi7b (Fin.cast (by omega) i0)) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.coe_refl, id_eq, cleanKStaticRRowsIndex]
  rfl

/-- The abstract residual composite sends the `i0`-th interactive-core source to the static
`v` coordinate `cleanKStaticVIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_vcore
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
    (i0 : Fin v) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm (Sum.inl (evInf.symm i0))))) =
      Sum.inl (cleanKStaticVIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
        omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.apply_symm_apply]
  rfl

/-- The abstract residual composite sends the `i0`-th mixed-left `Δtail` source to the static
`P`-coordinate `cleanKStaticDeltaTailPIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_deltaTail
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
    (i0 : Fin deltaTail) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0))))))))))) =
      Sum.inl (cleanKStaticDeltaTailPIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The abstract residual composite sends the `i0`-th mixed-left `Ω₁` source to the static
`P`-coordinate `cleanKStaticOmega1PIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_omega1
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
    (i0 : Fin omega1) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inr i0)))))))))) =
      Sum.inl (cleanKStaticOmega1PIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The abstract residual composite sends the `i0`-th mixed-left `Ω₂` source to the static
`P`-coordinate `cleanKStaticOmega2PIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_omega2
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
    (i0 : Fin omega2) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inr i0))))))))) =
      Sum.inl (cleanKStaticOmega2PIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The abstract residual composite sends the `i0`-th pure-left `Γ` source to the static
coordinate `cleanKStaticGammaIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_gamma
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
    (i0 : Fin gamma) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inr (epl.symm (Sum.inl i0)))))))) =
      Sum.inl (cleanKStaticGammaIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The abstract residual composite sends the `i0`-th pure-left `Γ̄` source to the static
coordinate `cleanKStaticGammaBarIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_gammaBar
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
    (i0 : Fin gammaBar) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inr (epl.symm (Sum.inr i0)))))))) =
      Sum.inl (cleanKStaticGammaBarIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the `i0`-th
fourwise-intersection source to the static coordinate `cleanKStaticGIndex … i0`. -/
theorem Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_g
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
    (i0 : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw (Sum.inr (Sum.inr i0)) =
      Sum.inl (cleanKStaticGIndex
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_g _ _ _ _ _ _ _ _ _
    _ _ _ _ _ (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
      d0Right eDelta0 delta1Equiv) _ _ _ i0

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the
pure-left `Γ` source to the static coordinate `cleanKStaticGammaIndex`. -/
theorem Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gamma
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
    (i0 : Fin gamma) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inr
              ((Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma).symm
                (Sum.inl i0)))))))) =
      Sum.inl (cleanKStaticGammaIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact
    Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_gamma _ _ _ _ _ _ _ _ _
      _ _ _ _ _ (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv) _ _ _ i0

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the
pure-left `Γ̄` source to the static coordinate `cleanKStaticGammaBarIndex`. -/
theorem Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gammaBar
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
    (i0 : Fin gammaBar) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inr
              ((Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma).symm
                (Sum.inr i0)))))))) =
      Sum.inl (cleanKStaticGammaBarIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact
    Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_gammaBar _ _ _ _ _ _ _ _ _
      _ _ _ _ _ (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
        d0Right eDelta0 delta1Equiv) _ _ _ i0

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the
interactive-core source to the static `v` coordinate `cleanKStaticVIndex`. -/
theorem Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_v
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
    (i0 : Fin v) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inl
              ((Eq29.ResidualSplits.coreIntersectionSplit A v hv).symm i0))))) =
      Sum.inl (cleanKStaticVIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_vcore _ _ _ _ _ _ _
    _ _ _ _ _ _ _ (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
      d0Right eDelta0 delta1Equiv) _ _ _ i0

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the
first-three-intersection source to the static `r(1)` coordinate `cleanKStaticRRowsIndex`. -/
theorem Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_rRows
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
    (i0 : Fin (NormalForm.BlockCounts.firstThreeIntersectionCount A)) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw (Sum.inr (Sum.inl i0)) =
      Sum.inl (cleanKStaticRRowsIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b
        (Fin.cast (by omega) i0)) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_rRows _ _ _ _ _ _ _
    _ _ _ _ _ _ _ (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
      d0Right eDelta0 delta1Equiv) _ _ _ i0

/-- A named interactive-core source is a first-row (`M1`) source. -/
theorem Eq29.FirstRowRouting.ambientSourceIsM1_of_vcore
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (vv : NormalForm.BlockBridge.VIndex
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM1 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
          m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm (Sum.inl vv))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
          m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm (Sum.inl vv)))) =
        Sum.inr (Sum.inl (Sum.inl vv)) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore A U m.toSigma m.toPhi
        m.toPsi vv).symm
  rw [hEq]
  exact trivial

/-- A named pure-left source is a first-row (`M1`) source. -/
theorem Eq29.FirstRowRouting.ambientSourceIsM1_of_pureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (pl : NormalForm.BlockBridge.PureLeftIndex
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.sourceIsM1 A U
      (Sum.inl (Sum.inl
        ((NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
          m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
              (Sum.inr (Sum.inl (Sum.inr pl))))))))) := by
  have hEq :
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
          m.toPhi m.toPsi).symm
          (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
              (Sum.inr (Sum.inl (Sum.inr pl)))))) =
        Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pl)))) :=
    (Equiv.symm_apply_eq _).mpr
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi
        m.toPsi pl).symm
  rw [hEq]
  exact trivial

/-- Every coordinate of the equation-(26) first-row display `firstInputRowCleanKTarget`
pulls back through the ambient renaming `eq29AmbientRenamingOfSplitsWithRouting` to a source
coordinate in `M₁` (`Eq29.sourceIsM1`). The adapted first-row basis of the Section 5
construction is built from this. -/
theorem Eq29.FirstRowRouting.eq29AmbientRenaming_semanticFirstRow_isM1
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
    (delta1 deltaTail omega1 omega2 gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A) :
    ∀ row : FirstInputRowsIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v psi7a d0Right delta1 deltaTail omega1 omega2 gamma gammaBar
        m.n1 m.n2 m.n5 m.n6,
      Eq29.sourceIsM1 A U
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
          delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
          psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
          hv hw rfl rfl rfl rfl rfl rfl).symm
          (firstInputRowCleanKTarget
            (NormalForm.BlockCounts.fourwiseIntersectionCount A)
            (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
            v psi7a d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
            psi7b m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 row)) := by
  let bRen :=
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
      psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
      hv hw rfl rfl rfl rfl rfl rfl
  change ∀ row, Eq29.sourceIsM1 A U
    (bRen.symm (firstInputRowCleanKTarget
      (NormalForm.BlockCounts.fourwiseIntersectionCount A)
      (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
      v psi7a d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w psi7b
      m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 row))
  obtain ⟨sP0, sP0pp, sP1, sY1, sY2, sY5, sY6, hsP0M1, hsP0ppM1,
      hsP1M1, hsY1M1, hsY2M1, hsY5M1, hsY6M1, hLive⟩ :=
    Eq29.AmbientRenaming.eq29AmbientRenaming_m1Routing A hPairDis m D delta1
      deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
      psi7b d0Right hZ7Domain eDelta0 hv hw
  change FirstRowBlockRouting
    (NormalForm.BlockCounts.fourwiseIntersectionCount A)
    (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
    v deltaTail omega1 omega2 gamma gammaBar w psi7b m.n1 m.n2 m.n3 m.n4
    m.n5 m.n6 psi7a d0Right delta1 bRen sP0 sP0pp sP1 sY1 sY2 sY5 sY6 at hLive
  have hPrivate : ∀ slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2,
      Eq29.sourceIsM1 A U
        (bRen.symm (Sum.inl (cleanKStaticPrivatePIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b slot))) := by
    intro slot
    let ml := (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1
      omega2 psi7a d0Right eDelta0 delta1Equiv).symm
      (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1 deltaTail
        omega1 omega2 slot)
    let src : Eq29.AmbientSourceIndex A U :=
      Sum.inl (Sum.inl
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl ml))))))
    have hroute : bRen src = Sum.inl (cleanKStaticPrivatePIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b slot) := by
      change
        Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
          delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
          psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
          hv hw rfl rfl rfl rfl rfl rfl src = _
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw src _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma
            m.toPhi m.toPsi ml))
        (Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateP A D m.n7 delta1
          deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw slot)
    rw [← hroute, bRen.symm_apply_apply]
    exact trivial
  have hGamma : ∀ gammaRow : Fin gamma,
      Eq29.sourceIsM1 A U
        (bRen.symm (Sum.inl (cleanKStaticGammaIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b gammaRow))) := by
    intro gammaRow
    let pl := (Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma).symm
      (Sum.inl gammaRow)
    let src : Eq29.AmbientSourceIndex A U :=
      Sum.inl (Sum.inl
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pl))))))
    have hroute : bRen src = Sum.inl (cleanKStaticGammaIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b gammaRow) := by
      change
        Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
          delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
          psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
          hv hw rfl rfl rfl rfl rfl rfl src = _
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw src _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi
            m.toPsi pl))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gamma A D m.n7
          delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
          d0Right hZ7Domain eDelta0 delta1Equiv hgamma hv hw gammaRow)
    rw [← hroute, bRen.symm_apply_apply]
    exact trivial
  have hGammaBar : ∀ gammaBarRow : Fin gammaBar,
      Eq29.sourceIsM1 A U
        (bRen.symm (Sum.inl (cleanKStaticGammaBarIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b gammaBarRow))) := by
    intro gammaBarRow
    let pl := (Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma).symm
      (Sum.inr gammaBarRow)
    let src : Eq29.AmbientSourceIndex A U :=
      Sum.inl (Sum.inl
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pl))))))
    have hroute : bRen src = Sum.inl (cleanKStaticGammaBarIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b gammaBarRow) := by
      change
        Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
          delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
          psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
          hv hw rfl rfl rfl rfl rfl rfl src = _
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw src _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi
            m.toPsi pl))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gammaBar A D
          m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
          d0Right hZ7Domain eDelta0 delta1Equiv hgamma hv hw gammaBarRow)
    rw [← hroute, bRen.symm_apply_apply]
    exact trivial
  intro row
  rcases row with ((((((((((((((row | row) | row) | row) | row) | row) | row) |
    row) | row) | row) | row) | row) | row) | row) | row)
  · let src : Eq29.AmbientSourceIndex A U := Sum.inr row
    have hroute : bRen src =
        Sum.inl (cleanKStaticGIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b row) := by
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw src
        (Sum.inr (Sum.inr row)) _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F4
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ row)
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_g A D m.n7 delta1
          deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw row)
    change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inl (cleanKStaticGIndex _ _ _ _ _ _ _ _ _ _ row)))
    rw [← hroute, bRen.symm_apply_apply]
    exact trivial
  · let base : Fin (NormalForm.BlockCounts.firstThreeIntersectionCount A) :=
      Fin.cast (by omega) row
    let src : Eq29.AmbientSourceIndex A U := Sum.inl (Sum.inr base)
    have hroute : bRen src =
        Sum.inl (cleanKStaticRRowsIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b row) := by
      have h := Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis
        m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw src
        (Sum.inr (Sum.inl base))
        (cleanKStaticRRowsIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b
          (Fin.cast (by omega) base))
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F3
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ base)
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_rRows A D m.n7
          delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
          d0Right hZ7Domain eDelta0 delta1Equiv hgamma hv hw base)
      change bRen src = _ at h
      convert h using 1 ; simp [base] ; try rfl
    change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inl (cleanKStaticRRowsIndex _ _ _ _ _ _ _ _ _ _ row)))
    rw [← hroute, bRen.symm_apply_apply]
    exact trivial
  · let vv := (Eq29.ResidualSplits.coreIntersectionSplit A v hv).symm row
    let src : Eq29.AmbientSourceIndex A U :=
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl vv))))
    have hroute : bRen src =
        Sum.inl (cleanKStaticVIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b row) := by
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw src _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore A U m.toSigma m.toPhi
            m.toPsi vv))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_v A D m.n7 delta1
          deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw row)
    change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inl (cleanKStaticVIndex _ _ _ _ _ _ _ _ _ _ row)))
    rw [← hroute, bRen.symm_apply_apply]
    exact trivial
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inr (cleanKPQ_P0Index row))))
    have hEq : bRen.symm (Sum.inr (Sum.inr (cleanKPQ_P0Index row))) =
        sP0 row := by
      rw [← hLive.routeP0 row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsP0M1 row
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex row))))
    have hEq : bRen.symm (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex row))) =
        sP0pp row := by
      rw [← hLive.routeP0pp row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsP0ppM1 row
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inr (cleanKPQ_P1Index row))))
    have hEq : bRen.symm (Sum.inr (Sum.inr (cleanKPQ_P1Index row))) =
        sP1 row := by
      rw [← hLive.routeP1 row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsP1M1 row
  · exact hPrivate (Sum.inl (Sum.inl row))
  · exact hPrivate (Sum.inl (Sum.inr row))
  · exact hPrivate (Sum.inr row)
  · exact hGamma row
  · exact hGammaBar row
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y1Index row))))
    have hEq : bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y1Index row))) =
        sY1 row := by
      rw [← hLive.routeY1 row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsY1M1 row
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y2Index row))))
    have hEq : bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y2Index row))) =
        sY2 row := by
      rw [← hLive.routeY2 row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsY2M1 row
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y5Index row))))
    have hEq : bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y5Index row))) =
        sY5 row := by
      rw [← hLive.routeY5 row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsY5M1 row
  · change Eq29.sourceIsM1 A U
      (bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y6Index row))))
    have hEq : bRen.symm (Sum.inr (Sum.inl (cleanKAYZ_Y6Index row))) =
        sY6 row := by
      rw [← hLive.routeY6 row]
      exact bRen.symm_apply_apply _
    rw [hEq]
    exact hsY6M1 row

end Grassmann.Pseudorandom
