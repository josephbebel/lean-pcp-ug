import Grassmann.Pseudorandom.Eq29.Renaming.ReshuffleMixed

/-!
# The residual composite on the static positions, for abstract block equivalences

For arbitrary block equivalences `hVblk`, `evInf`, `eMix`, `epl`, `epr`, `hZ7`, the residual
composite of the equation-(29) ambient renaming (Khot–Minzer–Safra, ECCC TR18-006, §5.5; see
`Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P0` for the composite) sends the following
positions to static coordinates (`Sum.inl …`) rather than to `P` or `Q` copies: the
interactive core `Vv`, the pure-left block `Pl` (`u_Γ`, `u_Γ̄`), the mixed-left and mixed-right
blocks `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, the pure-right block `Pr` (`w`), and the two intersection blocks
`r(1)` and `g`. The concrete lemmas `eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_*`
are instances of these.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Fourier.NormalForm

noncomputable section

universe u

/-- The residual composite sends each interactive-core position (`Vv`) to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_vcore
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (vv : Vv) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm (Sum.inl vv))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each pure-left position (`Pl`, the `u_Γ`, `u_Γ̄` blocks) to a
static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_pureLeft
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (pl : Pl) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inr pl))))))) := by
  rcases epl.symm.surjective pl with ⟨u, rfl⟩
  rcases u with u | u <;>
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.apply_symm_apply]
      rfl

/-- The residual composite sends each mixed-left `Δ_{[2:m]}` position to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_deltaTail
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin deltaTail) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0)))))))))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each mixed-left `Ω₁` position to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_omega1
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin omega1) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inr i0))))))))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each mixed-left `Ω₂` position to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_omega2
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin omega2) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inr i0)))))))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each mixed-right `Δ_{[2:m]}` position to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_qDeltaTail
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin deltaTail) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inr i0)))))))))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each mixed-right `Ω₁` position to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_qOmega1
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin omega1) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inr i0))))))))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each mixed-right `Ω₂` position to a static coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_qOmega2
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin omega2) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl (eMix.symm
            (Sum.inr (Sum.inr i0)))))))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each pure-right position (`Pr`, the `w` block) to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_pureRight
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (pr : Pr) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inr pr))))))) := by
  rcases epr.symm.surjective pr with ⟨u, rfl⟩
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each first-three-intersection (`r(1)`) position to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_rRows
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin rRows) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inr (Sum.inl i0))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.coe_refl, id_eq]
  rfl

/-- The residual composite sends each fourwise-intersection (`g`) position to a static
coordinate. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_g
    {VB Vv Ml Pl Pr : Type*}
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 n7 : ℕ)
    (hVblk : VB ≃ (Vv ⊕ ((Ml ⊕ Pl) ⊕ (Ml ⊕ Pr))))
    (evInf : Vv ≃ Fin v)
    (eMix :
      Ml ≃ ((Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)))
    (epl : Pl ≃ Fin gamma ⊕ Fin gammaBar)
    (epr : Pr ≃ Fin w)
    (hZ7 : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (i0 : Fin g) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inr (Sum.inr i0))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.coe_refl, id_eq]
  rfl


end

end Grassmann.Pseudorandom
