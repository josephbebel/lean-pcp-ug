import Grassmann.Pseudorandom.Eq29.Renaming.ResidualEquiv

/-!
# The residual composite on the `P`, `Q`, `Z0` positions, for abstract block equivalences

The residual bijection `Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting` is a
factor of the change of variables into the static/live split of §7 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), where (29)
is written. It is by definition the composite

  `((hVblk.trans (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr))))`
    `.sumCongr hZ7).sumCongr (Equiv.refl _)).trans Eq29.routedResidualAtomEquiv …`.

The lemmas here evaluate this composite for arbitrary block equivalences `hVblk`, `evInf`,
`eMix`, `epl`, `epr`, `hZ7`: the mixed-left (`p`) positions `Δ₀'`, `Δ₀''`, `Δ₁` go to the `P0`,
`P0''`, `P1` copies (the live coordinates `p_{Δ₀'}`, `p_{Δ₀''}`, `p_{Δ₁}`), the mixed-right
(`q`) ones to the `Q0`, `Q0''`, `Q1` copies, the `Ψ₇a` positions of the `A₇` index `Ψ₇` to the
`Z0` copies (`z_{Ψ₇a}`), and the `Ψ₇b` positions to static coordinates. The concrete lemmas
`eq29AmbientResidualEquivOfSplitsWithRouting_apply_*` are instances of these.

Stating the lemmas over abstract equivalences keeps the terms small: the
`Equiv.apply_symm_apply` cancellations hold only propositionally, and `simp` performs them
quickly here but not on the concrete basis-index composite.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Fourier.NormalForm

noncomputable section

universe u

/-- The residual composite sends the `i0`-th mixed-left `Δ₀' = Ψ₇a` position to the `P0` copy
`cleanKPQ_P0Index i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P0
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
    (i0 : Fin psi7a) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm (Sum.inl (Sum.inl i0))))))))) =
      Sum.inr (cleanKPQ_P0Index i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends the `i0`-th mixed-left `Δ₀'' = d0Right` position to the `P0''`
copy `cleanKPQ_P0ppIndex i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P0pp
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
    (i0 : Fin d0Right) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm (Sum.inl (Sum.inr i0))))))))) =
      Sum.inr (cleanKPQ_P0ppIndex i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends the `i0`-th mixed-left `Δ₁` position to the `P1` copy
`cleanKPQ_P1Index i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P1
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
    (i0 : Fin delta1) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inl (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0)))))))))) )=
      Sum.inr (cleanKPQ_P1Index i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends the `i0`-th mixed-right `Δ₀' = Ψ₇a` position to the `Q0` copy
`cleanKPQ_Q0Index i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Q0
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
    (i0 : Fin psi7a) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl (eMix.symm (Sum.inl (Sum.inl i0))))))))) =
      Sum.inr (cleanKPQ_Q0Index i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends the `i0`-th mixed-right `Δ₀'' = d0Right` position to the
`Q0''` copy `cleanKPQ_Q0ppIndex i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Q0pp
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
    (i0 : Fin d0Right) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl (eMix.symm (Sum.inl (Sum.inr i0))))))))) =
      Sum.inr (cleanKPQ_Q0ppIndex i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends the `i0`-th mixed-right `Δ₁` position to the `Q1` copy
`cleanKPQ_Q1Index i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Q1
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
    (i0 : Fin delta1) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inl (eMix.symm
            (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0)))))))))) )=
      Sum.inr (cleanKPQ_Q1Index i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends the `i0`-th `Ψ₇a` position of the `Ψ₇` tail to the `Z0` copy
`cleanKPQ_Z0Index i0`. -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Z0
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
    (i0 : Fin psi7a) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inr (hZ7.symm (Sum.inl i0)))) =
      Sum.inr (cleanKPQ_Z0Index i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual composite sends each `Ψ₇b` position of the `Ψ₇` tail to a static coordinate
(its image is a `Sum.inl`). -/
theorem Eq29.AmbientRenaming.eq29ResidualRouting_abstract_psi7b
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
    (i0 : Fin psi7b) :
    Sum.isLeft
      (((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr (eMix.sumCongr epr)))).sumCongr
            hZ7).sumCongr (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inr (hZ7.symm (Sum.inr i0))))) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl


end

end Grassmann.Pseudorandom
