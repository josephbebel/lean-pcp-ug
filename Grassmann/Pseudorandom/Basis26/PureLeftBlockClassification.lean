import Grassmann.Pseudorandom.Basis26.SecondRowSupport.Basic
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.Basic

/-!
# The pure-left (`u`) family lies in `M1Block` and `M3Block`

In basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (Section 5.5), the coordinates are grouped into blocks, whose sizes are recorded in
`data.HN.carriers` for `data : Basis26.NormalForm A`. This file proves that the pure-left
blocks `Γ` and `Γ̄` of equation (26) are contained in `M1Block` and `M3Block` and are disjoint
from `M2Block`. Hence the internal `Γ`/`Γ̄` re-split performed by
`Basis26.NormalForm.pureLeftIndexTransport` preserves membership in every `M_jBlock`.

## Proof outline

The routing is explicit. The field `Basis26.RoutingData.blockRenaming_apply_pureLeft` and its
proof `Eq29.FirstRowRouting.eq29AmbientRenaming_apply_pureLeft` state that the eq. (29) ambient
renaming sends the form-(18) source

```text
Sum.inl (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))
```

to `Sum.inl (cleanKStaticGammaIndex …)` or `Sum.inl (cleanKStaticGammaBarIndex …)` according
to the construction's pure-left split. So both blocks `Γ` and `Γ̄` have their preimages in the
single form-(18) variable family `u` = `GeneratedFactorFirstThreePureLeftVariable`: `Γ`/`Γ̄` is
a split of the `u` family, not of `u` against some other family.

The family `u` sits at `Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr _))))` of
`CoreTailFullVariableIndex A B C α = α ⊕ ((v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) ⊕ (y ⊕ z))`, i.e. inside
the `(p ⊕ u)` summand, on which `NormalForm.FirstThree.coreTailFullVariableIsFirstRow` is
`True`, `…IsThirdRow` is `True` and `…IsSecondRow` is `False`. This matches eq. (26) of the
paper: `M₁ = {v,p,u,y}`, `M₂ = {v,q,w,z}`, `M₃ = {a,p,q,u,w}` are unions of whole variable
families, and `u` belongs to `M₁` and `M₃` only.

(In eq. (19), `Γ` = `A₁₂ = {u_i + σ(v,w)}` and `Γ̄` = `A₁₃ = basis(rowspan(M₄) ∩ Span(v,w))`
involve `v` and `w`; in the block indexing used here `v` and `w` are their own blocks, and the
`Γ`/`Γ̄` pair carries only the `u` axis.)
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2
    (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
      NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}

/-! ### The `u` family is `M₁`, `M₃`, and not `M₂` -/

/-- The pure-left `u` variable is an `M₁` form-(18) variable (eq. (26):
`M₁ = {v,p,u,y}`). -/
theorem Basis26.isFirstRowVariable_pureLeftVariable
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Basis26.isFirstRowVariable
      (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) :=
  trivial

/-- The pure-left `u` variable is an `M₃` form-(18) variable (eq. (26):
`M₃ = {a,p,q,u,w}`). -/
theorem Basis26.isThirdRowVariable_pureLeftVariable
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Basis26.isThirdRowVariable
      (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) :=
  trivial

/-- The pure-left `u` variable is not an `M₂` form-(18) variable (eq. (26):
`M₂ = {v,q,w,z}`). -/
theorem Basis26.not_isSecondRowVariable_pureLeftVariable
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    ¬ Basis26.isSecondRowVariable
      (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) :=
  fun h => h

/-! ### The same three facts on the eq. (29) ambient source index -/

/-- The eq. (29) source coordinate of a pure-left `u` variable is `M₁`. -/
theorem Eq29.sourceIsM1_pureLeftVariable
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Eq29.sourceIsM1 A U
      (Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))) :=
  trivial

/-- The eq. (29) source coordinate of a pure-left `u` variable is `M₃`. -/
theorem Eq29.sourceIsM3_pureLeftVariable
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Eq29.sourceIsM3 A U
      (Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))) :=
  trivial

/-- The eq. (29) source coordinate of a pure-left `u` variable is not `M₂`. -/
theorem Eq29.not_sourceIsM2_pureLeftVariable
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    ¬ Eq29.sourceIsM2 A U
      (Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))) :=
  fun h => h

/-! ### Pure-left routing for an arbitrary block renaming

Stated over an arbitrary block renaming `e` together with the pure-left routing fact the §5.5
construction proves about it (`Basis26.RoutingData.blockRenaming_apply_pureLeft`), so it applies
to `data.blockSplitEquiv`. -/

section CarrierSide

variable {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}

/-- The `Γ` block coordinate pulls back to a pure-left `u` source. -/
theorem Basis26.blockRenaming_symm_gamma_eq_pureLeftVariable
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (pureLeftIndexEquiv :
      NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ≃
        Fin gamma ⊕ Fin gammaBar)
    (hpl :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        e (Sum.inl (Sum.inl
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))) =
          Sum.elim
            (fun gammaIndex =>
              Sum.inl (cleanKStaticGammaIndex g rRows v deltaTail omega1 omega2
                gamma gammaBar w psi7b gammaIndex))
            (fun gammaBarIndex =>
              Sum.inl (cleanKStaticGammaBarIndex g rRows v deltaTail omega1 omega2
                gamma gammaBar w psi7b gammaBarIndex))
            (pureLeftIndexEquiv pl))
    (k : Fin gamma) :
    e.symm (Sum.inl (cleanKStaticGammaIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b k)) =
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U
          (pureLeftIndexEquiv.symm (Sum.inl k)))) := by
  have h := hpl (pureLeftIndexEquiv.symm (Sum.inl k))
  rw [pureLeftIndexEquiv.apply_symm_apply] at h
  exact (Equiv.symm_apply_eq e).2 h.symm

/-- The `Γ̄` block coordinate pulls back to a pure-left `u` source. -/
theorem Basis26.blockRenaming_symm_gammaBar_eq_pureLeftVariable
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (pureLeftIndexEquiv :
      NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ≃
        Fin gamma ⊕ Fin gammaBar)
    (hpl :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        e (Sum.inl (Sum.inl
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))) =
          Sum.elim
            (fun gammaIndex =>
              Sum.inl (cleanKStaticGammaIndex g rRows v deltaTail omega1 omega2
                gamma gammaBar w psi7b gammaIndex))
            (fun gammaBarIndex =>
              Sum.inl (cleanKStaticGammaBarIndex g rRows v deltaTail omega1 omega2
                gamma gammaBar w psi7b gammaBarIndex))
            (pureLeftIndexEquiv pl))
    (k : Fin gammaBar) :
    e.symm (Sum.inl (cleanKStaticGammaBarIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b k)) =
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U
          (pureLeftIndexEquiv.symm (Sum.inr k)))) := by
  have h := hpl (pureLeftIndexEquiv.symm (Sum.inr k))
  rw [pureLeftIndexEquiv.apply_symm_apply] at h
  exact (Equiv.symm_apply_eq e).2 h.symm

end CarrierSide

/-! ### Pure-left routing on `Basis26.NormalForm`

`data.blockSplitEquiv.symm '' (Γ ⊕ Γ̄)` is contained in `M1Block` and in `M3Block`, and is
disjoint from `M2Block`. So the internal `Γ`/`Γ̄` re-split of
`Basis26.NormalForm.pureLeftIndexTransport` preserves membership in every `M_jBlock`. -/

section NormalFormLevel

variable (data : Basis26.NormalForm A)

/-- The `Γ` block coordinate pulls back to a pure-left `u` source. -/
theorem Basis26.NormalForm.blockSplitEquiv_symm_gamma
    (k : Fin data.HN.carriers.gamma) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) =
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A data.U
          (data.pureLeftIndexEquiv.symm (Sum.inl k)))) :=
  Basis26.blockRenaming_symm_gamma_eq_pureLeftVariable A data.U
    data.blockSplitEquiv data.pureLeftIndexEquiv
    data.blockSplitEquiv_apply_pureLeft k

/-- The `Γ̄` block coordinate pulls back to a pure-left `u` source. -/
theorem Basis26.NormalForm.blockSplitEquiv_symm_gammaBar
    (k : Fin data.HN.carriers.gammaBar) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaBarIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) =
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A data.U
          (data.pureLeftIndexEquiv.symm (Sum.inr k)))) :=
  Basis26.blockRenaming_symm_gammaBar_eq_pureLeftVariable A data.U
    data.blockSplitEquiv data.pureLeftIndexEquiv
    data.blockSplitEquiv_apply_pureLeft k

/-- Every `Γ` coordinate lies in `M1Block`. -/
theorem Basis26.NormalForm.gamma_mem_M1Block (k : Fin data.HN.carriers.gamma) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) ∈ data.M1Block := by
  rw [data.blockSplitEquiv_symm_gamma k]
  trivial

/-- Every `Γ̄` coordinate lies in `M1Block`. -/
theorem Basis26.NormalForm.gammaBar_mem_M1Block (k : Fin data.HN.carriers.gammaBar) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaBarIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) ∈ data.M1Block := by
  rw [data.blockSplitEquiv_symm_gammaBar k]
  trivial

/-- Every `Γ` coordinate lies in `M3Block`. -/
theorem Basis26.NormalForm.gamma_mem_M3Block (k : Fin data.HN.carriers.gamma) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) ∈ data.M3Block := by
  rw [data.blockSplitEquiv_symm_gamma k]
  trivial

/-- Every `Γ̄` coordinate lies in `M3Block`. -/
theorem Basis26.NormalForm.gammaBar_mem_M3Block (k : Fin data.HN.carriers.gammaBar) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaBarIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) ∈ data.M3Block := by
  rw [data.blockSplitEquiv_symm_gammaBar k]
  trivial

/-- No `Γ` coordinate lies in `M2Block`. -/
theorem Basis26.NormalForm.gamma_notMem_M2Block (k : Fin data.HN.carriers.gamma) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) ∉ data.M2Block := by
  rw [data.blockSplitEquiv_symm_gamma k]
  exact fun h => h

/-- No `Γ̄` coordinate lies in `M2Block`. -/
theorem Basis26.NormalForm.gammaBar_notMem_M2Block
    (k : Fin data.HN.carriers.gammaBar) :
    data.blockSplitEquiv.symm (Sum.inl (cleanKStaticGammaBarIndex
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b k)) ∉ data.M2Block := by
  rw [data.blockSplitEquiv_symm_gammaBar k]
  exact fun h => h

end NormalFormLevel

end Grassmann.Pseudorandom
