import Grassmann.Pseudorandom.Basis26.FirstRow.PhysicalVectorReadout
import Grassmann.Pseudorandom.Basis26.FirstRow.SelectedIndices
import Grassmann.Pseudorandom.Basis26.Genuine.SelectedAtoms
import Grassmann.Pseudorandom.Basis26.SelectedCorrection
import Grassmann.Pseudorandom.Basis26.Routing.Data
import Grassmann.Pseudorandom.Eq29.FirstRow.Layout

/-!
# The selected physical first-row family

This file constructs the `Qt ⊕ K1` family of rows of `M₁` used for `Term₁` in the proof of
Lemma 7.2 (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). Here `Qt` is the block of static coordinates private to `M₁` in
`Term₁` (`r(1) ∖ r(3)`, `p_{Δ_[2:m]}`, `p_{Ω₁}`, `p_{Ω₂}`, `v` and `u_{Γ̄}`, the last written
`GammaBar`), and `K1` is the live block `K₁ = (p_{Δ₀∪Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆})` of
the §7 split of the inputs of (26), whose seven blocks are the seven `K1` roles. The family
comes with a *dual readout*, a coordinate readout whose matrix against the family is the
identity (the Kronecker law).

There are two families.

* `firstSelectedFamilyForm18` is the form-(18) family: every non-GammaBar
  member is a literal form-(18) `ambientBasis` vector.  Its Kronecker law and its
  rowspace membership are proved, and it is used for the reference record of
  `Basis26.exists_normalForm`.  As explained in `Grassmann.Pseudorandom.Basis26.Genuine.QtRows`,
  form-(18) `p`-axis rows are not basis-(26) atoms, so the private readout they induce is a
  rectangular submatrix of an invertible matrix and need not be invertible.
* `firstSelectedFamily` is the basis-(26) family.  Every non-GammaBar member
  is a literal basis-(26) atom
  (`basis26StaticLiveOriginalAmbientBasis`), so the induced private readout is
  a sub-family of one basis.  The final GammaBar row is not an atom (it is a
  vector of the final pure-left basis, a change of basis on the pure-left
  axis made in Step 3 of §5.5), so it is installed through
  `selectedCorrection`, the triangular correction that restores the Kronecker
  law without changing the GammaBar readout.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Changing only the live `P0` count leaves a cleaned static coordinate
unchanged.  This is the exact transport used when `d0Left = psi7a` identifies
the equation-(26) and equation-(29) first-row carriers. -/
theorem cleanKAmbientSplitIndex_cast_static
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 d0Left psi7a d0Right delta1 : ℕ}
    (hpsi : psi7a = d0Left)
    (static : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    hpsi.symm ▸
        (Sum.inl static :
          CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
            gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 d0Left
            d0Right delta1) =
      (Sum.inl static :
        CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) := by
  subst d0Left
  rfl

/-- No live equation-(29) coordinate pulls back to a raw pure-left source. -/
theorem Basis26.RoutingData.blockRenaming_symm_live_ne_pureLeft
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (live : CleanKVariableIndex data.sigma1 data.sigma2 data.sigma3
      data.sigma4 data.phi5 data.phi6 data.psi7a data.d0Right data.delta1)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.blockRenaming.symm (Sum.inr live) ≠
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
          A U pl)) := by
  intro h
  have hroute := congrArg data.blockRenaming h
  rw [data.blockRenaming.apply_symm_apply,
    data.blockRenaming_apply_pureLeft] at hroute
  cases hsplit : data.pureLeftIndexEquiv pl <;> simp [hsplit] at hroute

/-- A cleaned static coordinate outside both named pure-left blocks does not
pull back to a raw pure-left source. -/
theorem Basis26.RoutingData.blockRenaming_symm_static_ne_pureLeft
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (static : CleanKAmbientStaticIndex data.g
      (data.n0 + data.n1 + data.n2 + data.n3) data.v data.deltaTail
      data.omega1 data.omega2 data.gamma data.gammaBar data.w data.psi7b)
    (hgamma : ∀ index : Fin data.gamma,
      static ≠ cleanKStaticGammaIndex data.g
        (data.n0 + data.n1 + data.n2 + data.n3) data.v data.deltaTail
        data.omega1 data.omega2 data.gamma data.gammaBar data.w data.psi7b
        index)
    (hgammaBar : ∀ index : Fin data.gammaBar,
      static ≠ cleanKStaticGammaBarIndex data.g
        (data.n0 + data.n1 + data.n2 + data.n3) data.v data.deltaTail
        data.omega1 data.omega2 data.gamma data.gammaBar data.w data.psi7b
        index)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.blockRenaming.symm (Sum.inl static) ≠
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
          A U pl)) := by
  intro h
  have hroute := congrArg data.blockRenaming h
  rw [data.blockRenaming.apply_symm_apply,
    data.blockRenaming_apply_pureLeft] at hroute
  cases hsplit : data.pureLeftIndexEquiv pl with
  | inl index => exact hgamma index (by simpa [hsplit] using hroute)
  | inr index => exact hgammaBar index (by simpa [hsplit] using hroute)

/-- The form-(18) source selected by a non-GammaBar private `Qt`
role.  Its concrete result type avoids unfolding the named intersection counts
when this selector is fed to the ambient basis. -/
def Basis26.RoutingData.m1QtPrefixSource
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (q : ((((Fin data.n2 ⊕ Fin data.deltaTail) ⊕ Fin data.omega1) ⊕
      Fin data.omega2) ⊕ Fin data.v)) :
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
  m1QtSourceCoord data.blockRenaming (Sum.inl q)

/-- Every selected private prefix source is an `M₁` form-(18)
coordinate. -/
theorem Basis26.RoutingData.m1QtPrefixSource_isM1
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (q : ((((Fin data.n2 ⊕ Fin data.deltaTail) ⊕ Fin data.omega1) ⊕
      Fin data.omega2) ⊕ Fin data.v)) :
    Eq29.sourceIsM1 A U (data.m1QtPrefixSource q) := by
  let row := firstInputRowOfQt
    (g := data.g) (n0 := data.n0) (n1 := data.n1) (n2 := data.n2)
    (n3 := data.n3) (v := data.v) (d0Left := data.d0Left)
    (d0Right := data.d0Right) (delta1 := data.delta1)
    (deltaTail := data.deltaTail) (omega1 := data.omega1)
    (omega2 := data.omega2) (gamma := data.gamma)
    (gammaBar := data.gammaBar) (sigma1 := data.sigma1)
    (sigma2 := data.sigma2) (phi5 := data.phi5) (phi6 := data.phi6)
    (Sum.inl q)
  have hsource := data.firstRowSemanticTargetsAreM1 row
  let static := firstInputQtCleanKStaticTarget data.g data.n0 data.n1 data.n2
    data.n3 data.v data.deltaTail data.omega1 data.omega2 data.gamma data.gammaBar
    data.w data.psi7b (Sum.inl q)
  let castTarget := data.hpsi.symm ▸
    (Sum.inl static : CleanKAmbientSplitIndex data.g
      (data.n0 + data.n1 + data.n2 + data.n3) data.v data.deltaTail data.omega1
      data.omega2 data.gamma data.gammaBar data.w data.psi7b data.sigma1
      data.sigma2 data.sigma3 data.sigma4 data.phi5 data.phi6 data.d0Left
      data.d0Right data.delta1)
  have hsource' :
      Eq29.sourceIsM1 A U (data.blockRenaming.symm castTarget) := by
    simpa only [row, static, castTarget,
      firstInputRowCleanKTarget_firstInputRowOfQt] using hsource
  have hcast : castTarget =
      (Sum.inl static : CleanKAmbientSplitIndex data.g
        (data.n0 + data.n1 + data.n2 + data.n3) data.v data.deltaTail data.omega1
        data.omega2 data.gamma data.gammaBar data.w data.psi7b data.sigma1
        data.sigma2 data.sigma3 data.sigma4 data.phi5 data.phi6 data.psi7a
        data.d0Right data.delta1) := by
    simpa only [castTarget] using
      cleanKAmbientSplitIndex_cast_static
        (g := data.g) (rRows := data.n0 + data.n1 + data.n2 + data.n3)
        (v := data.v) (deltaTail := data.deltaTail) (omega1 := data.omega1)
        (omega2 := data.omega2) (gamma := data.gamma)
        (gammaBar := data.gammaBar) (w := data.w) (psi7b := data.psi7b)
        (sigma1 := data.sigma1) (sigma2 := data.sigma2)
        (sigma3 := data.sigma3) (sigma4 := data.sigma4)
        (phi5 := data.phi5) (phi6 := data.phi6) (d0Left := data.d0Left)
        (psi7a := data.psi7a) (d0Right := data.d0Right)
        (delta1 := data.delta1) data.hpsi static
  have hsourceEq :
      data.blockRenaming.symm castTarget = data.m1QtPrefixSource q := by
    rw [hcast]
    unfold Basis26.RoutingData.m1QtPrefixSource m1QtSourceCoord
    rw [firstInputRowCleanKTarget_firstInputRowOfQt]
    try simp only [static]
    try rfl
  exact hsourceEq ▸ hsource'

/-- Every private non-GammaBar `Qt` source lies outside the raw
pure-left source block. -/
theorem Basis26.RoutingData.m1QtPrefixSource_ne_pureLeft
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (q : ((((Fin data.n2 ⊕ Fin data.deltaTail) ⊕ Fin data.omega1) ⊕
      Fin data.omega2) ⊕ Fin data.v))
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.m1QtPrefixSource q ≠
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
          A U pl)) := by
  unfold Basis26.RoutingData.m1QtPrefixSource m1QtSourceCoord
  rw [firstInputRowCleanKTarget_firstInputRowOfQt]
  apply data.blockRenaming_symm_static_ne_pureLeft
  · intro gammaIndex
    rcases q with (((q | q) | q) | q) | q <;>
      simp [firstInputQtCleanKStaticTarget, cleanKStaticGammaIndex,
        cleanKStaticRRowsIndex, cleanKStaticDeltaTailPIndex,
        cleanKStaticOmega1PIndex, cleanKStaticOmega2PIndex,
        cleanKStaticVIndex]
  · intro gammaBarIndex
    rcases q with (((q | q) | q) | q) | q <;>
      simp [firstInputQtCleanKStaticTarget, cleanKStaticGammaBarIndex,
        cleanKStaticRRowsIndex, cleanKStaticDeltaTailPIndex,
        cleanKStaticOmega1PIndex, cleanKStaticOmega2PIndex,
        cleanKStaticVIndex]

/-- The complete selected first-row carrier, in the paper order `Qt ⊕ K1`. -/
abbrev Basis26.RoutingData.FirstSelectedIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :=
  FirstInputQtIndex data.n2 data.deltaTail data.omega1 data.omega2 data.v
      data.gammaBar ⊕
    Eq29.ClearedK1Index data.sigma1 data.sigma2 data.phi5 data.phi6
      data.psi7a data.d0Right data.delta1

/-- The form-(18) source selected by one live K1 role. -/
def Basis26.RoutingData.m1SelectedK1Source
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (k : Eq29.ClearedK1Index data.sigma1 data.sigma2 data.phi5 data.phi6
      data.psi7a data.d0Right data.delta1) :=
  data.blockRenaming.symm
    (Sum.inr (eq29ClearedK1Target
      (sigma3 := data.sigma3) (sigma4 := data.sigma4) k))

/-- Evaluation of the selected live K1 source in the form-(18)
coordinates. -/
theorem Basis26.RoutingData.m1SelectedK1Source_eq_m1K1SourceCoord
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (k : Eq29.ClearedK1Index data.sigma1 data.sigma2 data.phi5 data.phi6
      data.psi7a data.d0Right data.delta1) :
    data.m1SelectedK1Source k =
      m1K1SourceCoord data.sourceP0 data.sourceP0pp data.sourceP1 data.sourceY1
        data.sourceY2 data.sourceY5 data.sourceY6 k := by
  exact m1K1SourceCoord_blockSplitEquiv_symm data.blockRenaming data.sourceP0
    data.sourceP0pp data.sourceP1 data.sourceY1 data.sourceY2 data.sourceY5
    data.sourceY6 data.m1Routing k

/-- The five non-GammaBar private `Qt` sources are pairwise distinct. -/
theorem Basis26.RoutingData.m1QtPrefixSource_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    Function.Injective (fun q : ((((Fin data.n2 ⊕ Fin data.deltaTail) ⊕
        Fin data.omega1) ⊕ Fin data.omega2) ⊕ Fin data.v) =>
      data.m1QtPrefixSource q) := by
  intro a b h
  unfold Basis26.RoutingData.m1QtPrefixSource m1QtSourceCoord at h
  have htarget := data.blockRenaming.symm.injective h
  have hrow := firstInputRowCleanKTarget_injective data.g
    (data.n0 + data.n1 + data.n2 + data.n3) data.v data.psi7a data.d0Right
    data.delta1 data.deltaTail data.omega1 data.omega2 data.gamma data.gammaBar
    data.w data.psi7b data.sigma1 data.sigma2 data.sigma3 data.sigma4
    data.phi5 data.phi6 htarget
  have hqt := firstInputRowOfQt_injective data.g data.n0 data.n1 data.n2
    data.n3 data.v data.psi7a data.d0Right data.delta1 data.deltaTail
    data.omega1 data.omega2 data.gamma data.gammaBar data.sigma1 data.sigma2
    data.phi5 data.phi6 hrow
  exact Sum.inl.inj hqt

/-- The seven selected K1 sources are pairwise distinct. -/
theorem Basis26.RoutingData.m1SelectedK1Source_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    Function.Injective data.m1SelectedK1Source := by
  intro a b h
  unfold Basis26.RoutingData.m1SelectedK1Source at h
  have htarget := data.blockRenaming.symm.injective h
  exact eq29ClearedK1Target_injective data.sigma1 data.sigma2 data.sigma3
    data.sigma4 data.phi5 data.phi6 data.psi7a data.d0Right data.delta1
    (Sum.inr.inj htarget)

/-- A private static `Qt` prefix source and a live K1 source are disjoint. -/
theorem Basis26.RoutingData.m1QtPrefixSource_ne_m1SelectedK1Source
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (q : ((((Fin data.n2 ⊕ Fin data.deltaTail) ⊕ Fin data.omega1) ⊕
      Fin data.omega2) ⊕ Fin data.v))
    (k : Eq29.ClearedK1Index data.sigma1 data.sigma2 data.phi5 data.phi6
      data.psi7a data.d0Right data.delta1) :
    data.m1QtPrefixSource q ≠
      data.m1SelectedK1Source k := by
  intro h
  unfold Basis26.RoutingData.m1QtPrefixSource m1QtSourceCoord
    Basis26.RoutingData.m1SelectedK1Source at h
  have htarget := data.blockRenaming.symm.injective h
  rw [firstInputRowCleanKTarget_firstInputRowOfQt] at htarget
  cases htarget

/-- The form-(18) selected physical first-row family.  The five private `Qt`
batches and all seven K1 roles are literal form-(18) rows; GammaBar uses the final
physical pure-left basis. -/
noncomputable def Basis26.RoutingData.firstSelectedFamilyForm18
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    data.FirstSelectedIndex →
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
  | Sum.inl (Sum.inl q) =>
      (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
        (data.m1QtPrefixSource q)
  | Sum.inl (Sum.inr gammaBar) =>
      Basis26.finalPureLeftAmbientVector A hnormal hUsup
        (Basis26.source A hPairDis).finePartition
        (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))
  | Sum.inr k =>
      (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
        (data.m1SelectedK1Source k)

/-- Dual readout for the form-(18) selected physical family. -/
noncomputable def Basis26.RoutingData.firstSelectedReadoutForm18
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      (data.FirstSelectedIndex → F2) :=
  LinearMap.pi fun selected =>
    match selected with
    | Sum.inl (Sum.inl q) =>
        (Finsupp.lapply (data.m1QtPrefixSource q)).comp
          (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr.toLinearMap
    | Sum.inl (Sum.inr gammaBar) =>
        (LinearMap.proj
          (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))).comp
            (Basis26.finalPureLeftAmbientReadout A hnormal hUsup
              (Basis26.source A hPairDis).finePartition)
    | Sum.inr k =>
        (Finsupp.lapply (data.m1SelectedK1Source k)).comp
          (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr.toLinearMap

/-- The selected physical family and its dual readout are exactly Kronecker on
the complete paper carrier `Qt ⊕ K1`. -/
@[simp] theorem Basis26.RoutingData.firstSelectedReadoutForm18_family
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FirstSelectedIndex]
    (selected : data.FirstSelectedIndex) :
    data.firstSelectedReadoutForm18 (data.firstSelectedFamilyForm18 selected) =
      Pi.single selected 1 := by
  classical
  funext target
  rcases selected with (q | k)
  · rcases q with q | gammaBar
    · rcases target with (q' | k')
      · rcases q' with q' | gammaBar'
        · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr
              ((NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
                (data.m1QtPrefixSource q))
              (data.m1QtPrefixSource q') = _
          rw [(NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr_self_apply]
          by_cases hq : q = q'
          · subst q'
            simp
          · have hsource :
                data.m1QtPrefixSource q ≠ data.m1QtPrefixSource q' :=
              fun h => hq (data.m1QtPrefixSource_injective h)
            simp [hq, hsource]
        · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
              (Basis26.source A hPairDis).finePartition
              ((NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
                (data.m1QtPrefixSource q))
              (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar')) = _
          rw [Basis26.finalPureLeftAmbientReadout_step1PAmbientBasis_eq_zero
            A hnormal hUsup (Basis26.source A hPairDis).finePartition
            (data.m1QtPrefixSource q)
            (data.m1QtPrefixSource_ne_pureLeft q)]
          simp
      · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr
            ((NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
              (data.m1QtPrefixSource q))
            (data.m1SelectedK1Source k') = _
        rw [(NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr_self_apply]
        have hsource := data.m1QtPrefixSource_ne_m1SelectedK1Source q k'
        simp [hsource]
    · rcases target with (q' | k')
      · rcases q' with q' | gammaBar'
        · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr
              (Basis26.finalPureLeftAmbientVector A hnormal hUsup
                (Basis26.source A hPairDis).finePartition
                (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar)))
              (data.m1QtPrefixSource q') = _
          rw [Basis26.finalPureLeftAmbientVector,
            Basis26.step1PAmbientBasis_repr_physicalPureLeftVector
              A hnormal hUsup (Basis26.source A hPairDis).finePartition,
            ← Basis26.finalPureLeftAmbientVector,
            Basis26.finalPureLeftAmbientVector_repr_eq_zero
            A hnormal hUsup (Basis26.source A hPairDis).finePartition
            (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))
            (data.m1QtPrefixSource q')
            (data.m1QtPrefixSource_ne_pureLeft q')]
          simp
        · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
              (Basis26.source A hPairDis).finePartition
              (Basis26.finalPureLeftAmbientVector A hnormal hUsup
                (Basis26.source A hPairDis).finePartition
                (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar)))
              (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar')) = _
          rw [Basis26.finalPureLeftAmbientReadout_vector]
          by_cases hgammaBar : gammaBar = gammaBar'
          · subst gammaBar'
            simp
          · have hcast :
                Fin.cast data.countsMatch.gammaBar_eq gammaBar ≠
                  Fin.cast data.countsMatch.gammaBar_eq gammaBar' :=
              fun h => hgammaBar
                ((Fin.cast_injective data.countsMatch.gammaBar_eq) h)
            simp [hgammaBar, hcast]
      · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr
            (Basis26.finalPureLeftAmbientVector A hnormal hUsup
              (Basis26.source A hPairDis).finePartition
              (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar)))
            (data.m1SelectedK1Source k') = _
        rw [Basis26.finalPureLeftAmbientVector,
          Basis26.step1PAmbientBasis_repr_physicalPureLeftVector
            A hnormal hUsup (Basis26.source A hPairDis).finePartition,
          ← Basis26.finalPureLeftAmbientVector,
          Basis26.finalPureLeftAmbientVector_repr_eq_zero
          A hnormal hUsup (Basis26.source A hPairDis).finePartition
          (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))
          (data.m1SelectedK1Source k')
          (fun pl => data.blockRenaming_symm_live_ne_pureLeft _ pl)]
        simp
  · rcases target with (q' | k')
    · rcases q' with q' | gammaBar'
      · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr
          ((NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
              (data.m1SelectedK1Source k))
            (data.m1QtPrefixSource q') = _
        rw [(NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr_self_apply]
        have hsource := data.m1QtPrefixSource_ne_m1SelectedK1Source q' k
        simp [hsource.symm]
      · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
            (Basis26.source A hPairDis).finePartition
            ((NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
              (data.m1SelectedK1Source k))
            (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar')) = _
        rw [Basis26.finalPureLeftAmbientReadout_step1PAmbientBasis_eq_zero
          A hnormal hUsup (Basis26.source A hPairDis).finePartition
          (data.m1SelectedK1Source k)
          (fun pl => data.blockRenaming_symm_live_ne_pureLeft _ pl)]
        simp
    · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr
          ((NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
            (data.m1SelectedK1Source k))
          (data.m1SelectedK1Source k') = _
      rw [(NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition).repr_self_apply]
      by_cases hk : k = k'
      · subst k'
        simp
      · have hsource : data.m1SelectedK1Source k ≠
            data.m1SelectedK1Source k' :=
          fun h => hk (data.m1SelectedK1Source_injective h)
        simp [hk, hsource]

/-- Every selected physical row lies in the first row space. -/
theorem Basis26.RoutingData.firstSelectedFamilyForm18_mem_firstRowSpace
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (selected : data.FirstSelectedIndex) :
    data.firstSelectedFamilyForm18 selected ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rcases selected with (q | k)
  · rcases q with q | gammaBar
    · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
          (data.m1QtPrefixSource q) ∈
        (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
      rw [NormalForm.step1PAmbientBasis_apply]
      refine Submodule.add_mem _ ?_ ?_
      · apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
        apply Submodule.subset_span
        refine Set.mem_image_of_mem _ ?_
        exact data.m1QtPrefixSource_isM1 q
      · exact Basis26.fullPureLeftAxis_mem_firstRowSpace A hnormal hUsup _
    · exact Basis26.finalPureLeftAmbientVector_mem_firstRowSpace
        A hnormal hUsup (Basis26.source A hPairDis).finePartition
        (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))
  · change (NormalForm.step1PAmbientBasis A hnormal hUsup
        (Basis26.source A hPairDis).finePartition)
        (data.m1SelectedK1Source k) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
    rw [NormalForm.step1PAmbientBasis_apply]
    refine Submodule.add_mem _ ?_
      (Basis26.fullPureLeftAxis_mem_firstRowSpace A hnormal hUsup _)
    rw [data.m1SelectedK1Source_eq_m1K1SourceCoord]
    exact m1K1SourceCoord_mem_firstRowSpace A hnormal hPairDis hUsup
      data.sourceP0 data.sourceP0pp data.sourceP1 data.sourceY1 data.sourceY2
      data.sourceY5 data.sourceY6 data.sourceP0_isM1 data.sourceP0pp_isM1
      data.sourceP1_isM1 data.sourceY1_isM1 data.sourceY2_isM1 data.sourceY5_isM1
      data.sourceY6_isM1 k

/-- The complete physical `Qt ⊕ K1` family is linearly independent. -/
theorem Basis26.RoutingData.firstSelectedFamilyForm18_linearIndependent
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FirstSelectedIndex] :
    LinearIndependent F2 data.firstSelectedFamilyForm18 := by
  apply LinearIndependent.of_comp data.firstSelectedReadoutForm18
  have hfamily :
      data.firstSelectedReadoutForm18 ∘ data.firstSelectedFamilyForm18 =
        Pi.basisFun F2 data.FirstSelectedIndex := by
    funext selected
    simp [Pi.basisFun_apply]
  rw [hfamily]
  exact (Pi.basisFun F2 data.FirstSelectedIndex).linearIndependent

/-! ### The basis-(26) selected family -/

/-- The non-GammaBar part of the selected first-row carrier: the five private
`Qt` batches, then the seven live `K1` roles. -/
abbrev Basis26.RoutingData.NonGammaSelectedIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :=
  ((((Fin data.n2 ⊕ Fin data.deltaTail) ⊕ Fin data.omega1) ⊕
      Fin data.omega2) ⊕ Fin data.v) ⊕
    Eq29.ClearedK1Index data.sigma1 data.sigma2 data.phi5 data.phi6 data.psi7a
      data.d0Right data.delta1

/-- The basis-(26) coordinate selected by one non-GammaBar first-row
role.  The `Qt` half lands on a static private/kernel/common atom, the `K1`
half on the corresponding live cleared-`K1` atom. -/
def Basis26.RoutingData.genuineSelectedIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    data.NonGammaSelectedIndex →
      (Basis26.source A hPairDis).simultaneousSplitIndex A
  | Sum.inl q =>
      Sum.inl (Basis26.firstSelectedPrivateStaticIndex
        data.countsMatch.rRows_eq data.countsMatch.v_eq
        data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
        data.countsMatch.omega2_eq q)
  | Sum.inr k =>
      Sum.inr (eq29ClearedK1Target
        (sigma3 := (Basis26.source A hPairDis).sharedA2.n3)
        (sigma4 := (Basis26.source A hPairDis).sharedA2.n4)
        (Basis26.firstSelectedK1IndexEquiv
          data.countsMatch.sigma1_eq data.countsMatch.sigma2_eq
          data.countsMatch.phi5_eq data.countsMatch.phi6_eq
          data.countsMatch.psi7a_eq data.countsMatch.d0Right_eq
          data.countsMatch.delta1_eq k))

/-- Distinct non-GammaBar roles select distinct basis-(26) atoms. -/
theorem Basis26.RoutingData.genuineSelectedIndex_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    Function.Injective data.genuineSelectedIndex := by
  rintro (a | a) (b | b) h <;>
    simp only [Basis26.RoutingData.genuineSelectedIndex, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl
      (Basis26.firstSelectedPrivateStaticIndex_injective
        data.countsMatch.rRows_eq data.countsMatch.v_eq
        data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
        data.countsMatch.omega2_eq h)
  · refine congrArg Sum.inr ?_
    exact (Basis26.firstSelectedK1IndexEquiv
        data.countsMatch.sigma1_eq data.countsMatch.sigma2_eq
        data.countsMatch.phi5_eq data.countsMatch.phi6_eq
        data.countsMatch.psi7a_eq data.countsMatch.d0Right_eq
        data.countsMatch.delta1_eq).injective
      (eq29ClearedK1Target_injective _ _ _ _ _ _ _ _ _ h)

/-- Every selected basis-(26) atom lies in `M₁`'s physical row space. -/
theorem Basis26.RoutingData.genuineSelectedAtom_mem_firstRowSpace
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (s : data.NonGammaSelectedIndex) :
    (Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
        A hnormal hUsup (data.genuineSelectedIndex s) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rcases s with ((((q | q) | q) | q) | q) | q
  · exact (Basis26.source A hPairDis).firstKernelStaticBasis_mem_firstRowSpace
      A hnormal hUsup _
  · exact (Basis26.source A hPairDis).privatePStaticBasis_mem_firstRowSpace
      A hnormal hUsup (Sum.inl (Sum.inl (Fin.cast data.countsMatch.deltaTail_eq q)))
  · exact (Basis26.source A hPairDis).privatePStaticBasis_mem_firstRowSpace
      A hnormal hUsup (Sum.inl (Sum.inr (Fin.cast data.countsMatch.omega1_eq q)))
  · exact (Basis26.source A hPairDis).privatePStaticBasis_mem_firstRowSpace
      A hnormal hUsup (Sum.inr (Fin.cast data.countsMatch.omega2_eq q))
  · exact (Basis26.source A hPairDis).commonVStaticBasis_mem_firstRowSpace
      A hnormal hUsup _
  · exact (Basis26.source A hPairDis).k1Basis_mem_firstRowSpace
      A hnormal hUsup _

/-- Every selected basis-(26) atom reads zero in the final Gamma/GammaBar basis.
This is the "atom vs. GammaBar" corner of the Kronecker law. -/
theorem Basis26.RoutingData.finalPureLeftAmbientReadout_genuineSelectedAtom
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (s : data.NonGammaSelectedIndex) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup
        (Basis26.source A hPairDis).finePartition
        ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup (data.genuineSelectedIndex s)) = 0 := by
  rcases s with ((((q | q) | q) | q) | q) | q
  · exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_firstKernelStaticBasis
      A hnormal hUsup _
  · exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_privatePStaticBasis
      A hnormal hUsup (Sum.inl (Sum.inl (Fin.cast data.countsMatch.deltaTail_eq q)))
  · exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_privatePStaticBasis
      A hnormal hUsup (Sum.inl (Sum.inr (Fin.cast data.countsMatch.omega1_eq q)))
  · exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_privatePStaticBasis
      A hnormal hUsup (Sum.inr (Fin.cast data.countsMatch.omega2_eq q))
  · exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_commonVStaticBasis
      A hnormal hUsup _
  · exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_k1Basis
      A hnormal hUsup _

/-- The final GammaBar row of the basis-(26) family: the final
pure-left vector, corrected against the selected basis-(26) atoms. -/
noncomputable def Basis26.RoutingData.genuineSelectedGammaBarRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (gammaBar : Fin data.gammaBar) :
    Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  selectedCorrection
    ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
      A hnormal hUsup)
    data.genuineSelectedIndex
    (Basis26.finalPureLeftAmbientVector A hnormal hUsup
      (Basis26.source A hPairDis).finePartition
      (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar)))

/-- The basis-(26) selected physical first-row family.  All twelve non-GammaBar
batches (five private `Qt` batches and seven `K1` roles) are literal basis-(26) atoms;
GammaBar is the corrected final pure-left row. -/
noncomputable def Basis26.RoutingData.firstSelectedFamily
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    data.FirstSelectedIndex →
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
  | Sum.inl (Sum.inl q) =>
      (Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
        A hnormal hUsup (data.genuineSelectedIndex (Sum.inl q))
  | Sum.inl (Sum.inr gammaBar) => data.genuineSelectedGammaBarRow gammaBar
  | Sum.inr k =>
      (Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
        A hnormal hUsup (data.genuineSelectedIndex (Sum.inr k))

/-- Dual readout for the basis-(26) selected family: literal basis-(26)
coordinates off GammaBar, and the final pure-left readout on GammaBar. -/
noncomputable def Basis26.RoutingData.firstSelectedReadout
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      (data.FirstSelectedIndex → F2) :=
  LinearMap.pi fun selected =>
    match selected with
    | Sum.inl (Sum.inl q) =>
        (Finsupp.lapply (data.genuineSelectedIndex (Sum.inl q))).comp
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr.toLinearMap
    | Sum.inl (Sum.inr gammaBar) =>
        (LinearMap.proj
          (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))).comp
            (Basis26.finalPureLeftAmbientReadout A hnormal hUsup
              (Basis26.source A hPairDis).finePartition)
    | Sum.inr k =>
        (Finsupp.lapply (data.genuineSelectedIndex (Sum.inr k))).comp
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr.toLinearMap

/-- The basis-(26) selected family and its dual readout are exactly Kronecker on
the complete paper carrier `Qt ⊕ K1`. -/
@[simp] theorem Basis26.RoutingData.firstSelectedReadout_family
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FirstSelectedIndex]
    (selected : data.FirstSelectedIndex) :
    data.firstSelectedReadout (data.firstSelectedFamily selected) =
      Pi.single selected 1 := by
  classical
  funext target
  rcases selected with (q | gammaBar) | k
  · rcases target with (q' | gammaBar') | k'
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup (data.genuineSelectedIndex (Sum.inl q)))
          (data.genuineSelectedIndex (Sum.inl q')) = _
      rw [Module.Basis.repr_self_apply]
      by_cases hq : q = q'
      · subst q'
        simp
      · have hindex :
            data.genuineSelectedIndex (Sum.inl q) ≠
              data.genuineSelectedIndex (Sum.inl q') :=
          fun h => hq (Sum.inl.inj (data.genuineSelectedIndex_injective h))
        simp [hq, hindex]
    · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
            (Basis26.source A hPairDis).finePartition
            ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
              A hnormal hUsup (data.genuineSelectedIndex (Sum.inl q)))
            (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar')) = _
      rw [data.finalPureLeftAmbientReadout_genuineSelectedAtom (Sum.inl q)]
      simp
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup (data.genuineSelectedIndex (Sum.inl q)))
          (data.genuineSelectedIndex (Sum.inr k')) = _
      rw [Module.Basis.repr_self_apply]
      have hindex :
          data.genuineSelectedIndex (Sum.inl q) ≠
            data.genuineSelectedIndex (Sum.inr k') :=
        fun h => absurd (data.genuineSelectedIndex_injective h) (by simp)
      simp [hindex]
  · rcases target with (q' | gammaBar') | k'
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          (data.genuineSelectedGammaBarRow gammaBar)
          (data.genuineSelectedIndex (Sum.inl q')) = _
      rw [Basis26.RoutingData.genuineSelectedGammaBarRow,
        selectedCorrection_repr_eq_zero _ _ data.genuineSelectedIndex_injective]
      simp
    · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
            (Basis26.source A hPairDis).finePartition
            (data.genuineSelectedGammaBarRow gammaBar)
            (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar')) = _
      rw [Basis26.RoutingData.genuineSelectedGammaBarRow,
        map_selectedCorrection _ _ _ _
          (fun s => data.finalPureLeftAmbientReadout_genuineSelectedAtom s),
        Basis26.finalPureLeftAmbientReadout_vector]
      by_cases hgammaBar : gammaBar = gammaBar'
      · subst gammaBar'
        simp
      · have hcast :
            Fin.cast data.countsMatch.gammaBar_eq gammaBar ≠
              Fin.cast data.countsMatch.gammaBar_eq gammaBar' :=
          fun h => hgammaBar
            ((Fin.cast_injective data.countsMatch.gammaBar_eq) h)
        simp [hgammaBar, hcast]
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          (data.genuineSelectedGammaBarRow gammaBar)
          (data.genuineSelectedIndex (Sum.inr k')) = _
      rw [Basis26.RoutingData.genuineSelectedGammaBarRow,
        selectedCorrection_repr_eq_zero _ _ data.genuineSelectedIndex_injective]
      simp
  · rcases target with (q' | gammaBar') | k'
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup (data.genuineSelectedIndex (Sum.inr k)))
          (data.genuineSelectedIndex (Sum.inl q')) = _
      rw [Module.Basis.repr_self_apply]
      have hindex :
          data.genuineSelectedIndex (Sum.inr k) ≠
            data.genuineSelectedIndex (Sum.inl q') :=
        fun h => absurd (data.genuineSelectedIndex_injective h) (by simp)
      simp [hindex]
    · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
            (Basis26.source A hPairDis).finePartition
            ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
              A hnormal hUsup (data.genuineSelectedIndex (Sum.inr k)))
            (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar')) = _
      rw [data.finalPureLeftAmbientReadout_genuineSelectedAtom (Sum.inr k)]
      simp
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup (data.genuineSelectedIndex (Sum.inr k)))
          (data.genuineSelectedIndex (Sum.inr k')) = _
      rw [Module.Basis.repr_self_apply]
      by_cases hk : k = k'
      · subst k'
        simp
      · have hindex :
            data.genuineSelectedIndex (Sum.inr k) ≠
              data.genuineSelectedIndex (Sum.inr k') :=
          fun h => hk (Sum.inr.inj (data.genuineSelectedIndex_injective h))
        simp [hk, hindex]

/-- Every row of the basis-(26) selected family lies in `M₁`'s row space. -/
theorem Basis26.RoutingData.firstSelectedFamily_mem_firstRowSpace
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (selected : data.FirstSelectedIndex) :
    data.firstSelectedFamily selected ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rcases selected with (q | gammaBar) | k
  · exact data.genuineSelectedAtom_mem_firstRowSpace (Sum.inl q)
  · exact selectedCorrection_mem _ _ _ _
      (Basis26.finalPureLeftAmbientVector_mem_firstRowSpace A hnormal hUsup
        (Basis26.source A hPairDis).finePartition
        (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar)))
      (fun s => data.genuineSelectedAtom_mem_firstRowSpace s)
  · exact data.genuineSelectedAtom_mem_firstRowSpace (Sum.inr k)

/-- The basis-(26) physical `Qt ⊕ K1` family is linearly independent. -/
theorem Basis26.RoutingData.firstSelectedFamily_linearIndependent
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FirstSelectedIndex] :
    LinearIndependent F2 data.firstSelectedFamily := by
  apply LinearIndependent.of_comp data.firstSelectedReadout
  have hfamily :
      data.firstSelectedReadout ∘ data.firstSelectedFamily =
        Pi.basisFun F2 data.FirstSelectedIndex := by
    funext selected
    simp [Pi.basisFun_apply]
  rw [hfamily]
  exact (Pi.basisFun F2 data.FirstSelectedIndex).linearIndependent

end Grassmann.Pseudorandom
