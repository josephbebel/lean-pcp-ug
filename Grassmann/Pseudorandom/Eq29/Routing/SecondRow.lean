import Grassmann.Pseudorandom.Eq29.FirstRow.Routing
import Grassmann.Pseudorandom.Basis26.Slot.M23Predicate

/-!
# `M₂` slots of the eq. (29) ambient pull back to `M₂` sources

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), where the inputs of (26) are split into static coordinates (`J_s`)
and live ones (`K_s`) before the Fourier expansion (29). A *slot* is one position of the split
ambient index `CleanKAmbientSplitIndex`, and an *`M₂` slot* is one that `M₂` reads in (26).
This file proves the second-row (`M₂`) case of the slot containment for the eq. (29) ambient
renaming, `Eq29.SecondRowRouting.eq29AmbientRenaming_semanticM2Slots_isM2`:

```text
∀ c ∈ cleanKSplitIsM2 …, Eq29.sourceIsM2 A U (blockRenaming.symm c)
```

that is, every eq. (26) `M₂` slot of `CleanKAmbientSplitIndex` is the image under the renaming
of a form-(18) variable of `M₂`. It is the `M₂` analogue of
`Eq29.FirstRowRouting.eq29AmbientRenaming_semanticFirstRow_isM1`, with the same proof: for each
named slot, exhibit the form-(18) variable that the renaming sends to it, and read off its block
classification.

Two static blocks need exact routing lemmas, for the pure-right `w` block and the `z_{Ψ₇b}`
block: `Eq29.AmbientRenaming.eq29ResidualRouting_abstract_pureRight` and
`…_abstract_psi7b` only state that the image is static (`Sum.isLeft`), which does not identify a
named slot. The exact versions `…_abstract_exact_pureRight` / `…_abstract_exact_psi7b`
(analogues of `Eq29.FirstRowRouting.eq29ResidualRouting_abstract_exact_gamma`) are proved
below, with the two static coordinates `cleanKStaticWIndex` and `cleanKStaticPsi7bIndex`.

The `M₂` slots of eq. (26) (the display of eq. (26) and the `J`/`K` split table after it) are,
block by block (`Δtail = Δ_{[2:m]} = Δ₂ ∪ … ∪ Δ_m`; a `Q` entry means only the `q` copy of a
static block that has both a `p` and a `q` copy):

| static | `g` | `r` | `v` | `Δtail` | `Ω₁` | `Ω₂` | `u_Γ` | `u_Γ̄` | `w` | `z_Ψ₇b` |
|--------|-----|-----|-----|---------|------|------|-------|--------|-----|---------|
| `M₂`   |  ✓  |  ✓  |  ✓  | `Q`     | `Q`  | `Q`  |  ✗    |  ✗     |  ✓  |   ✓     |

| copies | `z₁` | `z₃` | `z₅` | `Q₀` | `Z₀` | `Q₀''` | `Q₁` |
|--------|------|------|------|------|------|--------|------|
| `M₂`   |  ✓   |  ✓   |  ✓   |  ✓   |  ✓   |  ✓     |  ✓   |

Here `z₁, z₃, z₅` are `z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}`, `Q₀ = q_{Δ₀'}`, `Q₀'' = q_{Δ₀''}`,
`Q₁ = q_{Δ₁}` and `Z₀ = z_{Ψ₇a}`. The corresponding form-(18) sources are: the fourwise and
first-three intersections, the `v`-core, the mixed-right `q` block (three static `Q` copies and
the three `Q` copy slots), the pure-right `w` block, and the `z` variables (`z₁, z₃, z₅` and
both halves of `z_{Ψ₇}`). Each of these form-(18) blocks lies in `M₂` by
`NormalForm.FirstThree.coreTailFullVariableIsSecondRow` (`M₂ = {v, q, w, z}`), so each case
closes by `trivial` once the source is named.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-! ### Two static coordinates -/

/-- The pure-right `w` coordinate in the cleaned static ambient. -/
def cleanKStaticWIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin w) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inr i)

/-- The `z_{Ψ₇b}` coordinate in the cleaned static ambient. -/
def cleanKStaticPsi7bIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin psi7b) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inr i

/-! ### Exact residual routing for the pure-right `w` and `z_{Ψ₇b}` blocks -/

/-- The residual reshuffle sends the pure-right source `epr.symm i0` to the static coordinate
`cleanKStaticWIndex … i0`. This identifies the slot left unnamed by
`Eq29.AmbientRenaming.eq29ResidualRouting_abstract_pureRight`. -/
theorem Eq29.SecondRowRouting.eq29ResidualRouting_abstract_exact_pureRight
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
    (i0 : Fin w) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inl (hVblk.symm
          (Sum.inr (Sum.inr (Sum.inr (epr.symm i0))))))) =
      Sum.inl (cleanKStaticWIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- The residual reshuffle sends the `Ψ₇b` part `hZ7.symm (Sum.inr i0)` of the `z_{Ψ₇}` block to
the static coordinate `cleanKStaticPsi7bIndex … i0`. This identifies the slot left unnamed by
`Eq29.AmbientRenaming.eq29ResidualRouting_abstract_psi7b`. -/
theorem Eq29.SecondRowRouting.eq29ResidualRouting_abstract_exact_psi7b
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
    (i0 : Fin psi7b) :
    ((((hVblk.trans
              (evInf.sumCongr ((eMix.sumCongr epl).sumCongr
                (eMix.sumCongr epr)))).sumCongr hZ7).sumCongr
            (Equiv.refl (Fin rRows ⊕ Fin g))).trans
        (Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))
        (Sum.inl (Sum.inr (hZ7.symm (Sum.inr i0)))) =
      Sum.inl (cleanKStaticPsi7bIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.apply_symm_apply]
  rfl

/-- An equivalence between the pure-right block and `Fin w`, given
`w = pureRightCount A`; it is the split used inside
`Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting`, so that the exact routing
lemma below can be indexed by the `w` slot. -/
noncomputable def Eq29.SecondRowRouting.pureRightWSplit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (w : ℕ) (hw : w = NormalForm.BlockCounts.pureRightCount A) :
    NormalForm.BlockBridge.PureRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ≃ Fin w :=
  (Fintype.equivFin _).trans
    (finCongr (by
      rw [hw, NormalForm.BlockCounts.pureRightCount, Nat.card_eq_fintype_card]))

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the pure-right
position with `w`-index `i0` of the `v`-block to the static coordinate
`cleanKStaticWIndex … i0`. -/
theorem Eq29.SecondRowRouting.eq29AmbientResidualEquiv_apply_exact_w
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
    (i0 : Fin w) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inr
              ((Eq29.SecondRowRouting.pureRightWSplit A w hw).symm i0))))))) =
      Sum.inl (cleanKStaticWIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.SecondRowRouting.eq29ResidualRouting_abstract_exact_pureRight
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
      d0Right eDelta0 delta1Equiv) _
    (Eq29.SecondRowRouting.pureRightWSplit A w hw) _ i0

/-- The residual equivalence `eq29AmbientResidualEquivOfSplitsWithRouting` sends the `Ψ₇b`
position `i0` of the `z_{Ψ₇}` block to the static coordinate `cleanKStaticPsi7bIndex … i0`. -/
theorem Eq29.SecondRowRouting.eq29AmbientResidualEquiv_apply_exact_psi7b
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
    (i0 : Fin psi7b) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
        deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw
        (Sum.inl (Sum.inr (hZ7Domain.symm (Sum.inr i0)))) =
      Sum.inl (cleanKStaticPsi7bIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.SecondRowRouting.eq29ResidualRouting_abstract_exact_psi7b
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
      d0Right eDelta0 delta1Equiv) _ _ _ i0

/-- The `M₂` static `Q` copies of `Δtail/Ω₁/Ω₂` (the coordinates `q_{Δ_{[2:m]}}`, `q_{Ω₁}`,
`q_{Ω₂}`) are images under the eq. (29) renaming of mixed-right `q` sources, which are `M₂`
form-(18) variables. -/
theorem Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ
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
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1
              omega2 psi7a d0Right eDelta0 delta1Equiv).symm
            (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1
              deltaTail omega1 omega2 slot))))))))) =
      Sum.inl
        (cleanKStaticPrivateQIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b slot) :=
  Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
    psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
        m.toPhi m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi
        m.toPsi _))
    (Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateQ A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw slot)

/-- The static pure-right `w` coordinate is the image under the eq. (29) renaming of a pure-right
`w` source. -/
theorem Eq29.SecondRowRouting.blockRenaming_apply_exact_w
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
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin w) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr
          ((Eq29.SecondRowRouting.pureRightWSplit A w hw).symm i0)))))))) =
      Sum.inl (cleanKStaticWIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) :=
  Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
    psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
        m.toPhi m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureRight A U m.toSigma m.toPhi
        m.toPsi _))
    (Eq29.SecondRowRouting.eq29AmbientResidualEquiv_apply_exact_w A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0)

/-- The static `z_{Ψ₇b}` coordinate is the image under the eq. (29) renaming of a variable in the
`Ψ₇b` half of the `z_{Ψ₇}` block. -/
theorem Eq29.SecondRowRouting.blockRenaming_apply_exact_psi7b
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
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin psi7b) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
          (m.toPsi.equiv.symm (Sum.inr (hZ7Domain.symm (Sum.inr i0))))))))) =
      Sum.inl (cleanKStaticPsi7bIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) :=
  Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
    psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
    (Eq29.AmbientRenaming.matchedAYZ_apply_Z7 A m _ (hZ7Domain.symm (Sum.inr i0))
      ((Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U m.toSigma m.toPhi
          m.toPsi (m.toPsi.equiv.symm (Sum.inr (hZ7Domain.symm (Sum.inr i0))))).trans
        (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
          (m.toPsi.equiv.apply_symm_apply _))))
    (Eq29.SecondRowRouting.eq29AmbientResidualEquiv_apply_exact_psi7b A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0)

/-! ### `M₂` slots come from `M₂` sources -/

/--
Every eq. (26) `M₂` slot `c ∈ cleanKSplitIsM2 …` of `CleanKAmbientSplitIndex` is the image under
the eq. (29) ambient renaming of a form-(18) variable of the second row: `Eq29.sourceIsM2` holds
for the preimage of `c`.

This is the `M₂` analogue of `Eq29.FirstRowRouting.eq29AmbientRenaming_semanticFirstRow_isM1`;
it is used for `Basis26.NormalForm.m2_semanticSlotsAreM2`.
-/
theorem Eq29.SecondRowRouting.eq29AmbientRenaming_semanticM2Slots_isM2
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
    ∀ c ∈ cleanKSplitIsM2
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1,
      Eq29.sourceIsM2 A U
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
          delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
          psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
          hv hw rfl rfl rfl rfl rfl rfl).symm c) := by
  set bRen :=
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
      psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
      hv hw rfl rfl rfl rfl rfl rfl with hbRen
  -- For each slot, name a source, show the renaming sends it to the slot, and read
  -- off its form-(18) block classification.
  have key : ∀ (src : Eq29.AmbientSourceIndex A U) (c),
      bRen src = c → Eq29.sourceIsM2 A U src → Eq29.sourceIsM2 A U (bRen.symm c) := by
    rintro src c rfl h
    rwa [bRen.symm_apply_apply]
  rintro (stat | live) hc
  · rcases stat with ((((((((gi | ri) | vi) | dt) | o1) | o2) | ga) | gb) | wi) | pb
    · -- `g`: the fourwise intersection, `M₂` because `g ⊆ M₁ ∩ M₂ ∩ M₃`
      refine key (Sum.inr gi) _ ?_ trivial
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw (Sum.inr gi)
        (Sum.inr (Sum.inr gi)) _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F4
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ gi)
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_g A D m.n7 delta1
          deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw gi)
    · -- `r(2)`: the first-three intersection
      refine key (Sum.inl (Sum.inr (Fin.cast (by omega) ri))) _ ?_ trivial
      have h := Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis
        m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
        (Sum.inl (Sum.inr (Fin.cast (by omega) ri)))
        (Sum.inr (Sum.inl (Fin.cast (by omega) ri)))
        (cleanKStaticRRowsIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b
          (Fin.cast (by omega) (Fin.cast (by omega) ri)))
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F3
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ (Fin.cast (by omega) ri))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_rRows A D m.n7
          delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b
          d0Right hZ7Domain eDelta0 delta1Equiv hgamma hv hw
          (Fin.cast (by omega) ri))
      convert h using 1
      rfl
    · -- `v`: the interactive core, `M₂` because `M₂x = g, r(2), v, q, w, z`
      refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl
        ((Eq29.ResidualSplits.coreIntersectionSplit A v hv).symm vi)))))) _ ?_ trivial
      exact Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
            m.toPhi m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore A U m.toSigma m.toPhi
            m.toPsi _))
        (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_v A D m.n7 delta1
          deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw vi)
    · -- `Δtail`: the `P` copy is not in `M₂`; the `Q` copy is
      rcases dt with dP | dQ
      · exact hc.elim
      · refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inl (Sum.inl dQ))) trivial
    · rcases o1 with oP | oQ
      · exact hc.elim
      · refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inl (Sum.inr oQ))) trivial
    · rcases o2 with oP | oQ
      · exact hc.elim
      · refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inr oQ)) trivial
    · exact hc.elim -- `u_Γ` is a pure-left source, not in `M₂`
    · exact hc.elim -- `u_Γ̄` likewise
    · -- the pure-right `w`
      refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_w A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw wi) trivial
    · -- the `z_{Ψ₇b}` block
      refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_psi7b A hPairDis
        m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw pb) trivial
  · rcases live with ayz | pq
    · rcases ayz with (((((s1 | s2) | s3) | s4) | p5) | p6)
      · rcases s1 with (a1 | y1) | z1
        · exact hc.elim
        · exact hc.elim
        · -- `z₁`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
            (m.toPsi.equiv.symm (Sum.inl (Sum.inl (Sum.inl z1))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Z1 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ z1
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
                (m.toPsi.equiv.apply_symm_apply _)))
      · rcases s2 with a2 | y2
        · exact hc.elim
        · exact hc.elim
      · rcases s3 with a3 | z3
        · exact hc.elim
        · -- `z₃`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
            (m.toPsi.equiv.symm (Sum.inl (Sum.inl (Sum.inr z3))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Z3 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ z3
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
                (m.toPsi.equiv.apply_symm_apply _)))
      · exact hc.elim -- `a₄`
      · rcases p5 with y5 | z5
        · exact hc.elim
        · -- `z₅`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
            (m.toPsi.equiv.symm (Sum.inl (Sum.inr z5)))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Z5 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ z5
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
                (m.toPsi.equiv.apply_symm_apply _)))
      · exact hc.elim -- `y₆`
    · rcases pq with (d0p | d0pp) | d1
      · rcases d0p with (p0 | q0) | z0
        · exact hc.elim
        · -- `Q₀`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
                psi7a d0Right eDelta0 delta1Equiv).symm
              (Sum.inl (Sum.inl q0)))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Q0 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ q0
            (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma
              m.toPhi m.toPsi _)
        · -- `Z₀ = z_{Ψ₇a}`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
            (m.toPsi.equiv.symm (Sum.inr (hZ7Domain.symm (Sum.inl z0))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Z0 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ z0
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
                (m.toPsi.equiv.apply_symm_apply _)))
      · rcases d0pp with p0pp | q0pp
        · exact hc.elim
        · -- `Q₀''`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
                psi7a d0Right eDelta0 delta1Equiv).symm
              (Sum.inl (Sum.inr q0pp)))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Q0pp A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ q0pp
            (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma
              m.toPhi m.toPsi _)
      · rcases d1 with p1 | q1
        · exact hc.elim
        · -- `Q₁`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
                psi7a d0Right eDelta0 delta1Equiv).symm
              (Sum.inr (Sum.inl (Sum.inl (Sum.inl q1)))))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_Q1 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ q1
            (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma
              m.toPhi m.toPsi _)

end

end Grassmann.Pseudorandom
