import Grassmann.Pseudorandom.Eq29.Routing.SecondRow

/-!
# `M₃` slots of the eq. (29) ambient pull back to `M₃` sources

The third-row counterpart of `Grassmann.Pseudorandom.Eq29.Routing.SecondRow`, in §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). A *slot* is one position of the split ambient index `CleanKAmbientSplitIndex`
(static coordinates `J_s` and live coordinates `K_s` of §7), and an *`M₃` slot* is one that
`M₃` reads in (26). `Eq29.ThirdRowRouting.eq29AmbientRenaming_semanticM3Slots_isM3` states
that every eq. (26) `M₃` slot is the image under the eq. (29) ambient renaming of a form-(18)
variable of `M₃`.

The `M₃` slots (from eq. (26), `M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w`, and the `J`/`K` split
table below it) are as follows, with `Δtail = Δ_{[2:m]}`, `a₁, …, a₄ = a_{Σ₁}, …, a_{Σ₄}`,
`P₀ = p_{Δ₀'}`, `P₀'' = p_{Δ₀''}`, `P₁ = p_{Δ₁}` (similarly for `Q`) and `Z₀ = z_{Ψ₇a}`:

| static | `g` | `r` | `v` | `Δtail` | `Ω₁` | `Ω₂` | `u_Γ` | `u_Γ̄` | `w` | `z_Ψ₇b` |
|--------|-----|-----|-----|---------|------|------|-------|--------|-----|---------|
| `M₃`   |  ✓  |  ✓  |  ✗  | `P,Q`   | `P,Q`| `P,Q`|  ✓    |  ✓     |  ✓  |   ✗     |

| copies | `a₁` | `a₂` | `a₃` | `a₄` | `P₀` | `Q₀` | `Z₀` | `P₀''` | `Q₀''` | `P₁` | `Q₁` |
|--------|------|------|------|------|------|------|------|--------|--------|------|------|
| `M₃`   |  ✓   |  ✓   |  ✓   |  ✓   |  ✓   |  ✓   |  ✗   |  ✓     |  ✓     |  ✓   |  ✓   |

The `(p+q)` rows of eq. (26) are treated as in `Grassmann.Pseudorandom.Basis26.Slot.M23Predicate`:
a row `p_j + q_j` is a sum of two form-(18) basis vectors, and the set of ambient coordinates it
occupies is `{p_j, q_j}`, so the `M₃` slot set contains both the `P` and the `Q` copy of every
`Δ`/`Ω` block. Accordingly `sourceIsM3`
(`NormalForm.FirstThree.coreTailFullVariableIsThirdRow`, `{a, p, q, u, w}`)
holds on the mixed-left, mixed-right, pure-left, pure-right and `a` blocks
alike, and every case of the proof closes by `trivial` once its source is named.

Eq. (26) gives two differences from `M₂`: `M₃` has no interactive core `v` and no `z`
variables (so neither the `v` slot nor `z_{Ψ₇b}` nor `Z₀` is an `M₃` slot), and it contains the
whole pure-left pair `Γ ⊕ Γ̄`, which `M₂` does not.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The static `P` copies of `Δtail/Ω₁/Ω₂` are images under the eq. (29) renaming of mixed-left
`p` sources. -/
theorem Eq29.ThirdRowRouting.blockRenaming_apply_exact_privateP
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
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1
              omega2 psi7a d0Right eDelta0 delta1Equiv).symm
            (Eq29.StaticPQWiring.privateStaticFineSlot psi7a d0Right delta1
              deltaTail omega1 omega2 slot))))))))) =
      Sum.inl
        (cleanKStaticPrivatePIndex
          (NormalForm.BlockCounts.fourwiseIntersectionCount A)
          (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b slot) :=
  Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
    psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
        m.toPhi m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi
        m.toPsi _))
    (Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateP A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw slot)

/-- The static `u_Γ` coordinate is the image under the eq. (29) renaming of a pure-left source. -/
theorem Eq29.ThirdRowRouting.blockRenaming_apply_exact_gamma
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
    (i0 : Fin gamma) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr
          ((Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma).symm
            (Sum.inl i0))))))))) =
      Sum.inl (cleanKStaticGammaIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) :=
  Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
    psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
        m.toPhi m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi
        m.toPsi _))
    (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gamma A D m.n7
      delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0)

/-- The static `u_Γ̄` coordinate is the image under the eq. (29) renaming of a pure-left source. -/
theorem Eq29.ThirdRowRouting.blockRenaming_apply_exact_gammaBar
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
    (i0 : Fin gammaBar) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1
        deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw
        rfl rfl rfl rfl rfl rfl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr
          ((Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma).symm
            (Sum.inr i0))))))))) =
      Sum.inl (cleanKStaticGammaBarIndex
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b i0) :=
  Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
    delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
    psi7a psi7b d0Right hZ7Domain eDelta0 hv hw _ _ _
    (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma
        m.toPhi m.toPsi) _ _ _
      (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi
        m.toPsi _))
    (Eq29.FirstRowRouting.eq29AmbientResidualEquiv_apply_exact_gammaBar A D m.n7
      delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
      hZ7Domain eDelta0 delta1Equiv hgamma hv hw i0)

/-! ### `M₃` slots come from `M₃` sources -/

/--
Every eq. (26) `M₃` slot `c ∈ cleanKSplitIsM3 …` of `CleanKAmbientSplitIndex` is the image under
the eq. (29) ambient renaming of a form-(18) variable of the third row: `Eq29.sourceIsM3` holds
for the preimage of `c`. It is used for `Basis26.NormalForm.m3_semanticSlotsAreM3`.
-/
theorem Eq29.ThirdRowRouting.eq29AmbientRenaming_semanticM3Slots_isM3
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
    ∀ c ∈ cleanKSplitIsM3
        (NormalForm.BlockCounts.fourwiseIntersectionCount A)
        (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
        v deltaTail omega1 omega2 gamma gammaBar w psi7b
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 psi7a d0Right delta1,
      Eq29.sourceIsM3 A U
        ((Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
          delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
          psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
          hv hw rfl rfl rfl rfl rfl rfl).symm c) := by
  set bRen :=
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
      psi7a psi7b d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
      hv hw rfl rfl rfl rfl rfl rfl with hbRen
  have key : ∀ (src : Eq29.AmbientSourceIndex A U) (c),
      bRen src = c → Eq29.sourceIsM3 A U src → Eq29.sourceIsM3 A U (bRen.symm c) := by
    rintro src c rfl h
    rwa [bRen.symm_apply_apply]
  rintro (stat | live) hc
  · rcases stat with ((((((((gi | ri) | vi) | dt) | o1) | o2) | ga) | gb) | wi) | pb
    · -- `g`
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
    · -- `r(3)`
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
    · exact hc.elim -- eq. (26) gives `M₃` no interactive core `v`
    · -- `Δtail`: both copies are in `M₃` (the `(p+q)` rows)
      rcases dt with dP | dQ
      · refine key _ _ (Eq29.ThirdRowRouting.blockRenaming_apply_exact_privateP A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inl (Sum.inl dP))) trivial
      · refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inl (Sum.inl dQ))) trivial
    · rcases o1 with oP | oQ
      · refine key _ _ (Eq29.ThirdRowRouting.blockRenaming_apply_exact_privateP A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inl (Sum.inr oP))) trivial
      · refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inl (Sum.inr oQ))) trivial
    · rcases o2 with oP | oQ
      · refine key _ _ (Eq29.ThirdRowRouting.blockRenaming_apply_exact_privateP A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inr oP)) trivial
      · refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_privateQ A
          hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
          hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw
          (Sum.inr oQ)) trivial
    · -- `u_Γ`
      refine key _ _ (Eq29.ThirdRowRouting.blockRenaming_apply_exact_gamma A hPairDis
        m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw ga) trivial
    · -- `u_Γ̄`
      refine key _ _ (Eq29.ThirdRowRouting.blockRenaming_apply_exact_gammaBar A
        hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv
        hgamma v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw gb) trivial
    · -- the pure-right `w`
      refine key _ _ (Eq29.SecondRowRouting.blockRenaming_apply_exact_w A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w
        psi7a psi7b d0Right hZ7Domain eDelta0 hv hw wi) trivial
    · exact hc.elim -- eq. (26) gives `M₃` no `z` tail
  · rcases live with ayz | pq
    · rcases ayz with (((((s1 | s2) | s3) | s4) | p5) | p6)
      · rcases s1 with (a1 | y1) | z1
        · -- `a₁`
          refine key (Sum.inl (Sum.inl (Sum.inl
            (m.toSigma.equiv.symm (Sum.inl (Sum.inl (Sum.inl a1))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_A1 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ a1
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_ablock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg Sum.inl (m.toSigma.equiv.apply_symm_apply _)))
        · exact hc.elim
        · exact hc.elim
      · rcases s2 with a2 | y2
        · -- `a₂`
          refine key (Sum.inl (Sum.inl (Sum.inl
            (m.toSigma.equiv.symm (Sum.inl (Sum.inl (Sum.inr a2))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_A2 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ a2
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_ablock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg Sum.inl (m.toSigma.equiv.apply_symm_apply _)))
        · exact hc.elim
      · rcases s3 with a3 | z3
        · -- `a₃`
          refine key (Sum.inl (Sum.inl (Sum.inl
            (m.toSigma.equiv.symm (Sum.inl (Sum.inr a3)))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_A3 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ a3
            ((Eq29.AmbientRenaming.namedBlockEquiv_apply_ablock A U m.toSigma m.toPhi
                m.toPsi _).trans
              (congrArg Sum.inl (m.toSigma.equiv.apply_symm_apply _)))
        · exact hc.elim
      · -- `a₄`
        refine key (Sum.inl (Sum.inl (Sum.inl
          (m.toSigma.equiv.symm (Sum.inr s4))))) _ ?_ trivial
        exact Eq29.AmbientRenaming.blockRenaming_apply_A4 A hPairDis m D delta1
          deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
          psi7b d0Right hZ7Domain eDelta0 hv hw _ s4
          ((Eq29.AmbientRenaming.namedBlockEquiv_apply_ablock A U m.toSigma m.toPhi
              m.toPsi _).trans
            (congrArg Sum.inl (m.toSigma.equiv.apply_symm_apply _)))
      · rcases p5 with y5 | z5
        · exact hc.elim
        · exact hc.elim
      · exact hc.elim -- `y₆`
    · rcases pq with (d0p | d0pp) | d1
      · rcases d0p with (p0 | q0) | z0
        · -- `P₀`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
                psi7a d0Right eDelta0 delta1Equiv).symm
              (Sum.inl (Sum.inl p0)))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_P0 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ p0
            (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma
              m.toPhi m.toPsi _)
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
        · exact hc.elim -- `Z₀ = z_{Ψ₇a}` is a `z` variable, not in `M₃`
      · rcases d0pp with p0pp | q0pp
        · -- `P₀''`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
                psi7a d0Right eDelta0 delta1Equiv).symm
              (Sum.inl (Sum.inr p0pp)))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_P0pp A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ p0pp
            (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma
              m.toPhi m.toPsi _)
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
        · -- `P₁`
          refine key (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl
            ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2
                psi7a d0Right eDelta0 delta1Equiv).symm
              (Sum.inr (Sum.inl (Sum.inl (Sum.inl p1)))))))))))) _ ?_ trivial
          exact Eq29.AmbientRenaming.blockRenaming_apply_P1 A hPairDis m D delta1
            deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a
            psi7b d0Right hZ7Domain eDelta0 hv hw _ p1
            (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma
              m.toPhi m.toPsi _)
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
