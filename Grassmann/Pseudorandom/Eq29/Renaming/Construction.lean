import Grassmann.Pseudorandom.Eq29.Renaming.EresApplyStatic

/-!
# The ambient renaming of equation (29)

Part of the proof of Theorem 2.15 in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006): the change of variables that rewrites the
ambient coordinates in the variables of display (26), split as in §7 into the *static*
coordinates (the `J_s` inputs, `CleanKAmbientStaticIndex`) and the *live* ones (the `K_s`
inputs, which are Fourier-expanded to reach (29)). This file constructs the bijection
`Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting` from the source coordinates
`Eq29.AmbientSourceIndex` (the form-(18) variables of §5.2 and the two intersection blocks `g`,
`r` of §5.1) to these coordinates `CleanKAmbientSplitIndex`, together with its explicit formula
`eq29AmbientRenamingOfSplitsWithRouting_apply`. The live coordinates come in two groups: the
*`A, Y, Z` copies* (the `a`, `y`, `z` variables of the Lemma A.2 blocks, e.g. `a_{Σ₁}`,
`y_{Φ₁}`, `z_{Ψ₁}`) and the *`P, Q` copies* (`p` and `q` on `Δ₀'`, `Δ₀''`, `Δ₁`, and
`z_{Ψ₇a}`).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
**Ambient regrouping for equation (29).**

A bijection from the source coordinates `Eq29.AmbientSourceIndex A U` (the form-(18) full
variable index plus the first-three and fourwise intersection blocks) onto the equation-(29)
ambient coordinates `CleanKAmbientSplitIndex`, for the given block counts. It composes:

* the named-block relabeling of the form-(18) variables
  (`NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv`) with the extraction of the
  matched `A, Y, Z` copies (`NormalForm.BlockCount.matchedAYZCopies_withIntersections`);
* the residual bijection `Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting`,
  which sends the remaining blocks onto the static coordinates and the `P, Q` copies using the
  §5.5 Step 2 split `hZ7Domain : Ψ₇ ≃ Ψ₇a ⊕ Ψ₇b` of `A₇`, the split
  `eDelta0 : Δ₀ ≃ Δ₀' ⊕ Δ₀''`, and the Lemma A.3 split `delta1Equiv` of the remaining matched
  `p` indices into `Δ₁`, `Δ₂ ∪ … ∪ Δ_m`, `Ω₁`, `Ω₂`;
* the reassociation `Eq29.staticPqAyzSwap` and the replication equivalences
  `cleanKAmbientCopiesToSplitEquiv`, `cleanKAmbientSplitIndex_replicatedEquiv`.

The `A, Y, Z` counts `sigmaᵢ`, `phi5`, `phi6` are tied to the sizes `m.n1, …, m.n6` of the
matched Lemma A.2 blocks by the hypotheses `hsigmaᵢ`, `hphiᵢ`. Since the `P` blocks are routed
by the given splits, the first-, second- and third-row routing lemmas can compute the image of
each `P` coordinate.
-/
noncomputable def Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting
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
    -- the equation-(26) block counts:
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    -- hypotheses relating them to the normal form:
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (hsigma1 : sigma1 = m.n1) (hsigma2 : sigma2 = m.n2)
    (hsigma3 : sigma3 = m.n3) (hsigma4 : sigma4 = m.n4)
    (hphi5 : phi5 = m.n5) (hphi6 : phi6 = m.n6) :
      (Eq29.AmbientSourceIndex A U ≃
        Eq29.AmbientTargetIndex A v deltaTail omega1 omega2 gamma gammaBar
          w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1) := by
  classical
  change
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
        CleanKAmbientSplitIndex
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
  -- The matched seven-block partition `m` makes the equation-(26) tail size matchings
  -- (`Φ₁ = Σ₁ = Ψ₁`, `Φ₂ = Σ₂`, `Ψ₃ = Σ₃`, `Φ₅ = Ψ₅`) hold definitionally, so the `A, Y, Z`
  -- copies are assembled from matched blocks (`cleanKAYZMatchedSourceToCopiesEquiv`).
  set σ := m.toSigma with hσdef
  set φ := m.toPhi with hφdef
  set ψ := m.toPsi with hψdef
  have _namedBlockEquiv :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ≃ _ :=
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
  have _matchedCopies :
      cleanKAYZMatchedSourceIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 ≃
        CleanKAYZCopiesIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 :=
    cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
  -- Reduce the target from `CleanKAmbientSplitIndex` to its replicated form.
  suffices h :
          (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
              (CleanKAmbientStaticIndex
                  (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
                  (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
                  v deltaTail omega1
                  omega2 gamma gammaBar w psi7b ⊕
                (CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ⊕
                  CleanKPQReplicatedIndex psi7a d0Right delta1))) by
    exact h.trans
        (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
  -- Reduce further to the plain displayed-copies index `CleanKAmbientCopiesIndex`, via
  -- `cleanKAmbientCopiesToSplitEquiv`.
  suffices h :
          (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
              CleanKAmbientCopiesIndex
                (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
                (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
                v deltaTail omega1
                omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5
                phi6 psi7a d0Right delta1) by
    exact h.trans
        (cleanKAmbientCopiesToSplitEquiv
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
          v deltaTail
          omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1)
  -- Split the source as `residualSource ⊕ CleanKAYZCopiesIndex n₁ … n₆`, where the residual
  -- source consists of the `v`-block, the `Ψ₇` tail `Fin n₇`, and the two intersection blocks.
  have hAYZ :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
        (Eq29.ResidualSourceIndex A m.n7 ⊕
          CleanKAYZCopiesIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)) := by
    change
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
        (((Eq29.VBlockIndex A ⊕ Fin m.n7) ⊕
            (Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) ⊕
          CleanKAYZCopiesIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6))
    exact NormalForm.BlockCount.matchedAYZCopies_withIntersections _namedBlockEquiv _matchedCopies
  -- Send the residual source onto `CleanKAmbientStaticIndex ⊕ CleanKPQCopiesIndex` by the
  -- explicit residual bijection.
  have eres :=
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
      deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
      eDelta0 delta1Equiv hgamma hv hw
  -- Specialize the `A, Y, Z` counts to the matched counts `m.nᵢ`.
  simp only [hsigma1, hsigma2, hsigma3, hsigma4, hphi5, hphi6]
  -- source ≃ residualSource ⊕ AYZ ≃ (static ⊕ PQ) ⊕ AYZ ≃ static ⊕ (AYZ ⊕ PQ).
  exact hAYZ.trans ((Equiv.sumCongr eres (Equiv.refl _)).trans
    (Eq29.staticPqAyzSwap _ _ _))

/-- Explicit formula for `eq29AmbientRenamingOfSplitsWithRouting` at the matched counts, as
the composite of its constituent bijections. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting_apply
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
    (z : Eq29.AmbientSourceIndex A U) :
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting A hPairDis m D delta1 deltaTail
        omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right
        m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0 hv hw rfl rfl rfl rfl rfl rfl z =
      (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv
          (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1).symm
        (cleanKAmbientCopiesToSplitEquiv
          (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
          v deltaTail omega1 omega2 gamma gammaBar w psi7b m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
          psi7a d0Right delta1
          (Eq29.staticPqAyzSwap
            (CleanKAmbientStaticIndex (NormalForm.BlockCounts.fourwiseIntersectionCount A)
              (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0) v deltaTail omega1 omega2
              gamma gammaBar w psi7b)
            (CleanKPQCopiesIndex psi7a d0Right delta1)
            (CleanKAYZCopiesIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
            ((Equiv.sumCongr
                (Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D m.n7 delta1
                  deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
                  eDelta0 delta1Equiv hgamma hv hw)
                (Equiv.refl (CleanKAYZCopiesIndex m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)))
              (NormalForm.BlockCount.matchedAYZCopies_withIntersections
                (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
                (cleanKAYZMatchedSourceToCopiesEquiv m.n1 m.n2 m.n3 m.n4 m.n5 m.n6)
                z)))) :=
  rfl


end

end Grassmann.Pseudorandom
