import Grassmann.Pseudorandom.FinePartition.Wiring
import Grassmann.Pseudorandom.Eq29.Routing.AYZLive

/-!
# Cardinality splits of the pure-left and core blocks

Two equivalences used in the eq. (29) residual renaming of Khot–Minzer–Safra (§5.5): the
pure-left block of the form-(18) core splits as `Fin gamma ⊕ Fin gammaBar`, and the core
intersection (`V`) block is equivalent to `Fin v`, given the count identities. They are named
definitions so that the routing lemmas can refer to them without unfolding the residual
renaming.
-/

namespace Grassmann.Pseudorandom



/-- An equivalence between the pure-left block and `Fin gamma ⊕ Fin gammaBar` (the eq. (26)
`Γ`/`Γ̄` blocks), given `gamma + gammaBar = pureLeftCount A`. -/
noncomputable def Eq29.ResidualSplits.pureLeftGammaSplit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (gamma gammaBar : ℕ)
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A) :
    NormalForm.BlockBridge.PureLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ≃
      Fin gamma ⊕ Fin gammaBar := by
  classical
  apply (Fintype.equivFin _).trans
  apply (finCongr ?_).trans finSumFinEquiv.symm
  have hcount :
      NormalForm.BlockCounts.pureLeftCount A =
        Fintype.card
          (NormalForm.BlockBridge.PureLeftIndex
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) := by
    rw [NormalForm.BlockCounts.pureLeftCount, Nat.card_eq_fintype_card]
  omega

/-- An equivalence between the core intersection block `VIndex` and `Fin v` (the eq. (26) `v`
block), given `v = coreIntersectionCount A`. -/
noncomputable def Eq29.ResidualSplits.coreIntersectionSplit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (v : ℕ) (hv : v = NormalForm.BlockCounts.coreIntersectionCount A) :
    NormalForm.BlockBridge.VIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ≃ Fin v := by
  classical
  apply (Fintype.equivFin _).trans
  apply finCongr
  have hcount :
      NormalForm.BlockCounts.coreIntersectionCount A =
        Fintype.card
          (NormalForm.BlockBridge.VIndex
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) := by
    rw [NormalForm.BlockCounts.coreIntersectionCount, Nat.card_eq_fintype_card]
  omega

end Grassmann.Pseudorandom
