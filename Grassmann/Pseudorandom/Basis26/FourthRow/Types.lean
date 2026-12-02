import Grassmann.Pseudorandom.FinePartition.A7.CoefficientShear
import Grassmann.Pseudorandom.Basis26.Routing.Source
import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap

/-!
# Fourth-row coordinate types

Named index types for the fourth row (`M₄`) of basis (26) of Khot–Minzer–Safra,
"Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006), used in §7
for the factor `λ₄` of equation (29): the eight cleared `K₄` source blocks (the inputs of `λ₄`
after the `σ(·)` shifts are removed), the live index `CleanKVariableIndex` (the variables of the
cleaned `K` expansion) at the fourth-row counts, and the coordinate spaces over them. Naming
them keeps the dependent signatures of the fourth-row construction short.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index `Eq29.ClearedK4Index` of the eight cleared source blocks of `λ₄`,
`(a+y+z)₁, (a+y)₂, (a+z)₃, a_{Σ₄}, (y+z)₅, y_{Φ₆}, z_{Ψ₇a}+p_{Δ₀'}, p_{Δ₁}`, at the block sizes
of `S` and `H`. -/
abbrev Basis26.FourthRow.K4Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  Eq29.ClearedK4Index S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
    (S.a7RangeRank H)
    (Nat.card H.delta1)

/-- Relabel the Lemma A.3 block `Δ₁` (the type `H.delta1`) by the finite index
`Fin |Δ₁|` used in equation (29). -/
noncomputable def Basis26.FourthRow.deltaOneIndexEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    H.delta1 ≃ Fin (Nat.card H.delta1) :=
  Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])

/-- The live index `CleanKVariableIndex` (the union of the `K_s` variables) at the block sizes of
`S` and `H`. -/
abbrev Basis26.FourthRow.LiveIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  CleanKVariableIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
    (S.a7RangeRank H)
    (S.a7ComplementRank H) (Nat.card H.delta1)

/-- Coordinate vectors over `F2` on the cleared `K₄` source index `K4Index`. -/
abbrev Basis26.FourthRow.K4Space
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  Basis26.FourthRow.K4Index S H → F2

/-- Coordinate vectors over `F2` on the live index `LiveIndex`. -/
abbrev Basis26.FourthRow.LiveSpace
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  Basis26.FourthRow.LiveIndex S H → F2

end Grassmann.Pseudorandom
