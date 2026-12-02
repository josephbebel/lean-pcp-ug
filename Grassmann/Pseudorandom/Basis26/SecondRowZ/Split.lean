import Grassmann.Pseudorandom.Basis26.SecondRowZ.Coordinates
import Grassmann.Pseudorandom.Basis26.GraphBasis
import Grassmann.Pseudorandom.FinePartition.A7.DomainCoordinates

/-!
# The A7 split of the second-row `z` coordinates

This file is part of the construction of basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), for the `z` variables of `M₂`. It
follows the Lemma A.2 coordinates `Z1 = z_{Ψ₁}`, `Z3 = z_{Ψ₃}`, `Z5 = z_{Ψ₅}` and
`Z7 = z_{Ψ₇}` through the matched-core refinement (which writes the core `p`, `q` blocks in the
matched bases of Lemma A.3) and the A7 split of Step 2 of §5.5, which splits
`A₇ = {z_k : k ∈ Ψ₇}` into a range part `A₇a` and a kernel part `A₇b`. The first three blocks are
unchanged; the range part of `Z7` is the live `Z0` block (`z_{Ψ₇a}`, Fourier-expanded in §7) and
its kernel part (`z_{Ψ₇b}`) is static.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The matched-core refinement leaves the Lemma A.2 `z` coordinates of a `z`-axis vector
unchanged: they land in the non-core summand. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_zAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.fullZAxisMap A U z) =
      Finsupp.mapDomain Sum.inr (S.a2ZCoordinateMap A hnormal hUsup z) := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_apply_zAxis]
  rw [LinearEquiv.trans_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_zero,
    LinearEquiv.refl_apply]
  apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
  rw [LinearEquiv.apply_symm_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]

/-- The index of a `Z7` coordinate in the fine matched coordinates after the Lemma A.2 change. -/
def FinePartition.SevenBlockData.fullA2Z7Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : Fin S.n7) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inr (Sum.inr j)

/-- The A7 coordinate change sends a vector supported on the `Z7` block to its image under the
range/kernel coordinate equivalence `a7CoefficientCoordinateEquiv`, with zero `Δ₀`
component. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_z7
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (z7 : Fin S.n7 →₀ F2) :
    S.a7MatchedCoordinateEquiv H
        (Finsupp.mapDomain (S.fullA2Z7Index H) z7) =
      Finsupp.mapDomain Sum.inr
        (S.a7CoefficientCoordinateEquiv H (z7, 0)) := by
  induction z7 using Finsupp.induction with
  | zero =>
      rw [show Finsupp.mapDomain (S.fullA2Z7Index H) 0 = 0 by rfl, map_zero]
      have hpair :
          ((0 : Fin S.n7 →₀ F2), (0 : H.delta0 →₀ F2)) = 0 := rfl
      rw [hpair, map_zero]
      rfl
  | single_add j a z7 hj ha ih =>
      have hpair :
          (Finsupp.single j a + z7, (0 : H.delta0 →₀ F2)) =
            (Finsupp.single j a, 0) + (z7, 0) := by
        rfl
      rw [Finsupp.mapDomain_add, map_add, ih, hpair, map_add,
        Finsupp.mapDomain_add]
      congr 1
      rw [Finsupp.mapDomain_single]
      have hseparate :
          S.separateA7CoefficientIndexEquiv H (S.fullA2Z7Index H j) =
            Sum.inr (Sum.inl j) := by
        rfl
      rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv,
        LinearEquiv.trans_apply, Finsupp.domLCongr_single, hseparate,
        LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_right,
        LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, LinearEquiv.trans_apply,
        Basis26.sumFinsuppEquiv_single_left]
      apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
      rw [LinearEquiv.apply_symm_apply,
        FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]

end Grassmann.Pseudorandom
