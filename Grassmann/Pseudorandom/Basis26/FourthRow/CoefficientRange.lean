import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientCoordinates

/-!
# Fourth-row coefficient range

Part of §7 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), for the factor `λ₄` of equation (29). The fourth-row live map on
the form-(18) coefficient submodule (the map to the coordinates on the Fourier variables `K₄`)
is the cleared `K₄` map of equation (29) (with the `σ(·)` shifts removed) applied to the live
coordinates of the coefficient basis `Basis26.FourthRow.liveStaticCoefficientBasis`, in which
the coordinates of the Lemma A.2 block `A₇ = {z_k : k ∈ Ψ₇}` are split into range and kernel
parts (`A₇a` and `A₇b` of Step 2 of §5.5). Its range is the range of the `K₄` map.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The cleared `K₄` map `eq29ClearedK4Map` of equation (29), at the counts of the seven-block
data `S` with the `A₇` block split into its range rank and complement rank. -/
def Basis26.FourthRow.k4Map
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.FourthRow.K4Space S H →ₗ[F2]
      Basis26.FourthRow.LiveSpace S H :=
  eq29ClearedK4Map S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
    (S.a7RangeRank H)
    (S.a7ComplementRank H) (Nat.card H.delta1)

/-- The live map of the fourth row on the form-(18) coefficient submodule: take the live
coordinates in `Basis26.FourthRow.liveStaticCoefficientBasis`, then apply the `K₄` map. -/
noncomputable def Basis26.FourthRow.coefficientLiveMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      Basis26.FourthRow.LiveSpace S H :=
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  (Basis26.FourthRow.k4Map S H).comp
    (basisLeftCoordinateMap (K := F2)
      (Basis26.FourthRow.liveStaticCoefficientBasis S H))

/-- The fourth-row coefficient live map has the same range as the `K₄` map. -/
theorem Basis26.FourthRow.coefficientLiveMap_range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    LinearMap.range (Basis26.FourthRow.coefficientLiveMap S H) =
      LinearMap.range (Basis26.FourthRow.k4Map S H) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  exact range_comp_basisLeftCoordinateMap (K := F2)
    (Basis26.FourthRow.liveStaticCoefficientBasis S H)
    (Basis26.FourthRow.k4Map S H)

end Grassmann.Pseudorandom
