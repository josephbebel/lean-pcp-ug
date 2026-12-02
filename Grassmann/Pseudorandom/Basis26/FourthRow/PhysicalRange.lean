import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientRange
import Grassmann.Pseudorandom.Basis26.FourthRow.PhysicalCoordinates

/-!
# Range of the fourth-row live map on the row space

Part of §7 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006): the factor `λ₄` of equation (29) for the matrix `M₄` (Lean index
`3`). The *live map* of the fourth row sends a vector of `rowspan(M₄)` to its coordinates on
the live variables `K₄` of the Fourier expansion (the coordinates indexed by
`CleanKVariableIndex`).

The fourth-row coefficient live map `Basis26.FourthRow.coefficientLiveMap`, composed with the
surjection `Basis26.FourthRow.physicalToCoefficient` from the row space of the fourth factor map,
has the same range as the cleared `K4` map `Basis26.FourthRow.k4Map` (the map
`eq29ClearedK4Map` of (29) with the `σ(·)` shifts removed). Its extension to the whole ambient
space is `Basis26.FourthRow.ambientLiveMap`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The fourth-row live map on the row space of the fourth factor map: `coefficientLiveMap`
composed with `physicalToCoefficient`. -/
noncomputable def Basis26.FourthRow.physicalLiveMap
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
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.PhysicalRowSpace A 3 →ₗ[F2]
      Basis26.FourthRow.LiveSpace S H :=
  (Basis26.FourthRow.coefficientLiveMap S H).comp
    (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup)

/-- The live map on the fourth row space has the same range as the `K4` map, since
`physicalToCoefficient` is surjective. -/
theorem Basis26.FourthRow.physicalLiveMap_range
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
    (H : Basis26.FinePartition A hPairDis) :
    LinearMap.range
        (Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H) =
      LinearMap.range (Basis26.FourthRow.k4Map S H) := by
  calc
    LinearMap.range
        (Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H) =
        LinearMap.range (Basis26.FourthRow.coefficientLiveMap S H) := by
      unfold Basis26.FourthRow.physicalLiveMap
      exact LinearMap.range_comp_of_range_eq_top
        (Basis26.FourthRow.coefficientLiveMap S H)
        (LinearMap.range_eq_top_of_surjective
          (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup)
          (Basis26.FourthRow.physicalToCoefficient_surjective
            A hnormal hPairDis hUsup))
    _ = LinearMap.range (Basis26.FourthRow.k4Map S H) :=
      Basis26.FourthRow.coefficientLiveMap_range S H

end Grassmann.Pseudorandom
