import Grassmann.Pseudorandom.Basis26.FourthRow.PhysicalRange

/-!
# Fourth-row ambient range

Part of §7 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), for the factor `λ₄` of equation (29). The physical fourth-row live
map `Basis26.FourthRow.physicalLiveMap` sends a vector of the actual row space of `M₄` to its
coordinates on the live variables `K₄`. This module extends it to the common generated ambient
space, in the form needed for row-basis normalization, and shows that on the physical fourth
row space its range is the range of the cleared `K₄` map `Basis26.FourthRow.k4Map` (the map
of (29) with the `σ(·)` shifts removed).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A linear extension of the physical fourth-row live map to the common generated ambient. -/
noncomputable def Basis26.FourthRow.ambientLiveMap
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
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      Basis26.FourthRow.LiveSpace S H :=
  Classical.choose
    (LinearMap.exists_extend
      (Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H))

/-- The ambient extension restricts to the physical fourth-row live map. -/
theorem Basis26.FourthRow.ambientLiveMap_domRestrict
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
    (Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H).domRestrict
        (Basis26.PhysicalRowSpace A 3) =
      Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H :=
  Classical.choose_spec
    (LinearMap.exists_extend
      (Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H))

/-- On the physical fourth row space, the ambient extension has exactly the range of the cleared
`K₄` map `Basis26.FourthRow.k4Map`. -/
theorem Basis26.FourthRow.ambientLiveMap_range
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
        ((Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H).domRestrict
          (Basis26.PhysicalRowSpace A 3)) =
      LinearMap.range (Basis26.FourthRow.k4Map S H) := by
  calc
    LinearMap.range
        ((Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H).domRestrict
          (Basis26.PhysicalRowSpace A 3)) =
        LinearMap.range
          (Basis26.FourthRow.physicalLiveMap A hnormal hUsup S H) :=
      congrArg (fun f => LinearMap.range f)
        (Basis26.FourthRow.ambientLiveMap_domRestrict
          A hnormal hUsup S H)
    _ = LinearMap.range (Basis26.FourthRow.k4Map S H) :=
      Basis26.FourthRow.physicalLiveMap_range A hnormal hUsup S H

end Grassmann.Pseudorandom
