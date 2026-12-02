import PCP.MRLowDegree.Section8.Carrier.LocalFamily

/-!
# Section 8 nonedge spotting data for carrier-indexed local families

A *carrier* is the affine hyperplane on which a represented hyperplane index lives
(`PlowDimFixedCoreSection8CarrierLocalFamily` is a local decoder family indexed by carriers).
For such a family, two represented indices with the same carrier are automatically consistent,
so `CarrierSpottingData` asks only for the Section 8 spotting point, its marginal, and the
successful-fiber cover; `CarrierSpottingData.toSpottingGeometry` turns it into a
`SpottingGeometry`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n d : ℕ}

namespace Section8
namespace DistinctNonedge

/--
Nonedge spotting data for a carrier-indexed local family `L`: for each distinct nonedge pair
`(i, j)` of represented hyperplane indices, a spotting point on each pair fiber
(`spotPoint`), the domination of its point marginal by the uniform distribution
(`spotPoint_marginal`), and the fiber cover (`success_cover`).  The same-carrier consistency
field of `SpottingGeometry` is not needed, because it follows from `L`.
-/
structure CarrierSpottingData
    (B : ManifoldAmbient F (n + 2) → F)
    (L : PlowDimFixedCoreSection8CarrierLocalFamily K F (n + 1) d) where
  spotPoint :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) L.representedLocalPolynomial i j →
        PlowDimFixedCoreSection8PairFiber K F (n + 1) → ManifoldAmbient F n
  spotPoint_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) L.representedLocalPolynomial i j) →
        PointMarginalDomination (spotPoint i j hne hnonedge)
  success_cover :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) L.representedLocalPolynomial i j) →
        Section8.DistinctNonedge.fiberCover
          (K := K) (F := F) B L.representedLocalPolynomial
          (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
            (K := K) (F := F) L.represented_sameCarrierConsistent hne hnonedge)
          (spotPoint i j hne hnonedge)

namespace CarrierSpottingData

variable {B : ManifoldAmbient F (n + 2) → F}
variable {L : PlowDimFixedCoreSection8CarrierLocalFamily K F (n + 1) d}

/--
The `SpottingGeometry` given by carrier spotting data, with same-carrier consistency supplied by
the carrier local family `L` itself.
-/
def toSpottingGeometry
    (G : CarrierSpottingData (K := K) (F := F) (n := n) B L) :
    SpottingGeometry
      (K := K) (F := F) (n := n) B L.representedLocalPolynomial where
  sameCarrierConsistent := L.represented_sameCarrierConsistent
  spotPoint := G.spotPoint
  spotPoint_marginal := G.spotPoint_marginal
  success_cover := G.success_cover

end CarrierSpottingData

end DistinctNonedge
end Section8

end

end
end PCP.MRLowDegree
