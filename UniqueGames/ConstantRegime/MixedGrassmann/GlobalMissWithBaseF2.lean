import UniqueGames.ConstantRegime.MixedGrassmann.GlobalMissF2
import UniqueGames.ConstantRegime.MixedGrassmann.VertexMissWithBaseF2

/-!
# Global singleton miss mass with a parameterized robust Grassmann budget

This file extends the global left/right miss conversion to the with-base robust Grassmann budget.
It is the last bookkeeping layer before the final mixed-Grassmann gap route can consume a
concrete planar base constant such as `14`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/--
Left-side with-base robust vertexwise decoding, converted to global quotient-edge singleton
left-miss mass.
-/
theorem exists_leftVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
    [Nonempty G.U]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.U → ℝ)
    (B : ℝ)
    {τ leftConsistencyValue : ℝ}
    (hτ1 : τ < 1)
    (hB0 : 0 ≤ B)
    (hlocal :
      leftConsistencyValue ≤ τ + (1 - τ) *
        weightedConsistencyValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            leftVertexObservation (G := G) (r := r) u
              (fun edge => leftDecoded edge.1) (vertexConsistency u)))
    (hhit :
      ∀ u : G.U,
        ∃ label : AffineLabelSpace 2 G.a,
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (1 -
                (leftVertexObservation (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1) (vertexConsistency u)).consistencyValue) ≤
            (leftVertexObservation (G := G) (r := r) u
              (fun edge => leftDecoded edge.1) (vertexConsistency u)).hitMass
              ({label} : Finset (AffineLabelSpace 2 G.a))) :
    ∃ labU : G.LeftLabeling,
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - leftConsistencyValue) := by
  rcases
      exists_leftVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
        (G := G) (r := r) leftDecoded vertexConsistency B
        hτ1 hB0 hlocal hhit with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  rwa [uniformEdgeWeight_singletonLeftMiss_eq_avg_localSingletonLeftMiss
    (G := G) (r := r) leftDecoded labU]

/--
Right-side with-base robust vertexwise decoding, converted using the true right-vertex marginal.
-/
theorem exists_rightVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    (B : ℝ)
    {τ rightConsistencyValue : ℝ}
    (hτ1 : τ < 1)
    (hB0 : 0 ≤ B)
    (hlocal :
      rightConsistencyValue ≤ τ + (1 - τ) *
        weightedConsistencyValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v =>
            rightVertexObservation (G := G) (r := r) v
              (fun edge => rightDecoded edge.1) (vertexConsistency v)))
    (hhit :
      ∀ v : G.V,
        ∃ label : AffineLabelSpace 2 G.b,
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (1 -
                (rightVertexObservation (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1) (vertexConsistency v)).consistencyValue) ≤
            (rightVertexObservation (G := G) (r := r) v
              (fun edge => rightDecoded edge.1) (vertexConsistency v)).hitMass
              ({label} : Finset (AffineLabelSpace 2 G.b))) :
    ∃ labV : G.RightLabeling,
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonRightMiss rightDecoded labV)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - rightConsistencyValue) := by
  let Obs : G.V → QuotientObservationSystem 2 G.b r :=
    fun v =>
      rightVertexObservation (G := G) (r := r) v
        (fun edge => rightDecoded edge.1) (vertexConsistency v)
  have hObsWeight :
      ∀ v : G.V, (∑ edge : (Obs v).Patch, ((Obs v).weight edge : ℝ)) = 1 := by
    intro v
    exact rightVertexObservation_weight_sum_eq_one
      (G := G) (r := r) v (fun edge => rightDecoded edge.1) (vertexConsistency v)
  rcases exists_weightedMissMass_le_valueDeficit_of_robustGrassmannHitMassWithBase
      (rightVertexEdgeMarginalWeight (G := G) (r := r))
      (rightVertexEdgeMarginalWeight_sum_eq_one (G := G) (r := r))
      Obs B hObsWeight hτ1 hB0 hlocal hhit with
    ⟨labV, hmiss⟩
  refine ⟨labV, ?_⟩
  rwa [uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightVertexEdgeMarginal
    (G := G) (r := r) rightDecoded vertexConsistency labV]

/--
Paired left/right with-base robust vertexwise decoding after conversion to global quotient-edge
miss mass.
-/
theorem exists_vertexLabels_globalSingletonMisses_le_valueDeficit_of_robustGrassmannHitMassWithBase
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rightVertexConsistency : G.V → ℝ)
    (B : ℝ)
    {τ leftConsistencyValue rightConsistencyValue : ℝ}
    (hτ1 : τ < 1)
    (hB0 : 0 ≤ B)
    (hleftLocal :
      leftConsistencyValue ≤ τ + (1 - τ) *
        weightedConsistencyValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u =>
            leftVertexObservation (G := G) (r := r) u
              (fun edge => leftDecoded edge.1) (leftVertexConsistency u)))
    (hrightLocal :
      rightConsistencyValue ≤ τ + (1 - τ) *
        weightedConsistencyValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v =>
            rightVertexObservation (G := G) (r := r) v
              (fun edge => rightDecoded edge.1) (rightVertexConsistency v)))
    (hleftHit :
      ∀ u : G.U,
        ∃ label : AffineLabelSpace 2 G.a,
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (1 -
                (leftVertexObservation (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1) (leftVertexConsistency u)).consistencyValue) ≤
            (leftVertexObservation (G := G) (r := r) u
              (fun edge => leftDecoded edge.1) (leftVertexConsistency u)).hitMass
              ({label} : Finset (AffineLabelSpace 2 G.a)))
    (hrightHit :
      ∀ v : G.V,
        ∃ label : AffineLabelSpace 2 G.b,
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (1 -
                (rightVertexObservation (G := G) (r := r) v
                  (fun edge => rightDecoded edge.1) (rightVertexConsistency v)).consistencyValue) ≤
            (rightVertexObservation (G := G) (r := r) v
              (fun edge => rightDecoded edge.1) (rightVertexConsistency v)).hitMass
              ({label} : Finset (AffineLabelSpace 2 G.b))) :
    ∃ labU : G.LeftLabeling,
    ∃ labV : G.RightLabeling,
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - leftConsistencyValue)
      ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonRightMiss rightDecoded labV)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - rightConsistencyValue) := by
  rcases
      exists_leftVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
        (G := G) (r := r) leftDecoded leftVertexConsistency B
        hτ1 hB0 hleftLocal hleftHit with
    ⟨labU, hleft⟩
  rcases
      exists_rightVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
        (G := G) (r := r) rightDecoded rightVertexConsistency B
        hτ1 hB0 hrightLocal hrightHit with
    ⟨labV, hright⟩
  exact ⟨labU, labV, hleft, hright⟩

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
