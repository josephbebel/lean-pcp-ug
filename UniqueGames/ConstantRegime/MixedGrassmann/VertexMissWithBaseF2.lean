import UniqueGames.ConstantRegime.MixedGrassmann.VertexMissF2
import UniqueGames.ConstantRegime.MixedGrassmann.WeightedWithBaseF2

/-!
# Vertexwise miss bounds with a parameterized robust Grassmann budget

This file is the with-base companion to
`LongCodeVerifierCompressedQaryMixedGrassmannVertexMissF2`.  It keeps all quotient-edge
observation bookkeeping unchanged, but replaces the fixed public robust budget by
`robustGrassmannErrorF2WithBase B r`.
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
Left-side robust vertexwise decoding with a base-parameterized Grassmann hit-mass theorem.
-/
theorem exists_leftVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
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
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge => singletonLeftMiss leftDecoded labU edge.1))
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - leftConsistencyValue) := by
  let Obs : G.U → QuotientObservationSystem 2 G.a r :=
    fun u =>
      leftVertexObservation (G := G) (r := r) u
        (fun edge => leftDecoded edge.1) (vertexConsistency u)
  have hObsWeight :
      ∀ u : G.U, (∑ edge : (Obs u).Patch, ((Obs u).weight edge : ℝ)) = 1 := by
    intro u
    exact leftVertexObservation_weight_sum_eq_one
      (G := G) (r := r) u (fun edge => leftDecoded edge.1) (vertexConsistency u)
  rcases exists_weightedMissMass_le_valueDeficit_of_robustGrassmannHitMassWithBase
      (fun u : G.U => uniformObservationWeight u)
      (by
        exact uniformObservationWeight_sum_eq_one)
      Obs B hObsWeight hτ1 hB0 hlocal hhit with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  rwa [leftVertexWeightedMissMass_eq_avg_localSingletonLeftMiss
    (G := G) (r := r) leftDecoded vertexConsistency labU] at hmiss

/--
Right-side robust vertexwise decoding with a base-parameterized Grassmann hit-mass theorem.
-/
theorem exists_rightVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
    [Nonempty G.V]
    [∀ v : G.V,
      Nonempty {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v}]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    (B : ℝ)
    {τ rightConsistencyValue : ℝ}
    (hτ1 : τ < 1)
    (hB0 : 0 ≤ B)
    (hlocal :
      rightConsistencyValue ≤ τ + (1 - τ) *
        weightedConsistencyValue
          (fun v : G.V => uniformObservationWeight v)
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
      Probability.avg (fun v : G.V =>
        CompatibleEdgeMass.weightedMass
          (fun edge :
            {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
            uniformObservationWeight edge)
          (fun edge => singletonRightMiss rightDecoded labV edge.1))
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
      (fun v : G.V => uniformObservationWeight v)
      (by
        exact uniformObservationWeight_sum_eq_one)
      Obs B hObsWeight hτ1 hB0 hlocal hhit with
    ⟨labV, hmiss⟩
  refine ⟨labV, ?_⟩
  rwa [rightVertexWeightedMissMass_eq_avg_localSingletonRightMiss
    (G := G) (r := r) rightDecoded vertexConsistency labV] at hmiss

/--
Paired left/right robust vertexwise decoding with a base-parameterized Grassmann budget.
-/
theorem exists_vertexLabels_avgLocalSingletonMisses_le_valueDeficit_of_robustGrassmannHitMassWithBase
    [Nonempty G.U] [Nonempty G.V]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V,
      Nonempty {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v}]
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
          (fun v : G.V => uniformObservationWeight v)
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
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge => singletonLeftMiss leftDecoded labU edge.1))
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - leftConsistencyValue)
      ∧
      Probability.avg (fun v : G.V =>
        CompatibleEdgeMass.weightedMass
          (fun edge :
            {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
            uniformObservationWeight edge)
          (fun edge => singletonRightMiss rightDecoded labV edge.1))
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
        (1 - rightConsistencyValue) := by
  rcases
      exists_leftVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
        (G := G) (r := r) leftDecoded leftVertexConsistency B
        hτ1 hB0 hleftLocal hleftHit with
    ⟨labU, hleft⟩
  rcases
      exists_rightVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMassWithBase
        (G := G) (r := r) rightDecoded rightVertexConsistency B
        hτ1 hB0 hrightLocal hrightHit with
    ⟨labV, hright⟩
  exact ⟨labU, labV, hleft, hright⟩

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
