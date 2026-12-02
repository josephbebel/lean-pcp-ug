import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientVertexObservation
import UniqueGames.ConstantRegime.MixedGrassmann.RobustMissF2
import UniqueGames.ConstantRegime.MixedGrassmann.Projection.SingletonF2

/-!
# Vertexwise miss bounds for affine-projection quotient observations

This file connects the per-vertex quotient observation systems to the singleton miss predicates
used by the binary mixed-Grassmann projection theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

namespace CompatibleEdgeMass

/-- Weighted values with uniform finite weights are ordinary uniform averages. -/
theorem weightedValue_uniformObservationWeight_eq_avg
    {Z : Type*} [Fintype Z] (A : Z → ℝ) :
    weightedValue (fun z : Z => uniformObservationWeight z) A = Probability.avg A := by
  unfold weightedValue uniformObservationWeight Probability.avg
  rw [div_eq_mul_inv]
  change (∑ z : Z, (Fintype.card Z : ℝ)⁻¹ * A z) =
    (∑ z : Z, A z) * (Fintype.card Z : ℝ)⁻¹
  calc
    (∑ z : Z, (Fintype.card Z : ℝ)⁻¹ * A z)
        = ∑ z : Z, A z * (Fintype.card Z : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ = (∑ z : Z, A z) * (Fintype.card Z : ℝ)⁻¹ := by
          rw [Finset.sum_mul]

/-- Weighted masses with uniform finite weights are ordinary uniform averages of indicators. -/
theorem weightedMass_uniformObservationWeight_eq_avg
    {Z : Type*} [Fintype Z] (pred : Z → Prop) [DecidablePred pred] :
    weightedMass (fun z : Z => uniformObservationWeight z) pred =
      Probability.avg (fun z : Z => if pred z then (1 : ℝ) else 0) := by
  exact weightedValue_uniformObservationWeight_eq_avg _

end CompatibleEdgeMass

/-- `weightedMissMass` with uniform vertex weights is the uniform average of vertex miss masses. -/
theorem weightedMissMass_uniformObservationWeight_eq_avg
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (label : Z → AffineLabelSpace 2 dim) :
    weightedMissMass (fun z : Z => uniformObservationWeight z) Obs label =
      Probability.avg (fun z => (Obs z).missedMassBy ({label z} : Finset (AffineLabelSpace 2 dim))) := by
  unfold weightedMissMass
  exact CompatibleEdgeMass.weightedValue_uniformObservationWeight_eq_avg _

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/--
The left vertex observation missed mass is exactly the local quotient-edge mass of the singleton
left-miss predicate.
-/
theorem leftVertexObservation_missedMass_eq_localSingletonLeftMiss
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (consistencyValue : G.U → ℝ)
    (labU : G.LeftLabeling)
    (u : G.U) :
    (leftVertexObservation (G := G) (r := r) u
        (fun edge => leftDecoded edge.1) (consistencyValue u)).missedMassBy
        ({labU u} : Finset (AffineLabelSpace 2 G.a)) =
      CompatibleEdgeMass.weightedMass
        (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
          uniformObservationWeight edge)
        (fun edge =>
          singletonLeftMiss leftDecoded labU edge.1) := by
  classical
  let Obs :=
    leftVertexObservation (G := G) (r := r) u
      (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
        leftDecoded edge.1) (consistencyValue u)
  calc
    Obs.missedMassBy ({labU u} : Finset (AffineLabelSpace 2 G.a))
        =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun edge => (Obs.patch edge).eval (labU u) ≠ Obs.value edge) := by
          exact QuotientObservationSystem.missedMass_singleton_eq Obs (labU u)
    _ =
      CompatibleEdgeMass.weightedMass
        (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
          uniformObservationWeight edge)
        (fun edge => singletonLeftMiss leftDecoded labU edge.1) := by
          unfold Obs leftVertexObservation
          exact CompatibleEdgeMass.weightedMass_congr
            (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
              uniformObservationWeight edge)
            (fun edge => by
              rcases edge with ⟨edge, hedge⟩
              subst hedge
              rfl)

/--
The right vertex observation missed mass is exactly the local quotient-edge mass of the singleton
right-miss predicate.
-/
theorem rightVertexObservation_missedMass_eq_localSingletonRightMiss
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (consistencyValue : G.V → ℝ)
    (labV : G.RightLabeling)
    (v : G.V) :
    (rightVertexObservation (G := G) (r := r) v
        (fun edge => rightDecoded edge.1) (consistencyValue v)).missedMassBy
        ({labV v} : Finset (AffineLabelSpace 2 G.b)) =
      CompatibleEdgeMass.weightedMass
        (fun edge :
          {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
          uniformObservationWeight edge)
        (fun edge =>
          singletonRightMiss rightDecoded labV edge.1) := by
  classical
  let Obs :=
    rightVertexObservation (G := G) (r := r) v
      (fun edge :
        {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
        rightDecoded edge.1) (consistencyValue v)
  calc
    Obs.missedMassBy ({labV v} : Finset (AffineLabelSpace 2 G.b))
        =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun edge => (Obs.patch edge).eval (labV v) ≠ Obs.value edge) := by
          exact QuotientObservationSystem.missedMass_singleton_eq Obs (labV v)
    _ =
      CompatibleEdgeMass.weightedMass
        (fun edge :
          {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
          uniformObservationWeight edge)
        (fun edge => singletonRightMiss rightDecoded labV edge.1) := by
          unfold Obs rightVertexObservation
          exact CompatibleEdgeMass.weightedMass_congr
            (fun edge :
              {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
              uniformObservationWeight edge)
            (fun edge => by
              rcases edge with ⟨edge, hedge⟩
              subst hedge
              rfl)

/-- Uniform weighted left vertex miss mass as an average of local singleton-left misses. -/
theorem leftVertexWeightedMissMass_eq_avg_localSingletonLeftMiss
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (consistencyValue : G.U → ℝ)
    (labU : G.LeftLabeling) :
    weightedMissMass
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          leftVertexObservation (G := G) (r := r) u
            (fun edge => leftDecoded edge.1) (consistencyValue u))
        labU =
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge => singletonLeftMiss leftDecoded labU edge.1)) := by
  rw [weightedMissMass_uniformObservationWeight_eq_avg]
  exact avg_congr (fun u =>
    leftVertexObservation_missedMass_eq_localSingletonLeftMiss
      leftDecoded consistencyValue labU u)

/-- Uniform weighted right vertex miss mass as an average of local singleton-right misses. -/
theorem rightVertexWeightedMissMass_eq_avg_localSingletonRightMiss
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (consistencyValue : G.V → ℝ)
    (labV : G.RightLabeling) :
    weightedMissMass
        (fun v : G.V => uniformObservationWeight v)
        (fun v =>
          rightVertexObservation (G := G) (r := r) v
            (fun edge => rightDecoded edge.1) (consistencyValue v))
        labV =
      Probability.avg (fun v : G.V =>
        CompatibleEdgeMass.weightedMass
          (fun edge :
            {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
            uniformObservationWeight edge)
          (fun edge => singletonRightMiss rightDecoded labV edge.1)) := by
  rw [weightedMissMass_uniformObservationWeight_eq_avg]
  exact avg_congr (fun v =>
    rightVertexObservation_missedMass_eq_localSingletonRightMiss
      rightDecoded consistencyValue labV v)

/--
Left-side robust vertexwise decoding specialized to the quotient-edge observation systems.

This is the left half of the decoded-singleton construction needed by the final mixed-Grassmann
route: robust hit mass plus the local-to-decoded consistency inequality selects one left label at
every left vertex and bounds the averaged local singleton-left miss mass by the value deficit.
-/
theorem exists_leftVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
    [Nonempty G.U]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.U → ℝ)
    {τ leftConsistencyValue : ℝ}
    (hτ1 : τ < 1)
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
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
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
  rcases exists_weightedMissMass_le_valueDeficit_of_robustGrassmannHitMass
      (fun u : G.U => uniformObservationWeight u)
      (by
        exact uniformObservationWeight_sum_eq_one)
      Obs hObsWeight hτ1 hlocal hhit with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  rwa [leftVertexWeightedMissMass_eq_avg_localSingletonLeftMiss
    (G := G) (r := r) leftDecoded vertexConsistency labU] at hmiss

/--
Right-side robust vertexwise decoding specialized to the quotient-edge observation systems.

This is the right half of the decoded-singleton construction, stated for the vertex marginal that
averages uniformly over right vertices.
-/
theorem exists_rightVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
    [Nonempty G.V]
    [∀ v : G.V,
      Nonempty {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v}]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    {τ rightConsistencyValue : ℝ}
    (hτ1 : τ < 1)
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
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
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
  rcases exists_weightedMissMass_le_valueDeficit_of_robustGrassmannHitMass
      (fun v : G.V => uniformObservationWeight v)
      (by
        exact uniformObservationWeight_sum_eq_one)
      Obs hObsWeight hτ1 hlocal hhit with
    ⟨labV, hmiss⟩
  refine ⟨labV, ?_⟩
  rwa [rightVertexWeightedMissMass_eq_avg_localSingletonRightMiss
    (G := G) (r := r) rightDecoded vertexConsistency labV] at hmiss

/--
Paired left/right robust vertexwise decoding for the binary quotient-edge observations.

This packages the two independent vertexwise choices into the shape needed immediately before
the projection-compatible singleton theorem.
-/
theorem exists_vertexLabels_avgLocalSingletonMisses_le_valueDeficit_of_robustGrassmannHitMass
    [Nonempty G.U] [Nonempty G.V]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V,
      Nonempty {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v}]
    (leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (leftVertexConsistency : G.U → ℝ)
    (rightVertexConsistency : G.V → ℝ)
    {τ leftConsistencyValue rightConsistencyValue : ℝ}
    (hτ1 : τ < 1)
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
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
              (1 -
                (leftVertexObservation (G := G) (r := r) u
                  (fun edge => leftDecoded edge.1) (leftVertexConsistency u)).consistencyValue) ≤
            (leftVertexObservation (G := G) (r := r) u
              (fun edge => leftDecoded edge.1) (leftVertexConsistency u)).hitMass
              ({label} : Finset (AffineLabelSpace 2 G.a)))
    (hrightHit :
      ∀ v : G.V,
        ∃ label : AffineLabelSpace 2 G.b,
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
        (1 - leftConsistencyValue)
      ∧
      Probability.avg (fun v : G.V =>
        CompatibleEdgeMass.weightedMass
          (fun edge :
            {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v} =>
            uniformObservationWeight edge)
          (fun edge => singletonRightMiss rightDecoded labV edge.1))
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
        (1 - rightConsistencyValue) := by
  rcases exists_leftVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
      (G := G) (r := r) leftDecoded leftVertexConsistency
      hτ1 hleftLocal hleftHit with
    ⟨labU, hleft⟩
  rcases exists_rightVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
      (G := G) (r := r) rightDecoded rightVertexConsistency
      hτ1 hrightLocal hrightHit with
    ⟨labV, hright⟩
  exact ⟨labU, labV, hleft, hright⟩

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
