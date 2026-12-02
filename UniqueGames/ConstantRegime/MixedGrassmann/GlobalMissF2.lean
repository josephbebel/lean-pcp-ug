import UniqueGames.ConstantRegime.MixedGrassmann.VertexMissF2

/-!
# Global singleton miss mass from vertexwise quotient observations

This file converts the averaged local singleton-left miss bound into the global miss mass over
uniform affine-projection quotient edges.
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

/-- Product representation of quotient edges as left vertex, incidence index, and right patch. -/
def leftUniformEdgeEquiv :
    AffineProjectionQuotientEdge G r ≃
      G.U × (Fin D × QuotientPatch 2 G.b r) where
  toFun edge := (edge.u, edge.k, edge.patch)
  invFun data := ⟨data.1, data.2.1, data.2.2⟩
  left_inv edge := by
    cases edge
    rfl
  right_inv data := by
    rcases data with ⟨u, k, patch⟩
    rfl

/-- Uniform averaging over a product is the iterated uniform average. -/
theorem vertexMiss_avg_prod_eq_avg_avg
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun p : α × β => f p.1 p.2) =
      Probability.avg (fun a : α => Probability.avg (fun b : β => f a b)) := by
  classical
  unfold Probability.avg
  simp only [Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  have hsumDiv :
      (∑ a : α, (∑ b : β, f a b) / (Fintype.card β : ℝ)) =
        (∑ a : α, ∑ b : β, f a b) / (Fintype.card β : ℝ) := by
    simpa using
      (Finset.sum_div (s := (Finset.univ : Finset α))
        (f := fun a : α => ∑ b : β, f a b) (a := (Fintype.card β : ℝ))).symm
  rw [hsumDiv]
  simp [div_div]
  rw [mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]

/--
For the left-regular quotient-edge sampler, global singleton-left miss mass is exactly the
uniform average of the local left-fiber singleton miss masses.
-/
theorem uniformEdgeWeight_singletonLeftMiss_eq_avg_localSingletonLeftMiss
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (labU : G.LeftLabeling) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss leftDecoded labU) =
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge => singletonLeftMiss leftDecoded labU edge.1)) := by
  classical
  let fiberData := Fin D × QuotientPatch 2 G.b r
  let indicator : G.U → fiberData → ℝ :=
    fun u data =>
      if singletonLeftMiss leftDecoded labU ⟨u, data.1, data.2⟩ then (1 : ℝ) else 0
  have hlocal :
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge => singletonLeftMiss leftDecoded labU edge.1))
        =
      Probability.avg (fun u : G.U => Probability.avg (fun data : fiberData => indicator u data)) := by
    apply avg_congr
    intro u
    rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
    exact avg_equiv (leftVertexFiberEquiv (G := G) (r := r) u)
      (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
        if singletonLeftMiss leftDecoded labU edge.1 then (1 : ℝ) else 0)
      (fun data : fiberData => indicator u data)
      (fun edge => by
        rcases edge with ⟨edge, hedge⟩
        subst hedge
        rfl)
  calc
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss leftDecoded labU)
        =
      Probability.avg (fun edge : AffineProjectionQuotientEdge G r =>
        if singletonLeftMiss leftDecoded labU edge then (1 : ℝ) else 0) := by
          exact uniformEdgeWeight_weightedMass_eq_avg
            (G := G) (r := r) (singletonLeftMiss leftDecoded labU)
    _ =
      Probability.avg (fun data : G.U × fiberData => indicator data.1 data.2) := by
          exact avg_equiv (leftUniformEdgeEquiv (G := G) (r := r))
            (fun edge : AffineProjectionQuotientEdge G r =>
              if singletonLeftMiss leftDecoded labU edge then (1 : ℝ) else 0)
            (fun data : G.U × fiberData => indicator data.1 data.2)
            (fun edge => by
              cases edge
              rfl)
    _ =
      Probability.avg (fun u : G.U => Probability.avg (fun data : fiberData => indicator u data)) := by
          exact vertexMiss_avg_prod_eq_avg_avg indicator
    _ =
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge => singletonLeftMiss leftDecoded labU edge.1)) := hlocal.symm

/-- Incoming quotient edges at one right vertex. -/
abbrev rightVertexEdgeFiber (v : G.V) :=
  {edge : AffineProjectionQuotientEdge G r // G.edgeVertex edge.u edge.k = v}

/-- Right-vertex marginal induced by the uniform quotient-edge sampler. -/
def rightVertexEdgeMarginalWeight (v : G.V) : NNReal :=
  ⟨(Fintype.card (rightVertexEdgeFiber (G := G) (r := r) v) : ℝ) /
      (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ), by
    positivity⟩

/-- Quotient edges split as a right vertex and an incoming edge over that vertex. -/
def rightVertexEdgeFiberSigmaEquiv :
    (Σ v : G.V, rightVertexEdgeFiber (G := G) (r := r) v) ≃
      AffineProjectionQuotientEdge G r where
  toFun p := p.2.1
  invFun edge := ⟨G.edgeVertex edge.u edge.k, ⟨edge, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨v, edge, hedge⟩
    cases hedge
    rfl
  right_inv edge := by
    rfl

/-- The induced right-vertex edge marginal is normalized when quotient edges are nonempty. -/
theorem rightVertexEdgeMarginalWeight_sum_eq_one
    [Nonempty (AffineProjectionQuotientEdge G r)] :
    (∑ v : G.V, (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ)) = 1 := by
  classical
  let Edge := AffineProjectionQuotientEdge G r
  have hden : (Fintype.card Edge : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Edge ≠ 0)
  have hcardSigma :
      Fintype.card (Σ v : G.V, rightVertexEdgeFiber (G := G) (r := r) v) =
        Fintype.card Edge := by
    exact Fintype.card_congr (rightVertexEdgeFiberSigmaEquiv (G := G) (r := r))
  have hcardSumNat :
      (∑ v : G.V, Fintype.card (rightVertexEdgeFiber (G := G) (r := r) v)) =
        Fintype.card Edge := by
    simpa [Fintype.card_sigma] using hcardSigma
  have hcardSumReal :
      (∑ v : G.V, (Fintype.card (rightVertexEdgeFiber (G := G) (r := r) v) : ℝ)) =
        (Fintype.card Edge : ℝ) := by
    exact_mod_cast hcardSumNat
  unfold rightVertexEdgeMarginalWeight
  change
    (∑ v : G.V,
        (Fintype.card (rightVertexEdgeFiber (G := G) (r := r) v) : ℝ) /
          (Fintype.card Edge : ℝ)) = 1
  rw [← Finset.sum_div, hcardSumReal]
  exact div_self hden

/--
Uniform quotient-edge mass disintegrates into the right-vertex marginal and uniform mass inside
each incoming right-edge fiber.
-/
theorem uniformEdgeWeight_weightedMass_eq_rightVertexWeightedLocalMass
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (pred : AffineProjectionQuotientEdge G r → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r)) pred =
      ∑ v : G.V,
        (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
          CompatibleEdgeMass.weightedMass
            (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
              uniformObservationWeight edge)
            (fun edge => pred edge.1) := by
  classical
  let Edge := AffineProjectionQuotientEdge G r
  let indicator : Edge → ℝ := fun edge => if pred edge then (1 : ℝ) else 0
  have hleft :
      CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r)) pred =
        ∑ edge : Edge,
          (Fintype.card Edge : ℝ)⁻¹ * indicator edge := by
    unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
      uniformEdgeWeight indicator
    rfl
  have hfiber :
      ∀ v : G.V,
        (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
            CompatibleEdgeMass.weightedMass
              (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
                uniformObservationWeight edge)
              (fun edge => pred edge.1) =
          ∑ edge : rightVertexEdgeFiber (G := G) (r := r) v,
            (Fintype.card Edge : ℝ)⁻¹ * indicator edge.1 := by
    intro v
    let Fiber := rightVertexEdgeFiber (G := G) (r := r) v
    have hfiber_ne : (Fintype.card Fiber : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Fiber ≠ 0)
    unfold rightVertexEdgeMarginalWeight CompatibleEdgeMass.weightedMass
      CompatibleEdgeMass.weightedValue uniformObservationWeight indicator
    change
      ((Fintype.card Fiber : ℝ) / (Fintype.card Edge : ℝ)) *
          (∑ edge : Fiber,
            (Fintype.card Fiber : ℝ)⁻¹ *
              (if pred edge.1 then (1 : ℝ) else 0)) =
        ∑ edge : Fiber,
          (Fintype.card Edge : ℝ)⁻¹ *
            (if pred edge.1 then (1 : ℝ) else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro edge _
    let cF : ℝ := Fintype.card Fiber
    let cE : ℝ := Fintype.card Edge
    let x : ℝ := if pred edge.1 then (1 : ℝ) else 0
    have hcF : cF ≠ 0 := by
      exact hfiber_ne
    change (cF / cE) * (cF⁻¹ * x) = cE⁻¹ * x
    rw [div_eq_mul_inv]
    calc
      (cF * cE⁻¹) * (cF⁻¹ * x) = (cF * cF⁻¹) * (cE⁻¹ * x) := by
        ring
      _ = 1 * (cE⁻¹ * x) := by
        rw [mul_inv_cancel₀ hcF]
      _ = cE⁻¹ * x := by
        ring
  have hsigma :
      (∑ p : Σ v : G.V, rightVertexEdgeFiber (G := G) (r := r) v,
          (Fintype.card Edge : ℝ)⁻¹ * indicator p.2.1) =
        ∑ edge : Edge, (Fintype.card Edge : ℝ)⁻¹ * indicator edge := by
    exact Fintype.sum_equiv
      (rightVertexEdgeFiberSigmaEquiv (G := G) (r := r))
      (fun p : Σ v : G.V, rightVertexEdgeFiber (G := G) (r := r) v =>
        (Fintype.card Edge : ℝ)⁻¹ * indicator p.2.1)
      (fun edge : Edge => (Fintype.card Edge : ℝ)⁻¹ * indicator edge)
      (fun p => by rfl)
  have hright :
      (∑ v : G.V,
        (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
          CompatibleEdgeMass.weightedMass
            (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
              uniformObservationWeight edge)
            (fun edge => pred edge.1)) =
        ∑ edge : Edge, (Fintype.card Edge : ℝ)⁻¹ * indicator edge := by
    calc
      (∑ v : G.V,
        (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
          CompatibleEdgeMass.weightedMass
            (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
              uniformObservationWeight edge)
            (fun edge => pred edge.1))
          =
        ∑ v : G.V,
          ∑ edge : rightVertexEdgeFiber (G := G) (r := r) v,
            (Fintype.card Edge : ℝ)⁻¹ * indicator edge.1 := by
            apply Finset.sum_congr rfl
            intro v _
            exact hfiber v
      _ =
        (∑ p : Σ v : G.V, rightVertexEdgeFiber (G := G) (r := r) v,
          (Fintype.card Edge : ℝ)⁻¹ * indicator p.2.1) := by
            rw [Fintype.sum_sigma]
      _ = ∑ edge : Edge, (Fintype.card Edge : ℝ)⁻¹ * indicator edge := hsigma
  rw [hleft]
  exact hright.symm

/--
Global singleton-right miss mass is exactly the right-vertex marginal weighted sum of local
right-fiber singleton miss masses.
-/
theorem uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightVertexEdgeMarginal
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    (labV : G.RightLabeling) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonRightMiss rightDecoded labV) =
      weightedMissMass
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          rightVertexObservation (G := G) (r := r) v
            (fun edge => rightDecoded edge.1) (vertexConsistency v))
        labV := by
  classical
  calc
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonRightMiss rightDecoded labV)
        =
      ∑ v : G.V,
        (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
          CompatibleEdgeMass.weightedMass
            (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
              uniformObservationWeight edge)
            (fun edge => singletonRightMiss rightDecoded labV edge.1) := by
          exact uniformEdgeWeight_weightedMass_eq_rightVertexWeightedLocalMass
            (G := G) (r := r) (singletonRightMiss rightDecoded labV)
    _ =
      weightedMissMass
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          rightVertexObservation (G := G) (r := r) v
            (fun edge => rightDecoded edge.1) (vertexConsistency v))
        labV := by
          unfold weightedMissMass CompatibleEdgeMass.weightedValue
          apply Finset.sum_congr rfl
          intro v _
          have hmissEq :=
            rightVertexObservation_missedMass_eq_localSingletonRightMiss
              (G := G) (r := r) rightDecoded vertexConsistency labV v
          simpa using congrArg
            (fun miss : ℝ =>
              (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) * miss)
            hmissEq.symm

/--
Left-side robust vertexwise decoding, converted all the way to global quotient-edge singleton
left-miss mass.
-/
theorem exists_leftVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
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
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
        (1 - leftConsistencyValue) := by
  rcases exists_leftVertexLabels_avgLocalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
      (G := G) (r := r) leftDecoded vertexConsistency hτ1 hlocal hhit with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  rwa [uniformEdgeWeight_singletonLeftMiss_eq_avg_localSingletonLeftMiss
    (G := G) (r := r) leftDecoded labU]

/--
Right-side robust vertexwise decoding, converted using the true right-vertex marginal induced by
uniform quotient-edge sampling.
-/
theorem exists_rightVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (vertexConsistency : G.V → ℝ)
    {τ rightConsistencyValue : ℝ}
    (hτ1 : τ < 1)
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
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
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
      (rightVertexEdgeMarginalWeight (G := G) (r := r))
      (rightVertexEdgeMarginalWeight_sum_eq_one (G := G) (r := r))
      Obs hObsWeight hτ1 hlocal hhit with
    ⟨labV, hmiss⟩
  refine ⟨labV, ?_⟩
  rwa [uniformEdgeWeight_singletonRightMiss_eq_weightedMissMass_rightVertexEdgeMarginal
    (G := G) (r := r) rightDecoded vertexConsistency labV]

/--
Paired left/right robust vertexwise decoding after conversion to global quotient-edge miss mass.

The left side uses left-regular uniform averaging.  The right side uses the actual right-vertex
edge marginal induced by uniform quotient-edge sampling, so this theorem matches the global
projection sampler without a right-regularity assumption.
-/
theorem exists_vertexLabels_globalSingletonMisses_le_valueDeficit_of_robustGrassmannHitMass
    [Nonempty G.U]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [∀ u : G.U, Nonempty {edge : AffineProjectionQuotientEdge G r // edge.u = u}]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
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
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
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
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
        (1 - leftConsistencyValue)
      ∧
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonRightMiss rightDecoded labV)
        ≤
      (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
        (1 - rightConsistencyValue) := by
  rcases exists_leftVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
      (G := G) (r := r) leftDecoded leftVertexConsistency
      hτ1 hleftLocal hleftHit with
    ⟨labU, hleft⟩
  rcases exists_rightVertexLabels_globalSingletonMiss_le_valueDeficit_of_robustGrassmannHitMass
      (G := G) (r := r) rightDecoded rightVertexConsistency
      hτ1 hrightLocal hrightHit with
    ⟨labV, hright⟩
  exact ⟨labU, labV, hleft, hright⟩

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
