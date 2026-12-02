import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientSampler
import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseStitching

/-!
# Vertex observations for affine-projection quotient edges

This file constructs the per-vertex quotient-observation systems used by the robust
mixed-Grassmann route.  A global projection quotient edge gives a left local observation at its
left endpoint and a right local observation at its right endpoint; robust vertexwise decoding will
later be applied to these systems to produce singleton outer labels.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Uniform weight on an arbitrary finite observation fiber. -/
def uniformObservationWeight {Patch : Type*} [Fintype Patch] (_patch : Patch) : NNReal :=
  ⟨(Fintype.card Patch : ℝ)⁻¹, by positivity⟩

/-- Uniform observation weights have total mass one on nonempty finite fibers. -/
theorem uniformObservationWeight_sum_eq_one
    {Patch : Type*} [Fintype Patch] [Nonempty Patch] :
    (∑ patch : Patch, (uniformObservationWeight patch : ℝ)) = 1 := by
  have hcard : (Fintype.card Patch : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold uniformObservationWeight
  rw [Finset.sum_const]
  simp only [nsmul_eq_mul]
  change (Fintype.card Patch : ℝ) * (Fintype.card Patch : ℝ)⁻¹ = 1
  exact mul_inv_cancel₀ hcard

namespace QuotientObservationSystem

variable {q dim r : ℕ} [NeZero q]

/-- Singleton hit mass is the mass of patches on which the label has the decoded quotient value. -/
theorem hitMass_singleton_eq
    (Obs : QuotientObservationSystem q dim r)
    (lam : AffineLabelSpace q dim) :
    Obs.hitMass ({lam} : Finset (AffineLabelSpace q dim)) =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun patch => (Obs.patch patch).eval lam = Obs.value patch) := by
  classical
  unfold hitMass HitBy CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro patch _
  by_cases hvalue : (Obs.patch patch).eval lam = Obs.value patch
  · simp [hvalue]
  · simp [hvalue]

/-- Singleton missed mass is the mass of patches on which the label misses the decoded value. -/
theorem missedMass_singleton_eq
    (Obs : QuotientObservationSystem q dim r)
    (lam : AffineLabelSpace q dim) :
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace q dim)) =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun patch => (Obs.patch patch).eval lam ≠ Obs.value patch) := by
  classical
  unfold missedMassBy HitBy CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro patch _
  by_cases hvalue : (Obs.patch patch).eval lam = Obs.value patch
  · simp [hvalue]
  · simp [hvalue]

end QuotientObservationSystem

namespace AffineProjectionQuotientEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Quotient edges leaving a fixed left vertex are just its `D` incidences times the patch choice. -/
def leftVertexFiberEquiv (u : G.U) :
    {e : AffineProjectionQuotientEdge G r // e.u = u} ≃
      Fin D × QuotientPatch q G.b r where
  toFun e := (e.1.k, e.1.patch)
  invFun p := ⟨⟨u, p.1, p.2⟩, rfl⟩
  left_inv e := by
    rcases e with ⟨⟨u', k, patch⟩, hu⟩
    simp at hu
    subst u'
    rfl
  right_inv p := by
    rcases p with ⟨k, patch⟩
    rfl

/-- Quotient edges entering a fixed right vertex split into incoming incidences and patch choice. -/
def rightVertexFiberEquiv (v : G.V) :
    {e : AffineProjectionQuotientEdge G r // G.edgeVertex e.u e.k = v} ≃
      {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v} ×
        QuotientPatch q G.b r where
  toFun e := (⟨(e.1.u, e.1.k), e.2⟩, e.1.patch)
  invFun p := ⟨⟨p.1.1.1, p.1.1.2, p.2⟩, p.1.2⟩
  left_inv e := by
    rcases e with ⟨⟨u, k, patch⟩, hv⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨u, k⟩, hv⟩, patch⟩
    rfl

-- The `Patch` subtypes below are cut out by equations that instance resolution cannot decide, so
-- their `Fintype` instances need classical decidability -- in the `weight` field as well as in
-- `fintypePatch`.  Keep the `open scoped Classical` confined to this declaration.
open scoped Classical in
/-- Local quotient observation system at one left vertex. -/
def leftVertexObservation
    (u : G.U)
    (decoded :
      {e : AffineProjectionQuotientEdge G r // e.u = u} → SmallLabelSpace q r)
    (consistencyValue : ℝ) :
    QuotientObservationSystem q G.a r where
  Patch := {e : AffineProjectionQuotientEdge G r // e.u = u}
  fintypePatch := by
    classical
    infer_instance
  weight := uniformObservationWeight
  patch := fun patch => patch.1.leftPatch
  value := decoded
  consistencyValue := consistencyValue

open scoped Classical in
/-- Local quotient observation system at one right vertex. -/
def rightVertexObservation
    (v : G.V)
    (decoded :
      {e : AffineProjectionQuotientEdge G r // G.edgeVertex e.u e.k = v} →
        SmallLabelSpace q r)
    (consistencyValue : ℝ) :
    QuotientObservationSystem q G.b r where
  Patch := {e : AffineProjectionQuotientEdge G r // G.edgeVertex e.u e.k = v}
  fintypePatch := by
    classical
    infer_instance
  weight := uniformObservationWeight
  patch := fun patch => patch.1.rightPatch
  value := decoded
  consistencyValue := consistencyValue

/-- The left vertex observation is normalized whenever the outgoing quotient-edge fiber is nonempty. -/
theorem leftVertexObservation_weight_sum_eq_one
    (u : G.U)
    (decoded :
      {e : AffineProjectionQuotientEdge G r // e.u = u} → SmallLabelSpace q r)
    (consistencyValue : ℝ)
    [Nonempty {e : AffineProjectionQuotientEdge G r // e.u = u}] :
    (∑ patch : (leftVertexObservation (G := G) (r := r) u decoded consistencyValue).Patch,
        (((leftVertexObservation (G := G) (r := r) u decoded consistencyValue).weight patch) :
          ℝ)) =
      1 := by
  classical
  dsimp [leftVertexObservation]
  exact uniformObservationWeight_sum_eq_one

/-- The right vertex observation is normalized whenever the incoming quotient-edge fiber is nonempty. -/
theorem rightVertexObservation_weight_sum_eq_one
    (v : G.V)
    (decoded :
      {e : AffineProjectionQuotientEdge G r // G.edgeVertex e.u e.k = v} →
        SmallLabelSpace q r)
    (consistencyValue : ℝ)
    [Nonempty {e : AffineProjectionQuotientEdge G r // G.edgeVertex e.u e.k = v}] :
    (∑ patch : (rightVertexObservation (G := G) (r := r) v decoded consistencyValue).Patch,
        (((rightVertexObservation (G := G) (r := r) v decoded consistencyValue).weight patch) :
          ℝ)) =
      1 := by
  classical
  dsimp [rightVertexObservation]
  exact uniformObservationWeight_sum_eq_one

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
