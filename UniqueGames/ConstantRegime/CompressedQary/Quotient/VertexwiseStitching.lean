import UniqueGames.ConstantRegime.CompressedQary.Core.ProjectionStitchingFrontier

/-!
# Vertexwise quotient stitching frontier

This file records the sampler-facing quotient-stitching layer for the mixed-Grassmann route.
The deep Grassmann agreement theorem is kept as an explicit vertexwise decoding interface; the
mass bookkeeping that turns hit/miss/collision events into projection-list mass is proved here.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace CompatibleEdgeMass

/--
If every `A`-edge lies in one of four failure/success classes, then the weighted mass of `A` is
bounded by the sum of those four masses.  This is the pointwise indicator union bound used in the
projection quotient-stitching proof.
-/
theorem weightedMass_le_add_four_of_subset_union
    {E : Type*} [Fintype E] (w : E → NNReal)
    (A B C D F : E → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D] [DecidablePred F]
    (hcover : ∀ e, A e → B e ∨ C e ∨ D e ∨ F e) :
    weightedMass w A ≤
      weightedMass w B + weightedMass w C + weightedMass w D + weightedMass w F := by
  classical
  unfold weightedMass weightedValue
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hw_nonneg : 0 ≤ (w e : ℝ) := NNReal.coe_nonneg _
  by_cases hA : A e
  · by_cases hB : B e <;>
      by_cases hC : C e <;>
      by_cases hD : D e <;>
      by_cases hF : F e <;>
      simp [hA, hB, hC, hD, hF] <;>
      first
      | nlinarith [hw_nonneg]
      | have hcov := hcover e hA
        simp [hB, hC, hD, hF] at hcov
  · by_cases hB : B e <;>
      by_cases hC : C e <;>
      by_cases hD : D e <;>
      by_cases hF : F e <;>
        simp [hA, hB, hC, hD, hF] <;>
        nlinarith [hw_nonneg]

/--
Two-class version used for quotient-list satisfaction: if quotient-list satisfaction without
outer-list satisfaction is contained in a collision event, then quotient-list mass is bounded by
outer-list mass plus collision mass.
-/
theorem weightedMass_le_add_of_subset_union
    {E : Type*} [Fintype E] (w : E → NNReal)
    (A B C : E → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (hcover : ∀ e, A e → B e ∨ C e) :
    weightedMass w A ≤ weightedMass w B + weightedMass w C := by
  classical
  unfold weightedMass weightedValue
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hw_nonneg : 0 ≤ (w e : ℝ) := NNReal.coe_nonneg _
  by_cases hA : A e
  · by_cases hB : B e
    · by_cases hC : C e
      · simp [hA, hB, hC, hw_nonneg]
      · simp [hA, hB, hC]
    · by_cases hC : C e
      · simp [hA, hB, hC]
      · have hcov := hcover e hA
        simp [hB, hC] at hcov
  · by_cases hB : B e <;>
      by_cases hC : C e <;>
        simp [hA, hB, hC]

end CompatibleEdgeMass

/--
One-vertex quotient observation system.

For a concrete Grassmann sampler, `Patch` is a family of quotient patches at a fixed outer vertex,
`value` is the decoded quotient label, and `consistencyValue` is the local Grassmann pair
agreement value.
-/
structure QuotientObservationSystem (q dim r : ℕ) [NeZero q] where
  Patch : Type
  fintypePatch : Fintype Patch
  weight : Patch → NNReal
  patch : Patch → QuotientPatch q dim r
  value : Patch → SmallLabelSpace q r
  consistencyValue : ℝ

namespace QuotientObservationSystem

attribute [instance] fintypePatch

variable {q dim r : ℕ} [NeZero q] (Obs : QuotientObservationSystem q dim r)

/-- A vertex label list hits one quotient observation if some listed label maps to its value. -/
def HitBy (L : Finset (AffineLabelSpace q dim)) (P : Obs.Patch) : Prop :=
  ∃ lam ∈ L, (Obs.patch P).eval lam = Obs.value P

instance instDecidablePred_hitBy (L : Finset (AffineLabelSpace q dim)) :
    DecidablePred (Obs.HitBy L) := by
  classical
  infer_instance

/-- Weighted mass of observations hit by a list of ambient labels. -/
def hitMass (L : Finset (AffineLabelSpace q dim)) : ℝ :=
  CompatibleEdgeMass.weightedMass Obs.weight (Obs.HitBy L)

/-- Weighted mass of observations missed by a list of ambient labels. -/
def missedMassBy (L : Finset (AffineLabelSpace q dim)) : ℝ :=
  CompatibleEdgeMass.weightedMass Obs.weight (fun P => ¬ Obs.HitBy L P)

/-- Hit and missed masses partition the total observation weight. -/
theorem hitMass_add_missedMassBy
    (L : Finset (AffineLabelSpace q dim)) :
    Obs.hitMass L + Obs.missedMassBy L =
      ∑ P : Obs.Patch, (Obs.weight P : ℝ) := by
  classical
  unfold hitMass missedMassBy CompatibleEdgeMass.weightedMass
    CompatibleEdgeMass.weightedValue
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hhit : Obs.HitBy L P <;> simp [hhit]

end QuotientObservationSystem

/--
Black-box vertexwise Grassmann list-decoding theorem in quotient-observation language.

This is the real local theorem needed by the mixed sampler: high consistency at one outer vertex
produces a bounded list of actual ambient labels that hits all but a small observation mass.
-/
structure VertexwiseQuotientGrassmannListDecoding (q r : ℕ) [NeZero q] where
  listSize : ℝ → ℝ → ℕ
  decode :
    ∀ {dim : ℕ} (Obs : QuotientObservationSystem q dim r) {ξ η : ℝ},
      0 < η →
      0 ≤ ξ →
      1 - ξ ≤ Obs.consistencyValue →
        ∃ L : Finset (AffineLabelSpace q dim),
          L.card ≤ listSize ξ η ∧
            Obs.missedMassBy L ≤ η

/--
For normalized observation weights, the vertexwise decoding interface gives a bounded list whose
hit mass is at least `1 - η`.
-/
theorem VertexwiseQuotientGrassmannListDecoding.exists_list_hitMass_ge_one_sub_eta
    {q dim r : ℕ} [NeZero q]
    (D : VertexwiseQuotientGrassmannListDecoding q r)
    (Obs : QuotientObservationSystem q dim r)
    {ξ η : ℝ}
    (hη0 : 0 < η)
    (hξ0 : 0 ≤ ξ)
    (hcons : 1 - ξ ≤ Obs.consistencyValue)
    (hweight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1) :
    ∃ L : Finset (AffineLabelSpace q dim),
      L.card ≤ D.listSize ξ η ∧ 1 - η ≤ Obs.hitMass L := by
  rcases D.decode Obs hη0 hξ0 hcons with ⟨L, hLcard, hmiss⟩
  have hpartition := Obs.hitMass_add_missedMassBy L
  refine ⟨L, hLcard, ?_⟩
  nlinarith

/--
Projection quotient-list satisfaction is controlled by true outer-list satisfaction plus false
quotient collisions.
-/
theorem quotientListMass_le_outerListValue_add_collision
    {E : Type*} [Fintype E] (w : E → NNReal)
    (QuotientListSat OuterListSat FalseCollision : E → Prop)
    [DecidablePred QuotientListSat] [DecidablePred OuterListSat]
    [DecidablePred FalseCollision]
    {outerListValue collisionLoss : ℝ}
    (hpoint :
      ∀ e, QuotientListSat e → OuterListSat e ∨ FalseCollision e)
    (houter :
      CompatibleEdgeMass.weightedMass w OuterListSat ≤ outerListValue)
    (hcollision :
      CompatibleEdgeMass.weightedMass w FalseCollision ≤ collisionLoss) :
    CompatibleEdgeMass.weightedMass w QuotientListSat ≤
      outerListValue + collisionLoss := by
  have hmass :=
    CompatibleEdgeMass.weightedMass_le_add_of_subset_union
      w QuotientListSat OuterListSat FalseCollision hpoint
  nlinarith

/--
Abstract vertexwise stitching inequality for projection observations.

If every compatible projection edge is either missed on the left, missed on the right, a false
quotient collision, or genuinely outer-list satisfied, then compatible mass is bounded by the two
miss masses, the collision loss, and the outer list value.
-/
theorem projectionCompatibleMass_le_outerListValue_of_vertexwiseStitching
    {E : Type*} [Fintype E] (w : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ηL ηR collisionLoss outerListValue : ℝ}
    (hpoint :
      ∀ e, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterListSat e)
    (hleft : CompatibleEdgeMass.weightedMass w LeftMiss ≤ ηL)
    (hright : CompatibleEdgeMass.weightedMass w RightMiss ≤ ηR)
    (hcollision :
      CompatibleEdgeMass.weightedMass w FalseCollision ≤ collisionLoss)
    (houter :
      CompatibleEdgeMass.weightedMass w OuterListSat ≤ outerListValue) :
    CompatibleEdgeMass.weightedMass w Compatible ≤
      ηL + ηR + collisionLoss + outerListValue := by
  have hmass :=
    CompatibleEdgeMass.weightedMass_le_add_four_of_subset_union
      w Compatible LeftMiss RightMiss FalseCollision OuterListSat hpoint
  nlinarith

end

end UniqueGames.ConstantRegime
