import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberAgreementF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberBridgeF2

/-!
# Concrete representative-sampler marginal bridges

The concrete inter sampler supplies pair weights on endpoint pairs.  The representative
aggregation theorem consumes two facts:

* the pair weights have total mass one;
* the left and right endpoint incoherence masses are the observation incoherence mass.

This file proves those facts from explicit endpoint-marginal identities, without committing the
core sampler definitions to one concrete off-diagonal construction.  It also connects the
component-facing same-fiber sampler to the plurality/coherence endpoint proved earlier.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteRepresentativeMargins :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteRepresentativeMargins : NeZero 2 :=
  ⟨by decide⟩

namespace CompatibleEdgeMass

theorem weightedMass_endpoint_eq_of_marginal
    {Pair Patch : Type*} [Fintype Pair] [Fintype Patch] [DecidableEq Patch]
    (pairWeight : Pair → NNReal)
    (endpoint : Pair → Patch)
    (patchWeight : Patch → NNReal)
    (pred : Patch → Prop) [DecidablePred pred]
    (hmarg :
      ∀ patch : Patch,
        (∑ e : Pair, if endpoint e = patch then (pairWeight e : ℝ) else 0) =
          (patchWeight patch : ℝ)) :
    weightedMass pairWeight (fun e => pred (endpoint e)) =
      weightedMass patchWeight pred := by
  classical
  unfold weightedMass weightedValue
  calc
    (∑ e : Pair, (pairWeight e : ℝ) * if pred (endpoint e) then (1 : ℝ) else 0)
        =
      ∑ patch : Patch, ∑ e : Pair,
        (if endpoint e = patch then (pairWeight e : ℝ) else 0) *
          if pred patch then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _he
        rw [Finset.sum_eq_single (endpoint e)]
        · simp
        · intro patch _hpatch hpatch
          have hne : endpoint e ≠ patch := fun h => hpatch h.symm
          simp [hne]
        · intro hmem
          simp at hmem
    _ =
      ∑ patch : Patch, (patchWeight patch : ℝ) *
        if pred patch then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro patch _hpatch
        rw [← Finset.sum_mul]
        rw [hmarg patch]

theorem pairWeight_sum_eq_patchWeight_sum_of_marginal
    {Pair Patch : Type*} [Fintype Pair] [Fintype Patch] [DecidableEq Patch]
    (pairWeight : Pair → NNReal)
    (endpoint : Pair → Patch)
    (patchWeight : Patch → NNReal)
    (hmarg :
      ∀ patch : Patch,
        (∑ e : Pair, if endpoint e = patch then (pairWeight e : ℝ) else 0) =
          (patchWeight patch : ℝ)) :
    (∑ e : Pair, (pairWeight e : ℝ)) =
      ∑ patch : Patch, (patchWeight patch : ℝ) := by
  classical
  calc
    (∑ e : Pair, (pairWeight e : ℝ))
        =
      ∑ patch : Patch, ∑ e : Pair,
        if endpoint e = patch then (pairWeight e : ℝ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _he
        rw [Finset.sum_eq_single (endpoint e)]
        · simp
        · intro patch _hpatch hpatch
          have hne : endpoint e ≠ patch := fun h => hpatch h.symm
          simp [hne]
        · intro hmem
          simp at hmem
    _ = ∑ patch : Patch, (patchWeight patch : ℝ) := by
        apply Finset.sum_congr rfl
        intro patch _hpatch
        rw [hmarg patch]

end CompatibleEdgeMass

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

theorem leftRepresentativePairSampler_pairWeight_sum_eq_one_of_leftMarginal
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)]
    [Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    (hmarg :
      ∀ patch : LeftObservationPatch (G := G) (r := r) u,
        (∑ e : LeftInterPair (G := G) (r := r) u,
          if e.p₁ = patch then (pairWeight e : ℝ) else 0) =
          (uniformObservationWeight patch : ℝ)) :
    (∑ e : (leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).Pair,
        ((leftRepresentativePairSampler u decoded consistencyValue rep pairWeight
          ).pairWeight e : ℝ)) = 1 := by
  rw [leftRepresentativePairSampler_pairWeight_sum]
  rw [CompatibleEdgeMass.pairWeight_sum_eq_patchWeight_sum_of_marginal
    (pairWeight := pairWeight)
    (endpoint := fun e : LeftInterPair (G := G) (r := r) u => e.p₁)
    (patchWeight := fun patch : LeftObservationPatch (G := G) (r := r) u =>
      uniformObservationWeight patch)
    hmarg]
  exact uniformObservationWeight_sum_eq_one

theorem rightRepresentativePairSampler_pairWeight_sum_eq_one_of_leftMarginal
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)]
    [Nonempty (RightObservationPatch (G := G) (r := r) v)]
    (hmarg :
      ∀ patch : RightObservationPatch (G := G) (r := r) v,
        (∑ e : RightInterPair (G := G) (r := r) v,
          if e.p₁ = patch then (pairWeight e : ℝ) else 0) =
          (uniformObservationWeight patch : ℝ)) :
    (∑ e : (rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).Pair,
        ((rightRepresentativePairSampler v decoded consistencyValue rep pairWeight
          ).pairWeight e : ℝ)) = 1 := by
  rw [rightRepresentativePairSampler_pairWeight_sum]
  rw [CompatibleEdgeMass.pairWeight_sum_eq_patchWeight_sum_of_marginal
    (pairWeight := pairWeight)
    (endpoint := fun e : RightInterPair (G := G) (r := r) v => e.p₁)
    (patchWeight := fun patch : RightObservationPatch (G := G) (r := r) v =>
      uniformObservationWeight patch)
    hmarg]
  exact uniformObservationWeight_sum_eq_one

theorem leftRepresentativePairSampler_leftCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)]
    (hmarg :
      ∀ patch : LeftObservationPatch (G := G) (r := r) u,
        (∑ e : LeftInterPair (G := G) (r := r) u,
          if e.p₁ = patch then (pairWeight e : ℝ) else 0) =
          (uniformObservationWeight patch : ℝ)) :
    (leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).leftCoherenceMiss =
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  rw [leftRepresentativePairSampler_leftCoherenceMiss_eq]
  unfold QuotientObservationSystem.representativeCoherenceMiss
  convert CompatibleEdgeMass.weightedMass_endpoint_eq_of_marginal
    (pairWeight := pairWeight)
    (endpoint := fun e : LeftInterPair (G := G) (r := r) u => e.p₁)
    (patchWeight := fun patch : LeftObservationPatch (G := G) (r := r) u =>
      uniformObservationWeight patch)
    (pred := fun patch =>
      ¬ (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).RepresentativeCoherent rep patch)
    hmarg using 1 <;> congr 1

theorem leftRepresentativePairSampler_rightCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)]
    (hmarg :
      ∀ patch : LeftObservationPatch (G := G) (r := r) u,
        (∑ e : LeftInterPair (G := G) (r := r) u,
          if e.p₂ = patch then (pairWeight e : ℝ) else 0) =
          (uniformObservationWeight patch : ℝ)) :
    (leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).rightCoherenceMiss =
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  rw [leftRepresentativePairSampler_rightCoherenceMiss_eq]
  unfold QuotientObservationSystem.representativeCoherenceMiss
  convert CompatibleEdgeMass.weightedMass_endpoint_eq_of_marginal
    (pairWeight := pairWeight)
    (endpoint := fun e : LeftInterPair (G := G) (r := r) u => e.p₂)
    (patchWeight := fun patch : LeftObservationPatch (G := G) (r := r) u =>
      uniformObservationWeight patch)
    (pred := fun patch =>
      ¬ (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).RepresentativeCoherent rep patch)
    hmarg using 1 <;> congr 1

theorem rightRepresentativePairSampler_leftCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)]
    (hmarg :
      ∀ patch : RightObservationPatch (G := G) (r := r) v,
        (∑ e : RightInterPair (G := G) (r := r) v,
          if e.p₁ = patch then (pairWeight e : ℝ) else 0) =
          (uniformObservationWeight patch : ℝ)) :
    (rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).leftCoherenceMiss =
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  rw [rightRepresentativePairSampler_leftCoherenceMiss_eq]
  unfold QuotientObservationSystem.representativeCoherenceMiss
  convert CompatibleEdgeMass.weightedMass_endpoint_eq_of_marginal
    (pairWeight := pairWeight)
    (endpoint := fun e : RightInterPair (G := G) (r := r) v => e.p₁)
    (patchWeight := fun patch : RightObservationPatch (G := G) (r := r) v =>
      uniformObservationWeight patch)
    (pred := fun patch =>
      ¬ (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).RepresentativeCoherent rep patch)
    hmarg using 1 <;> congr 1

theorem rightRepresentativePairSampler_rightCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)]
    (hmarg :
      ∀ patch : RightObservationPatch (G := G) (r := r) v,
        (∑ e : RightInterPair (G := G) (r := r) v,
          if e.p₂ = patch then (pairWeight e : ℝ) else 0) =
          (uniformObservationWeight patch : ℝ)) :
    (rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).rightCoherenceMiss =
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  rw [rightRepresentativePairSampler_rightCoherenceMiss_eq]
  unfold QuotientObservationSystem.representativeCoherenceMiss
  convert CompatibleEdgeMass.weightedMass_endpoint_eq_of_marginal
    (pairWeight := pairWeight)
    (endpoint := fun e : RightInterPair (G := G) (r := r) v => e.p₂)
    (patchWeight := fun patch : RightObservationPatch (G := G) (r := r) v =>
      uniformObservationWeight patch)
    (pred := fun patch =>
      ¬ (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).RepresentativeCoherent rep patch)
    hmarg using 1 <;> congr 1

theorem leftFiberPairAgreement_le_representativeCoherenceMass
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    leftFiberPairAgreement (G := G) (r := r) decoded
        (leftFiberPairWeight (G := G) (r := r)) ≤
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMass
          (leftFiberPluralityRepresentative (G := G) (r := r) u decoded) := by
  rw [leftFiberPairAgreement_eq_pluralityPairAgreement (G := G) (r := r) u decoded]
  exact leftFiberPluralityPairAgreement_le_representativeCoherenceMass
    (G := G) (r := r) u decoded consistencyValue

theorem rightFiberPairAgreement_le_representativeCoherenceMass
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    rightFiberPairAgreement (G := G) (r := r) decoded
        (rightFiberPairWeight (G := G) (r := r)) ≤
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMass
          (rightFiberPluralityRepresentative (G := G) (r := r) v decoded) := by
  rw [rightFiberPairAgreement_eq_pluralityPairAgreement (G := G) (r := r) v decoded]
  exact rightFiberPluralityPairAgreement_le_representativeCoherenceMass
    (G := G) (r := r) v decoded consistencyValue

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
