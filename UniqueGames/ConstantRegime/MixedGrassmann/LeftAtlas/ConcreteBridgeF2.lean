import UniqueGames.ConstantRegime.MixedGrassmann.LeftAtlas.SamplerSupportF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.DecodedSplitF2

/-!
# Concrete bridge for the left pullback-atlas route

The atlas robust theorem is naturally stated for per-left-vertex pullback assignments.  The
concrete final route uses a single decoded value on every affine-projection quotient edge.  This
file relates those two surfaces and records the inter-only split absorption used by the corrected
left-atlas route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannLeftAtlasConcreteBridge :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannLeftAtlasConcreteBridge : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Convert a global decoded quotient-edge value into the per-left-vertex pullback assignment. -/
def leftPullbackGlobalAssignmentOfEdgeDecoded
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r) :
    LeftPullbackGlobalAssignment (G := G) (r := r) :=
  fun _u p => leftDecoded p.1

/--
The pullback-atlas global miss mass for an edge-decoded assignment is the concrete global
singleton-left miss mass.
-/
theorem leftPullbackWeightedMissMass_ofEdgeDecoded_eq_uniformEdgeWeight_singletonLeftMiss
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (labU : G.LeftLabeling) :
    leftPullbackWeightedMissMass (G := G) (r := r) S
        (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) labU =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss leftDecoded labU) := by
  classical
  change
    weightedMissMass
        (fun u : G.U => uniformObservationWeight u)
        (leftDecodedVertexObservation (G := G) (r := r)
          leftDecoded
          (fun u : G.U =>
            (S u).interAgreement
              (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded u)))
        labU =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss leftDecoded labU)
  rw [← uniformEdgeWeight_singletonLeftMiss_eq_weightedMissMass_leftDecodedVertexObservation]

/-- Push-forward of staged key mass to inter pairs preserves weighted mass. -/
theorem leftInterPairWeightOfStagedSampler_weightedMass
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u)
    (pred : LeftInterPair (G := G) (r := r) u → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)
        pred =
      CompatibleEdgeMass.weightedMass S.keyWeight
        (fun key : S.Key => pred (S.toInterPair key)) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    leftInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum, coe_ite_nnreal, NNReal.coe_zero]
  calc
    (∑ p : LeftInterPair (G := G) (r := r) u,
        (∑ key : S.Key, if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0) *
          if pred p then (1 : ℝ) else 0)
        =
      ∑ p : LeftInterPair (G := G) (r := r) u,
        ∑ key : S.Key,
          (if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0) *
            if pred p then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro p _hp
          rw [Finset.sum_mul]
    _ =
      ∑ key : S.Key,
        ∑ p : LeftInterPair (G := G) (r := r) u,
          (if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0) *
            if pred p then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ key : S.Key,
        (S.keyWeight key : ℝ) * if pred (S.toInterPair key) then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro key _hkey
          rw [Finset.sum_eq_single (S.toInterPair key)]
          · simp
          · intro p _hp hp
            have hne : S.toInterPair key ≠ p := fun h => hp h.symm
            simp [hne]
          · intro hp
            simp at hp

/--
The global pullback-atlas inter agreement is the concrete vertex-averaged inter-pair agreement
for the staged sampler push-forward.
-/
theorem leftPullbackWeightedInterAgreement_ofEdgeDecoded_eq_interBasePairAgreement
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r) :
    leftPullbackWeightedInterAgreement (G := G) (r := r) S
        (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) =
      CompatibleEdgeMass.weightedMass
        (leftInterBasePairWeightOfStagedSampler (G := G) (r := r) S)
        (fun e : Σ u : G.U, LeftInterPair (G := G) (r := r) u =>
          leftInterPairAgree (G := G) (r := r)
            (fun p : LeftObservationPatch (G := G) (r := r) e.1 => leftDecoded p.1) e.2) := by
  classical
  change
    leftPullbackWeightedInterAgreement (G := G) (r := r) S
        (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) =
      CompatibleEdgeMass.weightedMass
        (leftInterBasePairWeight (G := G) (r := r)
          (fun u : G.U =>
            leftInterPairWeightOfStagedSampler (G := G) (r := r) (S u)))
        (fun e : Σ u : G.U, LeftInterPair (G := G) (r := r) u =>
          leftInterPairAgree (G := G) (r := r)
            (fun p : LeftObservationPatch (G := G) (r := r) e.1 => leftDecoded p.1) e.2)
  rw [leftInterBaseWeightedMass_eq_vertexAverage
    (G := G) (r := r)
    (localWeight := fun u : G.U =>
      leftInterPairWeightOfStagedSampler (G := G) (r := r) (S u))
    (pred := fun u : G.U => fun p : LeftInterPair (G := G) (r := r) u =>
      leftInterPairAgree (G := G) (r := r)
        (fun q : LeftObservationPatch (G := G) (r := r) u => leftDecoded q.1) p)]
  unfold leftPullbackWeightedInterAgreement weightedConsistencyValue leftPullbackVertexObservation
  unfold LeftInterStagedSampler.interAgreement
  apply Finset.sum_congr rfl
  intro u _hu
  change
    (uniformObservationWeight u : ℝ) *
        CompatibleEdgeMass.weightedMass (S u).keyWeight
          (fun key : (S u).Key =>
            leftInterPairAgree (G := G) (r := r)
              (fun q : LeftObservationPatch (G := G) (r := r) u => leftDecoded q.1)
              ((S u).toInterPair key)) =
      (uniformObservationWeight u : ℝ) *
        CompatibleEdgeMass.weightedMass
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) (S u))
          (fun p : LeftInterPair (G := G) (r := r) u =>
            leftInterPairAgree (G := G) (r := r)
              (fun q : LeftObservationPatch (G := G) (r := r) u => leftDecoded q.1) p)
  have hlocal :
      CompatibleEdgeMass.weightedMass
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) (S u))
          (fun p : LeftInterPair (G := G) (r := r) u =>
            leftInterPairAgree (G := G) (r := r)
              (fun q : LeftObservationPatch (G := G) (r := r) u => leftDecoded q.1) p) =
        CompatibleEdgeMass.weightedMass (S u).keyWeight
          (fun key : (S u).Key =>
            leftInterPairAgree (G := G) (r := r)
              (fun q : LeftObservationPatch (G := G) (r := r) u => leftDecoded q.1)
              ((S u).toInterPair key)) :=
    leftInterPairWeightOfStagedSampler_weightedMass
      (G := G) (r := r) (S u)
      (fun p : LeftInterPair (G := G) (r := r) u =>
        leftInterPairAgree (G := G) (r := r)
          (fun q : LeftObservationPatch (G := G) (r := r) u => leftDecoded q.1) p)
  rw [hlocal]

/--
Inter-only split absorption.  If the left atlas robust theorem controls missed mass by the
inter-consistency deficit, then the native left consistency deficit controls it after enlarging
the constant by the inverse inter weight.
-/
theorem leftMiss_le_nativeConsistencyDeficit_of_interOnly
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    {leftMiss C KLeft : ℝ}
    (hmiss : leftMiss ≤ C * (1 - Split.leftInterConsistencyValue ℓ))
    (hC0 : 0 ≤ C)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hK : C / Split.αLi ≤ KLeft)
    (hInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1) :
    leftMiss ≤ KLeft * (1 - M.leftConsistencyValue ℓ) := by
  have hDi0 : 0 ≤ 1 - Split.leftInterConsistencyValue ℓ := by linarith
  have hDf0 : 0 ≤ 1 - Split.leftFiberConsistencyValue ℓ := by linarith
  have hK_i : C ≤ KLeft * Split.αLi := by
    rw [div_le_iff₀ hαLi0] at hK
    nlinarith
  have hKLeft0 : 0 ≤ KLeft := by
    have hdiv0 : 0 ≤ C / Split.αLi :=
      div_nonneg hC0 (le_of_lt hαLi0)
    exact le_trans hdiv0 hK
  have hscaled :
      C * (1 - Split.leftInterConsistencyValue ℓ) ≤
        KLeft * Split.αLi * (1 - Split.leftInterConsistencyValue ℓ) :=
    mul_le_mul_of_nonneg_right hK_i hDi0
  have hfiber_nonneg :
      0 ≤ KLeft * Split.αLf * (1 - Split.leftFiberConsistencyValue ℓ) := by
    positivity
  calc
    leftMiss ≤ C * (1 - Split.leftInterConsistencyValue ℓ) := hmiss
    _ ≤ KLeft * Split.αLi * (1 - Split.leftInterConsistencyValue ℓ) := hscaled
    _ ≤ KLeft * Split.αLi * (1 - Split.leftInterConsistencyValue ℓ) +
        KLeft * Split.αLf * (1 - Split.leftFiberConsistencyValue ℓ) := by
          linarith
    _ = KLeft * (1 - M.leftConsistencyValue ℓ) := by
      rw [Split.leftConsistencyValue_eq_inter_fiber_mix ℓ]
      calc
        KLeft * Split.αLi * (1 - Split.leftInterConsistencyValue ℓ) +
            KLeft * Split.αLf * (1 - Split.leftFiberConsistencyValue ℓ)
            =
          KLeft * ((Split.αLi + Split.αLf) -
            (Split.αLi * Split.leftInterConsistencyValue ℓ +
              Split.αLf * Split.leftFiberConsistencyValue ℓ)) := by
            ring
        _ = KLeft * (1 -
            (Split.αLi * Split.leftInterConsistencyValue ℓ +
              Split.αLf * Split.leftFiberConsistencyValue ℓ)) := by
            rw [Split.leftWeights_sum]

/--
Concrete global left singleton-miss bound from relation-complete pullback-atlas support and an
inter-consistency deficit comparison.
-/
theorem exists_leftLabels_uniformSingletonMiss_le_nativeConsistencyDeficit_of_atlasSupport
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (Split : M.ConsistencySplit)
    (H : LeftPullbackAtlasSamplerSupportComplete (r := r) G)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf) :
    ∃ KLeft : ℝ,
      0 ≤ KLeft ∧
      ∀ (ℓ : Labeling)
        (leftDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r),
        Split.leftInterConsistencyValue ℓ ≤ 1 →
        Split.leftFiberConsistencyValue ℓ ≤ 1 →
        1 - leftPullbackWeightedInterAgreement (G := G) (r := r) H.leftSampler
              (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) ≤
            1 - Split.leftInterConsistencyValue ℓ →
        ∃ labU : G.LeftLabeling,
          CompatibleEdgeMass.weightedMass
              (uniformEdgeWeight (G := G) (r := r))
              (singletonLeftMiss leftDecoded labU)
            ≤ KLeft * (1 - M.leftConsistencyValue ℓ) := by
  classical
  rcases H.robustDecode_global with ⟨CLeft, hCLeft0, hrobust⟩
  refine ⟨CLeft / Split.αLi, div_nonneg hCLeft0 (le_of_lt hαLi0), ?_⟩
  intro ℓ leftDecoded hInter1 hFiber1 hInterDeficit
  rcases hrobust
      (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded) with
    ⟨labU, hmiss⟩
  refine ⟨labU, ?_⟩
  have hmiss_uniform :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU) ≤
        CLeft *
          (1 - leftPullbackWeightedInterAgreement (G := G) (r := r)
            H.leftSampler
            (leftPullbackGlobalAssignmentOfEdgeDecoded (G := G) (r := r) leftDecoded)) := by
    rw [← leftPullbackWeightedMissMass_ofEdgeDecoded_eq_uniformEdgeWeight_singletonLeftMiss
      (G := G) (r := r) H.leftSampler leftDecoded labU]
    exact hmiss
  have hmiss_inter :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (singletonLeftMiss leftDecoded labU) ≤
        CLeft * (1 - Split.leftInterConsistencyValue ℓ) := by
    exact le_trans hmiss_uniform
      (mul_le_mul_of_nonneg_left hInterDeficit hCLeft0)
  exact leftMiss_le_nativeConsistencyDeficit_of_interOnly
    (M := M) Split ℓ hmiss_inter hCLeft0 hαLi0 hαLf0 le_rfl
    hInter1 hFiber1

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
