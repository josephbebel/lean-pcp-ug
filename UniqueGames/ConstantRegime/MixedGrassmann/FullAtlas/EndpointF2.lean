import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.RobustDecodeF2
import UniqueGames.ConstantRegime.CompressedQary.FullAtlas.EndpointRobust

/-!
# Auxiliary full-atlas endpoint aggregation

This file globalizes the full quotient-patch atlas robust endpoint over the auxiliary left and
right atlases from `AuxiliaryAtlasF2.lean`. Given the per-vertex endpoint inputs and averaged
agreement bounds, it bounds atlas miss masses and projection miss masses by consistency deficits.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasEndpoint :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasEndpoint : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- The full left-atlas decoded function at a fixed left vertex. -/
def leftAuxiliaryFullAtlasDecoded
    (decoded : AuxiliaryPatchDecoded G r) (u : G.U) :
    QuotientPatch 2 G.a r → SmallLabelSpace 2 r :=
  fun patch =>
    decoded (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch)

/-- The full right-atlas decoded function at a fixed right vertex. -/
def rightAuxiliaryFullAtlasDecoded
    (decoded : AuxiliaryPatchDecoded G r) (v : G.V) :
    QuotientPatch 2 G.b r → SmallLabelSpace 2 r :=
  fun patch =>
    decoded (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch)

/-- Local left auxiliary-atlas miss is the generic full-atlas miss at that left vertex. -/
theorem leftAtlasLocalMissMass_eq_fullAtlasMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) (u : G.U) :
    leftAtlasLocalMissMass (G := G) (r := r) decoded labU u =
      fullAtlasMissMass
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (labU u) := by
  classical
  calc
    leftAtlasLocalMissMass (G := G) (r := r) decoded labU u
        =
      Probability.avg (fun patch : QuotientPatch 2 G.a r =>
        if decoded
              (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch) ≠
            patch.eval (labU u) then
          (1 : ℝ)
        else
          0) := by
        unfold leftAtlasLocalMissMass
        rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
    _ =
      fullAtlasMissMass
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (labU u) := by
        unfold fullAtlasMissMass fullAtlasPatchHit leftAuxiliaryFullAtlasDecoded
        apply Probability.avg_eq_of_const
        intro patch
        by_cases hmiss :
            decoded
                (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch) =
              patch.eval (labU u)
        · have hhit :
              patch.eval (labU u) =
                decoded
                  (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch) :=
            hmiss.symm
          have hne :
              ¬ decoded
                  (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch) ≠
                patch.eval (labU u) := by
            intro h
            exact h hmiss
          rw [ite_eq_right hne, ite_eq_left hhit]
        · have hhit :
              ¬ patch.eval (labU u) =
                decoded
                  (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch) := by
            intro h
            exact hmiss h.symm
          rw [ite_eq_left hmiss, ite_eq_right hhit]

/-- Local right auxiliary-atlas miss is the generic full-atlas miss at that right vertex. -/
theorem rightAtlasLocalMissMass_eq_fullAtlasMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) (v : G.V) :
    rightAtlasLocalMissMass (G := G) (r := r) decoded labV v =
      fullAtlasMissMass
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (labV v) := by
  classical
  calc
    rightAtlasLocalMissMass (G := G) (r := r) decoded labV v
        =
      Probability.avg (fun patch : QuotientPatch 2 G.b r =>
        if decoded
              (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) ≠
            patch.eval (labV v) then
          (1 : ℝ)
        else
          0) := by
        unfold rightAtlasLocalMissMass
        rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
    _ =
      fullAtlasMissMass
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (labV v) := by
        unfold fullAtlasMissMass fullAtlasPatchHit rightAuxiliaryFullAtlasDecoded
        apply Probability.avg_eq_of_const
        intro patch
        by_cases hmiss :
            decoded
                (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) =
              patch.eval (labV v)
        · have hhit :
              patch.eval (labV v) =
                decoded
                  (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) :=
            hmiss.symm
          have hne :
              ¬ decoded
                  (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) ≠
                patch.eval (labV v) := by
            intro h
            exact h hmiss
          rw [ite_eq_right hne, ite_eq_left hhit]
        · have hhit :
              ¬ patch.eval (labV v) =
                decoded
                  (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) := by
            intro h
            exact hmiss h.symm
          rw [ite_eq_left hmiss, ite_eq_right hhit]

/--
Weighted average of the endpoint linear full-atlas bound.

This is the scalar bookkeeping needed after choosing one robust full-atlas label at each vertex.
-/
theorem weightedValue_fullAtlasRobustLinearBound_eq
    {Z : Type*} [Fintype Z]
    (weight : Z → NNReal) (ξ ζ : Z → ℝ) :
    CompatibleEdgeMass.weightedValue weight
        (fun z : Z => fullAtlasRobustLinearBound r (ξ z) (ζ z)) =
      GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1) *
          CompatibleEdgeMass.weightedValue weight ξ +
        (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) *
          CompatibleEdgeMass.weightedValue weight ζ := by
  classical
  unfold CompatibleEdgeMass.weightedValue fullAtlasRobustLinearBound
  calc
    (∑ z : Z,
        (weight z : ℝ) *
          (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
              (Nat.succ r - 1) * ξ z +
            (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
                (Nat.succ r - 1) + 1) * ζ z))
        =
      ∑ z : Z,
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) * ((weight z : ℝ) * ξ z) +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
              (Nat.succ r - 1) + 1) * ((weight z : ℝ) * ζ z)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
    _ =
      GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1) *
          (∑ z : Z, (weight z : ℝ) * ξ z) +
        (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) *
          (∑ z : Z, (weight z : ℝ) * ζ z) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/--
Choose left auxiliary full-atlas labels from the full-atlas endpoint theorem and average the
resulting linear miss bounds over left vertices.
-/
theorem exists_leftAtlasLabels_miss_le_endpointLinearAverage
    (decoded : AuxiliaryPatchDecoded G r)
    (rep : G.U → QuotientObservationDualRepresentative G.a r)
    (input : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (rep u))
    (fiberPairAgreement ξ ζ : G.U → ℝ)
    (bounds : ∀ u : G.U,
      FullAtlasRobustEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (rep u) (fiberPairAgreement u) (ξ u) (ζ u)) :
    ∃ labU : G.LeftLabeling,
      leftAtlasMissMass (G := G) (r := r) decoded labU ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u : G.U => fullAtlasRobustLinearBound r (ξ u) (ζ u)) := by
  classical
  have hlocal : ∀ u : G.U,
      ∃ lam : AffineLabelSpace 2 G.a,
        fullAtlasMissMass
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u) lam ≤
          fullAtlasRobustLinearBound r (ξ u) (ζ u) := by
    intro u
    exact
      fullQuotientPatchAtlas_robustDecode_F2_linear_of_endpointCase
        (m := G.a) (r := r)
        { decoded := leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u
          rep := rep u
          input := input u
          fiberPairAgreement := fiberPairAgreement u
          ξ := ξ u
          ζ := ζ u
          bounds := bounds u }
  choose labU hmiss using hlocal
  refine ⟨labU, ?_⟩
  unfold leftAtlasMissMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_le_sum
  intro u _
  exact mul_le_mul_of_nonneg_left
    (by
      change
        leftAtlasLocalMissMass (G := G) (r := r) decoded labU u ≤
          fullAtlasRobustLinearBound r (ξ u) (ζ u)
      rw [leftAtlasLocalMissMass_eq_fullAtlasMissMass
        (G := G) (r := r) decoded labU u]
      exact hmiss u)
    (NNReal.coe_nonneg _)

/--
Choose right auxiliary full-atlas labels from the full-atlas endpoint theorem and average the
resulting linear miss bounds over the projection-induced right marginal.
-/
theorem exists_rightAtlasLabels_miss_le_endpointLinearAverage
    (decoded : AuxiliaryPatchDecoded G r)
    (rep : G.V → QuotientObservationDualRepresentative G.b r)
    (input : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rep v))
    (fiberPairAgreement ξ ζ : G.V → ℝ)
    (bounds : ∀ v : G.V,
      FullAtlasRobustEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rep v) (fiberPairAgreement v) (ξ v) (ζ v)) :
    ∃ labV : G.RightLabeling,
      rightAtlasMissMass (G := G) (r := r) decoded labV ≤
        CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v : G.V => fullAtlasRobustLinearBound r (ξ v) (ζ v)) := by
  classical
  have hlocal : ∀ v : G.V,
      ∃ lam : AffineLabelSpace 2 G.b,
        fullAtlasMissMass
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v) lam ≤
          fullAtlasRobustLinearBound r (ξ v) (ζ v) := by
    intro v
    exact
      fullQuotientPatchAtlas_robustDecode_F2_linear_of_endpointCase
        (m := G.b) (r := r)
        { decoded := rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v
          rep := rep v
          input := input v
          fiberPairAgreement := fiberPairAgreement v
          ξ := ξ v
          ζ := ζ v
          bounds := bounds v }
  choose labV hmiss using hlocal
  refine ⟨labV, ?_⟩
  unfold rightAtlasMissMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left
    (by
      change
        rightAtlasLocalMissMass (G := G) (r := r) decoded labV v ≤
          fullAtlasRobustLinearBound r (ξ v) (ζ v)
      rw [rightAtlasLocalMissMass_eq_fullAtlasMissMass
        (G := G) (r := r) decoded labV v]
      exact hmiss v)
    (NNReal.coe_nonneg _)

/--
Left auxiliary full-atlas endpoint decoding, averaged and absorbed into the native left
consistency deficit.
-/
theorem exists_leftAtlasLabels_miss_le_valueDeficit_of_fullAtlasEndpoint
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (rep : G.U → QuotientObservationDualRepresentative G.a r)
    (input : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (rep u))
    (fiberPairAgreement ξ ζ : G.U → ℝ)
    (bounds : ∀ u : G.U,
      FullAtlasRobustEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (rep u) (fiberPairAgreement u) (ξ u) (ζ u))
    {KLeft : ℝ}
    (hξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) ξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) ζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αLf) ≤
          KLeft)
    (hInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1) :
    ∃ labU : G.LeftLabeling,
      leftAtlasMissMass (G := G) (r := r) decoded labU ≤
        KLeft * (1 - M.leftConsistencyValue ℓ) := by
  classical
  rcases
      exists_leftAtlasLabels_miss_le_endpointLinearAverage
        (G := G) (r := r) decoded rep input fiberPairAgreement ξ ζ bounds with
    ⟨labU, havg⟩
  refine ⟨labU, ?_⟩
  let C := GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1)
  have hC0 : 0 ≤ C :=
    GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg (by norm_num) _
  have hlinear :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u : G.U => fullAtlasRobustLinearBound r (ξ u) (ζ u)) =
        C * CompatibleEdgeMass.weightedValue
            (fun u : G.U => uniformObservationWeight u) ξ +
          (2 * C + 1) * CompatibleEdgeMass.weightedValue
            (fun u : G.U => uniformObservationWeight u) ζ := by
    exact weightedValue_fullAtlasRobustLinearBound_eq
      (r := r) (fun u : G.U => uniformObservationWeight u) ξ ζ
  have hmiss :
      leftAtlasMissMass (G := G) (r := r) decoded labU ≤
        C * (1 - Split.leftInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - Split.leftFiberConsistencyValue ℓ) := by
    calc
      leftAtlasMissMass (G := G) (r := r) decoded labU
          ≤
        CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u)
          (fun u : G.U => fullAtlasRobustLinearBound r (ξ u) (ζ u)) := havg
      _ =
        C * CompatibleEdgeMass.weightedValue
            (fun u : G.U => uniformObservationWeight u) ξ +
          (2 * C + 1) * CompatibleEdgeMass.weightedValue
            (fun u : G.U => uniformObservationWeight u) ζ := hlinear
      _ ≤
        C * (1 - Split.leftInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - Split.leftFiberConsistencyValue ℓ) := by
        have hC1 : 0 ≤ 2 * C + 1 := by nlinarith
        exact add_le_add
          (mul_le_mul_of_nonneg_left hξ hC0)
          (mul_le_mul_of_nonneg_left hζ hC1)
  exact
    leftMiss_le_nativeConsistencyDeficit_of_representativeSplit
      (M := M) Split ℓ hmiss hαLi0 hαLf0 hK hInter1 hFiber1

/--
Right auxiliary full-atlas endpoint decoding, averaged and absorbed into the native right
consistency deficit.
-/
theorem exists_rightAtlasLabels_miss_le_valueDeficit_of_fullAtlasEndpoint
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (rep : G.V → QuotientObservationDualRepresentative G.b r)
    (input : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rep v))
    (fiberPairAgreement ξ ζ : G.V → ℝ)
    (bounds : ∀ v : G.V,
      FullAtlasRobustEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rep v) (fiberPairAgreement v) (ξ v) (ζ v))
    {KRight : ℝ}
    (hξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) ξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) ζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αRf) ≤
          KRight)
    (hInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1) :
    ∃ labV : G.RightLabeling,
      rightAtlasMissMass (G := G) (r := r) decoded labV ≤
        KRight * (1 - M.rightConsistencyValue ℓ) := by
  classical
  rcases
      exists_rightAtlasLabels_miss_le_endpointLinearAverage
        (G := G) (r := r) decoded rep input fiberPairAgreement ξ ζ bounds with
    ⟨labV, havg⟩
  refine ⟨labV, ?_⟩
  let C := GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1)
  have hC0 : 0 ≤ C :=
    GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg (by norm_num) _
  have hlinear :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v : G.V => fullAtlasRobustLinearBound r (ξ v) (ζ v)) =
        C * CompatibleEdgeMass.weightedValue
            (rightVertexEdgeMarginalWeight (G := G) (r := r)) ξ +
          (2 * C + 1) * CompatibleEdgeMass.weightedValue
            (rightVertexEdgeMarginalWeight (G := G) (r := r)) ζ := by
    exact weightedValue_fullAtlasRobustLinearBound_eq
      (r := r) (rightVertexEdgeMarginalWeight (G := G) (r := r)) ξ ζ
  have hmiss :
      rightAtlasMissMass (G := G) (r := r) decoded labV ≤
        C * (1 - Split.rightInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - Split.rightFiberConsistencyValue ℓ) := by
    calc
      rightAtlasMissMass (G := G) (r := r) decoded labV
          ≤
        CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r))
          (fun v : G.V => fullAtlasRobustLinearBound r (ξ v) (ζ v)) := havg
      _ =
        C * CompatibleEdgeMass.weightedValue
            (rightVertexEdgeMarginalWeight (G := G) (r := r)) ξ +
          (2 * C + 1) * CompatibleEdgeMass.weightedValue
            (rightVertexEdgeMarginalWeight (G := G) (r := r)) ζ := hlinear
      _ ≤
        C * (1 - Split.rightInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - Split.rightFiberConsistencyValue ℓ) := by
        have hC1 : 0 ≤ 2 * C + 1 := by nlinarith
        exact add_le_add
          (mul_le_mul_of_nonneg_left hξ hC0)
          (mul_le_mul_of_nonneg_left hζ hC1)
  exact
    rightMiss_le_nativeConsistencyDeficit_of_representativeSplit
      (M := M) Split ℓ hmiss hαRi0 hαRf0 hK hInter1 hFiber1

/--
Projection endpoint misses are controlled by native consistency deficits once the auxiliary
full-atlas endpoint theorem has been instantiated on both sides.
-/
theorem auxiliaryAtlas_projectionMisses_le_consistencyDeficits_of_fullAtlasEndpoint
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftInput : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (leftFiberPairAgreement leftξ leftζ : G.U → ℝ)
    (leftBounds : ∀ u : G.U,
      FullAtlasRobustEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u) (leftFiberPairAgreement u) (leftξ u) (leftζ u))
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightInput : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (rightFiberPairAgreement rightξ rightζ : G.V → ℝ)
    (rightBounds : ∀ v : G.V,
      FullAtlasRobustEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v) (rightFiberPairAgreement v) (rightξ v) (rightζ v))
    {KLeft KRight K : ℝ}
    (hleftξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hleftζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hrightξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hrightζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hleftK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αLf) ≤
          KLeft)
    (hrightK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αRf) ≤
          KRight)
    (hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1)
    (hKLeft :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K)
    (hKRight : KRight ≤ K)
    (hleftValue1 : M.leftConsistencyValue ℓ ≤ 1)
    (hrightValue1 : M.rightConsistencyValue ℓ ≤ 1) :
    ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      projectionLeftMissMass (G := G) (r := r) decoded labU ≤
        K * (1 - M.leftConsistencyValue ℓ) ∧
      projectionRightMissMass (G := G) (r := r) decoded labV ≤
        K * (1 - M.rightConsistencyValue ℓ) := by
  classical
  have hleftAtlas :
      ∃ labU : G.LeftLabeling,
        leftAtlasMissMass (G := G) (r := r) decoded labU ≤
          KLeft * (1 - M.leftConsistencyValue ℓ) :=
    exists_leftAtlasLabels_miss_le_valueDeficit_of_fullAtlasEndpoint
      (G := G) (r := r) (M := M)
      Split ℓ decoded leftRep leftInput leftFiberPairAgreement leftξ leftζ
      leftBounds hleftξ hleftζ hαLi0 hαLf0 hleftK hleftInter1 hleftFiber1
  have hrightAtlas :
      ∃ labV : G.RightLabeling,
        rightAtlasMissMass (G := G) (r := r) decoded labV ≤
          KRight * (1 - M.rightConsistencyValue ℓ) :=
    exists_rightAtlasLabels_miss_le_valueDeficit_of_fullAtlasEndpoint
      (G := G) (r := r) (M := M)
      Split ℓ decoded rightRep rightInput rightFiberPairAgreement rightξ rightζ
      rightBounds hrightξ hrightζ hαRi0 hαRf0 hrightK hrightInter1 hrightFiber1
  exact
    auxiliaryAtlas_projectionMisses_le_consistencyDeficits
      (G := G) (r := r) decoded
      (leftConsistencyValue := M.leftConsistencyValue ℓ)
      (rightConsistencyValue := M.rightConsistencyValue ℓ)
      hleftAtlas hrightAtlas hKLeft hKRight hleftValue1 hrightValue1

/--
Auxiliary full-atlas endpoint data gives the projection-value tradeoff used by the mixed
Grassmann soundness closure.
-/
theorem projectionValue_le_tau_add_consistencyDeficits_auxiliaryAtlas_of_fullAtlasEndpoint
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftInput : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (leftFiberPairAgreement leftξ leftζ : G.U → ℝ)
    (leftBounds : ∀ u : G.U,
      FullAtlasRobustEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u) (leftFiberPairAgreement u) (leftξ u) (leftζ u))
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightInput : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (rightFiberPairAgreement rightξ rightζ : G.V → ℝ)
    (rightBounds : ∀ v : G.V,
      FullAtlasRobustEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v) (rightFiberPairAgreement v) (rightξ v) (rightζ v))
    {KLeft KRight K τP projectionValue compatibleMass χ s : ℝ}
    (hτP1 : τP ≤ 1)
    (hprojection : projectionValue ≤ τP + (1 - τP) * compatibleMass)
    (hcompatible : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
      compatibleMass ≤
        projectionLeftMissMass (G := G) (r := r) decoded labU +
          projectionRightMissMass (G := G) (r := r) decoded labV + χ + s)
    (hleftξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hleftζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hrightξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hrightζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hleftK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αLf) ≤
          KLeft)
    (hrightK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αRf) ≤
          KRight)
    (hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1)
    (hKLeft :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K)
    (hKRight : KRight ≤ K)
    (hleftValue1 : M.leftConsistencyValue ℓ ≤ 1)
    (hrightValue1 : M.rightConsistencyValue ℓ ≤ 1) :
    projectionValue ≤
      τP + (1 - τP) *
        (K * (1 - M.leftConsistencyValue ℓ) +
          K * (1 - M.rightConsistencyValue ℓ) + χ + s) := by
  have hmisses :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        projectionLeftMissMass (G := G) (r := r) decoded labU ≤
          K * (1 - M.leftConsistencyValue ℓ) ∧
        projectionRightMissMass (G := G) (r := r) decoded labV ≤
          K * (1 - M.rightConsistencyValue ℓ) :=
    auxiliaryAtlas_projectionMisses_le_consistencyDeficits_of_fullAtlasEndpoint
      (G := G) (r := r) (M := M)
      Split ℓ decoded leftRep leftInput leftFiberPairAgreement leftξ leftζ
      leftBounds rightRep rightInput rightFiberPairAgreement rightξ rightζ
      rightBounds hleftξ hleftζ hrightξ hrightζ hαLi0 hαLf0 hαRi0 hαRf0
      hleftK hrightK hleftInter1 hleftFiber1 hrightInter1 hrightFiber1
      hKLeft hKRight hleftValue1 hrightValue1
  exact
    projectionValue_le_tau_add_consistencyDeficits_auxiliaryAtlas
      (G := G) (r := r) decoded hτP1 hprojection hcompatible hmisses

/--
Chosen-weight mixed-value soundness from auxiliary full-atlas endpoint data.
-/
theorem mixedGrassmannAuxiliary_constantGap_of_fullAtlasEndpoint
    [Nonempty (QuotientPatch 2 G.a r)]
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (decoded : AuxiliaryPatchDecoded G r)
    (leftRep : G.U → QuotientObservationDualRepresentative G.a r)
    (leftInput : ∀ u : G.U,
      FullAtlasRobustEndpointInput G.a r
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u))
    (leftFiberPairAgreement leftξ leftζ : G.U → ℝ)
    (leftBounds : ∀ u : G.U,
      FullAtlasRobustEndpointBounds
        (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
        (leftRep u) (leftFiberPairAgreement u) (leftξ u) (leftζ u))
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightInput : ∀ v : G.V,
      FullAtlasRobustEndpointInput G.b r
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v))
    (rightFiberPairAgreement rightξ rightζ : G.V → ℝ)
    (rightBounds : ∀ v : G.V,
      FullAtlasRobustEndpointBounds
        (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
        (rightRep v) (rightFiberPairAgreement v) (rightξ v) (rightζ v))
    {KLeft KRight K τP projectionValue compatibleMass χ s γ : ℝ}
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP)
    (hτP1 : τP ≤ 1)
    (hτPgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + s ≤ 1 / 4)
    (hprojection : projectionValue ≤ τP + (1 - τP) * compatibleMass)
    (hcompatible : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
      compatibleMass ≤
        projectionLeftMissMass (G := G) (r := r) decoded labU +
          projectionRightMissMass (G := G) (r := r) decoded labV + χ + s)
    (hleftξ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftξ ≤
        1 - Split.leftInterConsistencyValue ℓ)
    (hleftζ :
      CompatibleEdgeMass.weightedValue
          (fun u : G.U => uniformObservationWeight u) leftζ ≤
        1 - Split.leftFiberConsistencyValue ℓ)
    (hrightξ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightξ ≤
        1 - Split.rightInterConsistencyValue ℓ)
    (hrightζ :
      CompatibleEdgeMass.weightedValue
          (rightVertexEdgeMarginalWeight (G := G) (r := r)) rightζ ≤
        1 - Split.rightFiberConsistencyValue ℓ)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hleftK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αLf) ≤
          KLeft)
    (hrightK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
            (Nat.succ r - 1) + 1) / Split.αRf) ≤
          KRight)
    (hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1)
    (hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1)
    (hKLeft :
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K)
    (hKRight : KRight ≤ K)
    (hleftValue1 : M.leftConsistencyValue ℓ ≤ 1)
    (hrightValue1 : M.rightConsistencyValue ℓ ≤ 1) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * M.leftConsistencyValue ℓ + wR * M.rightConsistencyValue ℓ +
        wP * projectionValue ≤
      1 - 3 * wP / 16 := by
  have hmisses :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        projectionLeftMissMass (G := G) (r := r) decoded labU ≤
          K * (1 - M.leftConsistencyValue ℓ) ∧
        projectionRightMissMass (G := G) (r := r) decoded labV ≤
          K * (1 - M.rightConsistencyValue ℓ) :=
    auxiliaryAtlas_projectionMisses_le_consistencyDeficits_of_fullAtlasEndpoint
      (G := G) (r := r) (M := M)
      Split ℓ decoded leftRep leftInput leftFiberPairAgreement leftξ leftζ
      leftBounds rightRep rightInput rightFiberPairAgreement rightξ rightζ
      rightBounds hleftξ hleftζ hrightξ hrightζ hαLi0 hαLf0 hαRi0 hαRf0
      hleftK hrightK hleftInter1 hleftFiber1 hrightInter1 hrightFiber1
      hKLeft hKRight hleftValue1 hrightValue1
  exact
    mixedGrassmannAuxiliary_constantGap
      (G := G) (r := r) decoded hK0 hτP0 hτP1 hτPgap hγ hχs
      hleftValue1 hrightValue1 hprojection hcompatible hmisses

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
