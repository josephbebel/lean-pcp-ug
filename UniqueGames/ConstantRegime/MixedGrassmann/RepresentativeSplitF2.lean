import UniqueGames.ConstantRegime.MixedGrassmann.ConsistencySplitF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.RepresentativeAggregationBaseF2

/-!
# Averaging representative split misses

This file formalizes the finite averaging step for representative split misses.
Representative aggregation is applied vertex-by-vertex and
returns a singleton label with miss
`C * ξ + (2*C + 1) * ζ`. The lemmas below assemble per-vertex label choices into a function
on the finite vertex set and average their local miss inequalities.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannRepresentativeSplit : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannRepresentativeSplit : NeZero 2 :=
  ⟨by decide⟩

/--
Finite weighted averaging of pointwise representative split miss bounds.

The caller supplies the per-vertex labels through `hdecode`; this theorem chooses them and proves
the averaged bound with the weighted averages of the inter and fiber error parameters.
-/
theorem weighted_vertexwiseRepresentativeSplitMiss_le_errors
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    {C : ℝ} (ξ ζ : Z → ℝ)
    (hdecode :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          (Obs z).missedMassBy ({label} : Finset (AffineLabelSpace 2 dim)) ≤
            C * ξ z + (2 * C + 1) * ζ z) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        C * CompatibleEdgeMass.weightedValue m ξ +
          (2 * C + 1) * CompatibleEdgeMass.weightedValue m ζ := by
  classical
  choose label hlabel using hdecode
  refine ⟨label, ?_⟩
  unfold weightedMissMass CompatibleEdgeMass.weightedValue
  have hsum :
      (∑ z : Z,
          (m z : ℝ) *
            (Obs z).missedMassBy
              ({label z} : Finset (AffineLabelSpace 2 dim))) ≤
        ∑ z : Z,
          (m z : ℝ) * (C * ξ z + (2 * C + 1) * ζ z) := by
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (hlabel z) (NNReal.coe_nonneg _)
  calc
    (∑ z : Z,
        (m z : ℝ) *
          (Obs z).missedMassBy
            ({label z} : Finset (AffineLabelSpace 2 dim)))
        ≤ ∑ z : Z,
          (m z : ℝ) * (C * ξ z + (2 * C + 1) * ζ z) := hsum
    _ =
        C * (∑ z : Z, (m z : ℝ) * ξ z) +
          (2 * C + 1) * (∑ z : Z, (m z : ℝ) * ζ z) := by
        calc
          (∑ z : Z, (m z : ℝ) * (C * ξ z + (2 * C + 1) * ζ z))
              =
            (∑ z : Z,
                (C * ((m z : ℝ) * ξ z) +
                  (2 * C + 1) * ((m z : ℝ) * ζ z))) := by
              apply Finset.sum_congr rfl
              intro z _
              ring
          _ =
            (∑ z : Z, C * ((m z : ℝ) * ξ z)) +
              ∑ z : Z, (2 * C + 1) * ((m z : ℝ) * ζ z) := by
              rw [Finset.sum_add_distrib]
          _ =
            C * (∑ z : Z, (m z : ℝ) * ξ z) +
              (2 * C + 1) * (∑ z : Z, (m z : ℝ) * ζ z) := by
              rw [Finset.mul_sum, Finset.mul_sum]

/--
Weighted representative split miss bound after replacing averaged inter/fiber errors by the
corresponding consistency deficits.
-/
theorem weighted_vertexwiseRepresentativeSplitMiss_le_deficits
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    {C interValue fiberValue : ℝ} (ξ ζ : Z → ℝ)
    (hC0 : 0 ≤ C)
    (hξ :
      CompatibleEdgeMass.weightedValue m ξ ≤ 1 - interValue)
    (hζ :
      CompatibleEdgeMass.weightedValue m ζ ≤ 1 - fiberValue)
    (hdecode :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          (Obs z).missedMassBy ({label} : Finset (AffineLabelSpace 2 dim)) ≤
            C * ξ z + (2 * C + 1) * ζ z) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        C * (1 - interValue) + (2 * C + 1) * (1 - fiberValue) := by
  rcases weighted_vertexwiseRepresentativeSplitMiss_le_errors
      m Obs ξ ζ hdecode with
    ⟨label, hmiss⟩
  refine ⟨label, ?_⟩
  have hC1 : 0 ≤ 2 * C + 1 := by nlinarith
  have hξ_scaled :
      C * CompatibleEdgeMass.weightedValue m ξ ≤ C * (1 - interValue) :=
    mul_le_mul_of_nonneg_left hξ hC0
  have hζ_scaled :
      (2 * C + 1) * CompatibleEdgeMass.weightedValue m ζ ≤
        (2 * C + 1) * (1 - fiberValue) :=
    mul_le_mul_of_nonneg_left hζ hC1
  nlinarith

/--
Weighted representative split miss bound with the per-vertex representative aggregation theorem
applied internally.

The caller supplies, for each vertex, the inter-pair sampler, the fiber-pair lower bound, and the
robust representative-family decoder.  This lemma performs the finite choice of vertex labels and
the weighted averaging into inter/fiber consistency deficits.
-/
theorem weighted_vertexwiseRepresentativeSplitMiss_le_deficits_of_representativeAggregation_withBase
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (rep : Z → QuotientObservationDualRepresentative dim r)
    (S : ∀ z : Z, RepresentativePairSampler (Obs z) (rep z))
    (B : ℝ) (hB0 : 0 ≤ B)
    {interValue fiberValue : ℝ} (fiberPairAgreement ξ ζ : Z → ℝ)
    (hξ : CompatibleEdgeMass.weightedValue m ξ ≤ 1 - interValue)
    (hζ : CompatibleEdgeMass.weightedValue m ζ ≤ 1 - fiberValue)
    (hpairWeight : ∀ z : Z, (∑ e : (S z).Pair, ((S z).pairWeight e : ℝ)) = 1)
    (hobsWeight : ∀ z : Z, (∑ P : (Obs z).Patch, ((Obs z).weight P : ℝ)) = 1)
    (hmargL : ∀ z : Z,
      (S z).leftCoherenceMiss = (Obs z).representativeCoherenceMiss (rep z))
    (hmargR : ∀ z : Z,
      (S z).rightCoherenceMiss = (Obs z).representativeCoherenceMiss (rep z))
    (hfiber_le_coh : ∀ z : Z,
      fiberPairAgreement z ≤ (Obs z).representativeCoherenceMass (rep z))
    (hrobust : ∀ z : Z,
      1 - (ξ z + 2 * ζ z) ≤ (S z).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          (Obs z).representativeMissMass (rep z) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ z + 2 * ζ z))
    (hinter : ∀ z : Z, 1 - ξ z ≤ (S z).interPairAgreement)
    (hfiber : ∀ z : Z, 1 - ζ z ≤ fiberPairAgreement z) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        GrassmannAgreement.robustGrassmannConstantF2WithBase B r * (1 - interValue) +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) *
            (1 - fiberValue) := by
  have hC0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2WithBase B r :=
    GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg hB0 r
  refine weighted_vertexwiseRepresentativeSplitMiss_le_deficits
    m Obs ξ ζ hC0 hξ hζ ?_
  intro z
  exact robustVertexwiseQuotientListDecode_F2_weightedRepresentative_linear_withBase
    (Obs z) (rep z) (S z) B (hpairWeight z) (hobsWeight z)
    (hmargL z) (hmargR z) (hfiber_le_coh z) (hrobust z)
    (hinter z) (hfiber z)

/--
Object-level left split absorption from averaged representative miss bounds.
-/
theorem leftMiss_le_nativeConsistencyDeficit_of_representativeSplit
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (S : M.ConsistencySplit)
    (ℓ : Labeling)
    {leftMiss C KLeft : ℝ}
    (hmiss :
      leftMiss ≤
        C * (1 - S.leftInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - S.leftFiberConsistencyValue ℓ))
    (hαLi0 : 0 < S.αLi)
    (hαLf0 : 0 < S.αLf)
    (hK :
      max (C / S.αLi) ((2 * C + 1) / S.αLf) ≤ KLeft)
    (hInter1 : S.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : S.leftFiberConsistencyValue ℓ ≤ 1) :
    leftMiss ≤ KLeft * (1 - M.leftConsistencyValue ℓ) := by
  exact S.leftMiss_le_splitConsistencyDeficit_of_max
    ℓ hmiss hαLi0 hαLf0 hK hInter1 hFiber1

/--
Object-level right split absorption from averaged representative miss bounds.
-/
theorem rightMiss_le_nativeConsistencyDeficit_of_representativeSplit
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (S : M.ConsistencySplit)
    (ℓ : Labeling)
    {rightMiss C KRight : ℝ}
    (hmiss :
      rightMiss ≤
        C * (1 - S.rightInterConsistencyValue ℓ) +
          (2 * C + 1) * (1 - S.rightFiberConsistencyValue ℓ))
    (hαRi0 : 0 < S.αRi)
    (hαRf0 : 0 < S.αRf)
    (hK :
      max (C / S.αRi) ((2 * C + 1) / S.αRf) ≤ KRight)
    (hInter1 : S.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : S.rightFiberConsistencyValue ℓ ≤ 1) :
    rightMiss ≤ KRight * (1 - M.rightConsistencyValue ℓ) := by
  exact S.rightMiss_le_splitConsistencyDeficit_of_max
    ℓ hmiss hαRi0 hαRf0 hK hInter1 hFiber1

/--
Left-side representative aggregation plus split absorption in one step.

This is the surface expected by the concrete decoded-split route: per-vertex inter/fiber
representative data produces an averaged left singleton miss bound controlled by the native left
consistency deficit.
-/
theorem leftMiss_le_nativeConsistencyDeficit_of_representativeAggregation_withBase
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (m : Z → NNReal)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (rep : Z → QuotientObservationDualRepresentative dim r)
    (S : ∀ z : Z, RepresentativePairSampler (Obs z) (rep z))
    (B : ℝ) (hB0 : 0 ≤ B)
    {KLeft : ℝ} (fiberPairAgreement ξ ζ : Z → ℝ)
    (hξ : CompatibleEdgeMass.weightedValue m ξ ≤ 1 - Split.leftInterConsistencyValue ℓ)
    (hζ : CompatibleEdgeMass.weightedValue m ζ ≤ 1 - Split.leftFiberConsistencyValue ℓ)
    (hpairWeight : ∀ z : Z, (∑ e : (S z).Pair, ((S z).pairWeight e : ℝ)) = 1)
    (hobsWeight : ∀ z : Z, (∑ P : (Obs z).Patch, ((Obs z).weight P : ℝ)) = 1)
    (hmargL : ∀ z : Z,
      (S z).leftCoherenceMiss = (Obs z).representativeCoherenceMiss (rep z))
    (hmargR : ∀ z : Z,
      (S z).rightCoherenceMiss = (Obs z).representativeCoherenceMiss (rep z))
    (hfiber_le_coh : ∀ z : Z,
      fiberPairAgreement z ≤ (Obs z).representativeCoherenceMass (rep z))
    (hrobust : ∀ z : Z,
      1 - (ξ z + 2 * ζ z) ≤ (S z).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          (Obs z).representativeMissMass (rep z) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ z + 2 * ζ z))
    (hinter : ∀ z : Z, 1 - ξ z ≤ (S z).interPairAgreement)
    (hfiber : ∀ z : Z, 1 - ζ z ≤ fiberPairAgreement z)
    (hαLi0 : 0 < Split.αLi)
    (hαLf0 : 0 < Split.αLf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αLi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) / Split.αLf) ≤
          KLeft)
    (hInter1 : Split.leftInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤ KLeft * (1 - M.leftConsistencyValue ℓ) := by
  rcases
      weighted_vertexwiseRepresentativeSplitMiss_le_deficits_of_representativeAggregation_withBase
        m Obs rep S B hB0 fiberPairAgreement ξ ζ hξ hζ hpairWeight hobsWeight
        hmargL hmargR hfiber_le_coh hrobust hinter hfiber with
    ⟨label, hmiss⟩
  refine ⟨label, ?_⟩
  exact leftMiss_le_nativeConsistencyDeficit_of_representativeSplit
    Split ℓ hmiss hαLi0 hαLf0 hK hInter1 hFiber1

/--
Right-side representative aggregation plus split absorption in one step.
-/
theorem rightMiss_le_nativeConsistencyDeficit_of_representativeAggregation_withBase
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    {Labeling : Type*} {M : MixedGrassmannUG Labeling}
    (Split : M.ConsistencySplit) (ℓ : Labeling)
    (m : Z → NNReal)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (rep : Z → QuotientObservationDualRepresentative dim r)
    (S : ∀ z : Z, RepresentativePairSampler (Obs z) (rep z))
    (B : ℝ) (hB0 : 0 ≤ B)
    {KRight : ℝ} (fiberPairAgreement ξ ζ : Z → ℝ)
    (hξ : CompatibleEdgeMass.weightedValue m ξ ≤ 1 - Split.rightInterConsistencyValue ℓ)
    (hζ : CompatibleEdgeMass.weightedValue m ζ ≤ 1 - Split.rightFiberConsistencyValue ℓ)
    (hpairWeight : ∀ z : Z, (∑ e : (S z).Pair, ((S z).pairWeight e : ℝ)) = 1)
    (hobsWeight : ∀ z : Z, (∑ P : (Obs z).Patch, ((Obs z).weight P : ℝ)) = 1)
    (hmargL : ∀ z : Z,
      (S z).leftCoherenceMiss = (Obs z).representativeCoherenceMiss (rep z))
    (hmargR : ∀ z : Z,
      (S z).rightCoherenceMiss = (Obs z).representativeCoherenceMiss (rep z))
    (hfiber_le_coh : ∀ z : Z,
      fiberPairAgreement z ≤ (Obs z).representativeCoherenceMass (rep z))
    (hrobust : ∀ z : Z,
      1 - (ξ z + 2 * ζ z) ≤ (S z).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          (Obs z).representativeMissMass (rep z) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ z + 2 * ζ z))
    (hinter : ∀ z : Z, 1 - ξ z ≤ (S z).interPairAgreement)
    (hfiber : ∀ z : Z, 1 - ζ z ≤ fiberPairAgreement z)
    (hαRi0 : 0 < Split.αRi)
    (hαRf0 : 0 < Split.αRf)
    (hK :
      max
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / Split.αRi)
        ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) / Split.αRf) ≤
          KRight)
    (hInter1 : Split.rightInterConsistencyValue ℓ ≤ 1)
    (hFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤ KRight * (1 - M.rightConsistencyValue ℓ) := by
  rcases
      weighted_vertexwiseRepresentativeSplitMiss_le_deficits_of_representativeAggregation_withBase
        m Obs rep S B hB0 fiberPairAgreement ξ ζ hξ hζ hpairWeight hobsWeight
        hmargL hmargR hfiber_le_coh hrobust hinter hfiber with
    ⟨label, hmiss⟩
  refine ⟨label, ?_⟩
  exact rightMiss_le_nativeConsistencyDeficit_of_representativeSplit
    Split ℓ hmiss hαRi0 hαRf0 hK hInter1 hFiber1

end

end UniqueGames.ConstantRegime
