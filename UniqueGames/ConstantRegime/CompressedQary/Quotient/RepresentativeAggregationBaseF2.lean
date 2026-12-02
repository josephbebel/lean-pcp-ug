import UniqueGames.ConstantRegime.CompressedQary.Quotient.RepresentativeAggregationF2
import UniqueGames.ConstantRegime.GrassmannAgreement.RobustErrorWithBaseF2

/-!
# Weighted representative aggregation with a parameterized robust Grassmann budget

This file hooks the representative/plurality aggregation layer to the
base-parameterized robust Grassmann error budget.  The old aggregation theorem
remains available for the original `100 * 9^r` budget; these endpoints are the
versions needed once the planar decoder is instantiated with the current
concrete constant `14`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_quotientRepresentativeAggregationWithBase : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_quotientRepresentativeAggregationWithBase : NeZero 2 :=
  ⟨by decide⟩

/--
Weighted representative aggregation theorem with a parameterized robust Grassmann budget.

The robust Grassmann step is supplied as a representative-family decoder; this theorem proves the
many-to-one quotient aggregation loss
`ζ + robustGrassmannErrorF2WithBase B r (ξ + 2ζ)`.
-/
theorem robustVertexwiseQuotientListDecode_F2_weightedRepresentative_withBase
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r)
    (S : RepresentativePairSampler Obs rep)
    (B : ℝ)
    {fiberPairAgreement ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hfiber_le_coh : fiberPairAgreement ≤ Obs.representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          Obs.representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 dim,
      Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
        ζ + GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ) := by
  classical
  have hcoh : 1 - ζ ≤ Obs.representativeCoherenceMass rep :=
    le_trans hfiber hfiber_le_coh
  have hrepPair :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement :=
    S.representativePairAgreement_ge_of_interAgreement_and_coherence
      hpairWeight hobsWeight hmargL hmargR hinter hcoh
  rcases hrobust hrepPair with ⟨lam, hrepMiss⟩
  refine ⟨lam, ?_⟩
  have hcohMiss : Obs.representativeCoherenceMiss rep ≤ ζ :=
    Obs.representativeCoherenceMiss_le_of_mass_ge rep hobsWeight hcoh
  have hmissUnion :=
    Obs.missedMassBy_singleton_le_coherenceMiss_add_representativeMiss rep lam
  nlinarith

/-- Linearized form of the base-parameterized weighted representative aggregation bound. -/
theorem robustVertexwiseQuotientListDecode_F2_weightedRepresentative_linear_withBase
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r)
    (S : RepresentativePairSampler Obs rep)
    (B : ℝ)
    {fiberPairAgreement ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hfiber_le_coh : fiberPairAgreement ≤ Obs.representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          Obs.representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 dim,
      Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
        GrassmannAgreement.robustGrassmannConstantF2WithBase B r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) * ζ := by
  classical
  rcases robustVertexwiseQuotientListDecode_F2_weightedRepresentative_withBase
      Obs rep S B hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
      hinter hfiber with
    ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  calc
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim))
        ≤ ζ + GrassmannAgreement.robustGrassmannErrorF2WithBase B r
            (ξ + 2 * ζ) := hmiss
    _ = GrassmannAgreement.robustGrassmannConstantF2WithBase B r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) * ζ := by
        rw [GrassmannAgreement.robustGrassmannErrorF2WithBase_eq_const_mul]
        ring

/-- Nonlinear weighted representative aggregation specialized to the current planar constant `14`. -/
theorem robustVertexwiseQuotientListDecode_F2_weightedRepresentative_14
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r)
    (S : RepresentativePairSampler Obs rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hfiber_le_coh : fiberPairAgreement ≤ Obs.representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          Obs.representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 dim,
      Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
        ζ + GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r (ξ + 2 * ζ) := by
  exact robustVertexwiseQuotientListDecode_F2_weightedRepresentative_withBase
    Obs rep S 14 hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
    hinter hfiber

/-- Linear weighted representative aggregation specialized to the current planar constant `14`. -/
theorem robustVertexwiseQuotientListDecode_F2_weightedRepresentative_linear_14
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r)
    (S : RepresentativePairSampler Obs rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hfiber_le_coh : fiberPairAgreement ≤ Obs.representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          Obs.representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 dim,
      Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
        GrassmannAgreement.robustGrassmannConstantF2WithBase 14 r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14 r + 1) * ζ := by
  exact robustVertexwiseQuotientListDecode_F2_weightedRepresentative_linear_withBase
    Obs rep S 14 hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
    hinter hfiber

end

end UniqueGames.ConstantRegime
