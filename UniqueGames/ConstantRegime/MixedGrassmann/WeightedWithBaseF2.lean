import UniqueGames.ConstantRegime.MixedGrassmann.WeightedF2
import UniqueGames.ConstantRegime.GrassmannAgreement.RobustErrorWithBaseF2

/-!
# Weighted binary mixed-Grassmann soundness algebra with a planar base constant

This is the with-base companion to
`LongCodeVerifierCompressedQaryMixedGrassmannWeightedF2`.  It lets downstream mixed-sampler code
use the current concrete planar constant `14` without passing through the older fixed-base
`robustGrassmannErrorF2` budget.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Weighted vertexwise decoding in the direct form produced by a base-parameterized binary robust
Grassmann hit-mass theorem.
-/
theorem weighted_vertexwiseQuotientDecode_F2_of_robustGrassmannHitMassWithBase
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (hm : (∑ z : Z, (m z : ℝ)) = 1)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (B : ℝ)
    (hObsWeight :
      ∀ z : Z, (∑ P : (Obs z).Patch, ((Obs z).weight P : ℝ)) = 1)
    (hhit :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (1 - (Obs z).consistencyValue) ≤
            (Obs z).hitMass ({label} : Finset (AffineLabelSpace 2 dim))) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        GrassmannAgreement.robustGrassmannConstantF2WithBase B r *
          (1 - weightedConsistencyValue m Obs) := by
  classical
  apply weighted_vertexwiseQuotientDecode_F2 m hm Obs
  intro z
  rcases hhit z with ⟨label, hlabel_hit⟩
  refine ⟨label, ?_⟩
  have hmiss :=
    quotientObservation_missedMass_singleton_le_of_hitMass_ge
      (Obs z) label (hObsWeight z) hlabel_hit
  calc
    (Obs z).missedMassBy ({label} : Finset (AffineLabelSpace 2 dim))
        ≤ GrassmannAgreement.robustGrassmannErrorF2WithBase B r
            (1 - (Obs z).consistencyValue) := hmiss
    _ ≤ GrassmannAgreement.robustGrassmannConstantF2WithBase B r *
          (1 - (Obs z).consistencyValue) := by
        rw [GrassmannAgreement.robustGrassmannErrorF2WithBase_eq_const_mul]

/--
Weighted robust hit-mass decoding with a base-parameterized budget plus the local consistency
decoder gives a singleton labeling whose weighted miss mass is controlled by the actual local
consistency value deficit.
-/
theorem exists_weightedMissMass_le_valueDeficit_of_robustGrassmannHitMassWithBase
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (hm : (∑ z : Z, (m z : ℝ)) = 1)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (B : ℝ)
    (hObsWeight :
      ∀ z : Z, (∑ patch : (Obs z).Patch, ((Obs z).weight patch : ℝ)) = 1)
    {τ consistencyValue : ℝ}
    (hτ1 : τ < 1)
    (hB0 : 0 ≤ B)
    (hlocal :
      consistencyValue ≤ τ + (1 - τ) * weightedConsistencyValue m Obs)
    (hhit :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase B r
              (1 - (Obs z).consistencyValue) ≤
            (Obs z).hitMass ({label} : Finset (AffineLabelSpace 2 dim))) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        (GrassmannAgreement.robustGrassmannConstantF2WithBase B r / (1 - τ)) *
          (1 - consistencyValue) := by
  rcases weighted_vertexwiseQuotientDecode_F2_of_robustGrassmannHitMassWithBase
      m hm Obs B hObsWeight hhit with
    ⟨label, hmiss⟩
  refine ⟨label, ?_⟩
  have hCr0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2WithBase B r :=
    GrassmannAgreement.robustGrassmannConstantF2WithBase_nonneg hB0 r
  exact weightedMissMass_le_K_mul_valueDeficit
    (τ := τ)
    (Cr := GrassmannAgreement.robustGrassmannConstantF2WithBase B r)
    (consistencyValue := consistencyValue)
    (decodedConsistencyMass := weightedConsistencyValue m Obs)
    (missMass := weightedMissMass m Obs label)
    hτ1 hCr0 hmiss hlocal

end

end UniqueGames.ConstantRegime
