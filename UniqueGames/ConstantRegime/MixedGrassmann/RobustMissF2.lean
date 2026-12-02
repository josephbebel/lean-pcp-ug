import UniqueGames.ConstantRegime.MixedGrassmann.WeightedF2

/-!
# Robust vertexwise miss bounds for the binary mixed-Grassmann route

This file packages the weighted robust Grassmann hit-mass output together with the
local-to-decoded consistency inequality.  The result is the exact value-deficit miss estimate
used by the final singleton projection theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Weighted robust hit-mass decoding plus the local consistency decoder gives a singleton labeling
whose weighted miss mass is controlled by the actual local consistency value deficit.
-/
theorem exists_weightedMissMass_le_valueDeficit_of_robustGrassmannHitMass
    {Z : Type*} [Fintype Z] {dim r : ℕ}
    (m : Z → NNReal)
    (hm : (∑ z : Z, (m z : ℝ)) = 1)
    (Obs : Z → QuotientObservationSystem 2 dim r)
    (hObsWeight :
      ∀ z : Z, (∑ patch : (Obs z).Patch, ((Obs z).weight patch : ℝ)) = 1)
    {τ consistencyValue : ℝ}
    (hτ1 : τ < 1)
    (hlocal :
      consistencyValue ≤ τ + (1 - τ) * weightedConsistencyValue m Obs)
    (hhit :
      ∀ z : Z,
        ∃ label : AffineLabelSpace 2 dim,
          1 - GrassmannAgreement.robustGrassmannErrorF2 r
              (1 - (Obs z).consistencyValue) ≤
            (Obs z).hitMass ({label} : Finset (AffineLabelSpace 2 dim))) :
    ∃ label : Z → AffineLabelSpace 2 dim,
      weightedMissMass m Obs label ≤
        (GrassmannAgreement.robustGrassmannConstantF2 r / (1 - τ)) *
          (1 - consistencyValue) := by
  rcases weighted_vertexwiseQuotientDecode_F2_of_robustGrassmannHitMass
      m hm Obs hObsWeight hhit with
    ⟨label, hmiss⟩
  refine ⟨label, ?_⟩
  have hCr0 : 0 ≤ GrassmannAgreement.robustGrassmannConstantF2 r := by
    unfold GrassmannAgreement.robustGrassmannConstantF2
    positivity
  exact weightedMissMass_le_K_mul_valueDeficit
    (τ := τ)
    (Cr := GrassmannAgreement.robustGrassmannConstantF2 r)
    (consistencyValue := consistencyValue)
    (decodedConsistencyMass := weightedConsistencyValue m Obs)
    (missMass := weightedMissMass m Obs label)
    hτ1 hCr0 hmiss hlocal

end

end UniqueGames.ConstantRegime
