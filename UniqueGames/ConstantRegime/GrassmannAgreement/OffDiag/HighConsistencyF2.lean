import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.HighConsistency
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.DecompositionF2

/-!
# High-consistency descent to the explicit off-diagonal sampler

The diagonal/off-diagonal counting theorem shows that high pair agreement forces high consistency
for the conditional off-diagonal hyperplane sampler in one Grassmann descent step.
This consistency event differs from the
`grassmannAdjacentPairGood` predicate, which also requires the two lower faces to be restrictions
of the sampled upper-patch label.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

/--
Binary one-step high-consistency descent with the exact off-diagonal sampler as the lower
agreement object.
-/
theorem pairAgreement_descend_high_crude_F2_of_offDiagSamplerConsistency
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), DecidableEq (GrassmannFunctional F2 V S)]
    (S₀ : GrassmannSubspace F2 V (k - 1)) (W₀ : GrassmannSubspace F2 V k)
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace F2 V (r := k - 1) (k := k) f
          (grassmannPlurality F2 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent F2 V (r := k - 1) (k := k)
          (grassmannPlurality F2 V f) W S T)]
    {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := k - 1) f) :
    1 - 3 * ε ≤
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannFaceConsistent F2 V (r := k - 1) (k := k)
            (grassmannPlurality F2 V f) s.patch s.faces.left s.faces.right then
          (1 : ℝ)
        else 0) := by
  classical
  have : Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W⟩
    rcases offDiagFaces_nonempty_F2 (V := V) hk W with ⟨faces⟩
    exact ⟨⟨W, faces⟩⟩
  let lowerPairAgreement : ℝ :=
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if grassmannFaceConsistent F2 V (r := k - 1) (k := k)
          (grassmannPlurality F2 V f) s.patch s.faces.left s.faces.right then
        (1 : ℝ)
      else 0)
  have hlower_nonneg : 0 ≤ lowerPairAgreement := by
    dsimp [lowerPairAgreement]
    exact finiteAvg_indicator_nonneg
      (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        grassmannFaceConsistent F2 V (r := k - 1) (k := k)
          (grassmannPlurality F2 V f) s.patch s.faces.left s.faces.right)
  have hdecomp :
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k)
                (grassmannPlurality F2 V f) W S T then
              (1 : ℝ)
            else 0))) ≤
        grassmannDiagonalMass 2 k + (1 - grassmannDiagonalMass 2 k) *
          lowerPairAgreement := by
    dsimp [lowerPairAgreement]
    exact grassmann_faceConsistencyMass_le_diagonalMass_add_offDiagSampler_F2
      (V := V) (k := k) hk (grassmannPlurality F2 V f)
  simpa [lowerPairAgreement] using
    pairAgreement_descend_high_crude_F2_of_finiteDimensional_geometry
      V (r := k - 1) (k := k)
      (Nat.sub_le k 1) hk S₀ W₀ f hε0 hlower_nonneg hpair hdecomp

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
