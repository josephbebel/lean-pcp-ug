import UniqueGames.ConstantRegime.DHKBridge.GoodCandidateDecodedOutput
import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListBinaryF2

/-!
# Binary quotient collision budget for good-candidate endpoint lists

This leaf preserves the valid finite collision theorem formerly housed beside the retired additive
per-instance producer.  The F2 quotient-kernel collision bound and the endpoint card bounds carried
by `GoodCandidateDecodedOutput` give the exact `NU * NV` list-collision charge.

The additive producer itself was retired after the sampled explanation interface was proved false.
-/

namespace UniqueGames.ConstantRegime
namespace GoodCandidateCollisionF2

open ConstantRegime.AffineProjectionQuotientEdge
open ConstantRegime.SupportedSemantics
open ConstantRegime.GoodCandidateDecodedOutput

noncomputable section

local instance instFactNatPrimeTwo_supportedAdditive : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedAdditive : NeZero 2 :=
  ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/--
The candidate-generated endpoint lists pay exactly the concrete binary quotient-patch list
collision budget.  This combines the F2 kernel collision theorem with the `NU * NV` pair union
bound, using the card bounds carried by the decoded output. -/
theorem goodCandidate_falseCollision_le_binaryBudget
    [Nonempty (QuotientPatch 2 G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    {εDHK : ℝ} {NU NV : ℕ}
    (out : ConstantRegime.GoodCandidateDecodedOutput G ιA hρ ℓ εDHK NU NV) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listFalseCollision (G := G) (r := r)
          (LUlist G out.Good (candLabU G out.Dec) (0 : G.LeftLabeling))
          (LVlist G out.Good (candLabV G out.Dec) (0 : G.RightLabeling))) ≤
      binaryQuotientListCollisionBudgetF2 r NU NV := by
  have hpair :=
    quotientPatchPairCollisionBound_of_kernelCollisionBound
      (quotientPatchKernelCollisionBoundF2 r)
  have hlist :=
    AffineProjectionQuotientEdge.listFalseCollision_mass_le_card_mul_pairCollision
      (G := G) (r := r) hpair
      (LUlist G out.Good (candLabU G out.Dec) (0 : G.LeftLabeling))
      (LVlist G out.Good (candLabV G out.Dec) (0 : G.RightLabeling))
      out.hLU out.hLV
  simpa [binaryQuotientListCollisionBudgetF2] using hlist

end

end GoodCandidateCollisionF2
end UniqueGames.ConstantRegime
