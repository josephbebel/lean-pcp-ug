import PCP.Composition.Soundness

/-!
# PCP decoders as ordinary PCPs

This file proves, for finite verifiers, the decoder case of the proposition of
Dinur–Harsha–Kindler (DHK), *Polynomially Low Error PCPs with polyloglog n Queries via Modular
Composition*, that distributional soundness yields PCPs: a decodable PCP with distributional
soundness becomes an ordinary PCP with the same distributional soundness error by sampling the
decoded index as part of the verifier randomness.
-/

namespace PCP

noncomputable section

namespace ProjectionDPCP
open Probability

variable {Stmt Proof Rand Index LocalView : Type*} [Fintype Rand] [Fintype Index]
variable (D : ProjectionDPCP Stmt Proof Rand Index LocalView)

/--
The ordinary PCP verifier obtained from a dPCP by making the decoded index part
of the random string.
-/
def toProjectionPCPWithRandomIndex :
    ProjectionPCP Stmt Proof (Index × Rand) LocalView where
  localView := fun φ π jR => D.localView φ π jR.2 jR.1
  accepts := D.accepts
  validProof := D.validProof

/--
Sampling the decoded index as part of the random string preserves the distributional
soundness error of a dPCP (the decoder case of the DHK proposition).
-/
theorem toProjectionPCPWithRandomIndex_distributionalSoundness
    [Nonempty Index]
    {δ : ℝ} (hδ : D.DistributionalSoundness δ) :
    (D.toProjectionPCPWithRandomIndex).DistributionalSoundness δ := by
  intro φ π
  rcases hδ φ π with ⟨E, hE⟩
  let Epcp :
      (D.toProjectionPCPWithRandomIndex).DistributionalExplanation φ π :=
    { ideal := fun jR => E.ideal jR.2
      ideal_valid := by
        intro jR πIdeal hideal
        exact E.ideal_valid jR.2 πIdeal hideal }
  refine ⟨Epcp, ?_⟩
  have hfiber :
      ∀ j : Index,
        eventProb
          (fun R : Rand =>
            ¬ ProjectionPCP.DistributionalExplanation.explainsOrRejects
              (V := D.toProjectionPCPWithRandomIndex) Epcp (j, R)) ≤ δ := by
    intro j
    simpa [Epcp, toProjectionPCPWithRandomIndex,
      ProjectionPCP.DistributionalExplanation.explainsOrRejects,
      ProjectionPCP.acceptanceEvent,
      DistributionalExplanation.explainsOrRejects,
      acceptanceEvent] using hE j
  exact eventProb_prod_le_of_right_fiber_bound
    (A := Index) (B := Rand)
    (E := fun jR : Index × Rand =>
      ¬ ProjectionPCP.DistributionalExplanation.explainsOrRejects
        (V := D.toProjectionPCPWithRandomIndex) Epcp jR)
    hfiber

/--
The sampled-index PCP of a dPCP with distributional soundness error `δ` has ordinary soundness
error `δ`.
-/
theorem toProjectionPCPWithRandomIndex_ordinarySoundness
    [Nonempty Index]
    {δ : ℝ} (hδ : D.DistributionalSoundness δ) :
  (D.toProjectionPCPWithRandomIndex).OrdinarySoundness δ :=
  (D.toProjectionPCPWithRandomIndex).ordinarySoundness_of_distributionalSoundness
    (toProjectionPCPWithRandomIndex_distributionalSoundness (D := D) hδ)

end ProjectionDPCP

end

end PCP
