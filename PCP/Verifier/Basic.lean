import Probability.Events.Basic

/-!
# Finite PCP verifiers

A finite PCP verifier (`PCPVerifier`): an acceptance predicate on statement, proof and a uniformly
random string from a finite set, together with the notion of a valid proof. The file defines
acceptance probability, perfect completeness and soundness, which are the forms used by the
query-reduction and repetition theorems.
-/

namespace PCP
section

noncomputable section

/--
A finite PCP verifier: `accepts φ π R` says that on statement `φ` and random string `R` the
verifier accepts the proof `π`, and `validProof φ π` says that `π` is a valid proof of `φ`. The
random string is uniform on the finite type `Rand`.

This structure carries only ordinary soundness; distributional soundness of dPCPs is expressed by
`PCP.ProjectionDPCP`.
-/
structure PCPVerifier (Stmt Proof Rand : Type*) [Fintype Rand] where
  accepts : Stmt → Proof → Rand → Prop
  validProof : Stmt → Proof → Prop

namespace PCPVerifier
open Probability

variable {Stmt Proof Rand : Type*} [Fintype Rand]
variable (V : PCPVerifier Stmt Proof Rand)

/-- The probability, over a uniform random string, that the verifier accepts `π` on `φ`. -/
def acceptanceProb (φ : Stmt) (π : Proof) : ℝ :=
  eventProb fun R : Rand => V.accepts φ π R

/-- The statement `φ` has a valid proof. -/
def HasValidProof (φ : Stmt) : Prop :=
  ∃ π : Proof, V.validProof φ π

/-- Perfect completeness: every statement with a valid proof has a proof accepted on every
random string. -/
def CompletenessOne : Prop :=
  ∀ φ : Stmt, V.HasValidProof φ → ∃ π : Proof, ∀ R : Rand, V.accepts φ π R

/-- Soundness with error `ε`: on every statement with no valid proof, every proof is accepted
with probability at most `ε`. -/
def Soundness (ε : ℝ) : Prop :=
  ∀ φ : Stmt, ¬ V.HasValidProof φ → ∀ π : Proof, V.acceptanceProb φ π ≤ ε

/-- Pointwise form of ordinary soundness. -/
theorem acceptanceProb_le_of_soundness {ε : ℝ} (hV : V.Soundness ε)
    {φ : Stmt} (hno : ¬ V.HasValidProof φ) (π : Proof) :
    V.acceptanceProb φ π ≤ ε :=
  hV φ hno π

end PCPVerifier

end

end
end PCP
