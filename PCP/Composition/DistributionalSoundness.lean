import Probability.Events.Basic

/-!
# Distributional soundness of PCPs and PCP decoders

This file formalizes, for finite verifiers, the notion of distributional soundness of
Dinur–Harsha–Kindler (DHK), *Polynomially Low Error PCPs with polyloglog n Queries via Modular
Composition*, for PCPs (`ProjectionPCP.DistributionalSoundness`) and for PCP decoders
(`ProjectionDPCP.DistributionalSoundness`), and the DHK proposition that distributional
soundness implies ordinary soundness with the same error
(`ProjectionPCP.ordinarySoundness_of_distributionalSoundness`).  The verifier model keeps only
the random local view, the acceptance predicate, and the notion of a globally valid proof,
which are the data the argument uses.  It also records the final union bound in the proof of
DHK Lemma 4.2 (`composedDistributionalSoundness_eventBound`).
-/

namespace PCP
open Probability

noncomputable section

/--
A finite projection-PCP verifier, as used in the DHK distributional-soundness
argument.  `Rand` is the finite random-string space; `localView φ π R` is the
query-local view of proof `π` on statement `φ` and randomness `R`; `accepts φ view` is the
verifier's decision on a local view; and `validProof φ π` says that `π` is a globally valid
proof of `φ`.
-/
structure ProjectionPCP
    (Stmt Proof Rand LocalView : Type*) [Fintype Rand] where
  localView : Stmt → Proof → Rand → LocalView
  accepts : Stmt → LocalView → Prop
  validProof : Stmt → Proof → Prop

namespace ProjectionPCP

variable {Stmt Proof Rand LocalView : Type*} [Fintype Rand]
variable (V : ProjectionPCP Stmt Proof Rand LocalView)

/-- Acceptance event for a fixed statement/proof pair. -/
def acceptanceEvent (φ : Stmt) (π : Proof) (R : Rand) : Prop :=
  V.accepts φ (V.localView φ π R)

/-- Acceptance probability of a fixed statement/proof pair. -/
def acceptanceProb (φ : Stmt) (π : Proof) : ℝ :=
  eventProb fun R : Rand => V.acceptanceEvent φ π R

/-- The statement `φ` has a globally valid proof. -/
def HasValidProof (φ : Stmt) : Prop :=
  ∃ π : Proof, V.validProof φ π

/-- Ordinary PCP soundness with error `δ`: on a statement without a valid proof, every proof is
accepted with probability at most `δ`. -/
def OrdinarySoundness (δ : ℝ) : Prop :=
  ∀ φ : Stmt, ¬ V.HasValidProof φ → ∀ π : Proof, V.acceptanceProb φ π ≤ δ

/--
An idealized explanation for the local views of a purported proof, as in the DHK definition
of distributional soundness: each random string is assigned either `⊥` (`none`) or a
globally valid proof.
-/
structure DistributionalExplanation (φ : Stmt) (π : Proof) where
  ideal : Rand → Option Proof
  ideal_valid :
    ∀ R πIdeal, ideal R = some πIdeal → V.validProof φ πIdeal

namespace DistributionalExplanation

variable {V}

/--
At randomness `R`, the ideal explanation succeeds if the real local view is
rejecting or agrees with the local view of the ideal proof selected at `R`.
This is the event `V^Π(Φ;R) = ⊥ or Π|_q = Π̃(R)|_q` of the DHK definition of distributional
soundness.
-/
def explainsOrRejects {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π) (R : Rand) : Prop :=
  ¬ V.acceptanceEvent φ π R ∨
    ∃ πIdeal : Proof,
      E.ideal R = some πIdeal ∧
        V.localView φ π R = V.localView φ πIdeal R

end DistributionalExplanation

/--
Distributional soundness with error `δ` (DHK), finite form.  Every purported proof has an
idealized explanation by random valid proofs or `⊥` whose unexplained accepting probability
is at most `δ`.
-/
def DistributionalSoundness (δ : ℝ) : Prop :=
  ∀ (φ : Stmt) (π : Proof),
    ∃ E : V.DistributionalExplanation φ π,
      eventProb (fun R : Rand => ¬ E.explainsOrRejects R) ≤ δ

/--
If a statement has no valid proof, every accepted random string is unexplained
by any idealized explanation.
-/
theorem acceptanceEvent_subset_unexplained_of_no_valid
    {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π)
    (hno : ¬ V.HasValidProof φ) :
    ∀ R : Rand,
      V.acceptanceEvent φ π R → ¬ E.explainsOrRejects R := by
  intro R hacc hexpl
  rcases hexpl with hreject | ⟨πIdeal, hideal, _hview⟩
  · exact hreject hacc
  · exact hno ⟨πIdeal, E.ideal_valid R πIdeal hideal⟩

/--
For an unsatisfied statement, the real acceptance probability is bounded by
the unexplained-acceptance probability of any ideal explanation.
-/
theorem acceptanceProb_le_unexplainedProb_of_no_valid
    {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π)
    (hno : ¬ V.HasValidProof φ) :
    V.acceptanceProb φ π ≤
      eventProb (fun R : Rand => ¬ E.explainsOrRejects R) := by
  unfold acceptanceProb
  exact eventProb_mono
    (V.acceptanceEvent_subset_unexplained_of_no_valid E hno)

/--
The DHK proposition, finite verifier form: distributional soundness implies
ordinary soundness with the same error parameter.
-/
theorem ordinarySoundness_of_distributionalSoundness
    {δ : ℝ} (hδ : V.DistributionalSoundness δ) :
    V.OrdinarySoundness δ := by
  intro φ hno π
  rcases hδ φ π with ⟨E, hE⟩
  exact (V.acceptanceProb_le_unexplainedProb_of_no_valid E hno).trans hE

/--
Contrapositive form of `ordinarySoundness_of_distributionalSoundness`: if some proof is
accepted with probability larger than the distributional soundness error, then the
statement has a globally valid proof.
-/
theorem exists_validProof_of_acceptanceProb_gt
    {δ : ℝ} (hδ : V.DistributionalSoundness δ)
    {φ : Stmt} {π : Proof}
    (hacc : δ < V.acceptanceProb φ π) :
    V.HasValidProof φ := by
  by_contra hno
  have hsound := V.ordinarySoundness_of_distributionalSoundness hδ φ hno π
  nlinarith

end ProjectionPCP

/--
A finite projection PCP decoder (dPCP), for the DHK definition of distributional soundness of
decoders.  Compared with `ProjectionPCP`, the local view also depends on a decoding index `j`.
-/
structure ProjectionDPCP
    (Stmt Proof Rand Index LocalView : Type*) [Fintype Rand] where
  localView : Stmt → Proof → Rand → Index → LocalView
  accepts : Stmt → LocalView → Prop
  validProof : Stmt → Proof → Prop

namespace ProjectionDPCP

variable {Stmt Proof Rand Index LocalView : Type*} [Fintype Rand]
variable (D : ProjectionDPCP Stmt Proof Rand Index LocalView)

/-- Acceptance event of a dPCP at a fixed decoding index. -/
def acceptanceEvent (φ : Stmt) (π : Proof) (R : Rand) (j : Index) : Prop :=
  D.accepts φ (D.localView φ π R j)

/--
An idealized dPCP explanation.  As in the DHK definition, the ideal proof
depends on the random string but not on the decoding index, while the soundness estimate must
hold for every decoding index.
-/
structure DistributionalExplanation (φ : Stmt) (π : Proof) where
  ideal : Rand → Option Proof
  ideal_valid :
    ∀ R πIdeal, ideal R = some πIdeal → D.validProof φ πIdeal

namespace DistributionalExplanation

variable {D}

/-- The dPCP local view is explained or rejects at random string `R` and index `j`. -/
def explainsOrRejects {φ : Stmt} {π : Proof}
    (E : D.DistributionalExplanation φ π) (R : Rand) (j : Index) : Prop :=
  ¬ D.acceptanceEvent φ π R j ∨
    ∃ πIdeal : Proof,
      E.ideal R = some πIdeal ∧
        D.localView φ π R j = D.localView φ πIdeal R j

end DistributionalExplanation

/--
Distributional soundness of a dPCP with error `δ` (DHK), finite form.  For every purported
proof, one idealized explanation by random valid proofs or `⊥` works simultaneously for every
decoding index, with error at most `δ` for each fixed index.
-/
def DistributionalSoundness (δ : ℝ) : Prop :=
  ∀ (φ : Stmt) (π : Proof),
    ∃ E : D.DistributionalExplanation φ π,
      ∀ j : Index,
        eventProb (fun R : Rand => ¬ E.explainsOrRejects R j) ≤ δ

/-- Fixing the decoding index turns a dPCP into an ordinary PCP verifier. -/
def toProjectionPCPAtIndex (j : Index) :
    ProjectionPCP Stmt Proof Rand LocalView where
  localView := fun φ π R => D.localView φ π R j
  accepts := D.accepts
  validProof := D.validProof

/--
Fixing any decoding index of a distributionally sound dPCP gives a distributionally sound PCP
with the same error.
-/
theorem toProjectionPCPAtIndex_distributionalSoundness
    {δ : ℝ} (hδ : D.DistributionalSoundness δ) (j : Index) :
    (D.toProjectionPCPAtIndex j).DistributionalSoundness δ := by
  intro φ π
  rcases hδ φ π with ⟨E, hE⟩
  let Epcp :
      (D.toProjectionPCPAtIndex j).DistributionalExplanation φ π :=
    { ideal := E.ideal
      ideal_valid := E.ideal_valid }
  refine ⟨Epcp, ?_⟩
  simpa [Epcp, toProjectionPCPAtIndex,
    ProjectionPCP.DistributionalExplanation.explainsOrRejects,
    ProjectionPCP.acceptanceEvent,
    DistributionalExplanation.explainsOrRejects,
    acceptanceEvent] using hE j

/--
A dPCP with distributional soundness error `δ` has ordinary soundness error `δ` at every fixed
decoding index.
-/
theorem toProjectionPCPAtIndex_ordinarySoundness
    {δ : ℝ} (hδ : D.DistributionalSoundness δ) (j : Index) :
    (D.toProjectionPCPAtIndex j).OrdinarySoundness δ :=
  (D.toProjectionPCPAtIndex j).ordinarySoundness_of_distributionalSoundness
    (D.toProjectionPCPAtIndex_distributionalSoundness hδ j)

end ProjectionDPCP

/--
The final union bound in the proof of DHK Lemma 4.2.  If the bad event is contained in the
union of outer-soundness failure, inner-soundness failure, and encoding-agreement failure,
its probability is at most the sum of the three corresponding errors.
-/
theorem composedDistributionalSoundness_eventBound
    {Ω : Type*} [Fintype Ω]
    {Bad outerFail innerFail agreementFail : Ω → Prop}
    {δOuter δInner η : ℝ}
    (hBad :
      ∀ ω, Bad ω → outerFail ω ∨ innerFail ω ∨ agreementFail ω)
    (hOuter : eventProb outerFail ≤ δOuter)
    (hInner : eventProb innerFail ≤ δInner)
    (hAgreement : eventProb agreementFail ≤ η) :
    eventProb Bad ≤ δOuter + δInner + η := by
  exact eventProb_union3_le_of_bounds hBad hOuter hInner hAgreement

end

end PCP
