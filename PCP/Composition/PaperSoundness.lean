import PCP.Composition.DecoderAsPCP
import Probability.Events.Logic

/-!
# Distributional soundness as a lower bound on the explained event

`PCP.Composition.DistributionalSoundness` states distributional soundness in the sense of
Dinur–Harsha–Kindler (DHK), *Polynomially Low Error PCPs with polyloglog n Queries via Modular
Composition*, as an upper bound on the unexplained (bad) event.  The paper states the same
condition as a lower bound `Pr[explained] ≥ 1 - δ`.  This file proves that the two forms are
equivalent, for PCPs and dPCPs over nonempty random-string spaces, and the remark following the
definition: the acceptance probability exceeds the probability of explained acceptance by at
most `δ`.
-/

namespace PCP

noncomputable section

open scoped BigOperators

namespace ProjectionPCP
open Probability

variable {Stmt Proof Rand LocalView : Type*} [Fintype Rand]
variable (V : ProjectionPCP Stmt Proof Rand LocalView)

/--
The paper's form of distributional soundness for PCPs (DHK): every purported proof has an
idealized explanation that succeeds with probability at least `1 - δ`.
-/
def DistributionalSoundnessAtLeast (δ : ℝ) : Prop :=
  ∀ (φ : Stmt) (π : Proof),
    ∃ E : V.DistributionalExplanation φ π,
      1 - δ ≤ eventProb (fun R : Rand => E.explainsOrRejects R)

/-- The bad-event form of distributional soundness implies the lower-bound form. -/
theorem distributionalSoundnessAtLeast_of_distributionalSoundness
    [Nonempty Rand] {δ : ℝ} (hδ : V.DistributionalSoundness δ) :
    V.DistributionalSoundnessAtLeast δ := by
  intro φ π
  rcases hδ φ π with ⟨E, hE⟩
  refine ⟨E, ?_⟩
  let G : Rand → Prop := fun R => E.explainsOrRejects R
  change 1 - δ ≤ eventProb G
  have hcomp := eventProb_not_eq_one_sub G
  have hbad : eventProb (fun R : Rand => ¬ G R) ≤ δ := by
    simpa [G] using hE
  nlinarith

/-- The lower-bound form of distributional soundness implies the bad-event form. -/
theorem distributionalSoundness_of_distributionalSoundnessAtLeast
    [Nonempty Rand] {δ : ℝ} (hδ : V.DistributionalSoundnessAtLeast δ) :
    V.DistributionalSoundness δ := by
  intro φ π
  rcases hδ φ π with ⟨E, hE⟩
  let G : Rand → Prop := fun R => E.explainsOrRejects R
  refine ⟨E, ?_⟩
  change eventProb (fun R : Rand => ¬ G R) ≤ δ
  have hcomp := eventProb_not_eq_one_sub G
  have hgood : 1 - δ ≤ eventProb G := by
    simpa [G] using hE
  nlinarith

/-- The bad-event and lower-bound forms of PCP distributional soundness are equivalent. -/
theorem distributionalSoundness_iff_atLeast [Nonempty Rand] {δ : ℝ} :
    V.DistributionalSoundness δ ↔ V.DistributionalSoundnessAtLeast δ :=
  ⟨V.distributionalSoundnessAtLeast_of_distributionalSoundness,
    V.distributionalSoundness_of_distributionalSoundnessAtLeast⟩

namespace DistributionalExplanation

variable {V}

/--
The accepting local view is explained by the ideal proof selected at this
random string.
-/
def acceptsAndAgrees {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π) (R : Rand) : Prop :=
  V.acceptanceEvent φ π R ∧
    ∃ πIdeal : Proof,
      E.ideal R = some πIdeal ∧
        V.localView φ π R = V.localView φ πIdeal R

/-- Explained accepting views are accepting views. -/
theorem acceptsAndAgrees_subset_acceptance {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π) :
    ∀ R : Rand, E.acceptsAndAgrees R → V.acceptanceEvent φ π R := by
  intro R hR
  exact hR.1

/--
Every accepting view is either explained by agreement with the ideal proof, or
belongs to the unexplained bad event.
-/
theorem acceptance_subset_acceptsAndAgrees_or_unexplained {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π) :
    ∀ R : Rand,
      V.acceptanceEvent φ π R →
        E.acceptsAndAgrees R ∨ ¬ E.explainsOrRejects R := by
  intro R hacc
  by_cases hexpl : E.explainsOrRejects R
  · rcases hexpl with hrej | hagree
    · exact False.elim (hrej hacc)
    · exact Or.inl ⟨hacc, hagree⟩
  · exact Or.inr hexpl

end DistributionalExplanation

/-- The explained accepting probability is bounded by the acceptance probability. -/
theorem acceptsAndAgreesProb_le_acceptanceProb {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π) :
    eventProb (fun R : Rand => E.acceptsAndAgrees R) ≤ V.acceptanceProb φ π := by
  unfold acceptanceProb
  exact eventProb_mono (E.acceptsAndAgrees_subset_acceptance)

/-- Acceptance is covered by explained acceptance plus unexplained acceptance. -/
theorem acceptanceProb_le_acceptsAndAgreesProb_add_unexplainedProb
    {φ : Stmt} {π : Proof}
    (E : V.DistributionalExplanation φ π) :
    V.acceptanceProb φ π ≤
      eventProb (fun R : Rand => E.acceptsAndAgrees R) +
        eventProb (fun R : Rand => ¬ E.explainsOrRejects R) := by
  unfold acceptanceProb
  have hsubset := eventProb_mono (E.acceptance_subset_acceptsAndAgrees_or_unexplained)
  have hor := eventProb_or_le
    (fun R : Rand => E.acceptsAndAgrees R)
    (fun R : Rand => ¬ E.explainsOrRejects R)
  nlinarith

/--
The remark following the DHK definition of distributional soundness: if the unexplained event
has probability at most `δ`, acceptance has probability at most explained acceptance plus `δ`.
-/
theorem acceptanceProb_le_acceptsAndAgreesProb_add_of_unexplained_bound
    {φ : Stmt} {π : Proof} {δ : ℝ}
    (E : V.DistributionalExplanation φ π)
    (hE : eventProb (fun R : Rand => ¬ E.explainsOrRejects R) ≤ δ) :
    V.acceptanceProb φ π ≤
      eventProb (fun R : Rand => E.acceptsAndAgrees R) + δ := by
  have hmain := V.acceptanceProb_le_acceptsAndAgreesProb_add_unexplainedProb E
  nlinarith

end ProjectionPCP

namespace ProjectionDPCP
open Probability

variable {Stmt Proof Rand Index LocalView : Type*} [Fintype Rand]
variable (D : ProjectionDPCP Stmt Proof Rand Index LocalView)

/--
The paper's form of distributional soundness for dPCPs (DHK): one explanation works for every
decoded index, and for each fixed index it succeeds with probability at least `1 - δ`.
-/
def DistributionalSoundnessAtLeast (δ : ℝ) : Prop :=
  ∀ (φ : Stmt) (π : Proof),
    ∃ E : D.DistributionalExplanation φ π,
      ∀ j : Index, 1 - δ ≤ eventProb (fun R : Rand => E.explainsOrRejects R j)

/-- The bad-event form of dPCP distributional soundness implies the lower-bound form. -/
theorem distributionalSoundnessAtLeast_of_distributionalSoundness
    [Nonempty Rand] {δ : ℝ} (hδ : D.DistributionalSoundness δ) :
    D.DistributionalSoundnessAtLeast δ := by
  intro φ π
  rcases hδ φ π with ⟨E, hE⟩
  refine ⟨E, ?_⟩
  intro j
  let G : Rand → Prop := fun R => E.explainsOrRejects R j
  change 1 - δ ≤ eventProb G
  have hcomp := eventProb_not_eq_one_sub G
  have hbad : eventProb (fun R : Rand => ¬ G R) ≤ δ := by
    simpa [G] using hE j
  nlinarith

/-- The lower-bound form of dPCP distributional soundness implies the bad-event form. -/
theorem distributionalSoundness_of_distributionalSoundnessAtLeast
    [Nonempty Rand] {δ : ℝ} (hδ : D.DistributionalSoundnessAtLeast δ) :
    D.DistributionalSoundness δ := by
  intro φ π
  rcases hδ φ π with ⟨E, hE⟩
  refine ⟨E, ?_⟩
  intro j
  let G : Rand → Prop := fun R => E.explainsOrRejects R j
  change eventProb (fun R : Rand => ¬ G R) ≤ δ
  have hcomp := eventProb_not_eq_one_sub G
  have hgood : 1 - δ ≤ eventProb G := by
    simpa [G] using hE j
  nlinarith

/-- The bad-event and lower-bound forms of dPCP distributional soundness are equivalent. -/
theorem distributionalSoundness_iff_atLeast [Nonempty Rand] {δ : ℝ} :
    D.DistributionalSoundness δ ↔ D.DistributionalSoundnessAtLeast δ :=
  ⟨D.distributionalSoundnessAtLeast_of_distributionalSoundness,
    D.distributionalSoundness_of_distributionalSoundnessAtLeast⟩

namespace DistributionalExplanation

variable {D}

/--
The accepting dPCP local view at a fixed decoded index is explained by the
ideal proof selected at this random string.
-/
def acceptsAndAgrees {φ : Stmt} {π : Proof}
    (E : D.DistributionalExplanation φ π) (R : Rand) (j : Index) : Prop :=
  D.acceptanceEvent φ π R j ∧
    ∃ πIdeal : Proof,
      E.ideal R = some πIdeal ∧
        D.localView φ π R j = D.localView φ πIdeal R j

/-- Explained accepting dPCP views are accepting views. -/
theorem acceptsAndAgrees_subset_acceptance {φ : Stmt} {π : Proof}
    (E : D.DistributionalExplanation φ π) (j : Index) :
    ∀ R : Rand, E.acceptsAndAgrees R j → D.acceptanceEvent φ π R j := by
  intro R hR
  exact hR.1

/--
Every accepting dPCP view is either explained by agreement with the ideal
proof, or belongs to the unexplained bad event for that decoded index.
-/
theorem acceptance_subset_acceptsAndAgrees_or_unexplained {φ : Stmt} {π : Proof}
    (E : D.DistributionalExplanation φ π) (j : Index) :
    ∀ R : Rand,
      D.acceptanceEvent φ π R j →
        E.acceptsAndAgrees R j ∨ ¬ E.explainsOrRejects R j := by
  intro R hacc
  by_cases hexpl : E.explainsOrRejects R j
  · rcases hexpl with hrej | hagree
    · exact False.elim (hrej hacc)
    · exact Or.inl ⟨hacc, hagree⟩
  · exact Or.inr hexpl

end DistributionalExplanation

/-- The explained accepting probability is bounded by the dPCP acceptance probability. -/
theorem acceptsAndAgreesProb_le_acceptanceProb {φ : Stmt} {π : Proof}
    (E : D.DistributionalExplanation φ π) (j : Index) :
    eventProb (fun R : Rand => E.acceptsAndAgrees R j) ≤
      eventProb (fun R : Rand => D.acceptanceEvent φ π R j) := by
  exact eventProb_mono (E.acceptsAndAgrees_subset_acceptance j)

/-- Fixed-index dPCP acceptance is covered by explained plus unexplained acceptance. -/
theorem acceptanceProb_le_acceptsAndAgreesProb_add_unexplainedProb
    {φ : Stmt} {π : Proof}
    (E : D.DistributionalExplanation φ π) (j : Index) :
    eventProb (fun R : Rand => D.acceptanceEvent φ π R j) ≤
      eventProb (fun R : Rand => E.acceptsAndAgrees R j) +
        eventProb (fun R : Rand => ¬ E.explainsOrRejects R j) := by
  have hsubset := eventProb_mono (E.acceptance_subset_acceptsAndAgrees_or_unexplained j)
  have hor := eventProb_or_le
    (fun R : Rand => E.acceptsAndAgrees R j)
    (fun R : Rand => ¬ E.explainsOrRejects R j)
  nlinarith

/--
The dPCP form of the remark following the DHK definition: for every fixed decoded index, if the
unexplained event has probability at most `δ`, acceptance has probability at most explained
acceptance plus `δ`.
-/
theorem acceptanceProb_le_acceptsAndAgreesProb_add_of_unexplained_bound
    {φ : Stmt} {π : Proof} {δ : ℝ}
    (E : D.DistributionalExplanation φ π) (j : Index)
    (hE : eventProb (fun R : Rand => ¬ E.explainsOrRejects R j) ≤ δ) :
    eventProb (fun R : Rand => D.acceptanceEvent φ π R j) ≤
      eventProb (fun R : Rand => E.acceptsAndAgrees R j) + δ := by
  have hmain := D.acceptanceProb_le_acceptsAndAgreesProb_add_unexplainedProb E j
  nlinarith

end ProjectionDPCP

end

end PCP
