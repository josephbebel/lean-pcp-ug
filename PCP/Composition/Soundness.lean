import Probability.Events.RandomFunction
import PCP.Composition.DistributionalSoundness
import Codes.ListDecoding.LocalDecoding

/-!
# Soundness of composition (DHK Lemma 4.2)

This file proves the finite logical core of Lemma 4.2 of Dinur–Harsha–Kindler (DHK),
"Polynomially Low Error PCPs with polyloglog n Queries via Modular Composition": once the
unexplained accepting event of the composed decoder is partitioned into the failure of the
outer distributional soundness, the failure of the inner distributional soundness, and the
failure of encoding agreement, the composed decoder has soundness error at most the sum of
the three errors. Generic table marginals and product probability bounds come from the
probability modules.
-/

namespace PCP
open Codes Probability

noncomputable section


/--
DHK Lemma 4.2, condition 2: over the composed randomness, the probability of a
consistency-check (decoding) failure is at most `τ + 4μ/τ²`, the local-decoding error of an
inner code with agreement at most `μ`. For fixed outer and inner randomness this is DHK
Claim 2.3; the two outer random choices are then restored by finite Fubini.
-/
theorem eventProb_composition_decodeFailure_le_codeAgreement
    {OuterRand InnerRand InnerIndex Message Symbol : Type*}
    [Fintype OuterRand] [Fintype InnerRand] [Fintype InnerIndex]
    [Fintype Message] [Nonempty OuterRand] [Nonempty InnerRand]
    (E : Message → InnerIndex → Symbol)
    (received : OuterRand → InnerIndex → Symbol)
    (idealInnerWord : OuterRand → InnerRand → Message)
    (τ μ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hdist : Agreement.CodeAgreementAtMost E μ) :
    eventProb
        (fun ω : OuterRand × (InnerRand × InnerIndex) =>
          Agreement.DecodeFailureAgainst E (received ω.1) τ
            (idealInnerWord ω.1 ω.2.1) ω.2.2)
      ≤ τ + 4 * μ / τ ^ 2 := by
  apply eventProb_prod_rightAssoc_le_of_last_fiber_bound
  intro ROuter RInner
  exact Agreement.decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_paper
    E (received ROuter) τ μ (idealInnerWord ROuter RInner)
      hτ0 hτ1 hμ0 hμsmall hdist

/-- The outer-bad event in the proof of DHK Lemma 4.2: the view is accepted and conditions 2
and 3 hold, but condition 1 fails. -/
def compositionOuterConditionFailure {Ω : Type*}
    (accept cond1 cond2 cond3 : Ω → Prop) (ω : Ω) : Prop :=
  accept ω ∧ cond3 ω ∧ cond2 ω ∧ ¬ cond1 ω

/-- The inner-bad event in the proof of DHK Lemma 4.2: the view is accepted and condition 3
fails. -/
def compositionInnerConditionFailure {Ω : Type*}
    (accept cond3 : Ω → Prop) (ω : Ω) : Prop :=
  accept ω ∧ ¬ cond3 ω

/-- The agreement-bad event in the proof of DHK Lemma 4.2: the view is accepted and condition
3 holds, but condition 2 fails. -/
def compositionAgreementConditionFailure {Ω : Type*}
    (accept cond2 cond3 : Ω → Prop) (ω : Ω) : Prop :=
  accept ω ∧ cond3 ω ∧ ¬ cond2 ω

/--
Finite form of the three-condition partition in the last paragraph of the proof of DHK
Lemma 4.2. If an accepting local view does not satisfy all three conditions, then the
highest failed condition places it in exactly one of the outer, inner, or agreement bad
events.
-/
theorem eventProb_composition_condition_partition_le
    {Ω : Type*} [Fintype Ω]
    {accept cond1 cond2 cond3 : Ω → Prop}
    {δOuter δInner η : ℝ}
    (hOuter :
      eventProb (compositionOuterConditionFailure accept cond1 cond2 cond3) ≤ δOuter)
    (hInner :
      eventProb (compositionInnerConditionFailure accept cond3) ≤ δInner)
    (hAgreement :
      eventProb (compositionAgreementConditionFailure accept cond2 cond3) ≤ η) :
    eventProb (fun ω : Ω => accept ω ∧ ¬ (cond1 ω ∧ cond2 ω ∧ cond3 ω))
      ≤ δOuter + δInner + η := by
  exact eventProb_union3_le_of_bounds
    (Bad := fun ω : Ω => accept ω ∧ ¬ (cond1 ω ∧ cond2 ω ∧ cond3 ω))
    (A := compositionOuterConditionFailure accept cond1 cond2 cond3)
    (B := compositionInnerConditionFailure accept cond3)
    (C := compositionAgreementConditionFailure accept cond2 cond3)
    (δA := δOuter) (δB := δInner) (δC := η)
    (by
      intro ω hbad
      rcases hbad with ⟨haccept, hnot_all⟩
      by_cases h3 : cond3 ω
      · by_cases h2 : cond2 ω
        · have h1not : ¬ cond1 ω := by
            intro h1
            exact hnot_all ⟨h1, h2, h3⟩
          exact Or.inl ⟨haccept, h3, h2, h1not⟩
        · exact Or.inr (Or.inr ⟨haccept, h3, h2⟩)
      · exact Or.inr (Or.inl ⟨haccept, h3⟩))
    hOuter hInner hAgreement

/--
Product-randomness version of the final probability estimate in the proof of DHK Lemma 4.2.
For composed randomness `(R_outer, (R_inner, j_inner))`, it is enough to bound the outer-failure
event on first fibers, the inner-failure event on middle fibers, and the agreement-failure
event on last fibers.
-/
theorem eventProb_composition_condition_partition_rightAssoc_le_of_fiber_bounds
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    {accept cond1 cond2 cond3 : A × (B × C) → Prop}
    {δOuter δInner η : ℝ}
    (hOuter :
      ∀ (b : B) (c : C),
        eventProb
          (fun a : A =>
            compositionOuterConditionFailure accept cond1 cond2 cond3 (a, (b, c))) ≤ δOuter)
    (hInner :
      ∀ (a : A) (c : C),
        eventProb
          (fun b : B =>
            compositionInnerConditionFailure accept cond3 (a, (b, c))) ≤ δInner)
    (hAgreement :
      ∀ (a : A) (b : B),
        eventProb
          (fun c : C =>
            compositionAgreementConditionFailure accept cond2 cond3 (a, (b, c))) ≤ η) :
    eventProb
      (fun ω : A × (B × C) => accept ω ∧ ¬ (cond1 ω ∧ cond2 ω ∧ cond3 ω))
        ≤ δOuter + δInner + η := by
  apply eventProb_composition_condition_partition_le
  · exact eventProb_prod_rightAssoc_le_of_first_fiber_bound
      (fun ω : A × (B × C) =>
        compositionOuterConditionFailure accept cond1 cond2 cond3 ω) hOuter
  · exact eventProb_prod_rightAssoc_le_of_middle_fiber_bound
      (fun ω : A × (B × C) =>
        compositionInnerConditionFailure accept cond3 ω) hInner
  · exact eventProb_prod_rightAssoc_le_of_last_fiber_bound
      (fun ω : A × (B × C) =>
        compositionAgreementConditionFailure accept cond2 cond3 ω) hAgreement

/--
Finite form of DHK Lemma 4.2 for the paper's randomness. The outer and inner
distributional-soundness failures are bounded fiberwise as in the paper, while the
condition-2 consistency failure is bounded from the distance and the local agreement decoder
of the inner encoding (`eventProb_composition_decodeFailure_le_codeAgreement`) rather than
taken as a probability hypothesis.
-/
theorem eventProb_composition_condition_partition_rightAssoc_le_of_codeAgreement
    {OuterRand InnerRand InnerIndex Message Symbol : Type*}
    [Fintype OuterRand] [Fintype InnerRand] [Fintype InnerIndex]
    [Fintype Message] [Nonempty OuterRand] [Nonempty InnerRand]
    [Nonempty InnerIndex]
    {accept cond1 cond2 cond3 : OuterRand × (InnerRand × InnerIndex) → Prop}
    (E : Message → InnerIndex → Symbol)
    (received : OuterRand → InnerIndex → Symbol)
    (idealInnerWord : OuterRand → InnerRand → Message)
    (τ μ δOuter δInner : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hdist : Agreement.CodeAgreementAtMost E μ)
    (hOuter :
      ∀ (RInner : InnerRand) (jInner : InnerIndex),
        eventProb
          (fun ROuter : OuterRand =>
            compositionOuterConditionFailure accept cond1 cond2 cond3
              (ROuter, (RInner, jInner))) ≤ δOuter)
    (hInner :
      ∀ (ROuter : OuterRand) (jInner : InnerIndex),
        eventProb
          (fun RInner : InnerRand =>
            compositionInnerConditionFailure accept cond3
              (ROuter, (RInner, jInner))) ≤ δInner)
    (hAgreementFailure :
      ∀ ω : OuterRand × (InnerRand × InnerIndex),
        compositionAgreementConditionFailure accept cond2 cond3 ω →
          Agreement.DecodeFailureAgainst E (received ω.1) τ
            (idealInnerWord ω.1 ω.2.1) ω.2.2) :
    eventProb
        (fun ω : OuterRand × (InnerRand × InnerIndex) =>
          accept ω ∧ ¬ (cond1 ω ∧ cond2 ω ∧ cond3 ω))
      ≤ δOuter + δInner + (τ + 4 * μ / τ ^ 2) := by
  apply eventProb_composition_condition_partition_le
  · exact eventProb_prod_rightAssoc_le_of_first_fiber_bound
      (fun ω : OuterRand × (InnerRand × InnerIndex) =>
        compositionOuterConditionFailure accept cond1 cond2 cond3 ω) hOuter
  · exact eventProb_prod_rightAssoc_le_of_middle_fiber_bound
      (fun ω : OuterRand × (InnerRand × InnerIndex) =>
        compositionInnerConditionFailure accept cond3 ω) hInner
  · exact (eventProb_mono hAgreementFailure).trans
      (eventProb_composition_decodeFailure_le_codeAgreement
        E received idealInnerWord τ μ hτ0 hτ1 hμ0 hμsmall hdist)

/--
DHK Lemma 4.2, through the three-condition probability estimate.

The distributional soundness of the outer and inner decodable PCPs (dPCPs) supplies their
explanation families. Of composed acceptance only the two checks it performs are used: the
simulated inner verifier accepts, and its decoded-symbol readout equals the consistency
prover's symbol. The conclusion constructs the component explanations and proves the full
outer/inner/agreement bad-event bound for every fixed outer decoded index.
-/
theorem exists_composition_condition_explanations_eventBound
    {OuterStmt OuterProof OuterRand OuterIndex OuterLocalView : Type*}
    {InnerStmt InnerProof InnerRand InnerIndex InnerLocalView : Type*}
    {Message Symbol : Type*}
    [Fintype OuterRand] [Fintype InnerRand] [Fintype InnerIndex]
    [Fintype Message] [Nonempty OuterRand] [Nonempty InnerRand]
    [Nonempty InnerIndex] [Nonempty Message]
    (DOuter : ProjectionDPCP
      OuterStmt OuterProof OuterRand OuterIndex OuterLocalView)
    (DInner : ProjectionDPCP
      InnerStmt InnerProof InnerRand InnerIndex InnerLocalView)
    (outerStmt : OuterStmt)
    (outerProof : InnerIndex → OuterProof)
    (innerStmt : OuterRand → OuterIndex → InnerStmt)
    (innerProof : OuterRand → OuterIndex → InnerProof)
    (innerMessage : InnerStmt → InnerProof → Message)
    (innerDecodedSymbol : InnerLocalView → Symbol)
    (E : Message → InnerIndex → Symbol)
    (received : OuterRand → OuterIndex → InnerIndex → Symbol)
    (accept : OuterIndex → OuterRand × (InnerRand × InnerIndex) → Prop)
    (τ μ δOuter δInner : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hdist : Agreement.CodeAgreementAtMost E μ)
    (hOuterSound : DOuter.DistributionalSoundness δOuter)
    (hInnerSound : DInner.DistributionalSoundness δInner)
    (hInnerReadout :
      ∀ (φ : InnerStmt) (π : InnerProof),
        DInner.validProof φ π →
          ∀ (RInner : InnerRand) (jInner : InnerIndex),
            innerDecodedSymbol (DInner.localView φ π RInner jInner) =
              E (innerMessage φ π) jInner)
    (hAcceptInner :
      ∀ (jOuter : OuterIndex)
        (ω : OuterRand × (InnerRand × InnerIndex)),
        accept jOuter ω →
          DInner.acceptanceEvent
            (innerStmt ω.1 jOuter) (innerProof ω.1 jOuter)
            ω.2.1 ω.2.2)
    (hAcceptConsistency :
      ∀ (jOuter : OuterIndex)
        (ω : OuterRand × (InnerRand × InnerIndex)),
        accept jOuter ω →
          innerDecodedSymbol
              (DInner.localView
                (innerStmt ω.1 jOuter) (innerProof ω.1 jOuter)
                ω.2.1 ω.2.2) =
            received ω.1 jOuter ω.2.2) :
    ∃ (outerExplanation :
        (jInner : InnerIndex) →
          DOuter.DistributionalExplanation outerStmt (outerProof jInner))
      (innerExplanation :
        (ROuter : OuterRand) → (jOuter : OuterIndex) →
          DInner.DistributionalExplanation
            (innerStmt ROuter jOuter) (innerProof ROuter jOuter))
      (idealInnerWord : OuterRand → OuterIndex → InnerRand → Message),
      (∀ (ROuter : OuterRand) (jOuter : OuterIndex)
          (RInner : InnerRand) (πIdeal : InnerProof),
          (innerExplanation ROuter jOuter).ideal RInner = some πIdeal →
            idealInnerWord ROuter jOuter RInner =
              innerMessage (innerStmt ROuter jOuter) πIdeal) ∧
      ∀ jOuter : OuterIndex,
        eventProb
            (fun ω : OuterRand × (InnerRand × InnerIndex) =>
              accept jOuter ω ∧
                ¬ ((outerExplanation ω.2.2).explainsOrRejects
                      ω.1 jOuter ∧
                    Agreement.LocallyDecodesTo E (received ω.1 jOuter) τ
                      ω.2.2 (idealInnerWord ω.1 jOuter ω.2.1) ∧
                    (innerExplanation ω.1 jOuter).explainsOrRejects
                      ω.2.1 ω.2.2))
          ≤ δOuter + δInner + (τ + 4 * μ / τ ^ 2) := by
  classical
  have hOuterExists :
      ∀ jInner : InnerIndex,
        ∃ explanation :
            DOuter.DistributionalExplanation outerStmt (outerProof jInner),
          ∀ jOuter : OuterIndex,
            eventProb
                (fun ROuter : OuterRand =>
                  ¬ explanation.explainsOrRejects ROuter jOuter) ≤ δOuter := by
    intro jInner
    exact hOuterSound outerStmt (outerProof jInner)
  choose outerExplanation hOuterBound using hOuterExists
  have hInnerExists :
      ∀ (ROuter : OuterRand) (jOuter : OuterIndex),
        ∃ explanation :
            DInner.DistributionalExplanation
              (innerStmt ROuter jOuter) (innerProof ROuter jOuter),
          ∀ jInner : InnerIndex,
            eventProb
                (fun RInner : InnerRand =>
                  ¬ explanation.explainsOrRejects RInner jInner) ≤ δInner := by
    intro ROuter jOuter
    exact hInnerSound
      (innerStmt ROuter jOuter) (innerProof ROuter jOuter)
  choose innerExplanation hInnerBound using hInnerExists
  let idealInnerWord : OuterRand → OuterIndex → InnerRand → Message :=
    fun ROuter jOuter RInner =>
      ((innerExplanation ROuter jOuter).ideal RInner).map
          (innerMessage (innerStmt ROuter jOuter)) |>.getD Classical.ofNonempty
  have hIdealInnerWord :
      ∀ (ROuter : OuterRand) (jOuter : OuterIndex)
        (RInner : InnerRand) (πIdeal : InnerProof),
        (innerExplanation ROuter jOuter).ideal RInner = some πIdeal →
          idealInnerWord ROuter jOuter RInner =
            innerMessage (innerStmt ROuter jOuter) πIdeal := by
    intro ROuter jOuter RInner πIdeal hideal
    simp [idealInnerWord, hideal]
  refine ⟨outerExplanation, innerExplanation, idealInnerWord,
    hIdealInnerWord, ?_⟩
  intro jOuter
  let cond1 : OuterRand × (InnerRand × InnerIndex) → Prop :=
    fun ω => (outerExplanation ω.2.2).explainsOrRejects ω.1 jOuter
  let cond2 : OuterRand × (InnerRand × InnerIndex) → Prop :=
    fun ω => Agreement.LocallyDecodesTo E (received ω.1 jOuter) τ
      ω.2.2 (idealInnerWord ω.1 jOuter ω.2.1)
  let cond3 : OuterRand × (InnerRand × InnerIndex) → Prop :=
    fun ω => (innerExplanation ω.1 jOuter).explainsOrRejects ω.2.1 ω.2.2
  have hOuter :
      ∀ (RInner : InnerRand) (jInner : InnerIndex),
        eventProb
            (fun ROuter : OuterRand =>
              compositionOuterConditionFailure (accept jOuter) cond1 cond2 cond3
                (ROuter, (RInner, jInner))) ≤ δOuter := by
    intro RInner jInner
    exact (eventProb_mono (fun ROuter hfail => hfail.2.2.2)).trans
      (hOuterBound jInner jOuter)
  have hInner :
      ∀ (ROuter : OuterRand) (jInner : InnerIndex),
        eventProb
            (fun RInner : InnerRand =>
              compositionInnerConditionFailure (accept jOuter) cond3
                (ROuter, (RInner, jInner))) ≤ δInner := by
    intro ROuter jInner
    exact (eventProb_mono (fun RInner hfail => hfail.2)).trans
      (hInnerBound ROuter jOuter jInner)
  have hAgreementFailure :
      ∀ ω : OuterRand × (InnerRand × InnerIndex),
        compositionAgreementConditionFailure (accept jOuter) cond2 cond3 ω →
          Agreement.DecodeFailureAgainst E (received ω.1 jOuter) τ
            (idealInnerWord ω.1 jOuter ω.2.1) ω.2.2 := by
    intro ω hfail
    rcases hfail with ⟨haccept, hcond3, hcond2⟩
    have hinnerAccept := hAcceptInner jOuter ω haccept
    have hinnerIdeal :
        ∃ πIdeal : InnerProof,
          (innerExplanation ω.1 jOuter).ideal ω.2.1 = some πIdeal ∧
            DInner.localView
                (innerStmt ω.1 jOuter) (innerProof ω.1 jOuter)
                ω.2.1 ω.2.2 =
              DInner.localView
                (innerStmt ω.1 jOuter) πIdeal ω.2.1 ω.2.2 := by
      rcases hcond3 with hreject | hagree
      · exact False.elim (hreject hinnerAccept)
      · exact hagree
    rcases hinnerIdeal with ⟨πIdeal, hideal, hview⟩
    have hvalid : DInner.validProof (innerStmt ω.1 jOuter) πIdeal :=
      (innerExplanation ω.1 jOuter).ideal_valid ω.2.1 πIdeal hideal
    have hreadout := hInnerReadout
      (innerStmt ω.1 jOuter) πIdeal hvalid ω.2.1 ω.2.2
    have hconsistency := hAcceptConsistency jOuter ω haccept
    constructor
    · rw [hIdealInnerWord ω.1 jOuter ω.2.1 πIdeal hideal]
      calc
        E (innerMessage (innerStmt ω.1 jOuter) πIdeal) ω.2.2 =
            innerDecodedSymbol
              (DInner.localView
                (innerStmt ω.1 jOuter) πIdeal ω.2.1 ω.2.2) := hreadout.symm
        _ = innerDecodedSymbol
              (DInner.localView
                (innerStmt ω.1 jOuter) (innerProof ω.1 jOuter)
                ω.2.1 ω.2.2) := congrArg innerDecodedSymbol hview.symm
        _ = received ω.1 jOuter ω.2.2 := hconsistency
    · exact hcond2
  have hbound :=
    eventProb_composition_condition_partition_rightAssoc_le_of_codeAgreement
      (accept := accept jOuter) (cond1 := cond1) (cond2 := cond2) (cond3 := cond3)
      E (fun ROuter => received ROuter jOuter)
      (fun ROuter RInner => idealInnerWord ROuter jOuter RInner)
      τ μ δOuter δInner hτ0 hτ1 hμ0 hμsmall hdist
      hOuter hInner hAgreementFailure
  simpa [cond1, cond2, cond3] using hbound

namespace ProjectionDPCP

variable {Stmt Proof Rand Index LocalView : Type*} [Fintype Rand]
variable (D : ProjectionDPCP Stmt Proof Rand Index LocalView)

/--
A certificate for the conclusion of DHK Lemma 4.2.

For every statement and purported composed proof, it supplies the idealized proof
explanation together with, for every decoded index, three bad events whose probabilities
are bounded by `δOuter`, `δInner` and `η`. The field `unexplained_subset` states that every
unexplained accepting local view belongs to one of these three events, as in the final
paragraph of the paper's proof.
-/
structure CompositionSoundnessWitness (δOuter δInner η : ℝ) where
  explanation :
    ∀ (φ : Stmt) (π : Proof), D.DistributionalExplanation φ π
  outerFail :
    Stmt → Proof → Index → Rand → Prop
  innerFail :
    Stmt → Proof → Index → Rand → Prop
  agreementFail :
    Stmt → Proof → Index → Rand → Prop
  unexplained_subset :
    ∀ (φ : Stmt) (π : Proof) (j : Index) (R : Rand),
      ¬ (explanation φ π).explainsOrRejects R j →
        outerFail φ π j R ∨ innerFail φ π j R ∨ agreementFail φ π j R
  outer_bound :
    ∀ (φ : Stmt) (π : Proof) (j : Index),
      eventProb (outerFail φ π j) ≤ δOuter
  inner_bound :
    ∀ (φ : Stmt) (π : Proof) (j : Index),
      eventProb (innerFail φ π j) ≤ δInner
  agreement_bound :
    ∀ (φ : Stmt) (π : Proof) (j : Index),
      eventProb (agreementFail φ π j) ≤ η

/--
Finite form of DHK Lemma 4.2: a `CompositionSoundnessWitness` gives distributional soundness
error `δOuter + δInner + η`.
-/
theorem distributionalSoundness_of_compositionSoundnessWitness
    {δOuter δInner η : ℝ}
    (W : D.CompositionSoundnessWitness δOuter δInner η) :
    D.DistributionalSoundness (δOuter + δInner + η) := by
  intro φ π
  refine ⟨W.explanation φ π, ?_⟩
  intro j
  exact composedDistributionalSoundness_eventBound
    (Bad := fun R : Rand => ¬ (W.explanation φ π).explainsOrRejects R j)
    (outerFail := W.outerFail φ π j)
    (innerFail := W.innerFail φ π j)
    (agreementFail := W.agreementFail φ π j)
    (W.unexplained_subset φ π j)
    (W.outer_bound φ π j)
    (W.inner_bound φ π j)
    (W.agreement_bound φ π j)

end ProjectionDPCP

end

end PCP
