import PCP.DHK.AlgebraicDecoder
import PCP.Composition.Soundness

/-!
# Distributional soundness of algebraic modular composition

This file proves the distributional-soundness lemma of the Composition Theorem of
Dinur–Harsha–Kindler (DHK), "Polynomially low error PCPs with polyloglog n queries via modular
composition" (Lemma 4.2 in the arXiv version), for algebraic PCP decoders: if the outer and
inner decoders have distributional soundness errors `δOuter` and `δInner`, the composed decoder
has error `δOuter + δInner + (τ + 4μ/τ²)`, where `μ` bounds the agreement of the inner
encoding (`modularCompose_distributionalSoundness`). The ideal composed proof is chosen once for
the full composed random string and therefore works simultaneously for every outer decoded
index.
-/

namespace PCP.DHK
open Codes Probability

noncomputable section

namespace Agreement
open Codes.Agreement

variable {Message Index Symbol : Type*}

/-- The paper's partial local decoder, totalized by an arbitrary default. -/
noncomputable def localDecodedMessage
    [Fintype Message] [Fintype Index] [Nonempty Message]
    (E : Message → Index → Symbol) (word : Index → Symbol)
    (τ : ℝ) (j : Index) : Message := by
  classical
  exact
    if h : ∃ message : Message, LocallyDecodesTo E word τ j message then
      Classical.choose h
    else
      Classical.ofNonempty

/-- If the word locally decodes to a message, `localDecodedMessage` selects that message. -/
theorem localDecodedMessage_eq_of_locallyDecodesTo
    [Fintype Message] [Fintype Index] [Nonempty Message]
    {E : Message → Index → Symbol} {word : Index → Symbol}
    {τ : ℝ} {j : Index} {message : Message}
    (h : LocallyDecodesTo E word τ j message) :
    localDecodedMessage E word τ j = message := by
  classical
  unfold localDecodedMessage
  split
  · rename_i hexists
    exact h.2.2 (Classical.choose hexists)
      (Classical.choose_spec hexists).1
      (Classical.choose_spec hexists).2.1
  · rename_i hnone
    exact False.elim (hnone ⟨message, h⟩)

end Agreement

namespace AlgebraicPCPDecoder

variable {Stmt Message Rand DecodedIndex MainQuery ProjectionIndex ProjectionQuery
  MainAnswer Symbol OutputIndex : Type*}

variable (D : AlgebraicPCPDecoder Stmt Message Rand DecodedIndex MainQuery
  ProjectionIndex ProjectionQuery MainAnswer Symbol OutputIndex)

/-- The algebraic decoder viewed as a finite projection decoder (`ProjectionDPCP`), whose local
view packs the statement, random string, decoded index and the decoder's local view. -/
def toProjectionDPCP
    (expected : Stmt → Message → DecodedIndex → OutputIndex → Symbol)
    [Fintype Rand] :
    ProjectionDPCP Stmt
      (AlgebraicPCPProof MainQuery ProjectionIndex ProjectionQuery MainAnswer Symbol)
      Rand DecodedIndex
      (Stmt × (Rand × (DecodedIndex ×
        AlgebraicPCPLocalView ProjectionIndex MainAnswer Symbol))) where
  localView := fun x π R j => (x, (R, (j, D.localView x π R j)))
  accepts := fun _ view =>
    D.Accepts view.1 view.2.1 view.2.2.1 view.2.2.2
  validProof := D.ValidProof expected

/-- Distributional soundness error `δ` for an algebraic PCP decoder, defined as distributional
soundness of `toProjectionDPCP`. -/
def DistributionalSoundness
    (expected : Stmt → Message → DecodedIndex → OutputIndex → Symbol)
    [Fintype Rand] (δ : ℝ) : Prop :=
  (D.toProjectionDPCP expected).DistributionalSoundness δ

/-- A message witnessing validity of the proof `π` (chosen classically), or an arbitrary message
if `π` is not valid. -/
noncomputable def decodedMessage [Nonempty Message]
    (expected : Stmt → Message → DecodedIndex → OutputIndex → Symbol)
    (x : Stmt)
    (π : AlgebraicPCPProof MainQuery ProjectionIndex ProjectionQuery MainAnswer Symbol) :
    Message := by
  classical
  exact
    if hvalid : D.ValidProof expected x π then
      Classical.choose hvalid
    else
      Classical.ofNonempty

/-- The selected message of a valid algebraic proof satisfies its complete output law. -/
theorem decodedMessage_spec [Nonempty Message]
    (expected : Stmt → Message → DecodedIndex → OutputIndex → Symbol)
    {x : Stmt}
    {π : AlgebraicPCPProof MainQuery ProjectionIndex ProjectionQuery MainAnswer Symbol}
    (hvalid : D.ValidProof expected x π) :
    D.validMessage x (D.decodedMessage expected x π) ∧
      ∀ (R : Rand) (j : DecodedIndex),
        D.evaluate x π R j = some (expected x (D.decodedMessage expected x π) j) := by
  simpa [decodedMessage, hvalid] using Classical.choose_spec hvalid

/-- Read one output coordinate from the packed local view used by `toProjectionDPCP`. -/
def packedOutput
    (o : OutputIndex)
    (view : Stmt × (Rand × (DecodedIndex ×
      AlgebraicPCPLocalView ProjectionIndex MainAnswer Symbol))) : Symbol :=
  D.output view.1 view.2.1 view.2.2.1 o view.2.2.2.main

/-- A valid packed local view has the output prescribed by its decoded message. -/
theorem packedOutput_eq_of_validProof [Nonempty Message] [Fintype Rand]
    (expected : Stmt → Message → DecodedIndex → OutputIndex → Symbol)
    {x : Stmt}
    {π : AlgebraicPCPProof MainQuery ProjectionIndex ProjectionQuery MainAnswer Symbol}
    (hvalid : (D.toProjectionDPCP expected).validProof x π)
    (R : Rand) (j : DecodedIndex) (o : OutputIndex) :
    D.packedOutput o ((D.toProjectionDPCP expected).localView x π R j) =
      expected x (D.decodedMessage expected x π) j o := by
  exact D.output_eq_of_evaluate_eq_some
    ((D.decodedMessage_spec expected hvalid).2 R j) o

end AlgebraicPCPDecoder

/-- The composed proof built from an outer proof and one inner proof for every pair
`(R_outer, j_outer)`: main queries and inner projections read the inner proofs, consistency
queries read the encoding `EInner` of the outer main answer, and outer projection queries read
the outer proof. -/
def modularComposeProof
    {OuterRand OuterIndex OuterMainQuery OuterProjection OuterProjectionQuery
      InnerMessage Symbol : Type*}
    {InnerMainQuery InnerProjection InnerProjectionQuery InnerMainAnswer : Type*}
    [Nonempty Symbol]
    (outerProof : AlgebraicPCPProof
      OuterMainQuery OuterProjection OuterProjectionQuery InnerMessage Symbol)
    (innerProof : OuterRand → OuterIndex → AlgebraicPCPProof
      InnerMainQuery InnerProjection InnerProjectionQuery InnerMainAnswer Symbol)
    (EInner : InnerMessage → InnerIndex → Symbol) :
    AlgebraicPCPProof
      (ModularMainQuery OuterRand OuterIndex InnerMainQuery)
      (ModularProjectionIndex InnerProjection OuterProjection)
      (ModularProjectionQuery OuterRand OuterIndex InnerProjectionQuery
        OuterMainQuery InnerIndex OuterProjectionQuery)
      InnerMainAnswer Symbol where
  main := fun query => (innerProof query.1 query.2.1).main query.2.2
  projection := fun i query =>
    match i, query with
    | Sum.inl iInner, Sum.inl innerQuery =>
        (innerProof innerQuery.1 innerQuery.2.1).projection iInner innerQuery.2.2
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl consistencyQuery) =>
        EInner (outerProof.main consistencyQuery.1) consistencyQuery.2
    | Sum.inr (Sum.inr iOuter), Sum.inr (Sum.inr outerQuery) =>
        outerProof.projection iOuter outerQuery
    | _, _ => Classical.ofNonempty

/--
The composed proof is valid when the outer proof is valid and every inner proof has the
complete output prescribed by the queried outer main answer. This is the proof-validity step in
the proof of DHK Lemma 4.2.
-/
theorem modularComposeProof_valid
    {OuterStmt OuterMessage OuterRand OuterIndex OuterMainQuery OuterProjection
      OuterProjectionQuery InnerMessage Symbol OuterOutput : Type*}
    {InnerStmt InnerRand InnerIndex InnerMainQuery InnerProjection
      InnerProjectionQuery InnerMainAnswer InnerOutput : Type*}
    [Nonempty Symbol]
    (outer : AlgebraicPCPDecoder
      OuterStmt OuterMessage OuterRand OuterIndex OuterMainQuery OuterProjection
      OuterProjectionQuery InnerMessage Symbol OuterOutput)
    (inner : AlgebraicPCPDecoder
      InnerStmt InnerMessage InnerRand InnerIndex InnerMainQuery InnerProjection
      InnerProjectionQuery InnerMainAnswer Symbol InnerOutput)
    (innerStmt : OuterStmt → OuterRand → OuterIndex → InnerStmt)
    (consistencySlot : InnerOutput)
    (outerProjectionSlot : OuterProjection → InnerOutput)
    (outerOutputSlot : OuterOutput → InnerOutput)
    (EInner : InnerMessage → InnerIndex → Symbol)
    (outerExpected : OuterStmt → OuterMessage → OuterIndex → OuterOutput → Symbol)
    (innerExpected : InnerStmt → InnerMessage → InnerIndex → InnerOutput → Symbol)
    (x : OuterStmt)
    (outerProof : AlgebraicPCPProof
      OuterMainQuery OuterProjection OuterProjectionQuery InnerMessage Symbol)
    (innerProof : OuterRand → OuterIndex → AlgebraicPCPProof
      InnerMainQuery InnerProjection InnerProjectionQuery InnerMainAnswer Symbol)
    (hOuterValid : outer.ValidProof outerExpected x outerProof)
    (hInnerProof :
      ∀ (ROuter : OuterRand) (jOuter : OuterIndex)
        (RInner : InnerRand) (jInner : InnerIndex),
        inner.evaluate (innerStmt x ROuter jOuter) (innerProof ROuter jOuter)
            RInner jInner =
          some (innerExpected (innerStmt x ROuter jOuter)
            (outerProof.main (outer.mainQuery x ROuter jOuter)) jInner))
    (hConsistencyOutput :
      ∀ (ROuter : OuterRand) (jOuter : OuterIndex)
        (message : InnerMessage) (jInner : InnerIndex),
        innerExpected (innerStmt x ROuter jOuter) message jInner consistencySlot =
          EInner message jInner)
    (hProjectionOutput :
      ∀ (ROuter : OuterRand) (jOuter : OuterIndex)
        (message : InnerMessage) (jInner : InnerIndex) (iOuter : OuterProjection),
        innerExpected (innerStmt x ROuter jOuter) message jInner
            (outerProjectionSlot iOuter) =
          outer.project x ROuter jOuter iOuter message)
    (hRetainedOutput :
      ∀ (ROuter : OuterRand) (jOuter : OuterIndex)
        (message : InnerMessage) (jInner : InnerIndex) (o : OuterOutput),
        innerExpected (innerStmt x ROuter jOuter) message jInner
            (outerOutputSlot o) =
          outer.output x ROuter jOuter o message) :
    (modularCompose outer inner innerStmt consistencySlot
      outerProjectionSlot outerOutputSlot).ValidProof outerExpected x
        (modularComposeProof outerProof innerProof EInner) := by
  classical
  rcases hOuterValid with ⟨message, hmessage, hOuterProof⟩
  refine ⟨message, hmessage, ?_⟩
  intro ω jOuter
  let ROuter := ω.1
  let RInner := ω.2.1
  let jInner := ω.2.2
  let statement := innerStmt x ROuter jOuter
  let innerMessage := outerProof.main (outer.mainQuery x ROuter jOuter)
  have hInnerEval := hInnerProof ROuter jOuter RInner jInner
  have hInnerAccept := inner.accepts_of_evaluate_eq_some hInnerEval
  have hInnerOutput := inner.output_eq_of_evaluate_eq_some hInnerEval
  have hOuterAccept := outer.accepts_of_evaluate_eq_some (hOuterProof ROuter jOuter)
  have hComposedAccept :
      (modularCompose outer inner innerStmt consistencySlot
        outerProjectionSlot outerOutputSlot).Accepts x ω jOuter
          ((modularCompose outer inner innerStmt consistencySlot
            outerProjectionSlot outerOutputSlot).localView x
              (modularComposeProof outerProof innerProof EInner) ω jOuter) := by
    constructor
    · simpa [AlgebraicPCPDecoder.localView, modularCompose, modularComposeProof,
        ROuter, RInner, jInner, statement] using hInnerAccept.1
    · intro i
      rcases i with iInner | iRest
      · simpa [AlgebraicPCPDecoder.localView, modularCompose, modularComposeProof,
          ROuter, RInner, jInner, statement] using hInnerAccept.2 iInner
      · rcases iRest with _ | iOuter
        · calc
            inner.output statement RInner jInner consistencySlot
                (inner.localView statement (innerProof ROuter jOuter)
                  RInner jInner).main =
              innerExpected statement innerMessage jInner consistencySlot :=
                hInnerOutput consistencySlot
            _ = EInner innerMessage jInner :=
              hConsistencyOutput ROuter jOuter innerMessage jInner
            _ = _ := by
              simp [AlgebraicPCPDecoder.localView, modularCompose, modularComposeProof,
                ROuter, jInner, innerMessage]
        · calc
            inner.output statement RInner jInner (outerProjectionSlot iOuter)
                (inner.localView statement (innerProof ROuter jOuter)
                  RInner jInner).main =
              innerExpected statement innerMessage jInner
                (outerProjectionSlot iOuter) := hInnerOutput _
            _ = outer.project x ROuter jOuter iOuter innerMessage :=
              hProjectionOutput ROuter jOuter innerMessage jInner iOuter
            _ = (outer.localView x outerProof ROuter jOuter).projection iOuter :=
              hOuterAccept.2 iOuter
            _ = _ := by
              simp [AlgebraicPCPDecoder.localView, modularCompose, modularComposeProof,
                ROuter]
  apply (modularCompose outer inner innerStmt consistencySlot
    outerProjectionSlot outerOutputSlot).evaluate_eq_some_of_accepts hComposedAccept
  intro o
  calc
    inner.output statement RInner jInner (outerOutputSlot o)
        (inner.localView statement (innerProof ROuter jOuter) RInner jInner).main =
      innerExpected statement innerMessage jInner (outerOutputSlot o) := hInnerOutput _
    _ = outer.output x ROuter jOuter o innerMessage :=
      hRetainedOutput ROuter jOuter innerMessage jInner o
    _ = outerExpected x message jOuter o :=
      outer.output_eq_of_evaluate_eq_some (hOuterProof ROuter jOuter) o

/--
DHK Lemma 4.2 for algebraic modular composition: if the outer and inner decoders have
distributional soundness errors `δOuter` and `δInner`, the inner decoder is complete, and the
inner encoding `EInner` has agreement at most `μ` with `0 ≤ μ ≤ τ²/4` and `0 < τ ≤ 1`, then the
composed decoder has distributional soundness error `δOuter + δInner + (τ + 4μ/τ²)`. The three
slot hypotheses identify the inner decoder outputs with the consistency encoding, the outer
projection maps, and the retained outer outputs.
-/
theorem modularCompose_distributionalSoundness
    {OuterStmt OuterMessage OuterRand OuterIndex OuterMainQuery OuterProjection
      OuterProjectionQuery InnerMessage Symbol OuterOutput : Type*}
    {InnerStmt InnerRand InnerIndex InnerMainQuery InnerProjection
      InnerProjectionQuery InnerMainAnswer InnerOutput : Type*}
    [Fintype OuterRand] [Fintype InnerRand] [Fintype InnerIndex]
    [Fintype InnerMessage]
    [Nonempty OuterRand] [Nonempty InnerRand] [Nonempty InnerIndex]
    [Nonempty InnerMessage] [Nonempty Symbol]
    (outer : AlgebraicPCPDecoder
      OuterStmt OuterMessage OuterRand OuterIndex OuterMainQuery OuterProjection
      OuterProjectionQuery InnerMessage Symbol OuterOutput)
    (inner : AlgebraicPCPDecoder
      InnerStmt InnerMessage InnerRand InnerIndex InnerMainQuery InnerProjection
      InnerProjectionQuery InnerMainAnswer Symbol InnerOutput)
    (innerStmt : OuterStmt → OuterRand → OuterIndex → InnerStmt)
    (consistencySlot : InnerOutput)
    (outerProjectionSlot : OuterProjection → InnerOutput)
    (outerOutputSlot : OuterOutput → InnerOutput)
    (EInner : InnerMessage → InnerIndex → Symbol)
    (outerExpected : OuterStmt → OuterMessage → OuterIndex → OuterOutput → Symbol)
    (innerExpected : InnerStmt → InnerMessage → InnerIndex → InnerOutput → Symbol)
    (τ μ δOuter δInner : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hdist : Agreement.CodeAgreementAtMost EInner μ)
    (hOuterSound : outer.DistributionalSoundness outerExpected δOuter)
    (hInnerSound : inner.DistributionalSoundness innerExpected δInner)
    (hInnerComplete : inner.Completeness innerExpected)
    (hInnerValid :
      ∀ (x : OuterStmt) (ROuter : OuterRand) (jOuter : OuterIndex)
        (message : InnerMessage),
        inner.validMessage (innerStmt x ROuter jOuter) message ↔
          outer.predicate x ROuter jOuter message)
    (hConsistencyOutput :
      ∀ (φ : InnerStmt) (message : InnerMessage) (jInner : InnerIndex),
        innerExpected φ message jInner consistencySlot =
          EInner message jInner)
    (hProjectionOutput :
      ∀ (x : OuterStmt) (ROuter : OuterRand) (jOuter : OuterIndex)
        (message : InnerMessage) (jInner : InnerIndex) (iOuter : OuterProjection),
        innerExpected (innerStmt x ROuter jOuter) message jInner
            (outerProjectionSlot iOuter) =
          outer.project x ROuter jOuter iOuter message)
    (hRetainedOutput :
      ∀ (x : OuterStmt) (ROuter : OuterRand) (jOuter : OuterIndex)
        (message : InnerMessage) (jInner : InnerIndex) (o : OuterOutput),
        innerExpected (innerStmt x ROuter jOuter) message jInner
            (outerOutputSlot o) =
          outer.output x ROuter jOuter o message) :
    (modularCompose outer inner innerStmt consistencySlot
      outerProjectionSlot outerOutputSlot).DistributionalSoundness outerExpected
        (δOuter + δInner + (τ + 4 * μ / τ ^ 2)) := by
  classical
  intro x composedProof
  let actualInnerProof : OuterRand → OuterIndex → AlgebraicPCPProof
      InnerMainQuery InnerProjection InnerProjectionQuery InnerMainAnswer Symbol :=
    fun ROuter jOuter =>
      { main := fun query => composedProof.main (ROuter, (jOuter, query))
        projection := fun iInner query =>
          composedProof.projection (Sum.inl iInner)
            (Sum.inl (ROuter, (jOuter, query))) }
  let receivedAtQuery : OuterMainQuery → InnerIndex → Symbol :=
    fun query jInner =>
      composedProof.projection (Sum.inr (Sum.inl ()))
        (Sum.inr (Sum.inl (query, jInner)))
  let actualOuterProof : InnerIndex → AlgebraicPCPProof
      OuterMainQuery OuterProjection OuterProjectionQuery InnerMessage Symbol :=
    fun jInner =>
      { main := fun query =>
          Agreement.localDecodedMessage EInner (receivedAtQuery query) τ jInner
        projection := fun iOuter query =>
          composedProof.projection (Sum.inr (Sum.inr iOuter))
            (Sum.inr (Sum.inr query)) }
  let received : OuterRand → OuterIndex → InnerIndex → Symbol :=
    fun ROuter jOuter jInner =>
      receivedAtQuery (outer.mainQuery x ROuter jOuter) jInner
  let accept : OuterIndex → ModularRand OuterRand InnerRand InnerIndex → Prop :=
    fun jOuter ω =>
      (modularCompose outer inner innerStmt consistencySlot
        outerProjectionSlot outerOutputSlot).evaluate x composedProof ω jOuter ≠ none
  have hAcceptsOfNonreject :
      ∀ (jOuter : OuterIndex) (ω : ModularRand OuterRand InnerRand InnerIndex),
        accept jOuter ω →
          (modularCompose outer inner innerStmt consistencySlot
            outerProjectionSlot outerOutputSlot).Accepts x ω jOuter
              ((modularCompose outer inner innerStmt consistencySlot
                outerProjectionSlot outerOutputSlot).localView
                  x composedProof ω jOuter) := by
    intro jOuter ω hnonreject
    by_contra hnot
    apply hnonreject
    simp [AlgebraicPCPDecoder.evaluate, hnot]
  have hAcceptInner :
      ∀ (jOuter : OuterIndex)
        (ω : OuterRand × (InnerRand × InnerIndex)),
        accept jOuter ω →
          (inner.toProjectionDPCP innerExpected).acceptanceEvent
            (innerStmt x ω.1 jOuter) (actualInnerProof ω.1 jOuter)
            ω.2.1 ω.2.2 := by
    intro jOuter ω hnonreject
    have hcomposed := hAcceptsOfNonreject jOuter ω hnonreject
    constructor
    · simpa [ProjectionDPCP.acceptanceEvent,
        AlgebraicPCPDecoder.toProjectionDPCP,
        AlgebraicPCPDecoder.localView, modularCompose, actualInnerProof] using
          hcomposed.1
    · intro iInner
      simpa [ProjectionDPCP.acceptanceEvent,
        AlgebraicPCPDecoder.toProjectionDPCP,
        AlgebraicPCPDecoder.localView, modularCompose, actualInnerProof] using
          hcomposed.2 (Sum.inl iInner)
  have hAcceptConsistency :
      ∀ (jOuter : OuterIndex)
        (ω : OuterRand × (InnerRand × InnerIndex)),
        accept jOuter ω →
          inner.packedOutput consistencySlot
              ((inner.toProjectionDPCP innerExpected).localView
                (innerStmt x ω.1 jOuter) (actualInnerProof ω.1 jOuter)
                ω.2.1 ω.2.2) =
            received ω.1 jOuter ω.2.2 := by
    intro jOuter ω hnonreject
    have hcomposed := hAcceptsOfNonreject jOuter ω hnonreject
    simpa [AlgebraicPCPDecoder.packedOutput,
      AlgebraicPCPDecoder.toProjectionDPCP,
      AlgebraicPCPDecoder.localView, modularCompose, actualInnerProof,
      received, receivedAtQuery] using hcomposed.2 (Sum.inr (Sum.inl ()))
  have hInnerReadout :
      ∀ (φ : InnerStmt)
        (π : AlgebraicPCPProof InnerMainQuery InnerProjection
          InnerProjectionQuery InnerMainAnswer Symbol),
        (inner.toProjectionDPCP innerExpected).validProof φ π →
          ∀ (RInner : InnerRand) (jInner : InnerIndex),
            inner.packedOutput consistencySlot
                ((inner.toProjectionDPCP innerExpected).localView
                  φ π RInner jInner) =
              EInner (inner.decodedMessage innerExpected φ π) jInner := by
    intro φ π hvalid RInner jInner
    calc
      inner.packedOutput consistencySlot
          ((inner.toProjectionDPCP innerExpected).localView
            φ π RInner jInner) =
        innerExpected φ (inner.decodedMessage innerExpected φ π)
          jInner consistencySlot :=
            inner.packedOutput_eq_of_validProof innerExpected
              hvalid RInner jInner consistencySlot
      _ = EInner (inner.decodedMessage innerExpected φ π) jInner :=
        hConsistencyOutput φ _ _
  rcases exists_composition_condition_explanations_eventBound
      (DOuter := outer.toProjectionDPCP outerExpected)
      (DInner := inner.toProjectionDPCP innerExpected)
      (outerStmt := x) (outerProof := actualOuterProof)
      (innerStmt := fun ROuter jOuter => innerStmt x ROuter jOuter)
      (innerProof := actualInnerProof)
      (innerMessage := fun φ π => inner.decodedMessage innerExpected φ π)
      (innerDecodedSymbol := inner.packedOutput consistencySlot)
      (E := EInner) (received := received) (accept := accept)
      τ μ δOuter δInner hτ0 hτ1 hμ0 hμsmall hdist
      hOuterSound hInnerSound hInnerReadout hAcceptInner hAcceptConsistency with
    ⟨outerExplanation, innerExplanation, idealInnerWord,
      hIdealInnerWord, hConditionsBound⟩
  have hIdealDataExists :
      ∀ (ω : OuterRand × (InnerRand × InnerIndex))
        (outerIdeal : AlgebraicPCPProof OuterMainQuery OuterProjection
          OuterProjectionQuery InnerMessage Symbol),
        (outerExplanation ω.2.2).ideal ω.1 = some outerIdeal →
          ∃ idealProof : AlgebraicPCPProof
              (ModularMainQuery OuterRand OuterIndex InnerMainQuery)
              (ModularProjectionIndex InnerProjection OuterProjection)
              (ModularProjectionQuery OuterRand OuterIndex InnerProjectionQuery
                OuterMainQuery InnerIndex OuterProjectionQuery)
              InnerMainAnswer Symbol,
            (modularCompose outer inner innerStmt consistencySlot
                outerProjectionSlot outerOutputSlot).ValidProof
              outerExpected x idealProof ∧
            (∀ (ROuter : OuterRand) (jOuter : OuterIndex)
                (innerIdeal : AlgebraicPCPProof InnerMainQuery InnerProjection
                  InnerProjectionQuery InnerMainAnswer Symbol),
              (innerExplanation ROuter jOuter).ideal ω.2.1 = some innerIdeal →
              inner.decodedMessage innerExpected (innerStmt x ROuter jOuter)
                  innerIdeal =
                outerIdeal.main (outer.mainQuery x ROuter jOuter) →
              (∀ query : InnerMainQuery,
                idealProof.main (ROuter, (jOuter, query)) = innerIdeal.main query) ∧
              ∀ (iInner : InnerProjection) (query : InnerProjectionQuery),
                idealProof.projection (Sum.inl iInner)
                    (Sum.inl (ROuter, (jOuter, query))) =
                  innerIdeal.projection iInner query) ∧
            (∀ (query : OuterMainQuery) (jInner : InnerIndex),
              idealProof.projection (Sum.inr (Sum.inl ()))
                  (Sum.inr (Sum.inl (query, jInner))) =
                EInner (outerIdeal.main query) jInner) ∧
            ∀ (iOuter : OuterProjection) (query : OuterProjectionQuery),
              idealProof.projection (Sum.inr (Sum.inr iOuter))
                  (Sum.inr (Sum.inr query)) =
                outerIdeal.projection iOuter query := by
    intro ω outerIdeal houterIdeal
    have hOuterValid :=
      (outerExplanation ω.2.2).ideal_valid ω.1 outerIdeal houterIdeal
    rcases hOuterValid with ⟨outerMessage, hOuterMessage, hOuterEval⟩
    have hFallbackExists :
        ∀ (ROuter : OuterRand) (jOuter : OuterIndex),
          ∃ fallback : AlgebraicPCPProof InnerMainQuery InnerProjection
              InnerProjectionQuery InnerMainAnswer Symbol,
            ∀ (RInner : InnerRand) (jInner : InnerIndex),
              inner.evaluate (innerStmt x ROuter jOuter) fallback RInner jInner =
                some (innerExpected (innerStmt x ROuter jOuter)
                  (outerIdeal.main (outer.mainQuery x ROuter jOuter)) jInner) := by
      intro ROuter jOuter
      apply hInnerComplete
      apply (hInnerValid x ROuter jOuter
        (outerIdeal.main (outer.mainQuery x ROuter jOuter))).2
      exact (outer.accepts_of_evaluate_eq_some (hOuterEval ROuter jOuter)).1
    choose fallback hFallbackEval using hFallbackExists
    have hSelectedExists :
        ∀ (ROuter : OuterRand) (jOuter : OuterIndex),
          ∃ selected : AlgebraicPCPProof InnerMainQuery InnerProjection
              InnerProjectionQuery InnerMainAnswer Symbol,
            (∀ (RInner : InnerRand) (jInner : InnerIndex),
              inner.evaluate (innerStmt x ROuter jOuter) selected RInner jInner =
                some (innerExpected (innerStmt x ROuter jOuter)
                  (outerIdeal.main (outer.mainQuery x ROuter jOuter)) jInner)) ∧
            ∀ innerIdeal : AlgebraicPCPProof InnerMainQuery InnerProjection
                InnerProjectionQuery InnerMainAnswer Symbol,
              (innerExplanation ROuter jOuter).ideal ω.2.1 = some innerIdeal →
              inner.decodedMessage innerExpected (innerStmt x ROuter jOuter)
                  innerIdeal =
                outerIdeal.main (outer.mainQuery x ROuter jOuter) →
              selected = innerIdeal := by
      intro ROuter jOuter
      by_cases hmatching :
          ∃ innerIdeal : AlgebraicPCPProof InnerMainQuery InnerProjection
              InnerProjectionQuery InnerMainAnswer Symbol,
            (innerExplanation ROuter jOuter).ideal ω.2.1 = some innerIdeal ∧
              inner.decodedMessage innerExpected (innerStmt x ROuter jOuter)
                  innerIdeal =
                outerIdeal.main (outer.mainQuery x ROuter jOuter)
      · let selected := Classical.choose hmatching
        have hselected := Classical.choose_spec hmatching
        refine ⟨selected, ?_, ?_⟩
        · have hvalid := (innerExplanation ROuter jOuter).ideal_valid
            ω.2.1 selected hselected.1
          intro RInner jInner
          calc
            inner.evaluate (innerStmt x ROuter jOuter) selected RInner jInner =
                some (innerExpected (innerStmt x ROuter jOuter)
                  (inner.decodedMessage innerExpected
                    (innerStmt x ROuter jOuter) selected) jInner) :=
              (inner.decodedMessage_spec innerExpected hvalid).2 RInner jInner
            _ = some (innerExpected (innerStmt x ROuter jOuter)
                (outerIdeal.main (outer.mainQuery x ROuter jOuter)) jInner) := by
              rw [hselected.2]
        · intro innerIdeal hideal hmessage
          exact Option.some.inj (hselected.1.symm.trans hideal)
      · refine ⟨fallback ROuter jOuter, hFallbackEval ROuter jOuter, ?_⟩
        intro innerIdeal hideal hmessage
        exact False.elim (hmatching ⟨innerIdeal, hideal, hmessage⟩)
    choose selectedInnerProof hSelected using hSelectedExists
    let idealProof := modularComposeProof outerIdeal selectedInnerProof EInner
    refine ⟨idealProof, ?_, ?_, ?_, ?_⟩
    · exact modularComposeProof_valid outer inner innerStmt consistencySlot
        outerProjectionSlot outerOutputSlot EInner outerExpected innerExpected
        x outerIdeal selectedInnerProof
        ⟨outerMessage, hOuterMessage, hOuterEval⟩
        (fun ROuter jOuter => (hSelected ROuter jOuter).1)
        (fun ROuter jOuter message jInner =>
          hConsistencyOutput (innerStmt x ROuter jOuter) message jInner)
        (hProjectionOutput x) (hRetainedOutput x)
    · intro ROuter jOuter innerIdeal hideal hmessage
      have hselected : selectedInnerProof ROuter jOuter = innerIdeal :=
        (hSelected ROuter jOuter).2 innerIdeal hideal hmessage
      constructor
      · intro query
        simp [idealProof, modularComposeProof, hselected]
      · intro iInner query
        simp [idealProof, modularComposeProof, hselected]
    · intro query jInner
      simp [idealProof, modularComposeProof]
    · intro iOuter query
      simp [idealProof, modularComposeProof]
  let explanation :
      ((modularCompose outer inner innerStmt consistencySlot
        outerProjectionSlot outerOutputSlot).toProjectionDPCP
          outerExpected).DistributionalExplanation x composedProof :=
    { ideal := fun ω =>
        if hexists : ∃ outerIdeal,
            (outerExplanation ω.2.2).ideal ω.1 = some outerIdeal then
          some (Classical.choose
            (hIdealDataExists ω (Classical.choose hexists)
              (Classical.choose_spec hexists)))
        else
          none
      ideal_valid := by
        intro ω idealProof hidealProof
        split at hidealProof
        · rename_i hexists
          injection hidealProof with hproof
          subst idealProof
          exact (Classical.choose_spec
            (hIdealDataExists ω (Classical.choose hexists)
              (Classical.choose_spec hexists))).1
        · simp at hidealProof }
  refine ⟨explanation, ?_⟩
  intro jOuter
  apply (eventProb_mono ?_).trans (hConditionsBound jOuter)
  intro ω hunexplained
  have haccept : accept jOuter ω := by
    by_contra hnotAccept
    apply hunexplained
    left
    intro hgenericAccept
    have haccepts :
        (modularCompose outer inner innerStmt consistencySlot
          outerProjectionSlot outerOutputSlot).Accepts x ω jOuter
            ((modularCompose outer inner innerStmt consistencySlot
              outerProjectionSlot outerOutputSlot).localView
                x composedProof ω jOuter) := by
      exact hgenericAccept
    simp [AlgebraicPCPDecoder.evaluate, haccepts] at hnotAccept
  refine ⟨haccept, ?_⟩
  intro hconditions
  apply hunexplained
  right
  rcases hconditions with ⟨hcond1, hcond2, hcond3⟩
  have hinnerAccept := hAcceptInner jOuter ω haccept
  rcases hcond3 with hinnerReject | ⟨innerIdeal, hinnerIdeal, hinnerView⟩
  · exact False.elim (hinnerReject hinnerAccept)
  have hinnerValid := (innerExplanation ω.1 jOuter).ideal_valid
    ω.2.1 innerIdeal hinnerIdeal
  have hinnerMessageValid :=
    (inner.decodedMessage_spec innerExpected hinnerValid).1
  have hinnerLocalView :
      inner.localView (innerStmt x ω.1 jOuter) (actualInnerProof ω.1 jOuter)
          ω.2.1 ω.2.2 =
        inner.localView (innerStmt x ω.1 jOuter) innerIdeal ω.2.1 ω.2.2 := by
    exact congrArg (fun view => view.2.2.2) hinnerView
  have hactualOuterMain :
      (actualOuterProof ω.2.2).main (outer.mainQuery x ω.1 jOuter) =
        idealInnerWord ω.1 jOuter ω.2.1 := by
    simpa [actualOuterProof, received] using
      (Agreement.localDecodedMessage_eq_of_locallyDecodesTo hcond2)
  have hinnerMessage :
      inner.decodedMessage innerExpected (innerStmt x ω.1 jOuter) innerIdeal =
        (actualOuterProof ω.2.2).main (outer.mainQuery x ω.1 jOuter) := by
    calc
      inner.decodedMessage innerExpected (innerStmt x ω.1 jOuter) innerIdeal =
          idealInnerWord ω.1 jOuter ω.2.1 :=
        (hIdealInnerWord ω.1 jOuter ω.2.1 innerIdeal hinnerIdeal).symm
      _ = (actualOuterProof ω.2.2).main
          (outer.mainQuery x ω.1 jOuter) := hactualOuterMain.symm
  have hcomposedAccept := hAcceptsOfNonreject jOuter ω haccept
  have hOuterActualAccept :
      outer.Accepts x ω.1 jOuter
        (outer.localView x (actualOuterProof ω.2.2) ω.1 jOuter) := by
    constructor
    · have hpredicate :=
        (hInnerValid x ω.1 jOuter
          (inner.decodedMessage innerExpected
            (innerStmt x ω.1 jOuter) innerIdeal)).1 hinnerMessageValid
      simpa [AlgebraicPCPDecoder.localView, hinnerMessage] using hpredicate
    · intro iOuter
      have hinnerEval :=
        (inner.decodedMessage_spec innerExpected hinnerValid).2 ω.2.1 ω.2.2
      have hinnerOutput := inner.output_eq_of_evaluate_eq_some hinnerEval
      calc
        outer.project x ω.1 jOuter iOuter
            (outer.localView x (actualOuterProof ω.2.2) ω.1 jOuter).main =
          outer.project x ω.1 jOuter iOuter
            (inner.decodedMessage innerExpected
              (innerStmt x ω.1 jOuter) innerIdeal) := by
            rw [AlgebraicPCPDecoder.localView, hinnerMessage]
        _ = innerExpected (innerStmt x ω.1 jOuter)
            (inner.decodedMessage innerExpected
              (innerStmt x ω.1 jOuter) innerIdeal) ω.2.2
              (outerProjectionSlot iOuter) :=
          (hProjectionOutput x ω.1 jOuter _ ω.2.2 iOuter).symm
        _ = inner.output (innerStmt x ω.1 jOuter) ω.2.1 ω.2.2
            (outerProjectionSlot iOuter)
              (inner.localView (innerStmt x ω.1 jOuter) innerIdeal
                ω.2.1 ω.2.2).main := (hinnerOutput _).symm
        _ = inner.output (innerStmt x ω.1 jOuter) ω.2.1 ω.2.2
            (outerProjectionSlot iOuter)
              (inner.localView (innerStmt x ω.1 jOuter)
                (actualInnerProof ω.1 jOuter) ω.2.1 ω.2.2).main := by
          rw [hinnerLocalView]
        _ = (outer.localView x (actualOuterProof ω.2.2)
            ω.1 jOuter).projection iOuter := by
          simpa [AlgebraicPCPDecoder.localView, modularCompose,
            actualInnerProof, actualOuterProof] using
              hcomposedAccept.2 (Sum.inr (Sum.inr iOuter))
  have hOuterGenericAccept :
      (outer.toProjectionDPCP outerExpected).acceptanceEvent
        x (actualOuterProof ω.2.2) ω.1 jOuter := by
    exact hOuterActualAccept
  rcases hcond1 with houterReject | ⟨outerIdeal, houterIdeal, houterView⟩
  · exact False.elim (houterReject hOuterGenericAccept)
  have houterLocalView :
      outer.localView x (actualOuterProof ω.2.2) ω.1 jOuter =
        outer.localView x outerIdeal ω.1 jOuter := by
    exact congrArg (fun view => view.2.2.2) houterView
  let hexists : ∃ outerIdeal,
      (outerExplanation ω.2.2).ideal ω.1 = some outerIdeal :=
    ⟨outerIdeal, houterIdeal⟩
  let chosenOuter := Classical.choose hexists
  have hchosenOuter : chosenOuter = outerIdeal := by
    exact Option.some.inj
      ((Classical.choose_spec hexists).symm.trans houterIdeal)
  have houterChosenLocalView :
      outer.localView x (actualOuterProof ω.2.2) ω.1 jOuter =
        outer.localView x chosenOuter ω.1 jOuter := by
    simpa only [hchosenOuter] using houterLocalView
  have hactualOuterMain_eq_chosen :
      (actualOuterProof ω.2.2).main (outer.mainQuery x ω.1 jOuter) =
        chosenOuter.main (outer.mainQuery x ω.1 jOuter) := by
    have houterMain :=
      congrArg AlgebraicPCPLocalView.main houterChosenLocalView
    simpa [AlgebraicPCPDecoder.localView] using houterMain
  have hinnerMessageChosen :
      inner.decodedMessage innerExpected (innerStmt x ω.1 jOuter) innerIdeal =
        chosenOuter.main (outer.mainQuery x ω.1 jOuter) :=
    hinnerMessage.trans hactualOuterMain_eq_chosen
  let idealProof := Classical.choose
    (hIdealDataExists ω chosenOuter (Classical.choose_spec hexists))
  have hidealData := Classical.choose_spec
    (hIdealDataExists ω chosenOuter (Classical.choose_spec hexists))
  refine ⟨idealProof, ?_, ?_⟩
  · simp [explanation, hexists, idealProof, chosenOuter]
  · suffices hlocal :
        (modularCompose outer inner innerStmt consistencySlot
          outerProjectionSlot outerOutputSlot).localView x composedProof ω jOuter =
        (modularCompose outer inner innerStmt consistencySlot
          outerProjectionSlot outerOutputSlot).localView x idealProof ω jOuter by
      simpa [AlgebraicPCPDecoder.toProjectionDPCP] using congrArg
        (fun view : AlgebraicPCPLocalView
            (ModularProjectionIndex InnerProjection OuterProjection)
            InnerMainAnswer Symbol => (x, (ω, (jOuter, view)))) hlocal
    unfold AlgebraicPCPDecoder.localView
    apply congrArg₂ AlgebraicPCPLocalView.mk
    · have hblock := hidealData.2.1 ω.1 jOuter innerIdeal hinnerIdeal
          hinnerMessageChosen
      have hinnerMain := congrArg AlgebraicPCPLocalView.main hinnerLocalView
      change composedProof.main
          (ω.1, (jOuter,
            inner.mainQuery (innerStmt x ω.1 jOuter) ω.2.1 ω.2.2)) =
        idealProof.main
          (ω.1, (jOuter,
            inner.mainQuery (innerStmt x ω.1 jOuter) ω.2.1 ω.2.2))
      have hactualMain :
          composedProof.main
              (ω.1, (jOuter,
                inner.mainQuery (innerStmt x ω.1 jOuter) ω.2.1 ω.2.2)) =
            innerIdeal.main
              (inner.mainQuery (innerStmt x ω.1 jOuter) ω.2.1 ω.2.2) := by
        simpa [AlgebraicPCPDecoder.localView, actualInnerProof] using hinnerMain
      exact hactualMain.trans (hblock.1 _).symm
    · funext i
      rcases i with iInner | iRest
      · have hblock := hidealData.2.1 ω.1 jOuter innerIdeal hinnerIdeal
            hinnerMessageChosen
        have hinnerProjection := congrArg
          (fun view => view.projection iInner) hinnerLocalView
        change composedProof.projection (Sum.inl iInner)
            (Sum.inl (ω.1, (jOuter,
              inner.projectionQuery (innerStmt x ω.1 jOuter)
                ω.2.1 ω.2.2 iInner))) =
          idealProof.projection (Sum.inl iInner)
            (Sum.inl (ω.1, (jOuter,
              inner.projectionQuery (innerStmt x ω.1 jOuter)
                ω.2.1 ω.2.2 iInner)))
        have hactualProjection :
            composedProof.projection (Sum.inl iInner)
                (Sum.inl (ω.1, (jOuter,
                  inner.projectionQuery (innerStmt x ω.1 jOuter)
                    ω.2.1 ω.2.2 iInner))) =
              innerIdeal.projection iInner
                (inner.projectionQuery (innerStmt x ω.1 jOuter)
                  ω.2.1 ω.2.2 iInner) := by
          simpa [AlgebraicPCPDecoder.localView, actualInnerProof] using
            hinnerProjection
        exact hactualProjection.trans (hblock.2 _ _).symm
      · rcases iRest with _ | iOuter
        · have hchosenMessage :
              chosenOuter.main (outer.mainQuery x ω.1 jOuter) =
                idealInnerWord ω.1 jOuter ω.2.1 := by
            calc
              chosenOuter.main (outer.mainQuery x ω.1 jOuter) =
                  (actualOuterProof ω.2.2).main
                    (outer.mainQuery x ω.1 jOuter) := by
                exact hactualOuterMain_eq_chosen.symm
              _ = idealInnerWord ω.1 jOuter ω.2.1 := hactualOuterMain
          change received ω.1 jOuter ω.2.2 =
            idealProof.projection (Sum.inr (Sum.inl ()))
              (Sum.inr (Sum.inl
                (outer.mainQuery x ω.1 jOuter, ω.2.2)))
          calc
            received ω.1 jOuter ω.2.2 =
                EInner (idealInnerWord ω.1 jOuter ω.2.1) ω.2.2 := hcond2.2.1.symm
            _ = EInner (chosenOuter.main
                (outer.mainQuery x ω.1 jOuter)) ω.2.2 := by rw [hchosenMessage]
            _ = idealProof.projection (Sum.inr (Sum.inl ()))
                (Sum.inr (Sum.inl
                  (outer.mainQuery x ω.1 jOuter, ω.2.2))) :=
              (hidealData.2.2.1 _ _).symm
        · have houterProjection := congrArg
            (fun view => view.projection iOuter) houterChosenLocalView
          change composedProof.projection (Sum.inr (Sum.inr iOuter))
              (Sum.inr (Sum.inr
                (outer.projectionQuery x ω.1 jOuter iOuter))) =
            idealProof.projection (Sum.inr (Sum.inr iOuter))
              (Sum.inr (Sum.inr
                (outer.projectionQuery x ω.1 jOuter iOuter)))
          have hactualProjection :
              composedProof.projection (Sum.inr (Sum.inr iOuter))
                  (Sum.inr (Sum.inr
                    (outer.projectionQuery x ω.1 jOuter iOuter))) =
                chosenOuter.projection iOuter
                  (outer.projectionQuery x ω.1 jOuter iOuter) := by
            simpa [AlgebraicPCPDecoder.localView, actualOuterProof] using
              houterProjection
          exact hactualProjection.trans (hidealData.2.2.2 _ _).symm

end

end PCP.DHK
