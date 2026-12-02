import PCP.BGHSV05.Machine.LayeredEval.FrontierRequestState
import PCP.BGHSV05.Machine.LayeredEval.FrontierParseLinear

/-! Connect tokenized program payloads to the native layered evaluator. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def frontierPayloadRequest (x : LayeredProgram × List Bool) : FrontierLayerState × List (List Bool) :=
  ((bodyWidth (encodeRequest x.1 x.2).length, x.2), parserProgramPayloads x.1)

def frontierParsePayloadRequest (x : FrontierLayerState × List (List Bool)) :
    FrontierLayerState × List ParserRecord :=
  (x.1, groupEvaluatorFields (0, 0, 0) (x.2.map classifyEvaluatorPayload))

def frontierPayloadPairEncoding : (FrontierLayerState × List (List Bool)) ↪ List Bool :=
  encPair frontierLayerStateEncoding (encList encBits)

def frontierPayloadRequestEncoding : (LayeredProgram × List Bool) ↪ List Bool where
  toFun x := frontierPayloadPairEncoding (frontierPayloadRequest x)
  inj' := by
    intro x y h
    have hs := frontierPayloadPairEncoding.injective h
    apply frontierParsedRequestEncoding.injective
    exact congrArg (frontierLayerMarshalEncoding ∘ frontierParsePayloadRequest) hs

theorem length_encList_eq_frameTokenizerWire (payloads : List (List Bool)) :
    (encList encBits payloads).length = (frameTokenizerWire payloads).length := by
  induction payloads with
  | nil => rfl
  | cons p ps ih =>
    rw [encList_cons, frameTokenizerWire_cons, List.length_append, List.length_append,
      length_frame, encBits_apply, frameTokenizerWire_frame_length, ih]

theorem frontierPayloadRequestEncoding_length_le (program : LayeredProgram) (values : List Bool) :
    (frontierPayloadRequestEncoding (program, values)).length ≤
      6 * (encodeRequest program values).length + 19 := by
  change (encPair frontierLayerStateEncoding (encList encBits)
    ((bodyWidth (encodeRequest program values).length, values), parserProgramPayloads program)).length ≤ _
  have hw := Nat.log_le_self 2 ((encodeRequest program values).length + 1)
  simp only [length_encPair, frontierLayerStateEncoding, encUnary_apply, List.length_replicate,
    encBits_apply, length_encList_eq_frameTokenizerWire]
  rw [show frameTokenizerWire (parserProgramPayloads program) =
    (program.map encodeLayer).flatten ++ progTerm from parserProgramPayloads_wire program]
  simp only [encodeRequest, List.length_append, bodyWidth] at hw ⊢
  omega

theorem computableInO_frontierParsePayloadRequest :
    ComputableInO frontierParsePayloadRequest frontierPayloadPairEncoding frontierLayerMarshalEncoding
      (fun x => (frontierPayloadPairEncoding x).length)
      (fun x => (frontierPayloadPairEncoding x).length) := by
  have hs := ComputableInO.fst frontierLayerStateEncoding (encList encBits)
  have hr := ComputableInO.snd frontierLayerStateEncoding (encList encBits)
  have h := hs.prod (computableInO_groupEvaluatorPayloads.comp_linear hr)
  exact h.mono 2 (fun _ => by unfold frontierPayloadPairEncoding; omega)
    (fun _ => by unfold frontierPayloadPairEncoding; omega)

theorem computableInO_frontierParseCanonicalPayloadRequest :
    ComputableInO (fun x : LayeredProgram × List Bool => x)
      frontierPayloadRequestEncoding frontierParsedRequestEncoding
      (fun x => (frontierPayloadRequestEncoding x).length)
      (fun x => (frontierPayloadRequestEncoding x).length) := by
  obtain ⟨c, ⟨k, Q, hQ, M, hM⟩, hlen⟩ := computableInO_frontierParsePayloadRequest
  exact ⟨c, ⟨k, Q, hQ, M, fun x => hM (frontierPayloadRequest x)⟩,
    fun x => hlen (frontierPayloadRequest x)⟩

theorem frontierParsedRequestEncoding_length_le :
    ∃ c : ℕ, ∀ x : LayeredProgram × List Bool,
      (frontierParsedRequestEncoding x).length ≤ c * ((encodeRequest x.1 x.2).length + 1) := by
  obtain ⟨k, hk⟩ := computableInO_frontierParseCanonicalPayloadRequest.length_le
  refine ⟨k * 20, fun x => (hk x).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by
    have := frontierPayloadRequestEncoding_length_le x.1 x.2
    change (frontierPayloadRequestEncoding (x.1, x.2)).length + 1 ≤ _
    omega)

/-- The parser and evaluator run as one native machine from canonical tokenizer output
paired with the request state. -/
theorem computableInO_frontierEvalPayloadRequest :
    ∃ g dv dr a b c d e K : ℕ,
      ComputableInO (fun x : LayeredProgram × List Bool => x.1.eval x.2)
        frontierPayloadRequestEncoding encBits
        (fun x => (frontierPayloadRequestEncoding x).length +
          ((frontierParsedRequestEncoding x).length +
            frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x)))
        (fun x => (frontierPayloadRequestEncoding x).length +
          ((frontierParsedRequestEncoding x).length +
            frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x))) := by
  obtain ⟨g, dv, dr, a, b, c, d, e, K, h⟩ := computableInO_frontierEvalParsedRequest
  exact ⟨g, dv, dr, a, b, c, d, e, K, h.comp' computableInO_frontierParseCanonicalPayloadRequest⟩

end PCP.BGHSV05
