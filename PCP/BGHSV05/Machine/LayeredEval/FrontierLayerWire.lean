import PCP.BGHSV05.Machine.LayeredEval.FrontierLoop

/-! Marshal a classified gate stream directly into the evaluator's nested list encoding. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- Escape each gate's inner frame for the enclosing layer frame. A layer delimiter
closes the enclosing frame and the program delimiter emits nothing. -/
def frontierLayerRecordWire (r : ParserRecord) : List Bool :=
  if r.1 < 5 then (frame (emitGateDataEncoding r)).flatMap (fun b => [true, b])
  else if r.1 = 5 then [false] else []

theorem computableInO_frontierLayerRecordWire :
    ComputableInO frontierLayerRecordWire emitGateDataEncoding encBits
      (fun r => (emitGateDataEncoding r).length) (fun r => (emitGateDataEncoding r).length) := by
  let N := fun r : ParserRecord => (emitGateDataEncoding r).length
  have htag := (ComputableInDegree.fst encNat (encPair encNat encNat)).inO_one
  have hlt (n : ℕ) : ComputableInO (fun r : ParserRecord => decide (r.1 < n))
      emitGateDataEncoding encBool N N := by
    have h := ComputableInDegree.natLt.inO_one.comp_linear
      (htag.prod (ComputableInO.const (encMid := encNat) n))
    exact h.mono 2 (fun _ => by simp [N]; omega) (fun _ => by simp [N]; omega)
  have hbits : ComputableInDegree (fun r => emitGateDataEncoding r)
      emitGateDataEncoding encBits 1 1 :=
    (ComputableInDegree.id' (enc := emitGateDataEncoding)).of_enc_eq fun _ => rfl
  have hescape := ComputableInDegree.bitsDropLast.inO_one.comp_linear hbits.inO_one.frame'.frame'
  have h := (hlt 5).iteDecide hescape ((hlt 6).iteDecide
    (ComputableInO.const (encMid := encBits) [false]) (ComputableInO.const (encMid := encBits) []))
  refine (h.mono 3 (fun r => ?_) (fun r => ?_)).of_enc_eq fun r => ?_
  · split <;> simp [N, ite_self] <;> omega
  · split <;> simp [N, ite_self] <;> omega
  · by_cases h5 : r.1 < 5
    · simp only [frontierLayerRecordWire, h5, ite_true, encBits_apply, Function.comp_apply]
      exact List.dropLast_concat.symm
    · have heq : r.1 < 6 ↔ r.1 = 5 := by omega
      simp [frontierLayerRecordWire, h5, heq]

theorem computableInO_frontierLayerWire :
    ComputableInO (fun rs => rs.flatMap frontierLayerRecordWire)
      (encList emitGateDataEncoding) encBits
      (fun rs => (encList emitGateDataEncoding rs).length)
      (fun rs => (encList emitGateDataEncoding rs).length) :=
  computableInO_emitRecords_linear computableInO_frontierLayerRecordWire (fun _ => rfl)

def frontierLayerMarshalEncoding : (FrontierLayerState × List ParserRecord) ↪ List Bool :=
  encPair frontierLayerStateEncoding (encList emitGateDataEncoding)

def frontierMarshalLayers (x : FrontierLayerState × List ParserRecord) : List Bool :=
  frame (frontierLayerStateEncoding x.1) ++ x.2.flatMap frontierLayerRecordWire

/-- Prepend the evaluator state to the layer stream without decoding or copying
successive suffixes of the record list. -/
theorem computableInO_frontierMarshalLayers :
    ComputableInO frontierMarshalLayers frontierLayerMarshalEncoding encBits
      (fun x => (frontierLayerMarshalEncoding x).length)
      (fun x => (frontierLayerMarshalEncoding x).length) := by
  let E := encList emitGateDataEncoding
  have hs := ComputableInO.fst frontierLayerStateEncoding E
  have hr := ComputableInO.snd frontierLayerStateEncoding E
  have hw := computableInO_frontierLayerWire.comp_linear hr
  have hb : ComputableInDegree (fun s => frontierLayerStateEncoding s)
      frontierLayerStateEncoding encBits 1 1 :=
    (ComputableInDegree.id' (enc := frontierLayerStateEncoding)).of_enc_eq fun _ => rfl
  have h := (hb.inO_one.comp_linear hs).frame'.bitsAppend' hw
  exact h.mono 2 (fun _ => by simp [frontierLayerMarshalEncoding, E]; omega)
    (fun _ => by simp [frontierLayerMarshalEncoding, E]; omega)

theorem frontierLayerRecordWire_gate (g : LayerGate) :
    frontierLayerRecordWire (parserGateFields g) =
      (frame (emitGateDataEncoding (parserGateFields g))).flatMap (fun b => [true, b]) := by
  cases g <;> rfl

theorem frontierLayerRecordWire_layer (layer : List LayerGate) :
    (layer.map parserGateFields ++ [(5, 0, 0)]).flatMap frontierLayerRecordWire =
      frame (frontierLayerEncoding (layer.map parserGateFields)) := by
  induction layer with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.cons_append, List.flatMap_cons, frontierLayerRecordWire_gate, ih]
    simp only [frontierLayerEncoding, encList_cons, frame, List.flatMap_append, List.append_assoc]

theorem frontierLayerWire_program (program : LayeredProgram) :
    (groupEvaluatorFields (0, 0, 0)
      ((parserProgramPayloads program).map classifyEvaluatorPayload)).flatMap frontierLayerRecordWire =
      encList frontierLayerEncoding (program.map (List.map parserGateFields)) := by
  rw [groupEvaluatorFields_program, List.flatMap_append]
  change _ ++ [] = _
  rw [List.append_nil]
  induction program with
  | nil => rfl
  | cons layer rest ih =>
    rw [List.flatMap_cons, List.flatMap_append, frontierLayerRecordWire_layer, ih,
      List.map_cons, encList_cons]

/-- The original request's value suffix and computed width precede the streamed layer frames. -/
theorem frontierLayerWire_loopInput (program : LayeredProgram) (values : List Bool) :
    let w := bodyWidth (encodeRequest program values).length
    frame (frontierLayerStateEncoding (w, values)) ++
      (groupEvaluatorFields (0, 0, 0)
        ((parserProgramPayloads program).map classifyEvaluatorPayload)).flatMap frontierLayerRecordWire =
      frontierLayerLoopEncoding ((w, values), program.map (List.map parserGateFields)) := by
  dsimp only
  rw [frontierLayerWire_program]
  rfl

theorem frontierMarshalLayers_eq_onRequest (program : LayeredProgram) (values : List Bool) :
    let w := bodyWidth (encodeRequest program values).length
    frontierMarshalLayers ((w, values), groupEvaluatorFields (0, 0, 0)
      ((parserProgramPayloads program).map classifyEvaluatorPayload)) =
      frontierLayerLoopEncoding ((w, values), program.map (List.map parserGateFields)) :=
  frontierLayerWire_loopInput program values

def frontierParsedRequest (x : LayeredProgram × List Bool) : FrontierLayerState × List ParserRecord :=
  ((bodyWidth (encodeRequest x.1 x.2).length, x.2), groupEvaluatorFields (0, 0, 0)
    ((parserProgramPayloads x.1).map classifyEvaluatorPayload))

def frontierDecodedRequest (x : LayeredProgram × List Bool) : FrontierLayerState × List FrontierLayer :=
  ((bodyWidth (encodeRequest x.1 x.2).length, x.2), x.1.map (List.map parserGateFields))

def frontierParsedRequestEncoding : (LayeredProgram × List Bool) ↪ List Bool where
  toFun x := frontierLayerMarshalEncoding (frontierParsedRequest x)
  inj' := by
    intro x y h
    have hm := congrArg frontierMarshalLayers (frontierLayerMarshalEncoding.injective h)
    change frontierMarshalLayers (frontierParsedRequest x) =
      frontierMarshalLayers (frontierParsedRequest y) at hm
    unfold frontierParsedRequest at hm
    rw [frontierMarshalLayers_eq_onRequest, frontierMarshalLayers_eq_onRequest] at hm
    have hd := frontierLayerLoopEncoding.injective hm
    have hg : Function.Injective parserGateFields := by
      intro g g' he
      have he' := congrArg (fun p : ParserRecord => gateOfFields p.1 p.2.1 p.2.2) he
      simpa only [gateOfParserGateFields] using he'
    exact Prod.ext (List.map_injective_iff.mpr (List.map_injective_iff.mpr hg) (congrArg Prod.snd hd))
      (congrArg (fun p => p.1.2) hd)

theorem computableInO_frontierMarshalRequest :
    ComputableInO frontierDecodedRequest frontierParsedRequestEncoding frontierLayerLoopEncoding
      (fun x => (frontierParsedRequestEncoding x).length)
      (fun x => (frontierParsedRequestEncoding x).length) := by
  obtain ⟨c, ⟨k, Q, hQ, M, hM⟩, hlen⟩ := computableInO_frontierMarshalLayers
  refine ⟨c, ⟨k, Q, hQ, M, fun x => ?_⟩, fun x => ?_⟩
  · simpa only [frontierParsedRequestEncoding, Function.Embedding.coeFn_mk, encBits_apply,
      frontierParsedRequest, frontierDecodedRequest, frontierMarshalLayers_eq_onRequest]
      using hM (frontierParsedRequest x)
  · simpa only [frontierParsedRequestEncoding, Function.Embedding.coeFn_mk, encBits_apply,
      frontierParsedRequest, frontierDecodedRequest, frontierMarshalLayers_eq_onRequest]
      using hlen (frontierParsedRequest x)

/-- Run the native evaluator directly from the parsed request representation. -/
theorem computableInO_frontierEvalParsedRequest :
    ∃ g dv dr a b c d e K : ℕ,
      ComputableInO (fun x : LayeredProgram × List Bool => x.1.eval x.2)
        frontierParsedRequestEncoding encBits
        (fun x => (frontierParsedRequestEncoding x).length +
          frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x))
        (fun x => (frontierParsedRequestEncoding x).length +
          frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x)) := by
  obtain ⟨g, dv, dr, a, b, c, d, e, K, scale, hloop⟩ := computableInTimeAndSpace_frontierLayerLoop
  let B := frontierLayerLoopBudget g dv dr a b c d e K
  have h : ComputableInO frontierLayerLoop frontierLayerLoopEncoding frontierLayerStateEncoding B B :=
    ComputableInO.of_bounds hloop scale
      (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (B x)))
      (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (B x)))
      (fun x => (hloop.length_le x).trans (Nat.mul_le_mul_left _ (Nat.le_succ (B x))))
  have hvalues := (ComputableInO.snd encUnary encBits).comp_linear h
  refine ⟨g, dv, dr, a, b, c, d, e, K,
    (hvalues.comp' computableInO_frontierMarshalRequest).of_enc_eq fun x => ?_⟩
  exact congrArg (fun s : FrontierLayerState => encBits s.2)
    (frontierLayerLoop_eq_onRequest x.1 x.2).symm

end PCP.BGHSV05
