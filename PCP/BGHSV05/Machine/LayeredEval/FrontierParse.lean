import PCP.BGHSV05.Machine.LayeredEval.FrontierGate
import PCP.BGHSV05.Machine.Radix.FrontierMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Native lexical analysis for the framed fields of the layered evaluator. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- A classified payload is a binary numeral, a layer/program marker, or malformed. The
Boolean tag distinguishes the markers from wire numerals with the same numerical value. -/
def classifyEvaluatorPayload (bits : List Bool) : Option (ℕ × Bool) :=
  if bits = [false] then some (0, true)
  else if bits = [true, false] then some (1, true)
  else (bghsv2DecodeNatFrame (bghsv2Frame bits)).map fun p => (p.1, false)

abbrev evaluatorPayloadEncoding : Option (ℕ × Bool) ↪ List Bool :=
  encOption (encPair encNat encBool)

theorem classifyEvaluatorPayload_nat (n : ℕ) :
    classifyEvaluatorPayload (Computability.encodeNat n) = some (n, false) := by
  have h := eccCanonicalBinary_encodeNat n
  have h₁ : Computability.encodeNat n ≠ [false] := by
    intro he
    rw [he] at h
    contradiction
  have h₂ : Computability.encodeNat n ≠ [true, false] := by
    intro he
    rw [he] at h
    contradiction
  have hd : bghsv2DecodeNatFrame (bghsv2Frame (Computability.encodeNat n)) = some (n, []) :=
    bghsv2DecodeNatFrame_eq_some_iff.mpr (by simp)
  simp [classifyEvaluatorPayload, h₁, h₂, hd]

theorem computableInO_classifyEvaluatorPayload :
    ComputableInO classifyEvaluatorPayload encBits evaluatorPayloadEncoding
      List.length List.length := by
  open ComputableInO in
  have hread := computableInO_bghsv2DecodeNatFrame.comp_linear computableInO_bghsv2Frame
  have hnum := (hread.optionGetD (0, [])).fst'
  have hnormal := hread.optionIsSome.ite
    (some'.comp_linear (hnum.prod (const (encMid := encBool) false)))
    (const (encMid := evaluatorPayloadEncoding) none)
  have hcopy : ComputableInO (fun w : List Bool => w) encBits encBits List.length List.length := id'
  have hlayer := computableInO_eccCompareBits.comp_linear (hcopy.prod (const [false]))
  have hprog := computableInO_eccCompareBits.comp_linear (hcopy.prod (const [true, false]))
  have h := hlayer.ite (const (encMid := evaluatorPayloadEncoding) (some (0, true)))
    (hprog.ite (const (encMid := evaluatorPayloadEncoding) (some (1, true))) hnormal)
  refine (h.of_enc_eq fun w => ?_).mono 7 (fun w => ?_) (fun w => ?_)
  · by_cases hl : w = [false]
    · simp [classifyEvaluatorPayload, hl]
    · by_cases hp : w = [true, false]
      · simp [classifyEvaluatorPayload, hp]
      · cases hd : bghsv2DecodeNatFrame (bghsv2Frame w) with
        | none => simp [classifyEvaluatorPayload, hl, hp, Function.comp_apply, hd]
        | some p => simp [classifyEvaluatorPayload, hl, hp, Function.comp_apply, hd]
  all_goals simp only [encBits_apply]; split <;> repeat' (first | omega | split)

/-- Classify a batch by streaming over the individual bounded-width payloads. -/
theorem computableInO_classifyEvaluatorPayloads :
    ∃ d : ℕ, ComputableInO (List.map classifyEvaluatorPayload) (encList encBits)
      (encList evaluatorPayloadEncoding) (recordMapBudget encBits d) (recordMapBudget encBits d) := by
  have hb : PolyBounded (fun w : List Bool => (encBits w).length) List.length :=
    .of_forall_le 1 1 (fun _ => by simp [encBits_apply])
  exact computableInO_mapRecords (computableInO_classifyEvaluatorPayload.computableInPolyTime hb hb)

/-- Three-field records use opcode tags 5 and 6 for layer and program boundaries. Tag 7 marks
the first malformed token or unexpected field. -/
abbrev ParserRecord := ℕ × ℕ × ℕ

abbrev parserRecordEncoding : ParserRecord ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- The scanner retains the gate tag and its first argument. Phases 0, 1 and 2 expect the tag,
first and second arguments. Phase 3 is terminal. -/
abbrev ParserFields := ℕ × ℕ × ℕ

abbrev ParserRound := ParserFields × Option (ℕ × Bool)

abbrev parserRoundEncoding : ParserRound ↪ List Bool :=
  encPair parserRecordEncoding evaluatorPayloadEncoding

def parserFieldValue (p : ParserRound) : ℕ := (p.2.getD (0, false)).1

def parserOrdinary (p : ParserRound) : Bool :=
  p.2.isSome && !(p.2.getD (0, false)).2

def parserNumericNext (p : ParserRound) : ParserFields :=
  if p.1.1 < 1 then
    if parserFieldValue p < 5 then (1, parserFieldValue p, 0) else (3, 0, 0)
  else if p.1.1 < 2 then (2, p.1.2.1, parserFieldValue p)
  else if p.1.1 < 3 then (0, 0, 0)
  else (3, 0, 0)

def parserMarkerIsLayer (p : ParserRound) : Bool :=
  (p.2.getD (0, false)).2 && decide (parserFieldValue p < 1)

def parserFieldNext (p : ParserRound) : ParserFields :=
  if parserOrdinary p then parserNumericNext p
  else if p.1.1 < 1 ∧ parserMarkerIsLayer p then (0, 0, 0)
  else (3, 0, 0)

def parserFieldEmit (p : ParserRound) : List ParserRecord :=
  if p.1.1 < 3 then
    if parserOrdinary p then
      if p.1.1 < 1 then
        if parserFieldValue p < 5 then [] else [(7, 0, 0)]
      else if p.1.1 < 2 then [] else [(p.1.2.1, p.1.2.2, parserFieldValue p)]
    else if p.1.1 < 1 ∧ (p.2.getD (0, false)).2 then
      if parserMarkerIsLayer p then [(5, 0, 0)] else [(6, 0, 0)]
    else [(7, 0, 0)]
  else []

theorem computableInPolyTime_parserRoundBase :
    ComputableInPolyTime parserFieldValue parserRoundEncoding encNat ∧
    ComputableInPolyTime parserOrdinary parserRoundEncoding encBool ∧
    ComputableInPolyTime parserMarkerIsLayer parserRoundEncoding encBool := by
  open ComputableInPolyTime in
  have hp := snd parserRecordEncoding evaluatorPayloadEncoding
  have hget := (ComputableInDegree.optionGetD (encPair encNat encBool) (0, false)).computableInPolyTime
  have hval := hget.comp hp
  have hv : ComputableInPolyTime parserFieldValue parserRoundEncoding encNat :=
    hval.fst'.of_enc_eq fun _ => rfl
  have ho : ComputableInPolyTime parserOrdinary parserRoundEncoding encBool :=
    (hp.optionIsSome.bool_and' (bool_not.comp hval.snd')).of_enc_eq fun _ => rfl
  exact ⟨hv, ho, (hval.snd'.bool_and' (binary_lt' hv (const 1))).of_enc_eq fun _ => rfl⟩

theorem computableInPolyTime_parserFieldNext :
    ComputableInPolyTime parserFieldNext parserRoundEncoding parserRecordEncoding := by
  open ComputableInPolyTime in
  obtain ⟨hv, ho, hl⟩ := computableInPolyTime_parserRoundBase
  have hs := fst parserRecordEncoding evaluatorPayloadEncoding
  have hphase := hs.fst'
  have htag := hs.snd'.fst'
  have h₁ := binary_lt' hphase (const 1)
  have h₂ := binary_lt' hphase (const 2)
  have h₃ := binary_lt' hphase (const 3)
  have htagRange := binary_lt' hv (const 5)
  have hdead := const (encIn := parserRoundEncoding) (encOut := parserRecordEncoding) (3, 0, 0)
  have hstart := const (encIn := parserRoundEncoding) (encOut := parserRecordEncoding) (0, 0, 0)
  have hstartTag := (const (encOut := encNat) 1).prod (hv.prod (const (encOut := encNat) 0))
  have hstartArg := (const (encOut := encNat) 2).prod (htag.prod hv)
  have hnum := h₁.ite_decide (htagRange.ite_decide hstartTag hdead)
    (h₂.ite_decide hstartArg (h₃.ite_decide hstart hdead))
  have hm := h₁.bool_and' hl
  refine (ho.ite hnum (hm.ite hstart hdead)).of_enc_eq fun p => ?_
  by_cases hp : p.1.1 < 1 <;> simp [parserFieldNext, parserNumericNext, hp]

theorem computableInPolyTime_parserFieldEmit :
    ComputableInPolyTime parserFieldEmit parserRoundEncoding (encList parserRecordEncoding) := by
  open ComputableInPolyTime in
  obtain ⟨hv, ho, hl⟩ := computableInPolyTime_parserRoundBase
  have hs := fst parserRecordEncoding evaluatorPayloadEncoding
  have hphase := hs.fst'
  have htag := hs.snd'.fst'
  have ha := hs.snd'.snd'
  have h₁ := binary_lt' hphase (const 1)
  have h₂ := binary_lt' hphase (const 2)
  have h₃ := binary_lt' hphase (const 3)
  have htagRange := binary_lt' hv (const 5)
  have hnone := const (encIn := parserRoundEncoding) (encOut := encList parserRecordEncoding) []
  have herr := const (encIn := parserRoundEncoding) (encOut := encList parserRecordEncoding)
    [(7, 0, 0)]
  have hgate := (htag.prod (ha.prod hv)).cons' hnone
  have hnum := h₁.ite_decide (htagRange.ite_decide hnone herr) (h₂.ite_decide hnone hgate)
  have hp := snd parserRecordEncoding evaluatorPayloadEncoding
  have hget := (ComputableInDegree.optionGetD (encPair encNat encBool) (0, false)).computableInPolyTime
  have hmark := (hget.comp hp).snd'
  have hhead := h₁.bool_and' hmark
  have hstop := hl.ite (const (encOut := encList parserRecordEncoding) [(5, 0, 0)])
    (const [(6, 0, 0)])
  refine (h₃.ite_decide (ho.ite hnum (hhead.ite hstop herr)) hnone).of_enc_eq fun p => ?_
  by_cases hp : p.1.1 < 1 <;> simp [parserFieldEmit, hp]

def groupEvaluatorFields (s : ParserFields) : List (Option (ℕ × Bool)) → List ParserRecord
  | [] => []
  | p :: ps => parserFieldEmit (s, p) ++ groupEvaluatorFields (parserFieldNext (s, p)) ps

theorem groupEvaluatorFields_stream (s : ParserFields) (ts : List (Option (ℕ × Bool))) :
    encList parserRecordEncoding (groupEvaluatorFields s ts) =
      streamEmit parserFieldNext (fun p => encList parserRecordEncoding (parserFieldEmit p)) s ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => rw [groupEvaluatorFields, encList_append, streamEmit, ih]

theorem parserFieldValue_length (p : ParserRound) :
    (encNat (parserFieldValue p)).length ≤ (evaluatorPayloadEncoding p.2).length := by
  cases h : p.2 with
  | none => simp [parserFieldValue, h]
  | some t =>
    obtain ⟨n, b⟩ := t
    simp [parserFieldValue, h, evaluatorPayloadEncoding, encOption, encPair, length_frame]
    omega

def ParserFieldsBounded (B : ℕ) (s : ParserFields) : Prop :=
  s.1 ≤ 3 ∧ (encNat s.2.1).length ≤ B ∧ (encNat s.2.2).length ≤ B

theorem parserFieldNext_bounded {B : ℕ} {s : ParserFields} {p : Option (ℕ × Bool)}
    (hs : ParserFieldsBounded B s) (hp : (evaluatorPayloadEncoding p).length ≤ B) :
    ParserFieldsBounded B (parserFieldNext (s, p)) := by
  have hn := (parserFieldValue_length (s, p)).trans hp
  unfold parserFieldNext parserNumericNext
  have hn' : (parserFieldValue (s, p)).bits.length ≤ B := hn
  have ha : s.2.1.bits.length ≤ B := hs.2.1
  split_ifs <;> simp [ParserFieldsBounded, ha, hn']

theorem parser_streamState_bounded {B : ℕ} (ts : List (Option (ℕ × Bool)))
    (j : ℕ) (s : ParserFields) (hs : ParserFieldsBounded B s)
    (ht : ∀ t ∈ ts, (evaluatorPayloadEncoding t).length ≤ B) :
    ParserFieldsBounded B (streamState s parserFieldNext ts j) := by
  unfold streamState
  have hfold (rs : List (Option (ℕ × Bool))) (s : ParserFields) (h : ParserFieldsBounded B s)
      (hr : ∀ r ∈ rs, (evaluatorPayloadEncoding r).length ≤ B) :
      ParserFieldsBounded B (rs.foldl (fun s t => parserFieldNext (s, t)) s) := by
    induction rs generalizing s with
    | nil => exact h
    | cons r rs ih =>
      exact ih _ (parserFieldNext_bounded h (hr r (by simp))) (fun q hq => hr q (by simp [hq]))
  exact hfold _ s hs fun t hm => ht t (List.mem_of_mem_take hm)

abbrev evaluatorFieldStreamEncoding :=
  encPair parserRecordEncoding (encList evaluatorPayloadEncoding)

def evaluatorFieldStreamWidth (p : ParserFields × List (Option (ℕ × Bool))) : ℕ :=
  3 * ((parserRecordEncoding p.1).length +
    listMax (fun t => (evaluatorPayloadEncoding t).length) p.2) + 7

theorem parser_streamState_length (p : ParserFields × List (Option (ℕ × Bool)))
    (j : ℕ) (hp : p.1.1 ≤ 3) :
    (parserRecordEncoding (streamState p.1 parserFieldNext p.2 j)).length ≤
      evaluatorFieldStreamWidth p := by
  let B := listMax (fun t => (evaluatorPayloadEncoding t).length) p.2 + (parserRecordEncoding p.1).length
  have ht (t : Option (ℕ × Bool)) (ht : t ∈ p.2) : (evaluatorPayloadEncoding t).length ≤ B :=
    (le_listMax (f := fun t => (evaluatorPayloadEncoding t).length) ht).trans (Nat.le_add_right _ _)
  let s := streamState p.1 parserFieldNext p.2 j
  have hi : ParserFieldsBounded B p.1 := by
    refine ⟨hp, ?_, ?_⟩ <;>
      unfold B <;> simp only [parserRecordEncoding, length_encPair] <;> omega
  have ⟨hq, htag, ha⟩ := parser_streamState_bounded p.2 j p.1 hi ht
  have hfinite := length_encNat_mono hq
  change (encNat s.1).length ≤ 2 at hfinite
  change (encNat s.2.1).length ≤ B at htag
  change (encNat s.2.2).length ≤ B at ha
  change (parserRecordEncoding s).length ≤ _
  simp only [evaluatorFieldStreamWidth, parserRecordEncoding, length_encPair]
  rw [show B = listMax (fun t => (evaluatorPayloadEncoding t).length) p.2 +
      (parserRecordEncoding p.1).length from rfl] at htag ha
  simp only [parserRecordEncoding, length_encPair, encNat_apply] at hfinite htag ha ⊢
  omega

def parserFieldInputEncoding : List (Option (ℕ × Bool)) ↪ List Bool :=
  (⟨fun ts => ((0, 0, 0), ts), fun _ _ h => congrArg Prod.snd h⟩ :
    List (Option (ℕ × Bool)) ↪ ParserFields × List (Option (ℕ × Bool))).trans
    evaluatorFieldStreamEncoding

def parserFieldInputWidth (ts : List (Option (ℕ × Bool))) : ℕ :=
  evaluatorFieldStreamWidth ((0, 0, 0), ts)

/-- The framed-token parser takes one streaming step per field and stores only a gate's pending
fields. Its input is the classified frame stream, with the raw program suffix handled separately. -/
theorem computableInTimeAndSpace_groupEvaluatorFields :
    ∃ c d, ComputableInTimeAndSpace (groupEvaluatorFields (0, 0, 0))
      parserFieldInputEncoding (encList parserRecordEncoding)
      (fun ts => c * ((parserFieldInputEncoding ts).length +
        (ts.length + 1) * (parserFieldInputWidth ts + 1) ^ d + 1))
      (fun ts => c * ((parserFieldInputWidth ts + 1) ^ d + 1)) := by
  exact ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := parserFieldInputEncoding) (fun _ => (0, 0, 0)) id (fun _ => rfl)
    computableInPolyTime_parserFieldNext computableInPolyTime_parserFieldEmit
    (g := groupEvaluatorFields (0, 0, 0)) (groupEvaluatorFields_stream (0, 0, 0))
    (lMax := parserFieldInputWidth)
    (fun ts j _ => parser_streamState_length ((0, 0, 0), ts) j (show (0 : ℕ) ≤ 3 by decide))
    (fun ts _ hj => by
      have h := le_listMax (f := fun t => (evaluatorPayloadEncoding t).length) (List.getElem_mem hj)
      unfold parserFieldInputWidth evaluatorFieldStreamWidth
      simp only [id_eq] at h ⊢
      omega)

def parserGateFields : LayerGate → ParserRecord
  | .const b => (0, b.toNat, 0)
  | .copy a => (1, a, 0)
  | .neg a => (2, a, 0)
  | .conj a b => (3, a, b)
  | .excl a b => (4, a, b)

def parserGatePayloads (g : LayerGate) : List (List Bool) :=
  g.fields.map Computability.encodeNat

def parserLayerPayloads (layer : List LayerGate) : List (List Bool) :=
  (layer.flatMap parserGatePayloads) ++ [[false]]

def parserProgramPayloads (program : LayeredProgram) : List (List Bool) :=
  (program.flatMap parserLayerPayloads) ++ [[true, false]]

theorem parserGatePayloads_wire (g : LayerGate) :
    ((parserGatePayloads g).map bghsv2Frame).flatten = g.encode := by
  rw [LayerGate.encode_eq_fields]
  simp only [parserGatePayloads, List.map_map]
  rfl

theorem parserLayerPayloads_wire (layer : List LayerGate) :
    ((parserLayerPayloads layer).map bghsv2Frame).flatten = encodeLayer layer := by
  simp only [parserLayerPayloads, encodeLayer, List.map_append, List.flatten_append,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  congr 1
  induction layer with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, parserGatePayloads_wire, ih]

theorem parserProgramPayloads_wire (program : LayeredProgram) :
    ((parserProgramPayloads program).map bghsv2Frame).flatten =
      (program.map encodeLayer).flatten ++ progTerm := by
  simp only [parserProgramPayloads, List.map_append, List.flatten_append,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  congr 1
  induction program with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, parserLayerPayloads_wire, ih]

theorem groupEvaluatorFields_gate (g : LayerGate) (rest : List (Option (ℕ × Bool))) :
    groupEvaluatorFields (0, 0, 0) ((parserGatePayloads g).map classifyEvaluatorPayload ++ rest) =
      parserGateFields g :: groupEvaluatorFields (0, 0, 0) rest := by
  cases g with
  | const b =>
    cases b <;> simp [parserGatePayloads, LayerGate.fields, classifyEvaluatorPayload_nat,
      groupEvaluatorFields, parserFieldNext, parserFieldEmit, parserOrdinary, parserNumericNext,
      parserFieldValue, parserGateFields]
  | copy a | neg a | conj a b | excl a b =>
    simp [parserGatePayloads, LayerGate.fields, classifyEvaluatorPayload_nat,
      groupEvaluatorFields, parserFieldNext, parserFieldEmit, parserOrdinary, parserNumericNext,
      parserFieldValue, parserGateFields]

theorem groupEvaluatorFields_layer (layer : List LayerGate) (rest : List (Option (ℕ × Bool))) :
    groupEvaluatorFields (0, 0, 0)
      ((parserLayerPayloads layer).map classifyEvaluatorPayload ++ rest) =
      layer.map parserGateFields ++ (5, 0, 0) :: groupEvaluatorFields (0, 0, 0) rest := by
  induction layer with
  | nil =>
    simp [parserLayerPayloads, classifyEvaluatorPayload, groupEvaluatorFields, parserFieldNext,
      parserFieldEmit, parserOrdinary, parserMarkerIsLayer, parserFieldValue]
  | cons g gs ih =>
    rw [show parserLayerPayloads (g :: gs) = parserGatePayloads g ++ parserLayerPayloads gs by
      simp [parserLayerPayloads, List.append_assoc]]
    rw [List.map_append, List.append_assoc, groupEvaluatorFields_gate, ih]
    rfl

/-- On a canonical request prefix, the parser preserves all layer boundaries and emits the
program boundary after the final layer. -/
theorem groupEvaluatorFields_program (program : LayeredProgram) :
    groupEvaluatorFields (0, 0, 0) ((parserProgramPayloads program).map classifyEvaluatorPayload) =
      (program.flatMap fun layer => layer.map parserGateFields ++ [(5, 0, 0)]) ++ [(6, 0, 0)] := by
  induction program with
  | nil =>
    simp [parserProgramPayloads, classifyEvaluatorPayload, groupEvaluatorFields, parserFieldEmit,
      parserOrdinary, parserMarkerIsLayer, parserFieldValue]
  | cons l ls ih =>
    rw [show parserProgramPayloads (l :: ls) = parserLayerPayloads l ++ parserProgramPayloads ls by
      simp [parserProgramPayloads, List.append_assoc]]
    rw [List.map_append, groupEvaluatorFields_layer, ih]
    simp [List.append_assoc]

end PCP.BGHSV05
