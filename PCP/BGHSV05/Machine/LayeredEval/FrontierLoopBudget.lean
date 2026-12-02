import PCP.BGHSV05.Machine.LayeredEval.FrontierRawEval
import PCP.BGHSV05.Machine.LayeredEval.FrontierBudget

/-! Relate the compiled evaluator's intermediate encodings to the original request. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- The parsed representation of a layer occupies at most a constant multiple of
its original wire length. -/
theorem frontierLayerEncoding_length_le :
    ∃ c : ℕ, ∀ layer : List LayerGate,
      (frontierLayerEncoding (layer.map parserGateFields)).length ≤ c * ((encodeLayer layer).length + 1) := by
  obtain ⟨c, hc⟩ := computableInO_groupEvaluatorPayloads.length_le
  refine ⟨c, fun layer => ?_⟩
  have h := hc (parserLayerPayloads layer)
  simp only [Function.comp_apply, length_encList_eq_frameTokenizerWire] at h
  rw [show frameTokenizerWire (parserLayerPayloads layer) = encodeLayer layer from
    parserLayerPayloads_wire layer] at h
  rw [show groupEvaluatorFields (0, 0, 0) ((parserLayerPayloads layer).map classifyEvaluatorPayload) =
    layer.map parserGateFields ++ [(5, 0, 0)] by
      simpa only [List.append_nil, groupEvaluatorFields] using groupEvaluatorFields_layer layer []] at h
  have hsub := length_encList_sublist parserRecordEncoding
    (List.sublist_append_left (layer.map parserGateFields) [(5, 0, 0)])
  exact hsub.trans h

theorem frontierClampedGateFieldsBudget_layer_le (g dv dr a b c d e K : ℕ) :
    ∃ C : ℕ, ∀ l (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool),
      evalPotential (layer :: rest, v) ≤ 3 * l →
      frontierClampedGateFieldsBudget g dv dr a b c d e K
        (bodyWidth l, v, layer.map parserGateFields) ≤
      C * (layerCharge layer v * (bodyWidth l + 1) ^
        max (max dv dr + 1) (max (max a (max b c) + 2) (max d e))) := by
  obtain ⟨k, hk⟩ := frontierLayerEncoding_length_le
  let D₁ := max dv dr + 1
  let D₂ := max (max a (max b c) + 2) (max d e)
  let D := max D₁ D₂
  let E := 44 + 4 ^ dv + 9 ^ dr
  let F := 144 * (49 + K) ^ D₂
  refine ⟨(39 + g) * (k + 5) + 2 * E + F + 1, ?_⟩
  intro l layer rest v h
  let w := bodyWidth l
  let W := w + 1
  let A := layerCharge layer v
  let M := A * W ^ D
  let fields := layer.map parserGateFields
  let gates := layer.map emitGateData
  let clipped := (w, v, gates.map (clampEmitGateData v.length))
  obtain ⟨hv, hs⟩ := layerRecordAddresses_fit h
  have hg : gates.length < 2 ^ w := by
    simp only [gates, List.length_map, w]
    omega
  have hcount : v.length + gates.length + 2 ≤ A := by
    have := three_mul_length_lt_encodeLayer layer
    simp only [A, layerCharge, gates, List.length_map]
    omega
  have hcode : ∀ q ∈ gates, q.2.2 ≤ 5 := by
    intro q hq
    obtain ⟨gate, _, rfl⟩ := List.mem_map.mp hq
    rw [← gateOfParserGateFields gate, emitGateData_gateOfFields]
    exact emitGateDataFromFields_opcode_le _
  have hproj : fields.map emitGateDataFromFields = gates := by
    simp only [fields, gates, List.map_map]
    apply List.map_congr_left
    intro g _
    have h := emitGateData_gateOfFields (parserGateFields g).1
      (parserGateFields g).2.1 (parserGateFields g).2.2
    rw [gateOfParserGateFields] at h
    exact h.symm
  have hwidth : 1 ≤ W := by unfold W; omega
  have hpow (i : ℕ) (hi : i ≤ D) : W ^ i ≤ W ^ D := Nat.pow_le_pow_right hwidth hi
  have hAW : A * W ≤ M := Nat.mul_le_mul_left _ (by
    simpa only [pow_one] using hpow 1 (by unfold D D₁; omega))
  have hA : A ≤ A * W := Nat.le_mul_of_pos_right _ hwidth
  have hW : W ≤ A * W := Nat.le_mul_of_pos_left _ (one_le_layerCharge layer v)
  have hL : (encList emitGateDataEncoding fields).length ≤ k * A := by
    exact (hk layer).trans (Nat.mul_le_mul_left _ (by unfold A layerCharge; omega))
  have hInput : (emitMergedInputEncoding (w, v, fields)).length ≤ (k + 5) * M := by
    simp only [emitMergedInputEncoding, length_encPair, encUnary_apply,
      List.length_replicate, encBits_apply]
    have hk' := Nat.mul_le_mul_left k (hA.trans hAW)
    have hv' : v.length ≤ M := (show v.length ≤ A by unfold A layerCharge; omega).trans (hA.trans hAW)
    have hw' := hW.trans hAW
    rw [Nat.add_mul]
    unfold W at hw'
    omega
  have hclip := clampEmitMergedBudget_projected_le v fields hv
  have ht : (fields.length + 1) * (w + 1) ≤ M := by
    refine (Nat.mul_le_mul_right W ?_).trans hAW
    simpa only [fields, gates, List.length_map] using (show gates.length + 1 ≤ A by omega)
  have hclip' : clampEmitMergedBudget (w, v, gates) ≤ 35 * ((k + 5) * M) + M := by
    rw [hproj] at hclip
    exact hclip.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hInput) ht)
  have hEmit : emitMergedBudget dv dr clipped ≤ E * M :=
    (emitMergedBudget_clamp_le dv dr v gates hv hg hcode).trans <|
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hcount (hpow _ (Nat.le_max_left _ _)))
  have hApply : emitApplyInputBudget dv dr clipped ≤ 2 * (E * M) := by
    have hn : (emitMergedInputEncoding clipped).length ≤ emitMergedBudget dv dr clipped := by
      unfold emitMergedBudget
      omega
    unfold emitApplyInputBudget
    omega
  have hSort : frontierFinishLayerBudget a b c d e K (emitApplyInput clipped) ≤ F * M := by
    change frontierFinishLayerBudget a b c d e K
      (emitApplyInput (w, v, gates.map (clampEmitGateData v.length))) ≤ _
    rw [emitApplyInput_clamp _ _ _ _ le_rfl]
    exact (frontierFinishLayerBudget_at_bodyWidth a b c d e K l layer v).trans <|
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_left (by unfold W w bodyWidth; omega) _).trans (hpow _ (Nat.le_max_right _ _)))
  have hfields : (encList emitGateDataEncoding fields).length ≤ (k + 5) * M := by
    refine le_trans ?_ hInput
    simp only [emitMergedInputEncoding, length_encPair]
    omega
  change frontierClampedGateFieldsBudget g dv dr a b c d e K (w, v, fields) ≤
    ((39 + g) * (k + 5) + 2 * E + F + 1) * M
  unfold frontierClampedGateFieldsBudget
  dsimp only
  rw [hproj]
  change 3 * (emitMergedInputEncoding (w, v, fields)).length +
    (g + 1) * (encList emitGateDataEncoding fields).length + clampEmitMergedBudget (w, v, gates) +
    emitApplyInputBudget dv dr clipped + frontierFinishLayerBudget a b c d e K (emitApplyInput clipped) ≤ _
  have hf := Nat.mul_le_mul_left (g + 1) hfields
  rw [show ((39 + g) * (k + 5) + 2 * E + F + 1) * M =
    3 * ((k + 5) * M) + (g + 1) * ((k + 5) * M) + (35 * ((k + 5) * M) + M) +
      2 * (E * M) + F * M by ring]
  omega

theorem frontierLayerRoundCharge_layer_le (g dv dr a b c d e K : ℕ) :
    ∃ C : ℕ, ∀ l (layer : List LayerGate) (rest : LayeredProgram) (v : List Bool),
      evalPotential (layer :: rest, v) ≤ 3 * l →
      frontierLayerRoundCharge g dv dr a b c d e K
        ((bodyWidth l, v), [layer.map parserGateFields]) 0 ≤
      C * (layerCharge layer v * (bodyWidth l + 1) ^
        max (max dv dr + 1) (max (max a (max b c) + 2) (max d e))) := by
  obtain ⟨C, hC⟩ := frontierClampedGateFieldsBudget_layer_le g dv dr a b c d e K
  obtain ⟨c₀, h₀⟩ := frontierLayerEncoding_length_le
  refine ⟨2 * C + 7 * c₀ + 54, fun l layer rest v h => ?_⟩
  let w := bodyWidth l
  let W := w + 1
  let D := max (max dv dr + 1) (max (max a (max b c) + 2) (max d e))
  let A := layerCharge layer v
  let M := A * W ^ D
  let row := layer.map parserGateFields
  have hbudget : frontierClampedGateFieldsBudget g dv dr a b c d e K (w, v, row) ≤ C * M :=
    hC l layer rest v h
  have hnext := frontierLayerNext_eq l layer rest v h
  have hwidth : 1 ≤ W := by unfold W; omega
  have hAW : A * W ≤ M := Nat.mul_le_mul_left _ (by
    simpa only [pow_one] using (Nat.pow_le_pow_right hwidth (show 1 ≤ D by unfold D; omega)))
  have hA : A ≤ M := (Nat.le_mul_of_pos_right _ hwidth).trans hAW
  have hw : w + 1 ≤ M := (Nat.le_mul_of_pos_left _ (one_le_layerCharge layer v)).trans hAW
  have hv : v.length ≤ M := (show v.length ≤ A by unfold A layerCharge; omega).trans hA
  have hg : layer.length ≤ M := (show layer.length ≤ A by
    have := three_mul_length_lt_encodeLayer layer
    unfold A layerCharge
    omega).trans hA
  have hr : (frontierLayerEncoding row).length ≤ c₀ * M :=
    (h₀ layer).trans (Nat.mul_le_mul_left _ ((show (encodeLayer layer).length + 1 ≤ A by
      unfold A layerCharge; omega).trans hA))
  change frontierLayerRoundCharge g dv dr a b c d e K ((w, v), [row]) 0 ≤
    (2 * C + 7 * c₀ + 54) * M
  change frontierLayerNext ((w, v), row) = (w, layer.map (LayerGate.eval v)) at hnext
  simp only [frontierLayerRoundCharge, streamState_zero, List.getD_cons_zero]
  rw [hnext]
  simp only [length_encPair, frontierLayerStateEncoding, encBits_apply, encUnary_apply,
    List.length_replicate, List.length_map]
  rw [show (2 * C + 7 * c₀ + 54) * M = 2 * (C * M) + 7 * (c₀ * M) + 54 * M by ring]
  omega

theorem frontierLayerRoundCharge_sum_quasilinear (g dv dr a b c d e K : ℕ) :
    ∃ C : ℕ, ∀ l (program : LayeredProgram) (v : List Bool), evalPotential (program, v) ≤ 3 * l →
      (∑ j ∈ Finset.range program.length, frontierLayerRoundCharge g dv dr a b c d e K
        ((bodyWidth l, v), program.map (List.map parserGateFields)) j) ≤
      C * (3 * l * (bodyWidth l + 1) ^
        max (max dv dr + 1) (max (max a (max b c) + 2) (max d e))) := by
  obtain ⟨C, hC⟩ := frontierLayerRoundCharge_layer_le g dv dr a b c d e K
  refine ⟨C, fun l program v h => ?_⟩
  let D := max (max dv dr + 1) (max (max a (max b c) + 2) (max d e))
  let W := (bodyWidth l + 1) ^ D
  let cost := fun (layer : List LayerGate) (values : List Bool) => frontierLayerRoundCharge g dv dr a b c d e K
    ((bodyWidth l, values), [layer.map parserGateFields]) 0
  have hrun (p : LayeredProgram) (values : List Bool) (hp : evalPotential (p, values) ≤ 3 * l) :
      layerRunCost cost p values ≤ C * (evalPotential (p, values) * W) := by
    induction p generalizing values with
    | nil => exact Nat.zero_le _
    | cons layer rest ih =>
      let next := layer.map (LayerGate.eval values)
      have hstep := evalPotential_step layer rest values
      rw [layerStep_cons] at hstep
      change layerCharge layer values + evalPotential (rest, next) ≤ _ at hstep
      have hrest := (Nat.le_add_left (evalPotential (rest, next)) _).trans (hstep.trans hp)
      have hrow : cost layer values ≤ C * (layerCharge layer values * W) := hC l layer rest values hp
      calc
        _ ≤ C * (layerCharge layer values * W) + C * (evalPotential (rest, next) * W) :=
          Nat.add_le_add hrow (ih next hrest)
        _ = C * ((layerCharge layer values + evalPotential (rest, next)) * W) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hstep)
  rw [frontierLayerRoundCharge_sum g dv dr a b c d e K l program v h]
  exact (hrun program v h).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W h))

theorem frontierLayerStreamState_length_le (l : ℕ) (program : LayeredProgram) (v : List Bool)
    (h : evalPotential (program, v) ≤ 3 * l) (j : ℕ) :
    (frontierLayerStateEncoding (streamState (bodyWidth l, v) frontierLayerNext
      (program.map (List.map parserGateFields)) j)).length ≤ 2 * bodyWidth l + 1 + 3 * l := by
  induction program generalizing v j with
  | nil =>
    have hv : v.length ≤ 3 * l := (Nat.le_add_left _ _).trans h
    simp only [List.map_nil, streamState, List.take_nil, List.foldl_nil,
      frontierLayerStateEncoding, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  | cons layer rest ih =>
    cases j with
    | zero =>
      have hv : v.length ≤ 3 * l := (Nat.le_add_left _ _).trans h
      simp only [streamState_zero, frontierLayerStateEncoding, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      omega
    | succ j =>
      have hstep := evalPotential_step layer rest v
      rw [layerStep_cons] at hstep
      have hv : evalPotential (rest, layer.map (LayerGate.eval v)) ≤ 3 * l :=
        (Nat.le_add_left _ _).trans (hstep.trans h)
      simpa only [streamState, List.map_cons, List.take_succ_cons, List.foldl_cons,
        frontierLayerNext_eq l layer rest v h] using ih _ hv j

theorem frontierDecodedRequestEncoding_length_le :
    ∃ C : ℕ, ∀ x : LayeredProgram × List Bool,
      (frontierLayerLoopEncoding (frontierDecodedRequest x)).length ≤
        C * ((frontierRawRequestEncoding x).length + 1) := by
  obtain ⟨c, hc⟩ := computableInO_frontierMarshalRequest.length_le
  obtain ⟨d, hd⟩ := frontierParsedRequestEncoding_length_le
  refine ⟨c * (d + 1), fun x => (hc x).trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h := hd x
  change (frontierParsedRequestEncoding x).length ≤ d * ((frontierRawRequestEncoding x).length + 1) at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem frontierLayerLoopWidth_request_le :
    ∃ C : ℕ, ∀ x : LayeredProgram × List Bool,
      frontierLayerLoopWidth (frontierDecodedRequest x) ≤ C * ((frontierRawRequestEncoding x).length + 1) := by
  obtain ⟨c, hc⟩ := frontierDecodedRequestEncoding_length_le
  refine ⟨c + 9, fun ⟨program, v⟩ => ?_⟩
  let l := (encodeRequest program v).length
  let rows := program.map (List.map parserGateFields)
  have hstate : (Finset.range (rows.length + 1)).sup (fun j =>
      (frontierLayerStateEncoding (streamState (bodyWidth l, v) frontierLayerNext rows j)).length) ≤
      2 * bodyWidth l + 1 + 3 * l := by
    apply Finset.sup_le
    intro j _
    exact frontierLayerStreamState_length_le l program v (evalPotential_le_length program v) j
  have hrows : listMax (fun row => (frontierLayerEncoding row).length) rows ≤
      (frontierLayerLoopEncoding (frontierDecodedRequest (program, v))).length := by
    apply listMax_le
    intro row hr
    refine (SizedListEncoding.length_elem_le (encA := frontierLayerEncoding)
      (encL := encList frontierLayerEncoding) rows row hr).trans ?_
    change (encList frontierLayerEncoding rows).length ≤
      (encPair frontierLayerStateEncoding (encList frontierLayerEncoding) ((bodyWidth l, v), rows)).length
    rw [length_encPair]
    change _ ≤ 2 * (frontierLayerStateEncoding (bodyWidth l, v)).length + 1 +
      (encList frontierLayerEncoding rows).length
    omega
  have hloop := hc (program, v)
  change _ ≤ c * (l + 1) at hloop
  have hw : Nat.log 2 (l + 1) ≤ l + 1 := Nat.log_le_self _ _
  change (Finset.range (rows.length + 1)).sup (fun j =>
      (frontierLayerStateEncoding (streamState (bodyWidth l, v) frontierLayerNext rows j)).length) +
    listMax (fun row => (frontierLayerEncoding row).length) rows ≤ (c + 9) * (l + 1)
  rw [Nat.add_mul]
  have hs : 2 * bodyWidth l + 1 + 3 * l ≤ 9 * (l + 1) := by unfold bodyWidth; omega
  omega

def frontierEvaluatorBudget (D : ℕ) (x : LayeredProgram × List Bool) : ℕ :=
  let l := (frontierRawRequestEncoding x).length
  (l + 1) * (bodyWidth l + 1) ^ D

/-- The raw evaluator runs in quasi-linear time and space on the request wire. -/
theorem computableInO_frontierEvalRawRequest_quasilinear :
    ∃ D : ℕ, ComputableInO (fun x : LayeredProgram × List Bool => x.1.eval x.2)
      frontierRawRequestEncoding encBits (frontierEvaluatorBudget D) (frontierEvaluatorBudget D) := by
  obtain ⟨g, dv, dr, a, b, c, d, e, K, h⟩ := computableInO_frontierEvalRawRequest
  obtain ⟨c₀, h₀⟩ := frontierParsedRequestEncoding_length_le
  obtain ⟨c₁, h₁⟩ := frontierDecodedRequestEncoding_length_le
  obtain ⟨c₂, h₂⟩ := frontierLayerLoopWidth_request_le
  obtain ⟨c₃, h₃⟩ := frontierLayerRoundCharge_sum_quasilinear g dv dr a b c d e K
  let D := max (max dv dr + 1) (max (max a (max b c) + 2) (max d e))
  have hbound (x : LayeredProgram × List Bool) : (frontierRawRequestEncoding x).length +
      ((frontierPayloadRequestEncoding x).length + ((frontierParsedRequestEncoding x).length +
        frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x))) ≤
      (22 + c₀ + c₁ + c₂ + 3 * c₃) * frontierEvaluatorBudget D x := by
    rcases x with ⟨program, v⟩
    let l := (encodeRequest program v).length
    let W := (bodyWidth l + 1) ^ D
    let B := frontierEvaluatorBudget D (program, v)
    have hL : l + 1 ≤ B := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hpayload : (frontierPayloadRequestEncoding (program, v)).length ≤ 19 * B :=
      (frontierPayloadRequestEncoding_length_le program v).trans <|
        (show 6 * l + 19 ≤ 19 * (l + 1) by omega).trans (Nat.mul_le_mul_left _ hL)
    have hp := (h₀ (program, v)).trans (Nat.mul_le_mul_left _ hL)
    have hi := (h₁ (program, v)).trans (Nat.mul_le_mul_left _ hL)
    have hw := (h₂ (program, v)).trans (Nat.mul_le_mul_left _ hL)
    have hsum := h₃ l program v (evalPotential_le_length program v)
    have hsum' : c₃ * (3 * l * W) ≤ (3 * c₃) * B := by
      change c₃ * (3 * l * W) ≤ (3 * c₃) * ((l + 1) * W)
      calc
        _ ≤ c₃ * (3 * (l + 1) * W) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
        _ = _ := by ring
    have hsumB := hsum.trans hsum'
    change l + 1 ≤ B at hL
    change l + ((frontierPayloadRequestEncoding (program, v)).length +
      ((frontierParsedRequestEncoding (program, v)).length +
        frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest (program, v)))) ≤ _
    unfold frontierLayerLoopBudget
    simp only [frontierDecodedRequest, List.length_map] at hi hw ⊢
    change (∑ j ∈ Finset.range program.length, frontierLayerRoundCharge g dv dr a b c d e K
      ((bodyWidth (encodeRequest program v).length, v), program.map (List.map parserGateFields)) j) ≤
      (3 * c₃) * B at hsumB
    change _ ≤ (22 + c₀ + c₁ + c₂ + 3 * c₃) * B
    rw [show (22 + c₀ + c₁ + c₂ + 3 * c₃) * B =
      22 * B + c₀ * B + c₁ * B + c₂ * B + (3 * c₃) * B by ring]
    omega
  refine ⟨D, h.mono (22 + c₀ + c₁ + c₂ + 3 * c₃) (fun x => ?_) (fun x => ?_)⟩
  all_goals exact (hbound x).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

end PCP.BGHSV05
