import PCP.BGHSV05.Machine.LayeredEval.FrontierApply
import PCP.BGHSV05.Machine.LayeredEval.FrontierEmit
import PCP.BGHSV05.Machine.LayeredEval.FrontierFetchRecords
import PCP.BGHSV05.Machine.LayeredEval.FrontierGateData
import PCP.BGHSV05.Machine.Radix.FrontierRecords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

/-! Assemble the layer evaluator's record passes once the input records have been emitted. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM LayerFetch

def sortApplyInput (x : ApplyInput) : ApplyInput :=
  ⟨(x.val.1, sortRawRecords (3 * x.val.1 + 1, x.val.2)), by
    rw [sortRawRecords_eq_radixPasses _ x.property]
    intro r hr
    exact x.property r ((perm_radixPasses _ _ _).mem_iff.mp hr)⟩

noncomputable def sortApplyInputBudget (a b c : ℕ) (x : ApplyInput) : ℕ :=
  3 * (applyInputEncoding x).length +
    sortRawRecordsBudget a b c (3 * x.val.1 + 1, x.val.2)

theorem computableInO_sortApplyInput :
    ∃ a b c : ℕ, ComputableInO sortApplyInput applyInputEncoding applyInputEncoding
      (sortApplyInputBudget a b c) (sortApplyInputBudget a b c) := by
  let E := encPair applyStateEncoding (encList encBits)
  let unbox (x : ApplyInput) : (ℕ × ApplyPending) × List (List Bool) :=
    ((x.val.1, none), x.val.2)
  have hstate := ComputableInDegree.fst applyStateEncoding (encList encBits)
  have hw := (ComputableInDegree.fst encUnary (encOption applyRecordEncoding)).comp hstate
  have hr := ComputableInDegree.snd applyStateEncoding (encList encBits)
  have h2w := ComputableInDegree.unaryAdd (d := 1) (e := 1) hw hw le_rfl le_rfl
  have h3w := ComputableInDegree.unaryAdd (d := 1) (e := 1) h2w hw le_rfl le_rfl
  have hrawWidth := ComputableInDegree.unary_succ.comp h3w
  have hconvert : ComputableInO (fun n => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.unaryToNat
  have hbinary := hconvert.comp_linear hrawWidth.inO_one
  obtain ⟨a, b, c, hsort⟩ := computableInO_sortRawRecords
  have hsorted := hsort.comp' (hbinary.prod hr.inO_one)
  have hboxed := hstate.inO_one.prod hsorted
  have h := (hboxed.of_encIn_eq (encD := applyInputEncoding) unbox (fun _ => rfl)).of_enc_eq
    (encC := applyInputEncoding) (g := sortApplyInput) fun x => by
      change E ((x.val.1, none), sortRawRecords (3 * x.val.1 + 1, x.val.2)) =
        E ((x.val.1, none), sortRawRecords (x.val.1 + x.val.1 + x.val.1 + 1, x.val.2))
      rw [show x.val.1 + x.val.1 + x.val.1 + 1 = 3 * x.val.1 + 1 by omega]
  refine ⟨a, b, c, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    have hwidth : x.val.1 + x.val.1 + x.val.1 + 1 = 3 * x.val.1 + 1 := by omega
    simp only [Function.comp_apply, unbox, hwidth, Nat.one_mul]
    change (applyInputEncoding x).length + ((applyInputEncoding x).length +
      (applyInputEncoding x).length + _) ≤ _
    unfold sortApplyInputBudget
    omega

def fetchApplyInput (x : ApplyInput) : ApplyInput :=
  ⟨(x.val.1, fetchStream x.val.1 false x.val.2), fun r hr => width_fetchStream _ _ _ r hr⟩

noncomputable def fetchApplyInputBudget (d : ℕ) (x : ApplyInput) : ℕ :=
  2 * (applyInputEncoding x).length +
    (fetchInputEncoding ⟨((x.val.1, false), x.val.2), x.property⟩).length +
    (x.val.2.length + 1) * (3 * x.val.1 + 3) ^ d

theorem computableInO_fetchApplyInput :
    ∃ d : ℕ, ComputableInO fetchApplyInput applyInputEncoding applyInputEncoding
      (fetchApplyInputBudget d) (fetchApplyInputBudget d) := by
  let E := encPair applyStateEncoding (encList encBits)
  let unbox (x : ApplyInput) : (ℕ × ApplyPending) × List (List Bool) :=
    ((x.val.1, none), x.val.2)
  let fetchIn (x : ApplyInput) : FetchInput := ⟨((x.val.1, false), x.val.2), x.property⟩
  have hstate := ComputableInDegree.fst applyStateEncoding (encList encBits)
  have hw := (ComputableInDegree.fst encUnary (encOption applyRecordEncoding)).comp hstate
  have hr := ComputableInDegree.snd applyStateEncoding (encList encBits)
  have hc : ComputableInDegree (fun _ : (ℕ × ApplyPending) × List (List Bool) => false)
      E encBool 1 1 := (ComputableInDegree.const false).mono (by decide) (by decide)
  have hpack := ((hw.prod hc).prod hr).inO_one
  have hprep := (hpack.of_encIn_eq (encD := applyInputEncoding) unbox (fun _ => rfl)).of_enc_eq
    (encC := fetchInputEncoding) (g := fetchIn) fun _ => rfl
  obtain ⟨d, hfetch⟩ := computableInO_fetchRecords
  have hkeep := hstate.inO_one.of_encIn_eq (encD := applyInputEncoding) unbox (fun _ => rfl)
  have h := (hkeep.prod (hfetch.comp' hprep)).of_enc_eq
    (encC := applyInputEncoding) (g := fetchApplyInput) fun _ => rfl
  refine ⟨d, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    change (applyInputEncoding x).length + ((applyInputEncoding x).length +
      ((fetchInputEncoding (fetchIn x)).length + _)) ≤ _
    dsimp only [fetchIn]
    unfold fetchApplyInputBudget
    omega

/-- Evaluate the emitted layer records by two sorts, a fetch, and an apply. -/
def frontierFinishLayer (x : ApplyInput) : List Bool :=
  let sorted := sortApplyInput (fetchApplyInput (sortApplyInput x))
  applyCoded (sorted.val.2.map (decodeBody sorted.val.1))

noncomputable def frontierFinishLayerBudget (a b c d e K : ℕ) (x : ApplyInput) : ℕ :=
  let sourceSorted := sortApplyInput x
  let fetched := fetchApplyInput sourceSorted
  let slotSorted := sortApplyInput fetched
  sortApplyInputBudget a b c x + fetchApplyInputBudget d sourceSorted +
    sortApplyInputBudget a b c fetched + (applyInputEncoding slotSorted).length +
      (slotSorted.val.2.length + 1) * (3 * slotSorted.val.1 + K + 2) ^ e

theorem computableInO_frontierFinishLayer :
    ∃ a b c d e K : ℕ, ComputableInO frontierFinishLayer applyInputEncoding encBits
      (frontierFinishLayerBudget a b c d e K) (frontierFinishLayerBudget a b c d e K) := by
  obtain ⟨a, b, c, hsort⟩ := computableInO_sortApplyInput
  obtain ⟨d, hfetch⟩ := computableInO_fetchApplyInput
  obtain ⟨e, K, happly⟩ := computableInO_applyCoded
  have h := happly.comp' (hsort.comp' (hfetch.comp' hsort))
  refine ⟨a, b, c, d, e, K, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [frontierFinishLayerBudget, Nat.add_assoc, Nat.one_mul]
    omega

theorem width_emitMergedData (x : EmitMergedInput) :
    ∀ r ∈ emitMergedData x, r.length = 3 * x.1 + 1 := by
  obtain ⟨w, v, gs⟩ := x
  have hv (i : ℕ) (bits : List Bool) :
      ∀ r ∈ emitValuesFrom w i bits, r.length = 3 * w + 1 := by
    induction bits generalizing i with
    | nil => simp [emitValuesFrom]
    | cons b bits ih =>
      simp [emitValuesFrom]
      exact ih (i + 1)
  have hg (i : ℕ) : ∀ r ∈ emitRequestsFrom w v.length i gs, r.length = 3 * w + 1 := by
    induction gs generalizing i with
    | nil => simp [emitRequestsFrom]
    | cons g gs ih =>
      obtain ⟨a, b, code⟩ := g
      simp [emitRequestsFrom, emitRequestPair]
      exact ih (i + 1)
  intro r hr
  exact (List.mem_append.mp hr).elim (hv 0 (v ++ [false]) r) (hg 0 r)

def emitApplyInput (x : EmitMergedInput) : ApplyInput :=
  ⟨(x.1, emitMergedData x), width_emitMergedData x⟩

noncomputable def emitApplyInputBudget (dv dr : ℕ) (x : EmitMergedInput) : ℕ :=
  (emitMergedInputEncoding x).length + emitMergedBudget dv dr x

theorem computableInO_emitApplyInput :
    ∃ dv dr : ℕ, ComputableInO emitApplyInput emitMergedInputEncoding applyInputEncoding
      (emitApplyInputBudget dv dr) (emitApplyInputBudget dv dr) := by
  obtain ⟨dv, dr, hemit⟩ := computableInO_emitMergedData
  have hw := ComputableInDegree.fst encUnary (encPair encBits (encList emitGateDataEncoding))
  have hn : ComputableInDegree (fun _ : EmitMergedInput => (none : ApplyPending))
      emitMergedInputEncoding (encOption applyRecordEncoding) 1 1 :=
    (ComputableInDegree.const none).mono (by decide) (by decide)
  exact ⟨dv, dr, ((hw.prod hn).inO_one.prod hemit).of_enc_eq fun _ => rfl⟩

/-- Evaluate one decoded layer using the native record emission, sorting, fetch, and apply passes. -/
def frontierEvalLayer (x : EmitMergedInput) : List Bool :=
  frontierFinishLayer (emitApplyInput x)

theorem computableInO_frontierEvalLayer :
    ∃ dv dr a b c d e K : ℕ,
      ComputableInO frontierEvalLayer emitMergedInputEncoding encBits
        (fun x => emitApplyInputBudget dv dr x +
          frontierFinishLayerBudget a b c d e K (emitApplyInput x))
        (fun x => emitApplyInputBudget dv dr x +
          frontierFinishLayerBudget a b c d e K (emitApplyInput x)) := by
  obtain ⟨dv, dr, hemit⟩ := computableInO_emitApplyInput
  obtain ⟨a, b, c, d, e, K, hfinish⟩ := computableInO_frontierFinishLayer
  exact ⟨dv, dr, a, b, c, d, e, K, hfinish.comp' hemit⟩

theorem frontierEvalLayer_eq (w : ℕ) (v : List Bool) (layer : List LayerGate)
    (hw : 3 ≤ w) (hv : v.length < 2 ^ w) (hs : 2 * layer.length + 1 < 2 ^ w) :
    frontierEvalLayer (w, v, layer.map emitGateData) = layer.map (LayerGate.eval v) := by
  rw [← layerMergedRadix_eq w v layer hv hs (valueCode_lt_of_three_le hw)]
  let W := 3 * w + 1
  have hW : 0 < W := by omega
  let emitted := emitMerged w v layer
  let fetched := fetchStream w false (radixPasses W W emitted)
  have he : ∀ r ∈ emitted, r.length = W := width_emitMerged _ _ _
  have hf : ∀ r ∈ fetched, r.length = W := width_fetchStream _ _ _
  change frontierFinishLayer (emitApplyInput (w, v, layer.map emitGateData)) =
    applyCoded ((chunkRecords W (radixSortList W
      (fetchStream w false (chunkRecords W (radixSortList W emitted.flatten))).flatten)).map
      (decodeBody w))
  rw [chunkRecords_radixSortList hW, chunkRecords_radixSortList hW,
    chunkRecords_flatten hW emitted he, chunkRecords_flatten hW fetched hf]
  have hinput : emitApplyInput (w, v, layer.map emitGateData) = (⟨(w, emitted), he⟩ : ApplyInput) :=
    Subtype.ext (Prod.ext rfl (emitMerged_eq_data w v layer).symm)
  rw [hinput]
  simp only [frontierFinishLayer, sortApplyInput, fetchApplyInput]
  rw [sortRawRecords_eq_radixPasses _ he, sortRawRecords_eq_radixPasses _ hf]

/-- Evaluate a layer whose records have just been read from the evaluator's gate encoding. -/
def frontierEvalGateFields (x : EmitMergedInput) : List Bool :=
  frontierEvalLayer (x.1, x.2.1, x.2.2.map emitGateDataFromFields)

theorem frontierEvalGateFields_eq (w : ℕ) (v : List Bool) (fields : List (ℕ × ℕ × ℕ))
    (hw : 3 ≤ w) (hv : v.length < 2 ^ w) (hs : 2 * fields.length + 1 < 2 ^ w) :
    frontierEvalGateFields (w, v, fields) =
      fields.map (fun p => (gateOfFields p.1 p.2.1 p.2.2).eval v) := by
  unfold frontierEvalGateFields
  rw [emitGateBatch_eq_decoded]
  have h := frontierEvalLayer_eq w v (fields.map (fun p => gateOfFields p.1 p.2.1 p.2.2))
    hw hv (by simpa using hs)
  rw [List.map_map, List.map_map] at h
  rw [List.map_map]
  exact h

noncomputable def frontierEvalGateFieldsBudget (g dv dr a b c d e K : ℕ)
    (x : EmitMergedInput) : ℕ :=
  let projected : EmitMergedInput := (x.1, x.2.1, x.2.2.map emitGateDataFromFields)
  3 * (emitMergedInputEncoding x).length + emitGateBatchBudget g x.2.2 +
    emitApplyInputBudget dv dr projected +
    frontierFinishLayerBudget a b c d e K (emitApplyInput projected)

theorem computableInO_frontierEvalGateFields :
    ∃ g dv dr a b c d e K : ℕ,
      ComputableInO frontierEvalGateFields emitMergedInputEncoding encBits
        (frontierEvalGateFieldsBudget g dv dr a b c d e K)
        (frontierEvalGateFieldsBudget g dv dr a b c d e K) := by
  let inputs := encPair encBits (encList emitGateDataEncoding)
  have hw := ComputableInO.fst encUnary inputs
  have hrest := ComputableInO.snd encUnary inputs
  obtain ⟨g, hgate⟩ := computableInO_emitGateBatch
  have hpack := hw.prod (hrest.fst'.prod (hgate.comp' hrest.snd'))
  obtain ⟨dv, dr, a, b, c, d, e, K, heval⟩ := computableInO_frontierEvalLayer
  have h := heval.comp' hpack
  refine ⟨g, dv, dr, a, b, c, d, e, K, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [frontierEvalGateFieldsBudget, Nat.one_mul]
    rw [show (encPair encUnary inputs x).length = (emitMergedInputEncoding x).length from rfl]
    omega

end PCP.BGHSV05
