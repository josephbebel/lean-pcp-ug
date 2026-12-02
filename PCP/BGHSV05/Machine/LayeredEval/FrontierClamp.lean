import PCP.BGHSV05.Machine.LayeredEval.FrontierSortedApply
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

/-! A common address cap for the decoded gate records of an evaluator request. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- Preserve the opcode and cap only the two source addresses. -/
def clampEmitGateData (cap : ℕ) (g : EmitGateData) : EmitGateData :=
  (min g.1 cap, min g.2.1 cap, g.2.2)

theorem clampEmitGateData_length_le {w cap : ℕ} (hcap : cap < 2 ^ w)
    (g : EmitGateData) (hcode : g.2.2 ≤ 5) :
    (emitGateDataEncoding (clampEmitGateData cap g)).length ≤ 4 * w + 5 := by
  have ha := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.min_le_right g.1 cap) hcap)
  have hb := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.min_le_right g.2.1 cap) hcap)
  have hc := length_encNat_mono hcode
  change (encNat g.2.2).length ≤ 3 at hc
  simp only [emitGateDataEncoding, clampEmitGateData, length_encPair]
  omega

theorem emitRequestStreamWidth_clamp_le {w : ℕ} (v : List Bool) (gs : List EmitGateData)
    (hv : v.length < 2 ^ w) (hg : gs.length < 2 ^ w)
    (hcode : ∀ g ∈ gs, g.2.2 ≤ 5) :
    emitRequestStreamWidth (emitMergedRequestInput (w, v, gs.map (clampEmitGateData v.length))) ≤
      9 * w + 7 := by
  have hmax : listMax (fun g => (emitGateDataEncoding g).length)
      (gs.map (clampEmitGateData v.length)) ≤ 4 * w + 5 := by
    apply listMax_le
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact clampEmitGateData_length_le hv a (hcode _ ha)
  have hng := length_encNat_le_of_lt_two_pow hg
  have hnv := length_encNat_le_of_lt_two_pow hv
  simp only [emitMergedRequestInput, emitRequestStreamWidth, Nat.zero_add, List.length_map,
    emitRequestStateEncoding, length_encPair, encUnary_apply, List.length_replicate] at hmax ⊢
  omega

theorem encode_clampedGateList_length_le {w : ℕ} (v : List Bool) (gs : List EmitGateData)
    (hv : v.length < 2 ^ w) (hcode : ∀ g ∈ gs, g.2.2 ≤ 5) :
    (encList emitGateDataEncoding (gs.map (clampEmitGateData v.length))).length ≤
      gs.length * (8 * w + 11) := by
  have hb := length_encList_le emitGateDataEncoding (gs.map (clampEmitGateData v.length))
    (b := 4 * w + 5) (by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact clampEmitGateData_length_le hv a (hcode _ ha))
  rwa [List.length_map, show 2 * (4 * w + 5) + 1 = 8 * w + 11 by omega] at hb

theorem emitValueStreamWidth_request_le {w : ℕ} (v : List Bool) (gs : List EmitGateData)
    (hv : v.length < 2 ^ w) :
    emitValueStreamWidth (emitMergedValueInput (w, v, gs)) ≤ 3 * w + 3 := by
  have hv' : v.length + 1 < 2 ^ (w + 1) := by
    have hp : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos _
    rw [pow_succ]
    omega
  have hlen := length_encNat_le_of_lt_two_pow hv'
  simp only [emitValueStreamWidth, emitMergedValueInput, emitValueStateEncoding, Nat.zero_add,
    List.length_append, List.length_singleton, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Once oversized addresses are clipped, the emission passes depend on the
working width and the number of records, with no dependence on the old addresses. -/
theorem emitMergedBudget_clamp_le (dv dr : ℕ) {w : ℕ}
    (v : List Bool) (gs : List EmitGateData) (hv : v.length < 2 ^ w) (hg : gs.length < 2 ^ w)
    (hcode : ∀ g ∈ gs, g.2.2 ≤ 5) :
    emitMergedBudget dv dr (w, v, gs.map (clampEmitGateData v.length)) ≤
      (44 + 4 ^ dv + 9 ^ dr) * ((v.length + gs.length + 2) * (w + 1) ^ (max dv dr + 1)) := by
  let xs := gs.map (clampEmitGateData v.length)
  let W := w + 1
  let k := v.length + gs.length + 2
  let D := max dv dr + 1
  have hs := encode_clampedGateList_length_le v gs hv hcode
  have hm := emitRequestStreamWidth_clamp_le v gs hv hg hcode
  have hn := emitValueStreamWidth_request_le v xs hv
  have hvb := length_encNat_le_of_lt_two_pow hv
  have hlist : (encList encBool (v ++ [false])).length ≤ 3 * (v.length + 1) := by
    apply (length_encList_le encBool (v ++ [false]) (b := 1) (by simp [encBool_apply])).trans
    simp only [List.length_append, List.length_singleton]
    omega
  have hp : (emitMergedInputEncoding (w, v, xs)).length ≤ 12 * (k * W) := by
    simp only [emitMergedInputEncoding, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate]
    change (encList emitGateDataEncoding xs).length ≤ _ at hs
    unfold k W
    nlinarith
  have hq : (emitValueStreamEncoding (emitMergedValueInput (w, v, xs))).length ≤ 8 * (k * W) := by
    simp only [emitMergedValueInput, emitValueStreamEncoding, emitValueStateEncoding,
      length_encPair, encUnary_apply, List.length_replicate]
    have hz : (encNat 0).length = 0 := rfl
    unfold k W
    nlinarith
  have hr : (emitRequestStreamEncoding (emitMergedRequestInput (w, v, xs))).length ≤ 12 * (k * W) := by
    simp only [emitMergedRequestInput, emitRequestStreamEncoding, emitRequestStateEncoding,
      length_encPair, encUnary_apply, List.length_replicate]
    have hz : (encNat 0).length = 0 := rfl
    change (encList emitGateDataEncoding xs).length ≤ _ at hs
    unfold k W
    nlinarith
  have hpow (e : ℕ) (he : e ≤ D) : W ^ e ≤ W ^ D :=
    Nat.pow_le_pow_right (by unfold W; omega) he
  have hbase : k * W ≤ k * W ^ D :=
    Nat.mul_le_mul_left _ (by simpa only [pow_one] using hpow 1 (by unfold D; omega))
  have hround (b e n m : ℕ) (hn : n ≤ k) (hm : m ≤ b * W) (he : e ≤ D) :
      n * m ^ e ≤ b ^ e * (k * W ^ D) := by
    calc
      _ ≤ k * (b * W) ^ e := Nat.mul_le_mul hn (Nat.pow_le_pow_left hm _)
      _ = b ^ e * (k * W ^ e) := by rw [Nat.mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow _ he))
  have hvalue := hround 4 dv (v.length + 2)
    (emitValueStreamWidth (emitMergedValueInput (w, v, xs)) + 1)
    (by unfold k; omega) (by unfold W; omega) ((Nat.le_max_left _ _).trans (Nat.le_succ _))
  have hgate := hround 9 dr (gs.length + 1)
    (emitRequestStreamWidth (emitMergedRequestInput (w, v, xs)) + 1)
    (by unfold k; omega) (by unfold W xs; omega) ((Nat.le_max_right _ _).trans (Nat.le_succ _))
  change emitMergedBudget dv dr (w, v, xs) ≤ (44 + 4 ^ dv + 9 ^ dr) * (k * W ^ D)
  unfold emitMergedBudget emitValueStreamBudget emitRequestStreamBudget
  simp only [emitMergedValueInput, emitMergedRequestInput, List.length_append, List.length_singleton,
    xs, List.length_map] at hp hq hr hvalue hgate ⊢
  rw [show (44 + 4 ^ dv + 9 ^ dr) * (k * W ^ D) =
    44 * (k * W ^ D) + 4 ^ dv * (k * W ^ D) + 9 ^ dr * (k * W ^ D) by ring]
  rw [show v.length + 1 + 1 = v.length + 2 by omega]
  omega

theorem emitRequestsFrom_clamp (w m i cap : ℕ) (gates : List EmitGateData) (hcap : m ≤ cap) :
    emitRequestsFrom w m i (gates.map (clampEmitGateData cap)) =
      emitRequestsFrom w m i gates := by
  induction gates generalizing i with
  | nil => rfl
  | cons g gates ih =>
    obtain ⟨a, b, cd⟩ := g
    simp [emitRequestsFrom, emitRequestPair, clampEmitGateData, ih, min_assoc,
      min_eq_right hcap]

/-- Capping at or beyond the end of the value vector leaves the emitted records unchanged. -/
theorem emitApplyInput_clamp (w cap : ℕ) (v : List Bool) (gates : List EmitGateData)
    (hcap : v.length ≤ cap) :
    emitApplyInput (w, v, gates.map (clampEmitGateData cap)) = emitApplyInput (w, v, gates) := by
  have hemit : emitMergedData (w, v, gates.map (clampEmitGateData cap)) =
      emitMergedData (w, v, gates) := by
    unfold emitMergedData
    rw [emitRequestsFrom_clamp w v.length 0 cap gates hcap]
  exact Subtype.ext (Prod.ext rfl hemit)

theorem frontierEvalLayer_clamp (w cap : ℕ) (v : List Bool) (gates : List EmitGateData)
    (hcap : v.length ≤ cap) :
    frontierEvalLayer (w, v, gates.map (clampEmitGateData cap)) =
      frontierEvalLayer (w, v, gates) :=
  congrArg frontierFinishLayer (emitApplyInput_clamp w cap v gates hcap)

theorem frontierEvalGateFields_eq_clamped (w : ℕ) (v : List Bool) (fields : List (ℕ × ℕ × ℕ)) :
    frontierEvalGateFields (w, v, fields) =
      frontierEvalLayer (w, v, fields.map (clampEmitGateData v.length ∘ emitGateDataFromFields)) := by
  rw [← List.map_map]
  exact (frontierEvalLayer_clamp w v.length v (fields.map emitGateDataFromFields) le_rfl).symm

/-- Binary clipping scans each operand in linear time, even when the source
address has more bits than the evaluator's chosen width. -/
theorem computableInO_frontierBinaryMin :
    ComputableInO (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length)
      (fun p => (encPair encNat encNat p).length) := by
  have htest := ComputableInDegree.natLt.inO_one
  have h := htest.ite (ComputableInO.fst encNat encNat) (ComputableInO.snd encNat encNat)
  refine (h.mono 2 (fun _ => by simp only [ite_self]; omega)
    (fun _ => by simp only [ite_self]; omega)).of_enc_eq fun p => ?_
  by_cases hp : p.1 < p.2
  · simp [hp, Nat.min_eq_left hp.le]
  · simp [hp, Nat.min_eq_right (Nat.le_of_not_lt hp)]

theorem computableInO_clampEmitGateData :
    ComputableInO (fun p : ℕ × EmitGateData => clampEmitGateData p.1 p.2)
      (encPair encNat emitGateDataEncoding) emitGateDataEncoding
      (fun p => (encPair encNat emitGateDataEncoding p).length)
      (fun p => (encPair encNat emitGateDataEncoding p).length) := by
  open ComputableInDegree in
  have hcap := fst encNat emitGateDataEncoding
  have hdata := snd encNat emitGateDataEncoding
  have ha := (fst encNat (encPair encNat encNat)).comp hdata
  have hrest := (snd encNat (encPair encNat encNat)).comp hdata
  have hb := (fst encNat encNat).comp hrest
  have hc := (snd encNat encNat).comp hrest
  have hm := computableInO_frontierBinaryMin.computableInDegree .self .self le_rfl
  exact (((hm.comp (ha.prod hcap)).prod ((hm.comp (hb.prod hcap)).prod hc)).inO_one)

def clampEmitGateBatch (x : ℕ × List EmitGateData) : List EmitGateData :=
  x.2.map (clampEmitGateData x.1)

/-- Clip each gate in one pass. Every record is charged by its own length and
the binary length of the shared cap. -/
theorem computableInO_clampEmitGateBatch :
    ComputableInO clampEmitGateBatch (encPair encNat (encList emitGateDataEncoding))
      (encList emitGateDataEncoding) (parameterRecordBudget emitGateDataEncoding encNat)
      (parameterRecordBudget emitGateDataEncoding encNat) := by
  have hf : ComputableInDegree (fun g : EmitGateData => g) emitGateDataEncoding
      (encFramed emitGateDataEncoding) 1 1 := .of_frame fun _ => rfl
  apply computableInO_emitRecordsWith_linear (hf.inO_one.comp_linear computableInO_clampEmitGateData)
  rintro ⟨cap, gs⟩
  change encList emitGateDataEncoding (gs.map (clampEmitGateData cap)) =
    gs.flatMap (fun g => frame (emitGateDataEncoding (clampEmitGateData cap g)))
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, encList_cons, List.flatMap_cons, ih]

def emitGateCapInput (x : EmitMergedInput) : ℕ × List EmitGateData := (x.2.1.length, x.2.2)

def clampEmitMergedInput (x : EmitMergedInput) : EmitMergedInput :=
  (x.1, x.2.1, clampEmitGateBatch (emitGateCapInput x))

def clampEmitMergedBudget (x : EmitMergedInput) : ℕ :=
  4 * (emitMergedInputEncoding x).length +
    parameterRecordBudget emitGateDataEncoding encNat (emitGateCapInput x)

theorem clampEmitMergedBudget_le {w : ℕ} (v : List Bool) (gs : List EmitGateData)
    (hv : v.length < 2 ^ w) :
    clampEmitMergedBudget (w, v, gs) ≤
      5 * (emitMergedInputEncoding (w, v, gs)).length + (gs.length + 1) * (w + 1) := by
  have hb : (encNat v.length).length ≤ w := length_encNat_le_of_lt_two_pow hv
  have hp := Nat.mul_le_mul_left (gs.length + 1) (Nat.add_le_add_right hb 1)
  simp only [clampEmitMergedBudget, parameterRecordBudget, emitGateCapInput,
    emitMergedInputEncoding, length_encPair]
  omega

theorem clampEmitMergedBudget_projected_le {w : ℕ} (v : List Bool) (fields : List EmitGateData)
    (hv : v.length < 2 ^ w) :
    clampEmitMergedBudget (w, v, fields.map emitGateDataFromFields) ≤
      35 * (emitMergedInputEncoding (w, v, fields)).length + (fields.length + 1) * (w + 1) := by
  have h := clampEmitMergedBudget_le v (fields.map emitGateDataFromFields) hv
  have hl := emitGateBatch_length_le fields
  simp only [emitMergedInputEncoding, length_encPair, List.length_map] at h ⊢
  omega

theorem computableInO_clampEmitMergedInput :
    ComputableInO clampEmitMergedInput emitMergedInputEncoding emitMergedInputEncoding
      clampEmitMergedBudget clampEmitMergedBudget := by
  let E := encList emitGateDataEncoding
  have hw := ComputableInO.fst encUnary (encPair encBits E)
  have hs := ComputableInO.snd encUnary (encPair encBits E)
  have hv := (ComputableInO.fst encBits E).comp_linear hs
  have hg := (ComputableInO.snd encBits E).comp_linear hs
  have hbin : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.unaryToNat
  have hcap := (hbin.comp_linear hv.bitsLengthUnary').prod hg
  have hclamp := computableInO_clampEmitGateBatch.comp' hcap
  have h := hw.prod (hv.prod hclamp)
  refine h.mono 1 (fun x => ?_) (fun x => ?_)
  all_goals
    change (emitMergedInputEncoding x).length + ((emitMergedInputEncoding x).length +
      ((emitMergedInputEncoding x).length + (emitMergedInputEncoding x).length + _)) ≤ _
    simp only [clampEmitMergedBudget, emitGateCapInput, Function.comp_apply, Nat.one_mul]
    omega

noncomputable def frontierClampedGateFieldsBudget (g dv dr a b c d e K : ℕ)
    (x : EmitMergedInput) : ℕ :=
  let projected : EmitMergedInput := (x.1, x.2.1, x.2.2.map emitGateDataFromFields)
  let clipped := clampEmitMergedInput projected
  3 * (emitMergedInputEncoding x).length + (g + 1) * (encList emitGateDataEncoding x.2.2).length +
    clampEmitMergedBudget projected + emitApplyInputBudget dv dr clipped +
    frontierFinishLayerBudget a b c d e K (emitApplyInput clipped)

/-- Evaluate gate fields after clipping their addresses to the value-vector sentinel. -/
theorem computableInO_frontierClampedGateFields :
    ∃ g dv dr a b c d e K : ℕ,
      ComputableInO frontierEvalGateFields emitMergedInputEncoding encBits
        (frontierClampedGateFieldsBudget g dv dr a b c d e K)
        (frontierClampedGateFieldsBudget g dv dr a b c d e K) := by
  let inputs := encPair encBits (encList emitGateDataEncoding)
  have hw := ComputableInO.fst encUnary inputs
  have hrest := ComputableInO.snd encUnary inputs
  have hgate := computableInO_mapRecords_linear computableInO_emitGateDataFromFields
  have hpack := hw.prod (hrest.fst'.prod (hgate.comp' hrest.snd'))
  obtain ⟨dv, dr, a, b, c, d, e, K, heval⟩ := computableInO_frontierEvalLayer
  have h := heval.comp' (computableInO_clampEmitMergedInput.comp' hpack)
  refine ⟨0, dv, dr, a, b, c, d, e, K,
    (h.mono 1 (fun x => ?_) (fun x => ?_)).of_enc_eq fun x => ?_⟩
  · simp only [frontierClampedGateFieldsBudget, Nat.zero_add, Nat.one_mul]
    rw [show (encPair encUnary inputs x).length = (emitMergedInputEncoding x).length from rfl]
    omega
  · simp only [frontierClampedGateFieldsBudget, Nat.zero_add, Nat.one_mul]
    rw [show (encPair encUnary inputs x).length = (emitMergedInputEncoding x).length from rfl]
    omega
  · rcases x with ⟨w, v, fields⟩
    simpa only [clampEmitMergedInput, emitGateCapInput, clampEmitGateBatch, List.map_map]
      using congrArg encBits (frontierEvalGateFields_eq_clamped w v fields)

end PCP.BGHSV05
