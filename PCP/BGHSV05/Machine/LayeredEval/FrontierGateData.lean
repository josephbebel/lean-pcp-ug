import PCP.BGHSV05.Machine.LayeredEval.FrontierEmit
import PCP.BGHSV05.Machine.Radix.FrontierMap

/-! Binary gate fields between the evaluator parser and record emitter. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- Translate the parser's three gate fields to the emitter's two sources and opcode. -/
def emitGateDataFromFields (p : ℕ × ℕ × ℕ) : EmitGateData :=
  let (tag, a, b) := p
  (if tag < 1 then 0 else a,
    if tag < 3 then 0 else b,
    if tag < 1 then (if a < 2 then a else 0) else if tag < 4 then tag + 1 else 5)

theorem emitGateData_gateOfFields (tag a b : ℕ) :
    emitGateData (gateOfFields tag a b) = emitGateDataFromFields (tag, a, b) := by
  match tag with
  | 0 =>
    have h (a : ℕ) : (if a == 1 then 1 else 0) = if a < 2 then a else 0 := by
      cases a with
      | zero => rfl
      | succ a => cases a <;> simp
    exact congrArg (fun c => (0, 0, c)) (h a)
  | 1 | 2 | 3 | 4 => rfl
  | tag + 5 =>
    have ht₀ : ¬tag + 5 < 1 := by omega
    have ht₁ : ¬tag + 5 < 3 := by omega
    have ht₂ : ¬tag + 5 < 4 := by omega
    simp [emitGateData, gateOfFields, LayerGate.args, gateCode, emitGateDataFromFields,
      ht₀, ht₁, ht₂]

/-- Gate field projection scans and copies binary addresses in linear time,
including addresses larger than the request's working width. -/
theorem computableInO_emitGateDataFromFields :
    ComputableInO emitGateDataFromFields emitGateDataEncoding emitGateDataEncoding
      (fun p => (emitGateDataEncoding p).length) (fun p => (emitGateDataEncoding p).length) := by
  let N := fun p : ℕ × ℕ × ℕ => (emitGateDataEncoding p).length
  let Linear {β : Type} (f : (ℕ × ℕ × ℕ) → β) (enc : β ↪ List Bool) :=
    ComputableInO f emitGateDataEncoding enc N N
  have choose {c : (ℕ × ℕ × ℕ) → Prop} [DecidablePred c] {f g : (ℕ × ℕ × ℕ) → ℕ}
      (hc : Linear (fun p => decide (c p)) encBool) (hf : Linear f encNat)
      (hg : Linear g encNat) : Linear (fun p => if c p then f p else g p) encNat :=
    (hc.iteDecide hf hg).mono 2 (fun _ => by simp only [ite_self]; omega)
      (fun _ => by simp only [ite_self]; omega)
  have htag := ComputableInDegree.fst encNat (encPair encNat encNat)
  have hargs := ComputableInDegree.snd encNat (encPair encNat encNat)
  have ha : Linear (fun p => p.2.1) encNat := ((ComputableInDegree.fst encNat encNat).comp hargs).inO_one
  have hb : Linear (fun p => p.2.2) encNat := ((ComputableInDegree.snd encNat encNat).comp hargs).inO_one
  have hc (n : ℕ) : Linear (fun _ => n) encNat := ComputableInO.const n
  have hlt {f : (ℕ × ℕ × ℕ) → ℕ} (hf : Linear f encNat) (n : ℕ) :
      Linear (fun p => decide (f p < n)) encBool := by
    have h := ComputableInDegree.natLt.inO_one.comp_linear (hf.prod (hc n))
    exact h.mono 2 (fun _ => by simp [N]; omega) (fun _ => by simp [N]; omega)
  have ht (n : ℕ) : Linear (fun p => decide (p.1 < n)) encBool := hlt htag.inO_one n
  have hop := choose (ht 1) (choose (hlt ha 2) ha (hc 0))
    (choose (ht 2) (hc 2) (choose (ht 3) (hc 3) (choose (ht 4) (hc 4) (hc 5))))
  have h := (choose (ht 1) (hc 0) ha).prod ((choose (ht 3) (hc 0) hb).prod hop)
  refine (h.mono 3 (fun _ => by simp [N]; omega)
    (fun _ => by simp [N]; omega)).of_enc_eq fun ⟨tag, a, b⟩ => ?_
  have ht' : (if tag < 1 then (if a < 2 then a else 0) else
      if tag < 2 then 2 else if tag < 3 then 3 else if tag < 4 then 4 else 5) =
      (if tag < 1 then (if a < 2 then a else 0) else if tag < 4 then tag + 1 else 5) := by
    split_ifs <;> omega
  exact congrArg (fun op => emitGateDataEncoding
    (if tag < 1 then 0 else a, if tag < 3 then 0 else b, op)) ht'.symm

theorem computableInPolyTime_emitGateDataFromFields :
    ComputableInPolyTime emitGateDataFromFields emitGateDataEncoding emitGateDataEncoding :=
  (computableInO_emitGateDataFromFields.computableInDegree .self .self le_rfl).computableInPolyTime

/-- The projection of a gate field record always yields one of the six evaluator opcodes. -/
theorem emitGateDataFromFields_opcode_le (g : ℕ × ℕ × ℕ) :
    (emitGateDataFromFields g).2.2 ≤ 5 := by
  obtain ⟨tag, a, b⟩ := g
  change (if tag < 1 then (if a < 2 then a else 0) else if tag < 4 then tag + 1 else 5) ≤ 5
  split_ifs <;> omega

theorem emitGateDataFromFields_length (p : ℕ × ℕ × ℕ) :
    (emitGateDataEncoding (emitGateDataFromFields p)).length ≤
      2 * (emitGateDataEncoding p).length + 3 := by
  obtain ⟨tag, a, b⟩ := p
  have hcode := emitGateDataFromFields_opcode_le (tag, a, b)
  have hwidth := length_encNat_mono hcode
  have ha : (emitGateDataFromFields (tag, a, b)).1 ≤ a := by
    change (if tag < 1 then 0 else a) ≤ a
    split <;> omega
  have hb : (emitGateDataFromFields (tag, a, b)).2.1 ≤ b := by
    change (if tag < 3 then 0 else b) ≤ b
    split <;> omega
  have hAs := length_encNat_mono ha
  have hBs := length_encNat_mono hb
  change (encNat (emitGateDataFromFields (tag, a, b)).2.2).length ≤ 3 at hwidth
  simp only [emitGateDataEncoding, length_encPair] at ⊢
  -- Both source fields are framed on output. The second source was the unframed last input
  -- field, so a factor of two is charged when passing from wire order to emitter order.
  omega

theorem emitGateBatch_length_le (rs : List (ℕ × ℕ × ℕ)) :
    (encList emitGateDataEncoding (rs.map emitGateDataFromFields)).length ≤
      7 * (encList emitGateDataEncoding rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := emitGateDataFromFields_length r
    simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    omega

def emitGateBatchWidth (rs : List (ℕ × ℕ × ℕ)) : ℕ :=
  listMax (fun r => (emitGateDataEncoding r).length) rs

def emitGateBatchBudget (d : ℕ) (rs : List (ℕ × ℕ × ℕ)) : ℕ :=
  (encList emitGateDataEncoding rs).length + (rs.length + 1) * (emitGateBatchWidth rs + 1) ^ d

/-- Project a whole batch without keeping previously projected records in the stream state. -/
theorem computableInO_emitGateBatch :
    ∃ d : ℕ, ComputableInO (List.map emitGateDataFromFields)
      (encList emitGateDataEncoding) (encList emitGateDataEncoding)
      (emitGateBatchBudget d) (emitGateBatchBudget d) :=
  ⟨0, (computableInO_mapRecords_linear computableInO_emitGateDataFromFields).mono 1
    (fun _ => by simp [emitGateBatchBudget]; omega)
    (fun _ => by simp [emitGateBatchBudget]; omega)⟩

theorem emitGateBatch_eq_decoded (rs : List (ℕ × ℕ × ℕ)) :
    rs.map emitGateDataFromFields =
      (rs.map fun p => gateOfFields p.1 p.2.1 p.2.2).map emitGateData := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨tag, a, b⟩ _
  exact (emitGateData_gateOfFields tag a b).symm

end PCP.BGHSV05
