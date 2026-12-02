import PCP.BGHSV05.Machine.LayeredEval.FrontierGate
import PCP.BGHSV05.EccStar.Segments
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold

/-! The live-program generator writes gate fields and layer terminators in one streaming pass. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM
open Codes.Spielman Codes.Spielman.VariableLength

/-- A gate's three numerical fields, or a marker terminating the current layer. -/
abbrev LiveProgramRecord := Option (ℕ × ℕ × ℕ)

abbrev liveProgramRecordEncoding : LiveProgramRecord ↪ List Bool :=
  encOption (encPair encNat (encPair encNat encNat))

def emitLiveProgramRecord : LiveProgramRecord → List Bool
  | none => layerTerm
  | some (tag, a, b) => natField tag ++ (natField a ++ natField b)

theorem computableInO_emitLiveProgramRecord :
    ComputableInO emitLiveProgramRecord liveProgramRecordEncoding encBits
      (fun r => (liveProgramRecordEncoding r).length)
      (fun r => (liveProgramRecordEncoding r).length) := by
  have hid := ComputableInO.id' (encMid := liveProgramRecordEncoding)
  have hw := computableInO_encodeGateFields.comp_linear (hid.optionGetD (0, 0, 0))
  have h := hid.optionIsSome.ite hw (ComputableInO.const layerTerm)
  refine (h.of_enc_eq fun r => ?_).mono 2 (fun r => ?_) (fun r => ?_)
  · cases r with
    | none => rfl
    | some p => obtain ⟨tag, a, b⟩ := p; rfl
  all_goals split <;> omega

/-- The precise binary fields sent to the writer by a computed layer gate. -/
def liveProgramGateRecord : LayerGate → LiveProgramRecord
  | .const b => some (0, b.toNat, 0)
  | .copy a => some (1, a, 0)
  | .neg a => some (2, a, 0)
  | .conj a b => some (3, a, b)
  | .excl a b => some (4, a, b)

theorem emitLiveProgramRecord_gate (g : LayerGate) :
    emitLiveProgramRecord (liveProgramGateRecord g) = g.encode := by
  cases g with
  | const b => cases b <;> rfl
  | copy a => simp [emitLiveProgramRecord, liveProgramGateRecord, LayerGate.encode, List.append_assoc]
  | neg a => simp [emitLiveProgramRecord, liveProgramGateRecord, LayerGate.encode, List.append_assoc]
  | conj a b => simp [emitLiveProgramRecord, liveProgramGateRecord, LayerGate.encode, List.append_assoc]
  | excl a b => simp [emitLiveProgramRecord, liveProgramGateRecord, LayerGate.encode, List.append_assoc]

def emitLiveProgram (records : List LiveProgramRecord) : List Bool :=
  (records.map emitLiveProgramRecord).flatten

@[simp] theorem emitLiveProgram_nil : emitLiveProgram [] = [] := rfl

def liveProgramRecords (P : LayeredProgram) : List LiveProgramRecord :=
  (P.map fun layer => layer.map liveProgramGateRecord ++ [none]).flatten

/-- Streaming the gate records emits exactly the request's program prefix, including empty layers. -/
theorem emitLiveProgram_liveProgramRecords (P : LayeredProgram) :
    emitLiveProgram (liveProgramRecords P) = (P.map encodeLayer).flatten := by
  induction P with
  | nil => rfl
  | cons layer P ih =>
    simp only [liveProgramRecords, List.map_cons, List.flatten_cons, emitLiveProgram] at *
    rw [List.map_append, List.flatten_append, ih]
    have hm : emitLiveProgramRecord ∘ liveProgramGateRecord = LayerGate.encode :=
      funext emitLiveProgramRecord_gate
    simp [List.map_map, hm, emitLiveProgramRecord, encodeLayer, List.append_assoc]

def liveProgramRecordWidth (records : List LiveProgramRecord) : ℕ :=
  listMax (fun r => (liveProgramRecordEncoding r).length) records

theorem emitLiveProgramRecord_length_le (r : LiveProgramRecord) :
    (emitLiveProgramRecord r).length ≤ 2 * (liveProgramRecordEncoding r).length + 3 := by
  cases r with
  | none => decide
  | some p =>
    obtain ⟨tag, a, b⟩ := p
    simp [emitLiveProgramRecord, natField, bghsv2Frame, bghsv2UnaryNat, encodeNat_eq_encNat,
      liveProgramRecordEncoding, encOption, encPair, length_frame]
    omega

theorem emitLiveProgram_length_le (records : List LiveProgramRecord) :
    (emitLiveProgram records).length ≤
      records.length * (2 * liveProgramRecordWidth records + 3) := by
  unfold emitLiveProgram
  rw [List.length_flatten, List.map_map]
  change (records.map fun r => (emitLiveProgramRecord r).length).sum ≤ _
  have he := List.sum_le_sum (l := records)
    (f := fun r => (emitLiveProgramRecord r).length)
    (g := fun _ => 2 * liveProgramRecordWidth records + 3) (by
      intro r hr
      have hlen := emitLiveProgramRecord_length_le r
      have hmax : (liveProgramRecordEncoding r).length ≤ liveProgramRecordWidth records :=
        le_listMax (f := fun r => (liveProgramRecordEncoding r).length) hr
      omega)
  simpa using he

theorem encList_emitLiveProgram_stream (records : List LiveProgramRecord) :
    encList encBool (emitLiveProgram records) =
      streamEmit (fun _ : Unit × LiveProgramRecord => ())
        (fun p => encList encBool (emitLiveProgramRecord p.2)) () records := by
  induction records with
  | nil => rfl
  | cons r rs ih =>
    change encList encBool (emitLiveProgramRecord r ++ emitLiveProgram rs) =
      encList encBool (emitLiveProgramRecord r) ++
        streamEmit (fun _ : Unit × LiveProgramRecord => ())
          (fun p => encList encBool (emitLiveProgramRecord p.2)) () rs
    rw [encList_append, ih]

def liveProgramEmitBudget (d : ℕ) (records : List LiveProgramRecord) : ℕ :=
  (encList liveProgramRecordEncoding records).length +
    (records.length + 1) * (liveProgramRecordWidth records + 1) ^ d

/-- Emit a live program without retaining or recopying the accumulated output. For input records of
logarithmic width, the bound is quasi-linear in the number of records and their encoded length. -/
theorem computableInO_emitLiveProgram :
    ∃ d : ℕ, ComputableInO emitLiveProgram (encList liveProgramRecordEncoding) encBits
      (liveProgramEmitBudget d) (liveProgramEmitBudget d) := by
  let E := liveProgramRecordEncoding
  let input := encList E
  let framed := encPair encUnit input
  have hb : PolyBounded (fun r => (E r).length) (fun r => (E r).length) :=
    .of_forall_le 1 1 (fun _ => by simp)
  have hrecord := computableInO_emitLiveProgramRecord.computableInPolyTime hb hb
  have hread := ComputableInPolyTime.snd encUnit E
  have hbits : ComputableInPolyTime (fun w : List Bool => w) encBits (encList encBool) :=
    ComputableInDegree.bitsToList.computableInPolyTime
  have hnext : ComputableInPolyTime (fun _ : Unit × LiveProgramRecord => ())
      (encPair encUnit E) encUnit := ComputableInPolyTime.const ()
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := framed) (fun p : Unit × List LiveProgramRecord => p.1) Prod.snd (fun _ => rfl)
    hnext (hbits.comp (hrecord.comp hread))
    (g := fun p => emitLiveProgram p.2)
    (fun ⟨u, rs⟩ => by cases u; exact encList_emitLiveProgram_stream rs)
    (lMax := fun p => liveProgramRecordWidth p.2)
    (fun _ _ _ => by simp [encUnit_apply])
    (fun p j hj => le_listMax (f := fun r => (E r).length) (List.getElem_mem hj))
  let D := d + 1
  let T := fun p : Unit × List LiveProgramRecord => liveProgramEmitBudget D p.2
  have hbound (p : Unit × List LiveProgramRecord) :
      let W := (liveProgramRecordWidth p.2 + 1) ^ D
      1 ≤ W ∧ liveProgramRecordWidth p.2 + 1 ≤ W ∧
        (liveProgramRecordWidth p.2 + 1) ^ d ≤ W := by
    dsimp [D]
    exact ⟨Nat.one_le_pow _ _ (by omega), Nat.le_self_pow (by omega) _,
      Nat.pow_le_pow_right (by omega) (by omega)⟩
  have hc := ComputableInO.of_bounds h (2 * c + 9) (T := T) (S := T) ?_ ?_ ?_
  · have hpack : ComputableInO (fun rs : List LiveProgramRecord => ((), rs)) input framed
        (fun rs => (input rs).length) (fun rs => (input rs).length) := by
      have hcopy := ComputableInO.id' (encMid := input)
      exact ((ComputableInO.const (encMid := encUnit) ()).prod hcopy).mono 2
        (fun _ => by omega) (fun _ => by omega)
    have hraw := ComputableInDegree.listToBits.inO_one.comp_linear hc
    refine ⟨D, ((hraw.comp' hpack).of_enc_eq fun _ => rfl).mono 2 (fun rs => ?_) (fun rs => ?_)⟩
    all_goals
      change (input rs).length + liveProgramEmitBudget D rs ≤ _
      unfold liveProgramEmitBudget
      change (input rs).length + ((input rs).length + _) ≤ _
      dsimp [input, E]
      omega
  · intro p
    have hpow := (hbound p).2.2
    have hmul := Nat.mul_le_mul_left (p.2.length + 1) hpow
    have ht : (framed p).length + (p.2.length + 1) * (liveProgramRecordWidth p.2 + 1) ^ d + 1
        ≤ T p + 2 := by
      unfold framed T liveProgramEmitBudget input
      simp only [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero]
      dsimp [E]
      omega
    calc
      _ ≤ c * (T p + 2) := Nat.mul_le_mul_left _ ht
      _ ≤ c * (2 * (T p + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * c) * (T p + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro p
    have hpow := (hbound p).2.2
    have hW : (liveProgramRecordWidth p.2 + 1) ^ D ≤ T p := by
      unfold T liveProgramEmitBudget
      have hm := Nat.le_mul_of_pos_left ((liveProgramRecordWidth p.2 + 1) ^ D)
        (show 0 < p.2.length + 1 by omega)
      omega
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro p
    have he := length_encList_le encBool (emitLiveProgram p.2)
      (b := 1) (fun b _ => by simp [encBool_apply])
    have hl := emitLiveProgram_length_le p.2
    have hw := (hbound p).2.1
    have h₁ := Nat.mul_le_mul_left p.2.length
      (show 2 * liveProgramRecordWidth p.2 + 3 ≤ 3 * (liveProgramRecordWidth p.2 + 1) ^ D by omega)
    have h₂ : p.2.length * (liveProgramRecordWidth p.2 + 1) ^ D ≤ T p := by
      unfold T liveProgramEmitBudget
      have hm := Nat.mul_le_mul_right ((liveProgramRecordWidth p.2 + 1) ^ D)
        (Nat.le_succ p.2.length)
      rw [Nat.succ_eq_add_one] at hm
      omega
    rw [Nat.mul_left_comm p.2.length 3] at h₁
    have hout : (encList encBool (emitLiveProgram p.2)).length ≤ 9 * T p := by omega
    exact hout.trans (Nat.mul_le_mul (by omega) (by omega))

/-- The records the live-program generator must produce before emitting its program segment. -/
noncomputable def eccStarProgramRecords (D : StrongRecursiveData) (bits : List Bool) :
    List LiveProgramRecord :=
  match bghsv2DecodeUnary bits with
  | none => []
  | some (t, u) =>
    if eccStarLength D u.length ≤ t then
      liveProgramRecords (circuitLiveProgram (spielmanSystematicCircuit D (dyadicScale u.length)))
    else []

theorem eccStarProgramSegment_eq_emitLiveProgram (D : StrongRecursiveData) (bits : List Bool) :
    eccStarProgramSegment D bits = emitLiveProgram (eccStarProgramRecords D bits) := by
  cases h : bghsv2DecodeUnary bits with
  | none => simp [eccStarProgramSegment, eccStarProgramRecords, emitLiveProgram, h]
  | some p =>
    obtain ⟨t, u⟩ := p
    by_cases hf : eccStarLength D u.length ≤ t <;>
      simp [eccStarProgramSegment, eccStarProgramRecords, emitLiveProgram_liveProgramRecords,
        h, hf]

/-- The program segment adds one streaming emission pass to the record generator. -/
theorem computableInO_eccStarProgramSegment_of_records
    {D : StrongRecursiveData} {T S : List Bool → ℕ}
    (hrecords : ComputableInO (eccStarProgramRecords D) encBits
      (encList liveProgramRecordEncoding) T S) :
    ∃ d : ℕ, ComputableInO (eccStarProgramSegment D) encBits encBits
      (fun bits => T bits + liveProgramEmitBudget d (eccStarProgramRecords D bits))
      (fun bits => S bits + liveProgramEmitBudget d (eccStarProgramRecords D bits)) := by
  obtain ⟨d, hemit⟩ := computableInO_emitLiveProgram
  refine ⟨d, (hemit.comp' hrecords).of_enc_eq fun bits => ?_⟩
  exact congrArg encBits (eccStarProgramSegment_eq_emitLiveProgram D bits)

end PCP.BGHSV05
