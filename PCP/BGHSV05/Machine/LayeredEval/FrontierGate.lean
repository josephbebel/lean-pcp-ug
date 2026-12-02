import PCP.BGHSV05.EccStar.FrontierFraming
import PCP.BGHSV05.Machine.EccStage.FrontierCompare
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison

/-! Linear parsing of one gate record for the layered evaluator. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- Emit the three canonical fields of an evaluator gate in linear time and space. -/
theorem computableInO_encodeGateFields :
    ComputableInO
      (fun p : ℕ × ℕ × ℕ => natField p.1 ++ (natField p.2.1 ++ natField p.2.2))
      (encPair encNat (encPair encNat encNat)) encBits
      (fun p => (encPair encNat (encPair encNat encNat) p).length)
      (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
  open ComputableInDegree in
  let input := encPair encNat (encPair encNat encNat)
  have hfield := computableInO_natField.computableInDegree .self .self le_rfl
  have htag : ComputableInDegree (fun p => natField p.1) input encBits 1 1 :=
    hfield.comp (fst encNat (encPair encNat encNat))
  have hargs := snd encNat (encPair encNat encNat)
  have hleft : ComputableInDegree (fun p => natField p.2.1) input encBits 1 1 :=
    hfield.comp ((fst encNat encNat).comp hargs)
  have hright : ComputableInDegree (fun p => natField p.2.2) input encBits 1 1 :=
    hfield.comp ((snd encNat encNat).comp hargs)
  have hpair := bitsAppend (d := 1) (e := 1) hleft hright le_rfl le_rfl
  exact (bitsAppend (d := 1) (e := 1) htag hpair le_rfl le_rfl).inO_one

/-- Return the tag, two arguments, and unconsumed suffix of a legal gate record. -/
def decodeGateFields (bits : List Bool) : Option (ℕ × ℕ × ℕ × List Bool) := do
  let (tag, r₁) ← bghsv2DecodeNatFrame bits
  let (a, r₂) ← bghsv2DecodeNatFrame r₁
  let (b, r₃) ← bghsv2DecodeNatFrame r₂
  if tag ≤ 4 then some (tag, a, b, r₃) else none

theorem decodeGate_eq_map_decodeGateFields (bits : List Bool) :
    decodeGate bits =
      (decodeGateFields bits).map (fun (tag, a, b, tail) => (gateOfFields tag a b, tail)) := by
  cases h₁ : bghsv2DecodeNatFrame bits with
  | none => simp [decodeGate, decodeGateFields, h₁]
  | some first =>
    obtain ⟨tag, r₁⟩ := first
    cases h₂ : bghsv2DecodeNatFrame r₁ with
    | none => simp [decodeGate, decodeGateFields, h₁, h₂]
    | some second =>
      obtain ⟨a, r₂⟩ := second
      cases h₃ : bghsv2DecodeNatFrame r₂ with
      | none => simp [decodeGate, decodeGateFields, h₁, h₂, h₃]
      | some third =>
        obtain ⟨b, r₃⟩ := third
        by_cases h : tag ≤ 4 <;> simp [decodeGate, decodeGateFields, h₁, h₂, h₃, h]

/-- The three field reads and the tag test take linear time in the input word. -/
theorem computableInO_decodeGateFields :
    ComputableInO decodeGateFields encBits
      (encOption (encPair encNat (encPair encNat (encPair encNat encBits))))
      List.length List.length := by
  open ComputableInO in
  let parse := bghsv2DecodeNatFrame
  have hfirst := computableInO_bghsv2DecodeNatFrame
  have hfirstPair := hfirst.optionGetD (0, [])
  have hsecond := (show ComputableInO parse encBits _ _ _ from hfirst).comp_linear
    hfirstPair.snd'
  have hsecondPair := hsecond.optionGetD (0, [])
  have hthird := (show ComputableInO parse encBits _ _ _ from hfirst).comp_linear
    hsecondPair.snd'
  have hthirdPair := hthird.optionGetD (0, [])
  have htag := (ComputableInDegree.natLt.inO_one).comp_linear
    (hfirstPair.fst'.prod (const (encMid := encNat) 5))
  have hvalid := ((hfirst.optionIsSome.and' hsecond.optionIsSome).and'
    hthird.optionIsSome).and' htag
  have hfields := hfirstPair.fst'.prod (hsecondPair.fst'.prod hthirdPair)
  have hresult := some'.comp_linear hfields
  refine ((hvalid.ite hresult (const none)).mono 8 (fun _ => ?_) (fun _ => ?_)).of_enc_eq
    fun bits => ?_
  · simp only [encBits_apply]
    split <;> omega
  · simp only [encBits_apply]
    split <;> omega
  · unfold decodeGateFields
    cases h₁ : bghsv2DecodeNatFrame bits with
    | none => simp [h₁]
    | some first =>
      obtain ⟨tag, r₁⟩ := first
      cases h₂ : bghsv2DecodeNatFrame r₁ with
      | none => simp [h₁, parse, h₂]
      | some second =>
        obtain ⟨a, r₂⟩ := second
        cases h₃ : bghsv2DecodeNatFrame r₂ with
        | none => simp [h₁, parse, h₂, h₃]
        | some third =>
          obtain ⟨b, r₃⟩ := third
          have htag : tag < 5 ↔ tag ≤ 4 := by omega
          simp [h₁, parse, h₂, h₃, htag]

/-- Read the next evaluator record. Tags 5 and 6 signal the layer and program terminators. -/
def decodeEvaluatorRecord (bits : List Bool) : Option (ℕ × ℕ × ℕ × List Bool) :=
  match bghsv2DecodeFrame bits with
  | some (field, rest) =>
      if field = [false] then some (5, 0, 0, rest)
      else if field = [true, false] then some (6, 0, 0, rest)
      else decodeGateFields bits
  | none => none

/-- Inspect one record and retain exactly the unconsumed suffix in linear time and space. -/
theorem computableInO_decodeEvaluatorRecord :
    ComputableInO decodeEvaluatorRecord encBits
      (encOption (encPair encNat (encPair encNat (encPair encNat encBits))))
      List.length List.length := by
  open ComputableInO in
  have hframe := computableInO_bghsv2DecodeFrame
  have hdata := hframe.optionGetD ([], [])
  have hlayer := computableInO_eccCompareBits.comp_linear
    (hdata.fst'.prod (const (encMid := encBits) [false]))
  have hprog := computableInO_eccCompareBits.comp_linear
    (hdata.fst'.prod (const (encMid := encBits) [true, false]))
  have htail := (const (encMid := encNat) 0).prod
    ((const (encMid := encNat) 0).prod hdata.snd')
  have hstopLayer := some'.comp_linear ((const (encMid := encNat) 5).prod htail)
  have hstopProg := some'.comp_linear ((const (encMid := encNat) 6).prod htail)
  have h := hframe.optionIsSome.ite
    (hlayer.ite hstopLayer (hprog.ite hstopProg computableInO_decodeGateFields)) (const none)
  refine (h.mono 10 (fun _ => ?_) (fun _ => ?_)).of_enc_eq fun bits => ?_
  · simp only [encBits_apply]
    split <;> repeat' (first | omega | split)
  · simp only [encBits_apply]
    split <;> repeat' (first | omega | split)
  · cases hf : bghsv2DecodeFrame bits with
    | none => simp [decodeEvaluatorRecord, hf]
    | some p =>
      obtain ⟨field, rest⟩ := p
      simp [decodeEvaluatorRecord, hf]

/-- A canonical tag remains distinct from both terminators during a record read. -/
theorem decodeEvaluatorRecord_natFields {tag : ℕ} (ht : tag ≤ 4) (a b : ℕ)
    (tail : List Bool) :
    decodeEvaluatorRecord (natField tag ++ (natField a ++ (natField b ++ tail))) =
      some (tag, a, b, tail) := by
  have hcanonical := eccCanonicalBinary_encodeNat tag
  have hlayer : Computability.encodeNat tag ≠ [false] := by
    intro h
    rw [h] at hcanonical
    contradiction
  have hprog : Computability.encodeNat tag ≠ [true, false] := by
    intro h
    rw [h] at hcanonical
    contradiction
  have hf :
      bghsv2DecodeFrame (natField tag ++ (natField a ++ (natField b ++ tail))) =
        some (Computability.encodeNat tag, natField a ++ (natField b ++ tail)) :=
    bghsv2DecodeFrame_append _ _
  simp [decodeEvaluatorRecord, hf, hlayer, hprog, decodeGateFields, decode_natField, ht]

@[simp] theorem decodeEvaluatorRecord_layerTerm (tail : List Bool) :
    decodeEvaluatorRecord (layerTerm ++ tail) = some (5, 0, 0, tail) := by
  simp [decodeEvaluatorRecord, decodeFrame_layerTerm]

@[simp] theorem decodeEvaluatorRecord_progTerm (tail : List Bool) :
    decodeEvaluatorRecord (progTerm ++ tail) = some (6, 0, 0, tail) := by
  simp [decodeEvaluatorRecord, decodeFrame_progTerm]

/-- Every successful record read consumes at least one bit. -/
theorem length_lt_of_decodeEvaluatorRecord {bits rest : List Bool} {tag a b : ℕ}
    (h : decodeEvaluatorRecord bits = some (tag, a, b, rest)) :
    rest.length < bits.length := by
  unfold decodeEvaluatorRecord at h
  cases hf : bghsv2DecodeFrame bits with
  | none => simp [hf] at h
  | some p =>
    obtain ⟨field, tail⟩ := p
    simp only [hf] at h
    split at h
    · cases h
      exact length_lt_of_decodeFrame hf
    · split at h
      · cases h
        exact length_lt_of_decodeFrame hf
      · apply length_lt_of_decodeGate (g := gateOfFields tag a b)
        simp [decodeGate_eq_map_decodeGateFields, h]

end PCP.BGHSV05
