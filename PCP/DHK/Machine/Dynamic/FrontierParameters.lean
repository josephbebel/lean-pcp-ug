import PCP.DHK.Machine.Dynamic.Parameters
import PCP.HPS.FrontierParser

/-! Polynomial-time parsing of the dynamic DHK composition descriptor. -/

namespace PCP.DHK.Encoding

open PCP.HPS.QuadEq (readUnary unaryBits readUnary_eq_some_iff
  readUnary_computableInPolyTime)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev natEntriesState := encPair (encList encUnary) encBits

/-- Consume one unary entry and add it to the reversed accumulator. -/
def natEntriesStep (state : Option (List ℕ × List Bool)) : Option (List ℕ × List Bool) := do
  let (values, bits) ← state
  let (value, rest) ← readUnary bits
  pure (value :: values, rest)

theorem natEntriesStep_computableInPolyTime :
    ComputableInPolyTime natEntriesStep (encOption natEntriesState) (encOption natEntriesState) := by
  let input := encOption natEntriesState
  let header := encPair encUnary encBits
  let bodyInput := encPair input natEntriesState
  have hstate := snd input natEntriesState
  have hheader := readUnary_computableInPolyTime.comp hstate.snd'
  have hvalues := (fst bodyInput header).snd'.fst'
  have hfield := snd bodyInput header
  have hbody := optionMapWithInput
    (f := fun p q => (q.1 :: p.2.1, q.2)) hheader
    ((cons' hfield.fst' hvalues).prod hfield.snd')
  apply (optionElimWithInput
    (body := fun _ p => (readUnary p.2).map (fun q => (q.1 :: p.1, q.2)))
    (id' (encIn := input)) (const none) hbody).of_enc_eq
  intro state
  cases state with
  | none => rfl
  | some p =>
    rcases p with ⟨values, bits⟩
    cases h : readUnary bits <;> simp [natEntriesStep, h]

theorem natEntriesState_length (values : List ℕ) (bits : List Bool) :
    (encOption natEntriesState (some (values, bits))).length =
      4 * values.sum + 2 * values.length + bits.length + 2 := by
  have hl (xs : List ℕ) : (encList encUnary xs).length = 2 * xs.sum + xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
        List.length_replicate, List.sum_cons, List.length_cons, ih]
      omega
  simp only [encOption_some, List.length_cons, natEntriesState, length_encPair,
    encBits_apply, hl]
  omega

theorem natEntriesStep_budget (limit : ℕ) (state : Option (List ℕ × List Bool))
    (h : ∀ values bits, state = some (values, bits) →
      values.sum + values.length + bits.length ≤ limit) :
    ∀ values bits, natEntriesStep state = some (values, bits) →
      values.sum + values.length + bits.length ≤ limit := by
  rcases state with _ | ⟨prior, input⟩
  · simp [natEntriesStep]
  intro values bits hstep
  cases hread : readUnary input with
  | none => simp [natEntriesStep, hread] at hstep
  | some result =>
    rcases result with ⟨n, rest⟩
    simp [natEntriesStep, hread] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have hprior := h prior input rfl
    rw [(readUnary_eq_some_iff input n rest).mp hread] at hprior
    simp only [List.sum_cons, List.length_cons, List.length_append,
      unaryBits, List.length_replicate] at *
    omega

theorem natEntriesStep_iterate (count : ℕ) (values : List ℕ) (bits : List Bool) :
    (natEntriesStep^[count] (some (values, bits))).map (fun p => (p.1.reverse, p.2)) =
      (decodeNatEntries count bits).map (fun p => (values.reverse ++ p.1, p.2)) := by
  induction count generalizing values bits with
  | zero => simp [decodeNatEntries]
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    cases hread : readUnary bits with
    | none =>
      have hnone : natEntriesStep^[count] none = none := by
        exact Function.iterate_fixed (f := natEntriesStep) rfl count
      simp [natEntriesStep, hread, decodeNatEntries, hnone]
    | some p =>
      rcases p with ⟨n, rest⟩
      simp only [natEntriesStep, Option.bind_eq_bind, Option.bind_some, hread, pure,
        decodeNatEntries]
      rw [ih]
      cases decodeNatEntries count rest <;> simp [List.reverse_cons, List.append_assoc]

/-- Decode a unary number of consecutive fields, returning their values and the suffix. -/
theorem decodeNatEntries_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeNatEntries p.1 p.2)
      (encPair encUnary encBits) (encOption natEntriesState) := by
  let input := encPair encUnary encBits
  let init := fun p : ℕ × List Bool => some (([] : List ℕ), p.2)
  have hinit : ComputableInPolyTime init input (encOption natEntriesState) :=
    (optionSome natEntriesState).comp ((const []).prod (snd encUnary encBits))
  let invariant := fun (p : ℕ × List Bool) (_ : ℕ) (state : Option (List ℕ × List Bool)) =>
    ∀ (values : List ℕ) (bits : List Bool), state = some (values, bits) →
      values.sum + values.length + bits.length ≤ p.2.length
  have hiter := (iterate_spec (fst encUnary encBits) hinit natEntriesStep_computableInPolyTime
    invariant
    (by
      rintro ⟨n, bits⟩ values rest h
      simp [init] at h
      rcases h with ⟨rfl, rfl⟩
      simp)
    (fun p _ state _ h => natEntriesStep_budget p.2.length state h)
    (size := fun p => 4 * (input p).length + 2)
    ((PolyBounded.const 4 |>.mul .self).add (.const 2))
    (by
      rintro ⟨n, bits⟩ i (_ | ⟨values, rest⟩) hi h
      · simp [input, encOption_none]
      · have hb := h values rest rfl
        change values.sum + values.length + rest.length ≤ bits.length at hb
        simp only [natEntriesState_length, input, length_encPair, encBits_apply,
          encUnary_apply, List.length_replicate]
        omega)).1
  have hfinish := optionMapWithInput (f := fun _ (p : List ℕ × List Bool) => (p.1.reverse, p.2))
    hiter ((listReverseWithInput (snd input natEntriesState).fst').prod
      (snd input natEntriesState).snd')
  apply hfinish.of_enc_eq
  rintro ⟨n, bits⟩
  simp only [init, natEntriesStep_iterate, List.reverse_nil, List.nil_append]
  cases decodeNatEntries n bits <;> rfl

theorem decodeNatListPrefix_computableInPolyTime :
    ComputableInPolyTime decodeNatListPrefix? encBits (encOption natEntriesState) := by
  have hbody := decodeNatEntries_computableInPolyTime.comp (snd encBits (encPair encUnary encBits))
  apply (optionElimWithInput (body := fun _ (p : ℕ × List Bool) => decodeNatEntries p.1 p.2)
    readUnary_computableInPolyTime (const none) hbody).of_enc_eq
  intro bits
  cases h : readUnary bits <;> simp [decodeNatListPrefix?, h]

/-- Keep the decoded fields and read one more field from the remaining bits. -/
def readDescriptorField {α β : Type}
    (read : List Bool → Option (β × List Bool)) (state : Option (α × List Bool)) :
    Option ((α × β) × List Bool) := do
  let (fields, bits) ← state
  let (field, rest) ← read bits
  pure ((fields, field), rest)

theorem readDescriptorField_computableInPolyTime {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {read : List Bool → Option (β × List Bool)}
    (hread : ComputableInPolyTime read encBits (encOption (encPair encB encBits))) :
    ComputableInPolyTime (readDescriptorField (α := α) read)
      (encOption (encPair encA encBits))
      (encOption (encPair (encPair encA encB) encBits)) := by
  let data := encPair encA encBits
  let input := encOption data
  let field := encPair encB encBits
  let branch := encPair input data
  have hparsed := hread.comp (snd input data).snd'
  have hnew := snd branch field
  have hprior := (fst branch field).snd'.fst'
  have hbody := optionMapWithInput
    (f := fun p q => ((p.2.1, q.1), q.2)) hparsed
    ((hprior.prod hnew.fst').prod hnew.snd')
  apply (optionElimWithInput
    (body := fun _ p => (read p.2).map (fun q => ((p.1, q.1), q.2)))
    (id' (encIn := input)) (const none) hbody).of_enc_eq
  intro state
  rcases state with _ | ⟨fields, bits⟩
  · rfl
  · cases h : read bits <;> simp [readDescriptorField, h]

abbrev descriptorFields := (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × List ℕ) × List ℕ

abbrev encDescriptorFields : descriptorFields ↪ List Bool :=
  encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
    encUnary) encUnary) (encList encUnary)) (encList encUnary)

def descriptorFieldsEquiv : DynamicModularParameters ≃ descriptorFields where
  toFun p := ((((((p.outerProjectionCount, p.innerProjectionCount), p.outerOutputCount),
    p.innerOutputCount), p.consistencySlot), p.outerProjectionSlots), p.outerOutputSlots)
  invFun
    | ((((((op, ip), oo), io), s), ps), os) => ⟨op, ip, oo, io, s, ps, os⟩
  left_inv := by rintro ⟨op, ip, oo, io, s, ps, os⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟨⟨⟨op, ip⟩, oo⟩, io⟩, s⟩, ps⟩, os⟩; rfl

def encDynamicModularParameters : DynamicModularParameters ↪ List Bool :=
  descriptorFieldsEquiv.toEmbedding.trans encDescriptorFields

theorem descriptorFields_computableInPolyTime :
    ComputableInPolyTime descriptorFieldsEquiv encDynamicModularParameters encDescriptorFields :=
  .of_eq fun _ => rfl

theorem descriptorOuterProjectionCount_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.outerProjectionCount
      encDynamicModularParameters encUnary :=
  descriptorFields_computableInPolyTime.fst'.fst'.fst'.fst'.fst'.fst'

theorem descriptorInnerProjectionCount_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.innerProjectionCount
      encDynamicModularParameters encUnary :=
  descriptorFields_computableInPolyTime.fst'.fst'.fst'.fst'.fst'.snd'

theorem descriptorOuterOutputCount_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.outerOutputCount
      encDynamicModularParameters encUnary :=
  descriptorFields_computableInPolyTime.fst'.fst'.fst'.fst'.snd'

theorem descriptorInnerOutputCount_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.innerOutputCount
      encDynamicModularParameters encUnary :=
  descriptorFields_computableInPolyTime.fst'.fst'.fst'.snd'

theorem descriptorConsistencySlot_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.consistencySlot
      encDynamicModularParameters encUnary :=
  descriptorFields_computableInPolyTime.fst'.fst'.snd'

theorem descriptorOuterProjectionSlots_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.outerProjectionSlots
      encDynamicModularParameters (encList encUnary) :=
  descriptorFields_computableInPolyTime.fst'.snd'

theorem descriptorOuterOutputSlots_computableInPolyTime :
    ComputableInPolyTime DynamicModularParameters.outerOutputSlots
      encDynamicModularParameters (encList encUnary) :=
  descriptorFields_computableInPolyTime.snd'

theorem decodeDynamicModularParametersPrefix_computableInPolyTime :
    ComputableInPolyTime decodeDynamicModularParametersPrefix? encBits
      (encOption (encPair encDynamicModularParameters encBits)) := by
  have hnat {α : Type} {ea : α ↪ List Bool} :=
    readDescriptorField_computableInPolyTime (encA := ea) readUnary_computableInPolyTime
  have hlist {α : Type} {ea : α ↪ List Bool} :=
    readDescriptorField_computableInPolyTime (encA := ea) decodeNatListPrefix_computableInPolyTime
  have hfields := hlist.comp (hlist.comp (hnat.comp (hnat.comp (hnat.comp
    (hnat.comp readUnary_computableInPolyTime)))))
  apply hfields.of_enc_eq
  intro bits
  simp only [decodeDynamicModularParametersPrefix?, Function.comp_apply, readDescriptorField,
    Option.bind_eq_bind]
  cases h₁ : readUnary bits with
  | none => rfl
  | some p₁ =>
    rcases p₁ with ⟨op, b₁⟩
    cases h₂ : readUnary b₁ with
    | none => simp [h₂]
    | some p₂ =>
      rcases p₂ with ⟨ip, b₂⟩
      cases h₃ : readUnary b₂ with
      | none => simp [h₂, h₃]
      | some p₃ =>
        rcases p₃ with ⟨oo, b₃⟩
        cases h₄ : readUnary b₃ with
        | none => simp [h₂, h₃, h₄]
        | some p₄ =>
          rcases p₄ with ⟨io, b₄⟩
          cases h₅ : readUnary b₄ with
          | none => simp [h₂, h₃, h₄, h₅]
          | some p₅ =>
            rcases p₅ with ⟨slot, b₅⟩
            cases h₆ : decodeNatListPrefix? b₅ with
            | none => simp [h₂, h₃, h₄, h₅, h₆]
            | some p₆ =>
              rcases p₆ with ⟨ps, b₆⟩
              cases h₇ : decodeNatListPrefix? b₆ with
              | none => simp [h₂, h₃, h₄, h₅, h₆, h₇]
              | some p₇ =>
                rcases p₇ with ⟨os, tail⟩
                simp [h₂, h₃, h₄, h₅, h₆, h₇, encDynamicModularParameters,
                  descriptorFieldsEquiv]

/-- Parse the descriptor and accept only when all input bits were consumed. -/
theorem decodeDynamicModularParameters_computableInPolyTime :
    ComputableInPolyTime decodeDynamicModularParameters? encBits
      (encOption encDynamicModularParameters) := by
  let packet := encPair encDynamicModularParameters encBits
  have hdata := snd encBits packet
  have hbody := ite' (unary_eq' (length_bits.comp hdata.snd') (const 0))
    ((optionSome encDynamicModularParameters).comp hdata.fst') (const none)
  apply (optionElimWithInput
    (body := fun _ (p : DynamicModularParameters × List Bool) =>
      if decide (p.2.length = 0) then some p.1 else none)
    decodeDynamicModularParametersPrefix_computableInPolyTime
    (const none) hbody).of_enc_eq
  intro bits
  unfold decodeDynamicModularParameters?
  cases h : decodeDynamicModularParametersPrefix? bits with
  | none => rfl
  | some p =>
    rcases p with ⟨params, tail⟩
    cases tail <;> simp

/-- Range and length checks for a plain slot list. -/
def slotListValid (bound count : ℕ) (values : List ℕ) : Bool :=
  decide (values.length = count) && values.all (fun value => decide (value < bound))

theorem slotListValid_eq_isSome (bound count : ℕ) (values : List ℕ) :
    slotListValid bound count values = (finVectorOfList? bound count values).isSome := by
  unfold slotListValid finVectorOfList?
  split
  · rename_i hlength
    have hbound :
        (∀ i : Fin count, values.get ⟨i.val, by omega⟩ < bound) ↔
          (∀ value ∈ values, value < bound) := by
      constructor
      · intro h value hmem
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        rw [← hi]
        exact h ⟨i.val, hlength ▸ i.isLt⟩
      · intro h i
        exact h _ (List.get_mem ..)
    by_cases h : ∀ value ∈ values, value < bound
    · have hall : values.all (fun value => decide (value < bound)) = true :=
        List.all_eq_true.mpr fun value hm => decide_eq_true (h value hm)
      rw [dite_eq_left (hbound.mpr h)]
      simp [hlength, hall]
    · have hall : values.all (fun value => decide (value < bound)) = false := by
        cases he : values.all (fun value => decide (value < bound))
        · rfl
        · exact (h fun value hm => of_decide_eq_true (List.all_eq_true.mp he value hm)).elim
      rw [dite_eq_right (fun hb => h (hbound.mp hb))]
      simp [hlength, hall]
  · rename_i hlength
    simp [hlength]

theorem slotListValid_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List ℕ => slotListValid p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList encUnary))) encBool := by
  let tail := encPair encUnary (encList encUnary)
  let input := encPair encUnary tail
  have hvalues := (snd encUnary tail).snd'
  have hlength := unary_eq' ((length encUnary).comp hvalues) (snd encUnary tail).fst'
  have htest : ComputableInPolyTime (fun p : (ℕ × ℕ × List ℕ) × ℕ => decide (p.2 < p.1.1))
      (encPair input encUnary) encBool :=
    unary_lt' (snd input encUnary) (fst input encUnary).fst'
  exact bool_and' hlength (allWithInput hvalues htest)

theorem dynamicModularSlotsValid_computableInPolyTime :
    ComputableInPolyTime (fun p : DynamicModularParameters => p.decodeSlots?.isSome)
      encDynamicModularParameters encBool := by
  have hops := descriptorOuterProjectionSlots_computableInPolyTime
  have hoos := descriptorOuterOutputSlots_computableInPolyTime
  have hop := descriptorOuterProjectionCount_computableInPolyTime
  have hoo := descriptorOuterOutputCount_computableInPolyTime
  have hio := descriptorInnerOutputCount_computableInPolyTime
  have hslot := descriptorConsistencySlot_computableInPolyTime
  have hproj := slotListValid_computableInPolyTime.comp (hio.prod (hop.prod hops))
  have hout := slotListValid_computableInPolyTime.comp (hio.prod (hoo.prod hoos))
  apply (bool_and' (unary_lt' hslot hio) (bool_and' hproj hout)).of_enc_eq
  intro p
  simp only [Function.comp_apply, slotListValid_eq_isSome]
  unfold DynamicModularParameters.decodeSlots?
  split
  · rename_i hconsistency
    cases finVectorOfList? p.innerOutputCount p.outerProjectionCount p.outerProjectionSlots <;>
      cases finVectorOfList? p.innerOutputCount p.outerOutputCount p.outerOutputSlots <;>
      simp [hconsistency]
  · rename_i hconsistency
    simp [hconsistency]

end PCP.DHK.Encoding
