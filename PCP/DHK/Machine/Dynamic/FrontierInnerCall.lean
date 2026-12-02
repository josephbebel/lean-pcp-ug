import PCP.DHK.Machine.Dynamic.FrontierParameters
import PCP.DHK.Machine.Splice.FrontierInnerCall

/-! Frontier polynomial-time certificates for the runtime-arity inner decoder call. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Consume one exact frame, retaining only the suffix. -/
def skipFrame (state : Option (List Bool)) : Option (List Bool) :=
  state.bind fun bits => (decodeWirePair? bits).map Prod.snd

theorem skipFrame_computableInPolyTime :
    ComputableInPolyTime skipFrame (encOption encBits) (encOption encBits) := by
  let input := encOption encBits
  let body := encPair input encBits
  let words := encPair encBits encBits
  have hdecode := decodeWirePair_computableInPolyTime.comp (snd input encBits)
  have hbody := optionMapWithInput (f := fun _ p => p.2) hdecode (snd body words).snd'
  apply (optionElimWithInput
    (body := fun _ bits => (decodeWirePair? bits).map Prod.snd)
    (id' (encIn := input)) (const none) hbody).of_enc_eq
  intro state
  cases state <;> rfl

theorem skipFrame_iterate (n : ℕ) (bits : List Bool) :
    skipFrame^[n] (some bits) =
      if fixedWordFramesValid n bits then some (fixedWordTail n bits) else none := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : decodeWirePair? bits with
    | none =>
      have hz : skipFrame^[n] none = none := Function.iterate_fixed (f := skipFrame) rfl n
      simp [skipFrame, h, fixedWordFramesValid, hz]
    | some p =>
      rcases p with ⟨word, tail⟩
      rw [eq_wirePair_of_decodeWirePair h]
      simp [skipFrame, fixedWordFramesValid, fixedWordTail, ih]

theorem skipFrames_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => skipFrame^[p.1] (some p.2))
      (encPair encUnary encBits) (encOption encBits) := by
  let input := encPair encUnary encBits
  let invariant := fun (p : ℕ × List Bool) (_ : ℕ) (state : Option (List Bool)) =>
    ∀ rest, state = some rest → rest.length ≤ p.2.length
  refine (iterate_spec (fst encUnary encBits)
    ((optionSome encBits).comp (snd encUnary encBits)) skipFrame_computableInPolyTime
    invariant ?_ ?_ (size := fun p => (input p).length + 1)
    (PolyBounded.self.add (.const 1)) ?_).1
  · rintro ⟨n, bits⟩ rest h
    cases h
    exact le_rfl
  · rintro p i (_ | bits) hi h rest hrest
    · simp [skipFrame] at hrest
    · cases hdecode : decodeWirePair? bits with
      | none => simp [skipFrame, hdecode] at hrest
      | some pair =>
        rcases pair with ⟨word, tail⟩
        have htail : tail.length ≤ bits.length := (decodeWirePair_parts_length_le hdecode).2
        simp [skipFrame, hdecode] at hrest
        subst rest
        exact htail.trans (h bits rfl)
  · rintro ⟨n, bits⟩ i (_ | rest) hi h
    · simp [input, encOption_none]
    · have hb := h rest rfl
      change rest.length ≤ bits.length at hb
      simp only [encOption_some, List.length_cons, input, length_encPair, encBits_apply,
        encUnary_apply, List.length_replicate]
      omega

theorem runtimeWordFramesValid_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => fixedWordFramesValid p.1 p.2)
      (encPair encUnary encBits) encBool := by
  apply (optionIsSome skipFrames_computableInPolyTime).of_enc_eq
  rintro ⟨n, bits⟩
  rw [skipFrame_iterate]
  cases fixedWordFramesValid n bits <;> rfl

theorem fixedWordTail_nil (n : ℕ) : fixedWordTail n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem fixedWordTail_eq_nil_of_invalid (n : ℕ) (bits : List Bool)
    (h : fixedWordFramesValid n bits = false) : fixedWordTail n bits = [] := by
  induction n generalizing bits with
  | zero => simp [fixedWordFramesValid] at h
  | succ n ih =>
    cases hdecode : decodeWirePair? bits with
    | none => simp [fixedWordTail, wirePairSuffix, hdecode, fixedWordTail_nil]
    | some p =>
      rcases p with ⟨word, tail⟩
      rw [eq_wirePair_of_decodeWirePair hdecode] at h ⊢
      simp [fixedWordFramesValid] at h
      simpa [fixedWordTail] using ih tail h

theorem runtimeWordTail_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => fixedWordTail p.1 p.2)
      (encPair encUnary encBits) encBits := by
  apply (optionGetDWithInput skipFrames_computableInPolyTime (const [])).of_enc_eq
  rintro ⟨n, bits⟩
  rw [skipFrame_iterate]
  cases hv : fixedWordFramesValid n bits
  · simp [fixedWordTail_eq_nil_of_invalid n bits hv]
  · rfl

theorem runtimeInnerStatement_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => fixedInnerStatement? p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encBits)) (encOption encBits) := by
  let tail := encPair encUnary encBits
  have hp := unary_add' (fst encUnary tail) (const 1)
  have ho := (snd encUnary tail).fst'
  have hbits := (snd encUnary tail).snd'
  have hstatement := runtimeWordTail_computableInPolyTime.comp (hp.prod hbits)
  have houtputs := runtimeWordTail_computableInPolyTime.comp (hp.prod hstatement)
  have hfinish := runtimeWordTail_computableInPolyTime.comp (ho.prod houtputs)
  have htest := bool_and'
    (bool_and'
      (bool_and' (runtimeWordFramesValid_computableInPolyTime.comp (hp.prod hbits))
        (runtimeWordFramesValid_computableInPolyTime.comp (hp.prod hstatement)))
      (runtimeWordFramesValid_computableInPolyTime.comp (ho.prod houtputs)))
    (decide_eq' hfinish (const []))
  exact ite' htest ((optionSome encBits).comp hstatement) (const none)

theorem runtimeInnerCallWords_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool =>
      fixedInnerCallWords p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encBits encBits))) encBits := by
  let words := encPair encBits encBits
  let tail := encPair encUnary words
  let input := encPair encUnary tail
  have hp := fst encUnary tail
  have ho := (snd encUnary tail).fst'
  have hreply := (snd encUnary tail).snd'.fst'
  have horiginal := (snd encUnary tail).snd'.snd'
  have htest := (fixedWordFramesValid_computableInPolyTime 4).comp horiginal
  have hstmt := runtimeInnerStatement_computableInPolyTime.comp (hp.prod (ho.prod hreply))
  have htail := (fixedWordTail_computableInPolyTime 3).comp horiginal
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List Bool × List Bool) × List Bool =>
        wirePair p.2 (fixedWordTail 3 p.1.2.2.2)) (encPair input encBits) encBits :=
    wirePair_computableInPolyTime.comp ((snd input encBits).prod (htail.comp (fst input encBits)))
  have hrequest := hstmt.optionElimWithInput
    (body := fun (p : ℕ × ℕ × List Bool × List Bool) statement =>
      wirePair statement (fixedWordTail 3 p.2.2.2)) (const []) hbody
  exact ite' htest hrequest (const [])

theorem dynamicDescriptorArity_computableInPolyTime :
    ComputableInPolyTime
      (fun p : DynamicModularParameters => (p.outerProjectionCount, p.outerOutputCount))
      encDynamicModularParameters (encPair encUnary encUnary) :=
  descriptorOuterProjectionCount_computableInPolyTime.prod
    descriptorOuterOutputCount_computableInPolyTime

def descriptorInnerCallWordsInput (p : List Bool × DynamicModularParameters) :
    ℕ × ℕ × List Bool × List Bool :=
  (p.2.outerProjectionCount, p.2.outerOutputCount, wirePairPrefix p.1,
    wirePairSuffix (wirePairSuffix p.1))

theorem descriptorInnerCallWordsInput_computableInPolyTime :
    ComputableInPolyTime descriptorInnerCallWordsInput (encPair encBits encDynamicModularParameters)
      (encPair encUnary (encPair encUnary (encPair encBits encBits))) := by
  have hcounts := dynamicDescriptorArity_computableInPolyTime.comp (snd encBits encDynamicModularParameters)
  have hreply := wirePairPrefix_computableInPolyTime.comp (fst encBits encDynamicModularParameters)
  have htail := wirePairSuffix_computableInPolyTime.comp (fst encBits encDynamicModularParameters)
  have horiginal := wirePairSuffix_computableInPolyTime.comp htail
  unfold descriptorInnerCallWordsInput
  exact hcounts.fst'.prod (hcounts.snd'.prod (hreply.prod horiginal))

/-- Decode the inner-call words using arities supplied by the descriptor. -/
def innerCallWithDescriptor (bits : List Bool) (params : DynamicModularParameters) : List Bool :=
  let input := descriptorInnerCallWordsInput (bits, params)
  fixedInnerCallWords input.1 input.2.1 input.2.2.1 input.2.2.2

theorem innerCallWithDescriptor_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × DynamicModularParameters =>
      innerCallWithDescriptor p.1 p.2) (encPair encBits encDynamicModularParameters) encBits :=
  (runtimeInnerCallWords_computableInPolyTime.comp
    descriptorInnerCallWordsInput_computableInPolyTime).of_enc_eq fun _ => rfl

theorem dynamicPackedModularInnerCallInput_eq_descriptor (bits : List Bool) :
    dynamicPackedModularInnerCallInput bits =
      if (decodeWirePair? bits).isSome &&
          (decodeWirePair? (wirePairSuffix bits)).isSome then
        (decodeDynamicModularParameters? (wirePairPrefix (wirePairSuffix bits))).elim
          [] (innerCallWithDescriptor bits)
      else [] := by
  unfold dynamicPackedModularInnerCallInput
  cases h₁ : decodeWirePair? bits with
  | none => simp
  | some p =>
    rcases p with ⟨reply, dynamicInput⟩
    have hbits := eq_wirePair_of_decodeWirePair h₁
    cases h₂ : decodeWirePair? dynamicInput with
    | none => simp [hbits, h₂]
    | some q =>
      rcases q with ⟨descriptor, original⟩
      have hdynamic := eq_wirePair_of_decodeWirePair h₂
      cases hp : decodeDynamicModularParameters? descriptor with
      | none => simp [hbits, hdynamic, hp]
      | some params =>
        have hf := (fixedInnerCallPacket_eq params.outerProjectionCount params.outerOutputCount
          (wirePair reply original)).symm
        simp [fixedInnerCallPacket] at hf
        simp [hbits, hdynamic, hp, hf, innerCallWithDescriptor, descriptorInnerCallWordsInput]

/-- The runtime descriptor supplies both arities to the Frontier inner-call machine. -/
theorem dynamicPackedModularInnerCallInput_computableInPolyTime :
    ComputableInPolyTime dynamicPackedModularInnerCallInput encBits encBits := by
  have hwire := optionIsSome decodeWirePair_computableInPolyTime
  have hvalid := bool_and' hwire (hwire.comp wirePairSuffix_computableInPolyTime)
  have hdescriptor := wirePairPrefix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime
  have hparams := decodeDynamicModularParameters_computableInPolyTime.comp hdescriptor
  have hrequest := optionElimWithInput (body := innerCallWithDescriptor) hparams (const [])
    innerCallWithDescriptor_computableInPolyTime
  exact (ite' hvalid hrequest (const [])).of_enc_eq fun bits =>
    congrArg encBits (dynamicPackedModularInnerCallInput_eq_descriptor bits)

theorem dynamicPackedModularInnerStage_computableInPolyTime
    {innerPacked : List Bool → List Bool}
    (hinner : ComputableInPolyTime innerPacked encBits encBits) :
    ComputableInPolyTime (dynamicPackedModularInnerStage innerPacked) encBits encBits :=
  wirePair_computableInPolyTime.comp
    ((hinner.comp dynamicPackedModularInnerCallInput_computableInPolyTime).prod id')

end PCP.DHK.Encoding
