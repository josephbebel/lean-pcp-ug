import PCP.DHK.Machine.QuerySerialization
import PCP.DHK.Machine.Dynamic.FrontierSplice

/-! Frontier polynomial-time certificates for the modular verifier's query word. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Validate the complete tuple, then write only the main and projection query fields. -/
def frontierTupleQueryWord (p o : ℕ) (bits : List Bool) : List Bool :=
  if (fixedInnerStatement? p o bits).isSome then
    wirePair (wirePairPrefix bits)
      (encodeIndexedWords p (fun k => fixedWordAt k (wirePairSuffix bits)) [])
  else []

theorem frontierTupleQueryWord_eq (p o : ℕ) (bits : List Bool) :
    frontierTupleQueryWord p o bits = primeFieldGeneratedTupleQueryWord p o bits := by
  unfold frontierTupleQueryWord primeFieldGeneratedTupleQueryWord
  rw [fixedInnerStatement?_eq]
  cases hd : decodePrimeFieldGeneratedTupleWords p o bits with
  | none => rfl
  | some result =>
    obtain ⟨t, tail⟩ := result
    cases tail with
    | cons b rest => rfl
    | nil =>
      rw [eq_encodePrimeFieldGeneratedTupleWords_of_decode_eq_some hd]
      simp [primeFieldGeneratedTupleWordsQueryWord, encodePrimeFieldGeneratedTupleWords,
        encodeIndexedWords_eq_encodeFinWords]

abbrev encTupleQueryInput : (ℕ × ℕ × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encUnary encBits)

theorem frontierTupleQueryWord_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => frontierTupleQueryWord x.1 x.2.1 x.2.2)
      encTupleQueryInput encBits := by
  let tail := encPair encUnary encBits
  have hp := fst encUnary tail
  have hb := (snd encUnary tail).snd'
  have hs := wirePairSuffix_computableInPolyTime.comp hb
  have hs' := hs.comp (fst encTupleQueryInput encUnary)
  have hi := snd encTupleQueryInput encUnary
  have hread : ComputableInPolyTime (fun x : (ℕ × ℕ × List Bool) × ℕ =>
      fixedWordAt x.2 (wirePairSuffix x.1.2.2)) (encPair encTupleQueryInput encUnary) encBits :=
    runtimeWordAt_computableInPolyTime.comp (hi.prod hs')
  have hwrite := encodeIndexedWords_computableInPolyTime
    (word := fun x k => fixedWordAt k (wirePairSuffix x.2.2)) hp hread (const [])
  have hpair := wirePair_computableInPolyTime.comp
    ((wirePairPrefix_computableInPolyTime.comp hb).prod hwrite)
  exact ite' (optionIsSome runtimeInnerStatement_computableInPolyTime) hpair (const [])

theorem primeFieldGeneratedTupleQueryWord_computableInPolyTime :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool => primeFieldGeneratedTupleQueryWord x.1 x.2.1 x.2.2)
      encTupleQueryInput encBits :=
  frontierTupleQueryWord_computableInPolyTime.of_enc_eq
    (fun x => congrArg encBits (frontierTupleQueryWord_eq x.1 x.2.1 x.2.2).symm)

def queryWordFromDescriptor (p : DynamicModularParameters) (reply : List Bool) : List Bool :=
  primeFieldGeneratedTupleQueryWord (p.innerProjectionCount + (1 + p.outerProjectionCount))
    p.outerOutputCount reply

theorem queryWordFromDescriptor_computableInPolyTime :
    ComputableInPolyTime (fun x : DynamicModularParameters × List Bool =>
      queryWordFromDescriptor x.1 x.2) (encPair encDynamicModularParameters encBits) encBits := by
  have hp := fst encDynamicModularParameters encBits
  have hi := descriptorInnerProjectionCount_computableInPolyTime.comp hp
  have ho := descriptorOuterProjectionCount_computableInPolyTime.comp hp
  have hn := unary_add' hi (unary_add' (const 1) ho)
  have hr := descriptorOuterOutputCount_computableInPolyTime.comp hp
  exact primeFieldGeneratedTupleQueryWord_computableInPolyTime.comp
    (hn.prod (hr.prod (snd encDynamicModularParameters encBits)))

def frontierQueryFromPacket (frames : ℕ) (eval : List Bool → List Bool) (bits : List Bool) :
    List Bool :=
  if fixedWordFramesValid (frames + 1) bits then
    (decodeDynamicModularParameters? (fixedWordAt frames bits)).elim [] fun p =>
      queryWordFromDescriptor p (eval bits)
  else []

theorem frontierQueryFromPacket_computableInPolyTime (frames : ℕ) {eval : List Bool → List Bool}
    (hEval : ComputableInPolyTime eval encBits encBits) :
    ComputableInPolyTime (frontierQueryFromPacket frames eval) encBits encBits := by
  have hdecode := decodeDynamicModularParameters_computableInPolyTime.comp
    (fixedWordAt_computableInPolyTime frames)
  have hbody : ComputableInPolyTime (fun x : List Bool × DynamicModularParameters =>
      queryWordFromDescriptor x.2 (eval x.1))
      (encPair encBits encDynamicModularParameters) encBits :=
    queryWordFromDescriptor_computableInPolyTime.comp ((snd encBits encDynamicModularParameters).prod
      (hEval.comp (fst encBits encDynamicModularParameters)))
  have hquery := hdecode.optionElimWithInput
    (body := fun bits p => queryWordFromDescriptor p (eval bits)) (const []) hbody
  exact ite' (fixedWordFramesValid_computableInPolyTime (frames + 1)) hquery (const [])

theorem frontierQueryFromPacket_compose_eq (outer inner : List Bool → List Bool) (bits : List Bool) :
    frontierQueryFromPacket 0 (dynamicPackedModularComposeGenerate outer inner) bits =
      dynamicPackedModularComposeGenerateQueryWord outer inner bits := by
  unfold frontierQueryFromPacket dynamicPackedModularComposeGenerateQueryWord
  cases h : decodeWirePair? bits with
  | none => simp [h, fixedWordFramesValid]
  | some pair =>
    obtain ⟨descriptor, input⟩ := pair
    have he := eq_wirePair_of_decodeWirePair h
    simp only [he, fixedWordFramesValid, decodeWirePair?_wirePair, Option.isSome_some,
      Bool.and_self, ite_true, fixedWordAt, fixedWordTail, wirePairPrefix_wirePair]
    cases decodeDynamicModularParameters? descriptor <;> rfl

theorem dynamicPackedModularComposeGenerateQueryWord_computableInPolyTime
    {outer inner : List Bool → List Bool}
    (ho : ComputableInPolyTime outer encBits encBits)
    (hi : ComputableInPolyTime inner encBits encBits) :
    ComputableInPolyTime (dynamicPackedModularComposeGenerateQueryWord outer inner) encBits encBits :=
  (frontierQueryFromPacket_computableInPolyTime 0
    (dynamicPackedModularComposeGenerate_computableInPolyTime ho hi)).of_enc_eq
    (fun bits => congrArg encBits (frontierQueryFromPacket_compose_eq outer inner bits).symm)

theorem frontierQueryFromPacket_splice_eq (bits : List Bool) :
    frontierQueryFromPacket 2 dynamicPackedModularSpliceOutput bits =
      dynamicPackedModularSpliceQueryWord bits := by
  unfold frontierQueryFromPacket dynamicPackedModularSpliceQueryWord
  cases hi : decodeWirePair? bits with
  | none => simp [hi, fixedWordFramesValid]
  | some first =>
    obtain ⟨inner, stage⟩ := first
    have he := eq_wirePair_of_decodeWirePair hi
    cases ho : decodeWirePair? stage with
    | none => simp [he, fixedWordFramesValid, ho]
    | some second =>
      obtain ⟨outer, rest⟩ := second
      have hs := eq_wirePair_of_decodeWirePair ho
      cases hp : decodeWirePair? rest with
      | none => simp [he, hs, fixedWordFramesValid, hp]
      | some third =>
        obtain ⟨descriptor, original⟩ := third
        have hr := eq_wirePair_of_decodeWirePair hp
        simp only [he, hs, hr, fixedWordFramesValid, decodeWirePair?_wirePair,
          wirePairSuffix_wirePair, Option.isSome_some, Bool.and_self, ite_true,
          fixedWordAt, fixedWordTail, wirePairPrefix_wirePair]
        cases decodeDynamicModularParameters? descriptor <;> rfl

theorem dynamicPackedModularSpliceQueryWord_computableInPolyTime :
    ComputableInPolyTime dynamicPackedModularSpliceQueryWord encBits encBits :=
  (frontierQueryFromPacket_computableInPolyTime 2
    dynamicPackedModularSpliceOutput_computableInPolyTime).of_enc_eq
    (fun bits => congrArg encBits (frontierQueryFromPacket_splice_eq bits).symm)

end PCP.DHK.Encoding
