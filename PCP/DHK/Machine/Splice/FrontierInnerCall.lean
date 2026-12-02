import PCP.DHK.Machine.Splice.FrontierOuterCall

/-! Frontier polynomial-time certificates for the fixed-arity inner decoder call. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Skip a fixed number of framed words. -/
def fixedWordTail : ℕ → List Bool → List Bool
  | 0, bits => bits
  | n + 1, bits => fixedWordTail n (wirePairSuffix bits)

theorem fixedWordTail_computableInPolyTime (n : ℕ) :
    ComputableInPolyTime (fixedWordTail n) encBits encBits := by
  induction n with
  | zero => exact id'
  | succ n ih => exact ih.comp wirePairSuffix_computableInPolyTime

/-- Test that a word has at least the specified number of valid frames. -/
def fixedWordFramesValid : ℕ → List Bool → Bool
  | 0, _ => true
  | n + 1, bits => (decodeWirePair? bits).isSome && fixedWordFramesValid n (wirePairSuffix bits)

theorem fixedWordFramesValid_computableInPolyTime (n : ℕ) :
    ComputableInPolyTime (fixedWordFramesValid n) encBits encBool := by
  induction n with
  | zero => exact const true
  | succ n ih =>
    exact bool_and' (optionIsSome decodeWirePair_computableInPolyTime)
      (ih.comp wirePairSuffix_computableInPolyTime)

theorem fixedWordFramesValid_decode (n : ℕ) (bits : List Bool) :
    fixedWordFramesValid n bits = (decodeFinWords n bits).isSome := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    cases h : decodeWirePair? bits with
    | none => simp [fixedWordFramesValid, decodeFinWords, h]
    | some pair =>
      obtain ⟨word, tail⟩ := pair
      have he := eq_wirePair_of_decodeWirePair h
      cases htail : decodeFinWords n tail <;>
        simp [he, fixedWordFramesValid, decodeFinWords, ih, htail]

@[simp] theorem fixedWordTail_encodeFinWords (n : ℕ) (words : Fin n → List Bool)
    (tail : List Bool) : fixedWordTail n (encodeFinWords n words tail) = tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [encodeFinWords, fixedWordTail, ih]

theorem fixedWordTail_decode {n : ℕ} {bits tail : List Bool} {words : Fin n → List Bool}
    (h : decodeFinWords n bits = some (words, tail)) : fixedWordTail n bits = tail := by
  rw [eq_encodeFinWords_of_decode_eq_some n bits words tail h, fixedWordTail_encodeFinWords]

/-- Read an indexed word from a fixed sequence of frames. -/
def fixedWordAt (i : ℕ) (bits : List Bool) : List Bool :=
  wirePairPrefix (fixedWordTail i bits)

theorem fixedWordAt_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (fixedWordAt i) encBits encBits :=
  wirePairPrefix_computableInPolyTime.comp (fixedWordTail_computableInPolyTime i)

@[simp] theorem fixedWordAt_encodeFinWords (n : ℕ) (words : Fin n → List Bool)
    (tail : List Bool) (i : Fin n) : fixedWordAt i.val (encodeFinWords n words tail) = words i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fixedWordAt, fixedWordTail, encodeFinWords]
    · simpa [fixedWordAt, fixedWordTail, encodeFinWords] using ih (fun j => words j.succ) j

/-- Assemble any fixed number of certified word writers in the tuple's wire format. -/
theorem encodeFinWords_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) (words : α → Fin n → List Bool) (suffix : α → List Bool)
    (hwords : ∀ i, ComputableInPolyTime (fun a => words a i) enc encBits)
    (hsuffix : ComputableInPolyTime suffix enc encBits) :
    ComputableInPolyTime (fun a => encodeFinWords n (words a) (suffix a)) enc encBits := by
  induction n with
  | zero => exact hsuffix
  | succ n ih =>
    exact wirePair_computableInPolyTime.comp ((hwords 0).prod
      (ih (fun a i => words a i.succ) (fun i => hwords i.succ)))

/-- Read the circuit subtuple, checking the query frames and the whole circuit suffix. -/
def fixedInnerStatement? (p o : ℕ) (bits : List Bool) : Option (List Bool) :=
  let statement := fixedWordTail (p + 1) bits
  let outputs := fixedWordTail (p + 1) statement
  if fixedWordFramesValid (p + 1) bits && fixedWordFramesValid (p + 1) statement &&
      fixedWordFramesValid o outputs && decide (fixedWordTail o outputs = []) then
    some statement
  else none

theorem fixedInnerStatement?_computableInPolyTime (p o : ℕ) :
    ComputableInPolyTime (fixedInnerStatement? p o) encBits (encOption encBits) := by
  have hstatement := fixedWordTail_computableInPolyTime (p + 1)
  have houtputs := hstatement.comp hstatement
  have hfinish := (fixedWordTail_computableInPolyTime o).comp houtputs
  have hframe := fixedWordFramesValid_computableInPolyTime (p + 1)
  have htest := bool_and' (bool_and' (bool_and' hframe (hframe.comp hstatement))
    ((fixedWordFramesValid_computableInPolyTime o).comp houtputs))
    (decide_eq' hfinish (const []))
  exact ite' htest ((optionSome encBits).comp hstatement) (const none)

theorem fixedInnerStatement?_eq (p o : ℕ) (bits : List Bool) :
    fixedInnerStatement? p o bits =
      match decodePrimeFieldGeneratedTupleWords p o bits with
      | some (tuple, []) => some (encodePrimeFieldInnerStatementWords tuple)
      | _ => none := by
  unfold fixedInnerStatement? decodePrimeFieldGeneratedTupleWords
  cases hmain : decodeWirePair? bits with
  | none => simp [fixedWordFramesValid, hmain]
  | some main =>
    obtain ⟨mainWord, rest⟩ := main
    have hbits := eq_wirePair_of_decodeWirePair hmain
    cases hproj : decodeFinWords p rest with
    | none => simp [hbits, fixedWordFramesValid, fixedWordFramesValid_decode, hproj]
    | some proj =>
      obtain ⟨projWords, statement⟩ := proj
      have htail := fixedWordTail_decode hproj
      simp only [hbits, fixedWordTail, wirePairSuffix_wirePair, htail,
        fixedWordFramesValid, decodeWirePair?_wirePair, Option.isSome_some,
        Bool.true_and, fixedWordFramesValid_decode, hproj]
      cases hpred : decodeWirePair? statement with
      | none => simp
      | some pred =>
        obtain ⟨predWord, rest₂⟩ := pred
        have hstatement := eq_wirePair_of_decodeWirePair hpred
        cases hproject : decodeFinWords p rest₂ with
        | none => simp [hstatement, hproject]
        | some project =>
          obtain ⟨projectWords, outputs⟩ := project
          have houtputs := fixedWordTail_decode hproject
          simp only [hstatement, Option.isSome_some, Bool.true_and,
            wirePairSuffix_wirePair, hproject, houtputs]
          cases hout : decodeFinWords o outputs with
          | none => simp
          | some output =>
            obtain ⟨outputWords, tail⟩ := output
            have ht := fixedWordTail_decode hout
            cases tail with
            | nil =>
              simp [encodePrimeFieldInnerStatementWords,
                eq_encodeFinWords_of_decode_eq_some _ _ _ _ hproject,
                eq_encodeFinWords_of_decode_eq_some _ _ _ _ hout]
            | cons hd tl => simp [ht]

theorem fixedWordFramesValid_modular (bits : List Bool) :
    fixedWordFramesValid 4 bits = (decodeModularGenerateInput bits).isSome := by
  unfold decodeModularGenerateInput
  cases h₁ : decodeWirePair? bits with
  | none => simp [fixedWordFramesValid, h₁]
  | some a =>
    obtain ⟨w₁, r₁⟩ := a
    have he₁ := eq_wirePair_of_decodeWirePair h₁
    cases h₂ : decodeWirePair? r₁ with
    | none => simp [he₁, fixedWordFramesValid, h₂]
    | some a =>
      obtain ⟨w₂, r₂⟩ := a
      have he₂ := eq_wirePair_of_decodeWirePair h₂
      cases h₃ : decodeWirePair? r₂ with
      | none => simp [he₁, he₂, fixedWordFramesValid, h₃]
      | some a =>
        obtain ⟨w₃, r₃⟩ := a
        have he₃ := eq_wirePair_of_decodeWirePair h₃
        cases h₄ : decodeWirePair? r₃ <;>
          simp [he₁, he₂, he₃, fixedWordFramesValid, h₄]

/-- The inner request from the outer reply and the retained original input. -/
def fixedInnerCallWords (p o : ℕ) (reply original : List Bool) : List Bool :=
  if fixedWordFramesValid 4 original then
    (fixedInnerStatement? p o reply).elim [] (fun statement =>
      wirePair statement (fixedWordTail 3 original))
  else []

theorem fixedInnerCallWords_computableInPolyTime (p o : ℕ) :
    ComputableInPolyTime (fun q : List Bool × List Bool => fixedInnerCallWords p o q.1 q.2)
      (encPair encBits encBits) encBits := by
  let input := encPair encBits encBits
  have htest := (fixedWordFramesValid_computableInPolyTime 4).comp (snd encBits encBits)
  have hstmt := (fixedInnerStatement?_computableInPolyTime p o).comp (fst encBits encBits)
  have htail := (fixedWordTail_computableInPolyTime 3).comp (snd encBits encBits)
  have hbody : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
      wirePair q.2 (fixedWordTail 3 q.1.2)) (encPair input encBits) encBits :=
    wirePair_computableInPolyTime.comp ((snd input encBits).prod (htail.comp (fst input encBits)))
  have hrequest := hstmt.optionElimWithInput
    (body := fun (q : List Bool × List Bool) statement =>
      wirePair statement (fixedWordTail 3 q.2)) (const []) hbody
  exact ite' htest hrequest (const [])

def fixedInnerCallPacket (p o : ℕ) (bits : List Bool) : List Bool :=
  if (decodeWirePair? bits).isSome then
    fixedInnerCallWords p o (wirePairPrefix bits) (wirePairSuffix bits)
  else []

theorem fixedInnerCallPacket_computableInPolyTime (p o : ℕ) :
    ComputableInPolyTime (fixedInnerCallPacket p o) encBits encBits := by
  have htest := optionIsSome decodeWirePair_computableInPolyTime
  have hbody := (fixedInnerCallWords_computableInPolyTime p o).comp
    (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)
  exact ite' htest hbody (const [])

theorem fixedInnerCallPacket_eq (p o : ℕ) (bits : List Bool) :
    fixedInnerCallPacket p o bits = packedModularInnerCallInput p o bits := by
  unfold fixedInnerCallPacket packedModularInnerCallInput
  cases h : decodeWirePair? bits with
  | none => simp
  | some words =>
    obtain ⟨reply, original⟩ := words
    have hbits := eq_wirePair_of_decodeWirePair h
    simp only [hbits, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Option.isSome_some, ite_true]
    unfold fixedInnerCallWords
    rw [fixedWordFramesValid_modular]
    cases hin : decodeModularGenerateInput original with
    | none => simp
    | some input =>
      have he := eq_encodeModularGenerateInput_of_decode_eq_some hin
      simp only [Option.isSome_some, ite_true, fixedInnerStatement?_eq]
      have htail : fixedWordTail 3 original = wirePair input.innerRand input.innerIndex := by
        rw [he]
        simp [fixedWordTail, encodeModularGenerateInput]
      rw [htail]
      cases hout : decodePrimeFieldGeneratedTupleWords p o reply with
      | none => rfl
      | some result =>
        obtain ⟨tuple, tail⟩ := result
        cases tail <;> rfl

theorem packedModularInnerCallInput_computableInPolyTime (p o : ℕ) :
    ComputableInPolyTime (packedModularInnerCallInput p o) encBits encBits :=
  (fixedInnerCallPacket_computableInPolyTime p o).of_enc_eq
    (fun bits => congrArg encBits (fixedInnerCallPacket_eq p o bits).symm)

theorem packedModularInnerStage_computableInPolyTime (p o : ℕ)
    {innerPacked : List Bool → List Bool} (hinner : ComputableInPolyTime innerPacked encBits encBits) :
    ComputableInPolyTime (packedModularInnerStage p o innerPacked) encBits encBits :=
  wirePair_computableInPolyTime.comp
    ((hinner.comp (packedModularInnerCallInput_computableInPolyTime p o)).prod id')

end PCP.DHK.Encoding
