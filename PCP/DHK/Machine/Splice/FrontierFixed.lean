import PCP.DHK.Machine.Splice.FrontierInnerCall

/-! Frontier polynomial-time certificates for the final fixed-arity splice. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Read the fields using total projections. The splice separately checks all frames. -/
def fixedTupleFields (p o : ℕ) (bits : List Bool) : PrimeFieldGeneratedTupleWords p o :=
  let projections := wirePairSuffix bits
  let predicate := fixedWordTail p projections
  let projects := wirePairSuffix predicate
  let outputs := fixedWordTail p projects
  ⟨wirePairPrefix bits, fun i => fixedWordAt i.val projections, wirePairPrefix predicate,
    fun i => fixedWordAt i.val projects, fun i => fixedWordAt i.val outputs⟩

@[simp] theorem fixedTupleFields_encode {p o : ℕ} (t : PrimeFieldGeneratedTupleWords p o) :
    fixedTupleFields p o (encodePrimeFieldGeneratedTupleWords t) = t := by
  cases t
  simp only [fixedTupleFields, encodePrimeFieldGeneratedTupleWords, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, fixedWordTail_encodeFinWords, fixedWordAt_encodeFinWords]

theorem fixedTupleFields_decode {p o : ℕ} {bits : List Bool}
    {t : PrimeFieldGeneratedTupleWords p o}
    (h : decodePrimeFieldGeneratedTupleWords p o bits = some (t, [])) :
    fixedTupleFields p o bits = t := by
  rw [eq_encodePrimeFieldGeneratedTupleWords_of_decode_eq_some h, fixedTupleFields_encode]

theorem encodePrimeFieldGeneratedTupleWords_computableInPolyTime {α : Type}
    {enc : α ↪ List Bool} {p o : ℕ} {tuple : α → PrimeFieldGeneratedTupleWords p o}
    (hm : ComputableInPolyTime (fun a => (tuple a).mainQuery) enc encBits)
    (hq : ∀ i, ComputableInPolyTime (fun a => (tuple a).projectionQuery i) enc encBits)
    (hp : ComputableInPolyTime (fun a => (tuple a).predicateWord) enc encBits)
    (hc : ∀ i, ComputableInPolyTime (fun a => (tuple a).projectWord i) enc encBits)
    (ho : ∀ i, ComputableInPolyTime (fun a => (tuple a).outputWord i) enc encBits) :
    ComputableInPolyTime (fun a => encodePrimeFieldGeneratedTupleWords (tuple a)) enc encBits :=
  wirePair_computableInPolyTime.comp (hm.prod
    (encodeFinWords_computableInPolyTime p _ _ hq
      (wirePair_computableInPolyTime.comp (hp.prod
        (encodeFinWords_computableInPolyTime p _ _ hc
          (encodeFinWords_computableInPolyTime o _ _ ho (const [])))))))

/-- Write the spliced tuple from the three words of a validated packet. -/
def fixedSpliceWrite {p i o j : ℕ} (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j)
    (words : List Bool × List Bool × List Bool) : List Bool :=
  encodePrimeFieldGeneratedTupleWords
    (splicePrimeFieldGeneratedTupleWords (fixedWordAt 1 words.2.2) (fixedWordAt 2 words.2.2)
      (fixedWordTail 4 words.2.2) (fixedTupleFields p o words.2.1)
      (fixedTupleFields i j words.1) slot proj out)

theorem fixedSpliceWrite_computableInPolyTime {p i o j : ℕ}
    (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j) :
    ComputableInPolyTime (fixedSpliceWrite (i := i) slot proj out)
      (encPair encBits (encPair encBits encBits)) encBits := by
  let pair := encPair encBits encBits
  let input := encPair encBits pair
  have hInner := fst encBits pair
  have hOuter := (snd encBits pair).fst'
  have hSource := (snd encBits pair).snd'
  have hr := (fixedWordAt_computableInPolyTime 1).comp hSource
  have hk := (fixedWordAt_computableInPolyTime 2).comp hSource
  have hl := (fixedWordTail_computableInPolyTime 4).comp hSource
  have hprefix {f : _ → List Bool} (hf : ComputableInPolyTime f input encBits) :=
    wirePairPrefix_computableInPolyTime.comp hf
  have hsuffix {f : _ → List Bool} (hf : ComputableInPolyTime f input encBits) :=
    wirePairSuffix_computableInPolyTime.comp hf
  have hskip (n : ℕ) {f : _ → List Bool} (hf : ComputableInPolyTime f input encBits) :=
    (fixedWordTail_computableInPolyTime n).comp hf
  have hword (n : ℕ) {f : _ → List Bool} (hf : ComputableInPolyTime f input encBits) :=
    (fixedWordAt_computableInPolyTime n).comp hf
  have hpair {f g : _ → List Bool} (hf : ComputableInPolyTime f input encBits)
      (hg : ComputableInPolyTime g input encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  unfold fixedSpliceWrite
  apply encodePrimeFieldGeneratedTupleWords_computableInPolyTime
  · exact hpair hr (hpair hk (hprefix hInner))
  · intro q
    simp only [splicePrimeFieldGeneratedTupleWords]
    cases hq : modularProjectionFinEquiv i p q with
    | inl v =>
      exact hpair (const _) (hpair hr (hpair hk (hword v.val (hsuffix hInner))))
    | inr v =>
      cases v with
      | inl _ => exact hpair (const _) (hpair (hprefix hOuter) hl)
      | inr v => exact hpair (const _) (hword v.val (hsuffix hOuter))
  · exact hprefix (hskip i (hsuffix hInner))
  · intro q
    simp only [splicePrimeFieldGeneratedTupleWords]
    have hp := hsuffix (hskip i (hsuffix hInner))
    have ho := hskip i hp
    cases hq : modularProjectionFinEquiv i p q with
    | inl v => exact hword v.val hp
    | inr v =>
      cases v with
      | inl _ => exact hword slot.val ho
      | inr v => exact hword (proj v).val ho
  · intro v
    exact hword (out v).val (hskip i (hsuffix (hskip i (hsuffix hInner))))

def fixedSplicePacket {p i o j : ℕ} (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j)
    (bits : List Bool) : List Bool :=
  let stage := wirePairSuffix bits
  let inner := wirePairPrefix bits
  let outer := wirePairPrefix stage
  let original := wirePairSuffix stage
  if (decodeWirePair? bits).isSome && (decodeWirePair? stage).isSome &&
      fixedWordFramesValid 4 original &&
      (fixedInnerStatement? p o outer).isSome && (fixedInnerStatement? i j inner).isSome then
    fixedSpliceWrite (i := i) slot proj out (inner, outer, original)
  else []

theorem fixedSplicePacket_computableInPolyTime {p i o j : ℕ}
    (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j) :
    ComputableInPolyTime (fixedSplicePacket (i := i) slot proj out) encBits encBits := by
  have hstage := wirePairSuffix_computableInPolyTime
  have hinner := wirePairPrefix_computableInPolyTime
  have houter := wirePairPrefix_computableInPolyTime.comp hstage
  have hsource := wirePairSuffix_computableInPolyTime.comp hstage
  have houterValid := optionIsSome ((fixedInnerStatement?_computableInPolyTime p o).comp houter)
  have hinnerValid := optionIsSome ((fixedInnerStatement?_computableInPolyTime i j).comp hinner)
  have hframes := bool_and' (optionIsSome decodeWirePair_computableInPolyTime)
    (optionIsSome (decodeWirePair_computableInPolyTime.comp hstage))
  have hvalid := bool_and' (bool_and' (bool_and' hframes
    ((fixedWordFramesValid_computableInPolyTime 4).comp hsource)) houterValid) hinnerValid
  have hwrite := (fixedSpliceWrite_computableInPolyTime (i := i) slot proj out).comp
    (hinner.prod (houter.prod hsource))
  exact ite' hvalid hwrite (const [])

theorem fixedSplicePacket_eq {p i o j : ℕ}
    (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j) (bits : List Bool) :
    fixedSplicePacket (i := i) slot proj out bits =
      packedModularSpliceOutput p i o j slot proj out bits := by
  unfold fixedSplicePacket packedModularSpliceOutput
  cases hbits : decodeWirePair? bits with
  | none => simp
  | some pair =>
    obtain ⟨inner, stage⟩ := pair
    have hb := eq_wirePair_of_decodeWirePair hbits
    simp only [hb, wirePairSuffix_wirePair, wirePairPrefix_wirePair,
      Option.isSome_some, Bool.true_and]
    cases hstage : decodeWirePair? stage with
    | none => simp
    | some pair =>
      obtain ⟨outer, original⟩ := pair
      have hs := eq_wirePair_of_decodeWirePair hstage
      simp only [hs, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Option.isSome_some,
        Bool.true_and]
      have horiginal := fixedWordFramesValid_modular original
      cases hinput : decodeModularGenerateInput original with
      | none => simp [horiginal, hinput]
      | some input =>
        simp only [horiginal, hinput, Option.isSome_some, Bool.true_and, fixedInnerStatement?_eq]
        cases houter : decodePrimeFieldGeneratedTupleWords p o outer with
        | none => simp
        | some result =>
          obtain ⟨outerTuple, outerRest⟩ := result
          cases outerRest with
          | cons a l => simp
          | nil =>
            cases hinner : decodePrimeFieldGeneratedTupleWords i j inner with
            | none => simp
            | some result =>
              obtain ⟨innerTuple, innerRest⟩ := result
              cases innerRest with
              | cons a l => simp
              | nil =>
                simp only [Option.isSome_some, Bool.true_and, ite_true, fixedSpliceWrite,
                  fixedTupleFields_decode houter, fixedTupleFields_decode hinner]
                rw [eq_encodeModularGenerateInput_of_decode_eq_some hinput]
                simp [fixedWordAt, fixedWordTail, encodeModularGenerateInput]

theorem packedModularSpliceOutput_computableInPolyTime {p i o j : ℕ}
    (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j) :
    ComputableInPolyTime (packedModularSpliceOutput p i o j slot proj out) encBits encBits :=
  (fixedSplicePacket_computableInPolyTime (i := i) slot proj out).of_enc_eq
    (fun bits => congrArg encBits (fixedSplicePacket_eq (i := i) slot proj out bits).symm)

theorem packedModularComposeGenerate_computableInPolyTime {p i o j : ℕ}
    (slot : Fin j) (proj : Fin p → Fin j) (out : Fin o → Fin j)
    {outerPacked innerPacked : List Bool → List Bool}
    (hOuter : ComputableInPolyTime outerPacked encBits encBits)
    (hInner : ComputableInPolyTime innerPacked encBits encBits) :
    ComputableInPolyTime
      (packedModularComposeGenerate p i o j slot proj out outerPacked innerPacked) encBits encBits := by
  rw [packedModularComposeGenerate_eq_stages]
  exact (packedModularSpliceOutput_computableInPolyTime (i := i) slot proj out).comp
    ((packedModularInnerStage_computableInPolyTime p o hInner).comp
      (packedModularOuterStage_computableInPolyTime hOuter))

end PCP.DHK.Encoding
