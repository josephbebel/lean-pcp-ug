import PCP.DHK.Machine.Dynamic.FrontierInnerCall
import PCP.DHK.Machine.Splice.FrontierFixed
import PCP.DHK.Machine.Splice.FrontierWords

/-! Frontier field readers for the runtime-arity tuple splice. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem runtimeWordAt_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => fixedWordAt p.1 p.2)
      (encPair encUnary encBits) encBits :=
  wirePairPrefix_computableInPolyTime.comp runtimeWordTail_computableInPolyTime

/-- The predicate frame follows the main query and the projection-query vector. -/
def tuplePredicateFrame (p : ℕ) (bits : List Bool) : List Bool :=
  fixedWordTail p (wirePairSuffix bits)

theorem tuplePredicateFrame_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => tuplePredicateFrame x.1 x.2)
      (encPair encUnary encBits) encBits :=
  runtimeWordTail_computableInPolyTime.comp
    ((fst encUnary encBits).prod (wirePairSuffix_computableInPolyTime.comp (snd encUnary encBits)))

/-- The output frames follow the predicate and the project-circuit vector. -/
def tupleOutputFrames (p : ℕ) (bits : List Bool) : List Bool :=
  fixedWordTail p (wirePairSuffix (tuplePredicateFrame p bits))

theorem tupleOutputFrames_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => tupleOutputFrames x.1 x.2)
      (encPair encUnary encBits) encBits :=
  runtimeWordTail_computableInPolyTime.comp ((fst encUnary encBits).prod
    (wirePairSuffix_computableInPolyTime.comp tuplePredicateFrame_computableInPolyTime))

/-- Assemble the composed large-prover query. -/
def runtimeSpliceMainQuery (original inner : List Bool) : List Bool :=
  encodeModularMainQuery (fixedWordAt 1 original, fixedWordAt 2 original, wirePairPrefix inner)

theorem runtimeSpliceMainQuery_computableInPolyTime :
    ComputableInPolyTime (fun x : List Bool × List Bool => runtimeSpliceMainQuery x.1 x.2)
      (encPair encBits encBits) encBits := by
  have hsource := fst encBits encBits
  have hr := (fixedWordAt_computableInPolyTime 1).comp hsource
  have hk := (fixedWordAt_computableInPolyTime 2).comp hsource
  have hq := wirePairPrefix_computableInPolyTime.comp (snd encBits encBits)
  exact wirePair_computableInPolyTime.comp (hr.prod
    (wirePair_computableInPolyTime.comp (hk.prod hq)))

abbrev SpliceWords := List Bool × List Bool × List Bool

abbrev encSpliceWords : SpliceWords ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- Select and tag a query in the inner, consistency, or outer projection family. -/
def runtimeSpliceProjectionQuery (innerCount index : ℕ) (words : SpliceWords) : List Bool :=
  if index < innerCount then
    wirePair (PCP.HPS.QuadEq.unaryBits 0)
      (wirePair (fixedWordAt 1 words.2.2)
        (wirePair (fixedWordAt 2 words.2.2) (fixedWordAt index (wirePairSuffix words.1))))
  else if index = innerCount then
    wirePair (PCP.HPS.QuadEq.unaryBits 1)
      (wirePair (wirePairPrefix words.2.1) (fixedWordTail 4 words.2.2))
  else
    wirePair (PCP.HPS.QuadEq.unaryBits 2)
      (fixedWordAt (index - (innerCount + 1)) (wirePairSuffix words.2.1))

theorem runtimeSpliceProjectionQuery_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × SpliceWords =>
      runtimeSpliceProjectionQuery x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary encSpliceWords)) encBits := by
  let input := encPair encUnary (encPair encUnary encSpliceWords)
  have hn := fst encUnary (encPair encUnary encSpliceWords)
  have hi := (snd encUnary (encPair encUnary encSpliceWords)).fst'
  have hw := (snd encUnary (encPair encUnary encSpliceWords)).snd'
  have hin := hw.fst'
  have hout := hw.snd'.fst'
  have hs := hw.snd'.snd'
  have hlt := unary_lt' hi hn
  have heq := decide_eq' hi hn
  have hpair {f g : _ → List Bool} (hf : ComputableInPolyTime f input encBits)
      (hg : ComputableInPolyTime g input encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  have hinner := runtimeWordAt_computableInPolyTime.comp
    (hi.prod (wirePairSuffix_computableInPolyTime.comp hin))
  have hoIndex := unary_sub' hi (unary_add' hn (const 1))
  have houter := runtimeWordAt_computableInPolyTime.comp
    (hoIndex.prod (wirePairSuffix_computableInPolyTime.comp hout))
  apply (ite' hlt
    (hpair (const (PCP.HPS.QuadEq.unaryBits 0))
      (hpair ((fixedWordAt_computableInPolyTime 1).comp hs)
        (hpair ((fixedWordAt_computableInPolyTime 2).comp hs) hinner)))
    (ite' heq
      (hpair (const (PCP.HPS.QuadEq.unaryBits 1))
        (hpair (wirePairPrefix_computableInPolyTime.comp hout)
          ((fixedWordTail_computableInPolyTime 4).comp hs)))
      (hpair (const (PCP.HPS.QuadEq.unaryBits 2)) houter))).of_enc_eq
  intro x
  simp [runtimeSpliceProjectionQuery, Function.comp_apply]

theorem modularProjectionFinEquiv_symm_val {i p : ℕ}
    (x : ModularProjectionIndex (Fin i) (Fin p)) :
    ((modularProjectionFinEquiv i p).symm x).val =
      match x with
      | .inl v => v.val
      | .inr (.inl _) => i
      | .inr (.inr v) => i + 1 + v.val := by
  rcases x with v | u
  · simp [modularProjectionFinEquiv, finSumFinEquiv_apply_left]
  · rcases u with v | v
    · simp [modularProjectionFinEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · simp [modularProjectionFinEquiv, finSumFinEquiv_apply_right, Nat.add_assoc]

theorem runtimeSpliceProjectionQuery_encode {i p j o : ℕ}
    (input : PackedModularGenerateInput) (outer : PrimeFieldGeneratedTupleWords p o)
    (inner : PrimeFieldGeneratedTupleWords i j) (slot : Fin j) (proj : Fin p → Fin j)
    (out : Fin o → Fin j) (q : Fin (i + (1 + p))) :
    runtimeSpliceProjectionQuery i q.val (encodePrimeFieldGeneratedTupleWords inner,
      encodePrimeFieldGeneratedTupleWords outer, encodeModularGenerateInput input) =
      (splicePrimeFieldGeneratedTupleWords input.outerRand input.outerIndex input.innerIndex
        outer inner slot proj out).projectionQuery q := by
  obtain ⟨x, rfl⟩ := (modularProjectionFinEquiv i p).symm.surjective q
  rw [modularProjectionFinEquiv_symm_val]
  simp only [splicePrimeFieldGeneratedTupleWords, Equiv.apply_symm_apply]
  rcases x with v | u
  · simp [runtimeSpliceProjectionQuery, v.isLt, encodeModularProjectionQuery,
      encodeModularGenerateInput, encodePrimeFieldGeneratedTupleWords]
    simp [fixedWordAt, fixedWordTail]
  · rcases u with v | v
    · simp [runtimeSpliceProjectionQuery, encodeModularProjectionQuery,
        encodeModularGenerateInput, encodePrimeFieldGeneratedTupleWords, fixedWordTail]
    · have hlt : ¬ i + 1 + v.val < i := by omega
      have hne : i + 1 + v.val ≠ i := by omega
      have hidx : i + 1 + v.val - (i + 1) = v.val := by omega
      simp [runtimeSpliceProjectionQuery, hlt, hne, hidx, encodeModularProjectionQuery,
        encodePrimeFieldGeneratedTupleWords]

/-- The inner project circuits precede the output circuits in the inner reply. -/
def runtimeSpliceProjectWord (params : DynamicModularParameters)
    (index : ℕ) (inner : List Bool) : List Bool :=
  let n := params.innerProjectionCount
  if index < n then
    fixedWordAt index (wirePairSuffix (tuplePredicateFrame n inner))
  else
    let slot := if index = n then params.consistencySlot
      else params.outerProjectionSlots.getD (index - (n + 1)) 0
    fixedWordAt slot (tupleOutputFrames n inner)

/-- Each outer output is supplied by the corresponding slot of the inner reply. -/
def runtimeSpliceOutputWord (params : DynamicModularParameters)
    (index : ℕ) (inner : List Bool) : List Bool :=
  fixedWordAt (params.outerOutputSlots.getD index 0)
    (tupleOutputFrames params.innerProjectionCount inner)

abbrev encSpliceCircuitInput : (DynamicModularParameters × ℕ × List Bool) ↪ List Bool :=
  encPair encDynamicModularParameters (encPair encUnary encBits)

theorem runtimeSpliceProjectWord_computableInPolyTime :
    ComputableInPolyTime (fun x : DynamicModularParameters × ℕ × List Bool =>
      runtimeSpliceProjectWord x.1 x.2.1 x.2.2) encSpliceCircuitInput encBits := by
  let tail := encPair encUnary encBits
  have hp := fst encDynamicModularParameters tail
  have hi := (snd encDynamicModularParameters tail).fst'
  have hw := (snd encDynamicModularParameters tail).snd'
  have hn := descriptorInnerProjectionCount_computableInPolyTime.comp hp
  have hs := descriptorConsistencySlot_computableInPolyTime.comp hp
  have hv := descriptorOuterProjectionSlots_computableInPolyTime.comp hp
  have hpair := hn.prod hw
  have hlt := unary_lt' hi hn
  have heq := decide_eq' hi hn
  have hprojects := wirePairSuffix_computableInPolyTime.comp
    (tuplePredicateFrame_computableInPolyTime.comp hpair)
  have houtputs := tupleOutputFrames_computableInPolyTime.comp hpair
  have hinner := runtimeWordAt_computableInPolyTime.comp (hi.prod hprojects)
  have hindex := unary_sub' hi (unary_add' hn (const 1))
  have hslot := ite' heq hs (listGetDWithInput hv hindex 0)
  apply (ite' hlt hinner (runtimeWordAt_computableInPolyTime.comp (hslot.prod houtputs))).of_enc_eq
  intro x
  simp [runtimeSpliceProjectWord, Function.comp_apply]

theorem runtimeSpliceOutputWord_computableInPolyTime :
    ComputableInPolyTime (fun x : DynamicModularParameters × ℕ × List Bool =>
      runtimeSpliceOutputWord x.1 x.2.1 x.2.2) encSpliceCircuitInput encBits := by
  let tail := encPair encUnary encBits
  have hp := fst encDynamicModularParameters tail
  have hi := (snd encDynamicModularParameters tail).fst'
  have hw := (snd encDynamicModularParameters tail).snd'
  have hn := descriptorInnerProjectionCount_computableInPolyTime.comp hp
  have hv := descriptorOuterOutputSlots_computableInPolyTime.comp hp
  exact runtimeWordAt_computableInPolyTime.comp ((listGetDWithInput hv hi 0).prod
    (tupleOutputFrames_computableInPolyTime.comp (hn.prod hw)))

theorem finVectorOfList?_value {bound count : ℕ} {values : List ℕ} {slots : Fin count → Fin bound}
    (h : finVectorOfList? bound count values = some slots) (q : Fin count) :
    values.getD q.val 0 = (slots q).val := by
  unfold finVectorOfList? at h
  split at h
  · rename_i hlen
    dsimp only at h
    split at h
    · cases Option.some.inj h
      exact List.getD_eq_getElem _ _ (by simp [hlen])
    · contradiction
  · contradiction

theorem decodeSlots_value {params : DynamicModularParameters} {slots : DynamicModularSlots params}
    (h : params.decodeSlots? = some slots) :
    params.consistencySlot = slots.consistencySlot.val ∧
    (∀ q, params.outerProjectionSlots.getD q.val 0 = (slots.outerProjectionSlot q).val) ∧
    (∀ q, params.outerOutputSlots.getD q.val 0 = (slots.outerOutputSlot q).val) := by
  unfold DynamicModularParameters.decodeSlots? at h
  split at h
  · split at h
    · contradiction
    · rename_i proj hproj
      split at h
      · contradiction
      · rename_i out hout
        cases Option.some.inj h
        exact ⟨rfl, finVectorOfList?_value hproj, finVectorOfList?_value hout⟩
  · contradiction

theorem runtimeSpliceProjectWord_encode {params : DynamicModularParameters}
    {slots : DynamicModularSlots params} (h : params.decodeSlots? = some slots)
    (inner : PrimeFieldGeneratedTupleWords params.innerProjectionCount params.innerOutputCount)
    (q : Fin (params.innerProjectionCount + (1 + params.outerProjectionCount))) :
    runtimeSpliceProjectWord params q.val (encodePrimeFieldGeneratedTupleWords inner) =
      match modularProjectionFinEquiv _ _ q with
      | .inl v => inner.projectWord v
      | .inr (.inl _) => inner.outputWord slots.consistencySlot
      | .inr (.inr v) => inner.outputWord (slots.outerProjectionSlot v) := by
  obtain ⟨x, rfl⟩ := (modularProjectionFinEquiv _ _).symm.surjective q
  rw [modularProjectionFinEquiv_symm_val, Equiv.apply_symm_apply]
  rcases x with v | u
  · simp [runtimeSpliceProjectWord, v.isLt, tuplePredicateFrame, encodePrimeFieldGeneratedTupleWords]
  · rcases u with v | v
    · simp [runtimeSpliceProjectWord, (decodeSlots_value h).1, tupleOutputFrames,
        tuplePredicateFrame, encodePrimeFieldGeneratedTupleWords]
    · have hlt : ¬ params.innerProjectionCount + 1 + v.val < params.innerProjectionCount := by omega
      have hne : params.innerProjectionCount + 1 + v.val ≠ params.innerProjectionCount := by omega
      have hidx : params.innerProjectionCount + 1 + v.val - (params.innerProjectionCount + 1) =
          v.val := by omega
      simp only [runtimeSpliceProjectWord, hlt, hne, ite_false, hidx,
        (decodeSlots_value h).2.1 v, tupleOutputFrames, tuplePredicateFrame,
        encodePrimeFieldGeneratedTupleWords, wirePairSuffix_wirePair,
        fixedWordTail_encodeFinWords, fixedWordAt_encodeFinWords]

theorem runtimeSpliceOutputWord_encode {params : DynamicModularParameters}
    {slots : DynamicModularSlots params} (h : params.decodeSlots? = some slots)
    (inner : PrimeFieldGeneratedTupleWords params.innerProjectionCount params.innerOutputCount)
    (q : Fin params.outerOutputCount) :
    runtimeSpliceOutputWord params q.val (encodePrimeFieldGeneratedTupleWords inner) =
      inner.outputWord (slots.outerOutputSlot q) := by
  simp only [runtimeSpliceOutputWord, (decodeSlots_value h).2.2 q, tupleOutputFrames,
    tuplePredicateFrame, encodePrimeFieldGeneratedTupleWords, wirePairSuffix_wirePair,
    fixedWordTail_encodeFinWords, fixedWordAt_encodeFinWords]

abbrev SpliceInput := DynamicModularParameters × SpliceWords

abbrev encSpliceInput : SpliceInput ↪ List Bool :=
  encPair encDynamicModularParameters encSpliceWords

def runtimeSpliceWrite (x : SpliceInput) : List Bool :=
  let p := x.1
  let n := p.innerProjectionCount + (1 + p.outerProjectionCount)
  let words := x.2
  let inner := words.1
  wirePair (runtimeSpliceMainQuery words.2.2 inner)
    (encodeIndexedWords n (fun k => runtimeSpliceProjectionQuery p.innerProjectionCount k words)
      (wirePair (wirePairPrefix (tuplePredicateFrame p.innerProjectionCount inner))
        (encodeIndexedWords n (fun k => runtimeSpliceProjectWord p k inner)
          (encodeIndexedWords p.outerOutputCount (fun k => runtimeSpliceOutputWord p k inner) []))))

theorem runtimeSpliceEmittedCircuits_computableInPolyTime :
    ComputableInPolyTime (fun x : SpliceInput =>
      encodeIndexedWords (x.1.innerProjectionCount + (1 + x.1.outerProjectionCount))
        (fun k => runtimeSpliceProjectWord x.1 k x.2.1)
        (encodeIndexedWords x.1.outerOutputCount (fun k => runtimeSpliceOutputWord x.1 k x.2.1) []))
      encSpliceInput encBits := by
  have hp := fst encDynamicModularParameters encSpliceWords
  have hw := snd encDynamicModularParameters encSpliceWords
  have hn := descriptorInnerProjectionCount_computableInPolyTime.comp hp
  have houter := descriptorOuterProjectionCount_computableInPolyTime.comp hp
  have hcount := unary_add' hn (unary_add' (const 1) houter)
  have ho := descriptorOuterOutputCount_computableInPolyTime.comp hp
  have hin := hw.fst'
  have hs := fst encSpliceInput encUnary
  have hk := snd encSpliceInput encUnary
  have hcircuits := (hp.comp hs).prod (hk.prod (hin.comp hs))
  have hproject : ComputableInPolyTime (fun x : SpliceInput × ℕ =>
      runtimeSpliceProjectWord x.1.1 x.2 x.1.2.1) (encPair encSpliceInput encUnary) encBits :=
    runtimeSpliceProjectWord_computableInPolyTime.comp hcircuits
  have houtput : ComputableInPolyTime (fun x : SpliceInput × ℕ =>
      runtimeSpliceOutputWord x.1.1 x.2 x.1.2.1) (encPair encSpliceInput encUnary) encBits :=
    runtimeSpliceOutputWord_computableInPolyTime.comp hcircuits
  have houtputs := encodeIndexedWords_computableInPolyTime
    (word := fun x k => runtimeSpliceOutputWord x.1 k x.2.1) ho houtput (const [])
  exact encodeIndexedWords_computableInPolyTime
    (word := fun x k => runtimeSpliceProjectWord x.1 k x.2.1) hcount hproject houtputs

theorem runtimeSpliceWrite_computableInPolyTime :
    ComputableInPolyTime runtimeSpliceWrite encSpliceInput encBits := by
  have hp := fst encDynamicModularParameters encSpliceWords
  have hw := snd encDynamicModularParameters encSpliceWords
  have hn := descriptorInnerProjectionCount_computableInPolyTime.comp hp
  have houter := descriptorOuterProjectionCount_computableInPolyTime.comp hp
  have hcount := unary_add' hn (unary_add' (const 1) houter)
  have hin := hw.fst'
  have hs := fst encSpliceInput encUnary
  have hk := snd encSpliceInput encUnary
  have hq : ComputableInPolyTime (fun x : SpliceInput × ℕ =>
      runtimeSpliceProjectionQuery x.1.1.innerProjectionCount x.2 x.1.2)
      (encPair encSpliceInput encUnary) encBits :=
    runtimeSpliceProjectionQuery_computableInPolyTime.comp
      ((hn.comp hs).prod (hk.prod (hw.comp hs)))
  have hmain := runtimeSpliceMainQuery_computableInPolyTime.comp (hw.snd'.snd'.prod hin)
  have hpred := wirePairPrefix_computableInPolyTime.comp
    (tuplePredicateFrame_computableInPolyTime.comp (hn.prod hin))
  have hfields := wirePair_computableInPolyTime.comp
    (hpred.prod runtimeSpliceEmittedCircuits_computableInPolyTime)
  exact wirePair_computableInPolyTime.comp (hmain.prod
    (encodeIndexedWords_computableInPolyTime
      (word := fun x k => runtimeSpliceProjectionQuery x.1.innerProjectionCount k x.2) hcount hq
      hfields))

theorem runtimeSpliceWrite_encode {p : DynamicModularParameters} {slots : DynamicModularSlots p}
    (h : p.decodeSlots? = some slots) (input : PackedModularGenerateInput)
    (outer : PrimeFieldGeneratedTupleWords p.outerProjectionCount p.outerOutputCount)
    (inner : PrimeFieldGeneratedTupleWords p.innerProjectionCount p.innerOutputCount) :
    runtimeSpliceWrite (p, encodePrimeFieldGeneratedTupleWords inner,
      encodePrimeFieldGeneratedTupleWords outer, encodeModularGenerateInput input) =
      encodePrimeFieldGeneratedTupleWords
        (splicePrimeFieldGeneratedTupleWords input.outerRand input.outerIndex input.innerIndex
          outer inner slots.consistencySlot slots.outerProjectionSlot slots.outerOutputSlot) := by
  unfold runtimeSpliceWrite
  dsimp only
  simp only [encodeIndexedWords_eq_encodeFinWords, runtimeSpliceProjectionQuery_encode
    input outer inner slots.consistencySlot slots.outerProjectionSlot slots.outerOutputSlot,
    runtimeSpliceProjectWord_encode h, runtimeSpliceOutputWord_encode h]
  simp [encodePrimeFieldGeneratedTupleWords, splicePrimeFieldGeneratedTupleWords,
    runtimeSpliceMainQuery, tuplePredicateFrame, encodeModularGenerateInput, fixedWordAt, fixedWordTail]
  congr 5
  funext q
  rcases modularProjectionFinEquiv p.innerProjectionCount p.outerProjectionCount q with v | u
  · rfl
  · cases u <;> rfl

def runtimeSpliceValidatedWrite (x : SpliceInput) : List Bool :=
  let p := x.1
  let w := x.2
  if p.decodeSlots?.isSome && fixedWordFramesValid 4 w.2.2 &&
      (fixedInnerStatement? p.outerProjectionCount p.outerOutputCount w.2.1).isSome &&
      (fixedInnerStatement? p.innerProjectionCount p.innerOutputCount w.1).isSome then
    runtimeSpliceWrite x
  else []

theorem runtimeSpliceValidatedWrite_computableInPolyTime :
    ComputableInPolyTime runtimeSpliceValidatedWrite encSpliceInput encBits := by
  have hp := fst encDynamicModularParameters encSpliceWords
  have hw := snd encDynamicModularParameters encSpliceWords
  have hslots := dynamicModularSlotsValid_computableInPolyTime.comp hp
  have hsource := (fixedWordFramesValid_computableInPolyTime 4).comp hw.snd'.snd'
  have hop := descriptorOuterProjectionCount_computableInPolyTime.comp hp
  have hoo := descriptorOuterOutputCount_computableInPolyTime.comp hp
  have hip := descriptorInnerProjectionCount_computableInPolyTime.comp hp
  have hio := descriptorInnerOutputCount_computableInPolyTime.comp hp
  have houter := optionIsSome (runtimeInnerStatement_computableInPolyTime.comp
    (hop.prod (hoo.prod hw.snd'.fst')))
  have hinner := optionIsSome (runtimeInnerStatement_computableInPolyTime.comp
    (hip.prod (hio.prod hw.fst')))
  exact ite' (bool_and' (bool_and' (bool_and' hslots hsource) houter) hinner)
    runtimeSpliceWrite_computableInPolyTime (const [])

theorem runtimeSpliceValidatedWrite_eq (p : DynamicModularParameters) (w : SpliceWords) :
    runtimeSpliceValidatedWrite (p, w) =
      match p.decodeSlots? with
      | none => []
      | some slots =>
        packedModularSpliceOutput p.outerProjectionCount p.innerProjectionCount
          p.outerOutputCount p.innerOutputCount slots.consistencySlot slots.outerProjectionSlot
          slots.outerOutputSlot (wirePair w.1 (wirePair w.2.1 w.2.2)) := by
  obtain ⟨inner, outer, original⟩ := w
  unfold runtimeSpliceValidatedWrite
  dsimp only
  rw [fixedWordFramesValid_modular]
  cases hs : p.decodeSlots? with
  | none => simp
  | some slots =>
    simp only [Option.isSome_some, Bool.true_and, packedModularSpliceOutput,
      decodeWirePair?_wirePair, fixedInnerStatement?_eq]
    cases hi : decodeModularGenerateInput original with
    | none => simp
    | some input =>
      cases ho : decodePrimeFieldGeneratedTupleWords p.outerProjectionCount p.outerOutputCount outer with
      | none => simp
      | some outerResult =>
        obtain ⟨outerTuple, outerRest⟩ := outerResult
        cases outerRest with
        | cons a l => simp
        | nil =>
          cases hn : decodePrimeFieldGeneratedTupleWords p.innerProjectionCount p.innerOutputCount inner with
          | none => simp
          | some innerResult =>
            obtain ⟨innerTuple, innerRest⟩ := innerResult
            cases innerRest with
            | cons a l => simp
            | nil =>
              simp only [Option.isSome_some, Bool.true_and, ite_true]
              rw [eq_encodeModularGenerateInput_of_decode_eq_some hi,
                eq_encodePrimeFieldGeneratedTupleWords_of_decode_eq_some ho,
                eq_encodePrimeFieldGeneratedTupleWords_of_decode_eq_some hn]
              exact runtimeSpliceWrite_encode hs input outerTuple innerTuple

def runtimeSplicePacket (bits : List Bool) : List Bool :=
  if fixedWordFramesValid 3 bits then
    (decodeDynamicModularParameters? (fixedWordAt 2 bits)).elim [] fun p =>
      runtimeSpliceValidatedWrite (p, fixedWordAt 0 bits, fixedWordAt 1 bits, fixedWordTail 3 bits)
  else []

theorem runtimeSplicePacket_computableInPolyTime :
    ComputableInPolyTime runtimeSplicePacket encBits encBits := by
  let pair := encPair encBits encDynamicModularParameters
  have hinput := fst encBits encDynamicModularParameters
  have hwords := ((fixedWordAt_computableInPolyTime 0).comp hinput).prod
    (((fixedWordAt_computableInPolyTime 1).comp hinput).prod
      ((fixedWordTail_computableInPolyTime 3).comp hinput))
  have hbody : ComputableInPolyTime (fun x : List Bool × DynamicModularParameters =>
      runtimeSpliceValidatedWrite (x.2, fixedWordAt 0 x.1, fixedWordAt 1 x.1, fixedWordTail 3 x.1))
      pair encBits :=
    runtimeSpliceValidatedWrite_computableInPolyTime.comp
      ((snd encBits encDynamicModularParameters).prod hwords)
  have hdecode := decodeDynamicModularParameters_computableInPolyTime.comp
    (fixedWordAt_computableInPolyTime 2)
  have hvalid := fixedWordFramesValid_computableInPolyTime 3
  have hwrite := hdecode.optionElimWithInput (body := fun bits p =>
    runtimeSpliceValidatedWrite (p, fixedWordAt 0 bits, fixedWordAt 1 bits, fixedWordTail 3 bits))
    (const []) hbody
  exact ite' hvalid hwrite (const [])

theorem runtimeSplicePacket_eq (bits : List Bool) :
    runtimeSplicePacket bits = dynamicPackedModularSpliceOutput bits := by
  unfold runtimeSplicePacket dynamicPackedModularSpliceOutput
  cases hi : decodeWirePair? bits with
  | none => simp [fixedWordFramesValid, hi]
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
          wirePairSuffix_wirePair, Option.isSome_some, Bool.and_self, ite_true, fixedWordAt,
          fixedWordTail, wirePairPrefix_wirePair]
        cases hdesc : decodeDynamicModularParameters? descriptor with
        | none => rfl
        | some p => exact runtimeSpliceValidatedWrite_eq p (inner, outer, original)

theorem dynamicPackedModularSpliceOutput_computableInPolyTime :
    ComputableInPolyTime dynamicPackedModularSpliceOutput encBits encBits :=
  runtimeSplicePacket_computableInPolyTime.of_enc_eq
    (fun bits => congrArg encBits (runtimeSplicePacket_eq bits).symm)

theorem dynamicPackedModularComposeGenerate_computableInPolyTime
    {outerPacked innerPacked : List Bool → List Bool}
    (houter : ComputableInPolyTime outerPacked encBits encBits)
    (hinner : ComputableInPolyTime innerPacked encBits encBits) :
    ComputableInPolyTime (dynamicPackedModularComposeGenerate outerPacked innerPacked)
      encBits encBits := by
  rw [dynamicPackedModularComposeGenerate_eq_stages]
  exact dynamicPackedModularSpliceOutput_computableInPolyTime.comp
    ((dynamicPackedModularInnerStage_computableInPolyTime hinner).comp
      (dynamicPackedModularOuterStage_computableInPolyTime houter))

end PCP.DHK.Encoding
