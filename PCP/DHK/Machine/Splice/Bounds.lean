import PCP.DHK.Machine.Splice.Packed

/-! Length bounds for the serialized tuples used by modular decoder composition. -/

namespace PCP.DHK.Encoding

open PCP.BGHSV05 UniqueGames.DKKMS

/-- Every component word of a generated tuple has length at most `bound`. -/
def PrimeFieldGeneratedTupleWordsComponentLengthLE
    {projectionCount outputCount : ℕ} (bound : ℕ)
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) : Prop :=
  tuple.mainQuery.length ≤ bound ∧
    (∀ i, (tuple.projectionQuery i).length ≤ bound) ∧
    tuple.predicateWord.length ≤ bound ∧
    (∀ i, (tuple.projectWord i).length ≤ bound) ∧
    (∀ o, (tuple.outputWord o).length ≤ bound)

/-- Every member word contributes no more than the complete finite-family encoding. -/
theorem finWord_length_le_encodeFinWordsLength :
    ∀ {count : ℕ} (words : Fin count → List Bool) (i : Fin count),
      (words i).length ≤ encodeFinWordsLength count words := by
  intro count
  induction count with
  | zero =>
      intro words i
      exact Fin.elim0 i
  | succ count ih =>
      intro words i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [encodeFinWordsLength]
        omega
      · have htail := ih (fun j => words j.succ) j
        simp only [encodeFinWordsLength]
        omega

/-- Every component word is no longer than the encoding of the whole tuple. -/
theorem primeFieldGeneratedTupleWords_components_le_encoding
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    PrimeFieldGeneratedTupleWordsComponentLengthLE
      (encodePrimeFieldGeneratedTupleWords tuple).length tuple := by
  have hprojection : ∀ i, (tuple.projectionQuery i).length ≤
      encodeFinWordsLength projectionCount tuple.projectionQuery :=
    finWord_length_le_encodeFinWordsLength tuple.projectionQuery
  have hproject : ∀ i, (tuple.projectWord i).length ≤
      encodeFinWordsLength projectionCount tuple.projectWord :=
    finWord_length_le_encodeFinWordsLength tuple.projectWord
  have houtput : ∀ i, (tuple.outputWord i).length ≤
      encodeFinWordsLength outputCount tuple.outputWord :=
    finWord_length_le_encodeFinWordsLength tuple.outputWord
  unfold PrimeFieldGeneratedTupleWordsComponentLengthLE
  simp only [encodePrimeFieldGeneratedTupleWords, UniqueGames.DKKMS.wirePair_length,
    encodeFinWords_length, List.length_nil, Nat.add_zero]
  constructor
  · omega
  constructor
  · intro i
    have := hprojection i
    omega
  constructor
  · omega
  constructor
  · intro i
    have := hproject i
    omega
  · intro i
    have := houtput i
    omega

/-- `PrimeFieldGeneratedTupleWordsComponentLengthLE` is monotone in the bound. -/
theorem PrimeFieldGeneratedTupleWordsComponentLengthLE.mono
    {projectionCount outputCount smaller larger : ℕ}
    {tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount}
    (hbound : smaller ≤ larger)
    (h : PrimeFieldGeneratedTupleWordsComponentLengthLE smaller tuple) :
    PrimeFieldGeneratedTupleWordsComponentLengthLE larger tuple := by
  rcases h with ⟨hmain, hprojection, hpredicate, hproject, houtput⟩
  exact ⟨hmain.trans hbound, fun i => (hprojection i).trans hbound,
    hpredicate.trans hbound, fun i => (hproject i).trans hbound,
    fun o => (houtput o).trans hbound⟩

/-- Both components returned by the wire pair parser are no longer than the input. -/
theorem decodeWirePair_parts_length_le
    {bits first second : List Bool}
    (hdecode : decodeWirePair? bits = some (first, second)) :
    first.length ≤ bits.length ∧ second.length ≤ bits.length := by
  rw [eq_wirePair_of_decodeWirePair hdecode, wirePair_length]
  omega

/-- The three splice-relevant fields of a decoded modular input are bounded by its encoding. -/
theorem modularGenerateInput_splice_fields_length_le
    {bits : List Bool} {input : PackedModularGenerateInput}
    (hdecode : decodeModularGenerateInput bits = some input) :
    input.outerRand.length ≤ bits.length ∧
      input.outerIndex.length ≤ bits.length ∧
      input.innerIndex.length ≤ bits.length := by
  rw [eq_encodeModularGenerateInput_of_decode_eq_some hdecode]
  simp only [encodeModularGenerateInput, UniqueGames.DKKMS.wirePair_length]
  omega

/-- If a tuple decodes from `bits` with nothing left over, every component word has length at
most `bits.length`. -/
theorem primeFieldGeneratedTupleWords_components_le_of_decode_eq_some
    {projectionCount outputCount : ℕ} {bits : List Bool}
    {tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount}
    (hdecode : decodePrimeFieldGeneratedTupleWords projectionCount outputCount bits =
      some (tuple, [])) :
    PrimeFieldGeneratedTupleWordsComponentLengthLE bits.length tuple := by
  rw [eq_encodePrimeFieldGeneratedTupleWords_of_decode_eq_some hdecode]
  exact primeFieldGeneratedTupleWords_components_le_encoding tuple

/-- Output bound for the word-level splice: if every component has length at most `bound`, the
encoded splice has length at most `splicePrimeFieldGeneratedTupleLengthBound … bound`, the bound
`splicePrimeFieldGeneratedTuple_length_le` gives for the circuit-level splice. -/
theorem splicePrimeFieldGeneratedTupleWords_length_le
    {outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount bound : ℕ}
    (outerRand outerIndex innerIndex : List Bool)
    (outerTuple : PrimeFieldGeneratedTupleWords outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTupleWords innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (hOuterRand : outerRand.length ≤ bound)
    (hOuterIndex : outerIndex.length ≤ bound)
    (hInnerIndex : innerIndex.length ≤ bound)
    (hOuterTuple : PrimeFieldGeneratedTupleWordsComponentLengthLE bound outerTuple)
    (hInnerTuple : PrimeFieldGeneratedTupleWordsComponentLengthLE bound innerTuple) :
    (encodePrimeFieldGeneratedTupleWords
      (splicePrimeFieldGeneratedTupleWords outerRand outerIndex innerIndex
        outerTuple innerTuple consistencySlot outerProjectionSlot outerOutputSlot)).length ≤
      splicePrimeFieldGeneratedTupleLengthBound innerProjectionCount outerProjectionCount
        outerOutputCount bound := by
  rcases hOuterTuple with
    ⟨hOuterMain, hOuterProjection, _hOuterPredicate, _hOuterProject, _hOuterOutput⟩
  rcases hInnerTuple with
    ⟨hInnerMain, hInnerProjection, hInnerPredicate, hInnerProject, hInnerOutput⟩
  let tuple := splicePrimeFieldGeneratedTupleWords outerRand outerIndex innerIndex
    outerTuple innerTuple consistencySlot outerProjectionSlot outerOutputSlot
  have hmain : tuple.mainQuery.length ≤ 5 * bound + 4 := by
    simp [tuple, splicePrimeFieldGeneratedTupleWords, encodeModularMainQuery]
    omega
  have hprojection : ∀ i, (tuple.projectionQuery i).length ≤ 5 * bound + 8 := by
    intro i
    simp only [tuple, splicePrimeFieldGeneratedTupleWords]
    apply encodeModularProjectionQuery_length_le
    generalize modularProjectionFinEquiv innerProjectionCount outerProjectionCount i = index
    rcases index with iInner | consistencyOrOuter
    · exact ⟨hOuterRand, hOuterIndex, hInnerProjection iInner⟩
    · rcases consistencyOrOuter with consistency | iOuter
      · exact ⟨hOuterMain, hInnerIndex⟩
      · exact hOuterProjection iOuter
  have hpredicate : tuple.predicateWord.length ≤ bound := hInnerPredicate
  have hproject : ∀ i, (tuple.projectWord i).length ≤ bound := by
    intro i
    simp only [tuple, splicePrimeFieldGeneratedTupleWords]
    generalize modularProjectionFinEquiv innerProjectionCount outerProjectionCount i = index
    rcases index with iInner | consistencyOrOuter
    · exact hInnerProject iInner
    · rcases consistencyOrOuter with consistency | iOuter
      · exact hInnerOutput consistencySlot
      · exact hInnerOutput (outerProjectionSlot iOuter)
  have houtput : ∀ o, (tuple.outputWord o).length ≤ bound := by
    intro o
    exact hInnerOutput (outerOutputSlot o)
  unfold encodePrimeFieldGeneratedTupleWords
  simp only [UniqueGames.DKKMS.wirePair_length, encodeFinWords_length, List.length_nil,
    Nat.add_zero]
  have hwords := encodeFinWordsLength_le tuple.projectionQuery hprojection
  have hprojects := encodeFinWordsLength_le tuple.projectWord hproject
  have houtputs := encodeFinWordsLength_le tuple.outputWord houtput
  simp [splicePrimeFieldGeneratedTupleLengthBound, Nat.add_mul, Nat.mul_add] at hwords ⊢
  nlinarith

/-- The splice output has length at most `splicePrimeFieldGeneratedTupleLengthBound` of the
input length, on every input. -/
theorem packedModularSpliceOutput_length_le
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (bits : List Bool) :
    (packedModularSpliceOutput outerProjectionCount innerProjectionCount
      outerOutputCount innerOutputCount consistencySlot outerProjectionSlot
      outerOutputSlot bits).length ≤
        splicePrimeFieldGeneratedTupleLengthBound innerProjectionCount
          outerProjectionCount outerOutputCount bits.length := by
  simp only [packedModularSpliceOutput]
  cases htop : decodeWirePair? bits with
  | none => simp
  | some top =>
      obtain ⟨innerResult, outerStage⟩ := top
      cases hstage : decodeWirePair? outerStage with
      | none => simp [hstage]
      | some stage =>
          obtain ⟨outerResult, originalInput⟩ := stage
          cases hinput : decodeModularGenerateInput originalInput with
          | none => simp [hstage, hinput]
          | some input =>
              cases houter : decodePrimeFieldGeneratedTupleWords
                  outerProjectionCount outerOutputCount outerResult with
              | none => simp [hstage, hinput, houter]
              | some outerDecoded =>
                  obtain ⟨outerTuple, outerTail⟩ := outerDecoded
                  cases outerTail with
                  | cons bit tail => simp [hstage, hinput, houter]
                  | nil =>
                      cases hinner : decodePrimeFieldGeneratedTupleWords
                          innerProjectionCount innerOutputCount innerResult with
                      | none => simp [hstage, hinput, houter, hinner]
                      | some innerDecoded =>
                          obtain ⟨innerTuple, innerTail⟩ := innerDecoded
                          cases innerTail with
                          | cons bit tail =>
                              simp [hstage, hinput, houter, hinner]
                          | nil =>
                              simp only [hstage, hinput, houter, hinner]
                              have htopLengths := decodeWirePair_parts_length_le htop
                              have hstageLengths := decodeWirePair_parts_length_le hstage
                              have hinputLengths :=
                                modularGenerateInput_splice_fields_length_le hinput
                              have hOuterTuple :=
                                primeFieldGeneratedTupleWords_components_le_of_decode_eq_some houter
                              have hInnerTuple :=
                                primeFieldGeneratedTupleWords_components_le_of_decode_eq_some hinner
                              apply splicePrimeFieldGeneratedTupleWords_length_le
                              · exact hinputLengths.1.trans
                                  (hstageLengths.2.trans htopLengths.2)
                              · exact hinputLengths.2.1.trans
                                  (hstageLengths.2.trans htopLengths.2)
                              · exact hinputLengths.2.2.trans
                                  (hstageLengths.2.trans htopLengths.2)
                              · exact hOuterTuple.mono
                                  (hstageLengths.1.trans htopLengths.2)
                              · exact hInnerTuple.mono htopLengths.1

end PCP.DHK.Encoding
