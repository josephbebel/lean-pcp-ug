import PCP.DHK.Machine.Dynamic.Parameters
import PCP.DHK.VerifierEncoding

/-!
# The query word of a generated tuple

The modular-composition evaluator of the DHK (Dinur–Harsha–Kindler) construction outputs a
serialized tuple: a main query, the projection queries, the predicate circuit and the output
circuits. The verifier's query stage needs only the main query and the projection queries, in
`Fin` order. This file defines that projection as a total function on bit strings
(`primeFieldGeneratedTupleQueryWord`, `dynamicPackedModularSpliceQueryWord`), shows that it
commutes with the stage decomposition of the composed evaluator and computes it on encoded
typed inputs (`dynamicPackedModularComposeGenerateQueryWord_of_canonical`), and maps query words to
fixed-width addresses (`queryWordAddressBits`). The projection treats circuit fields as
uninterpreted words, and every malformed input is sent to the empty word.
-/

namespace PCP.DHK
namespace Encoding

open UniqueGames.DKKMS

/-! ### Structural query projection -/

/-- The query word of a tuple: its main query paired with the encoding of its projection queries
`tuple.projectionQuery i`, in order. -/
def primeFieldGeneratedTupleWordsQueryWord
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) : List Bool :=
  wirePair tuple.mainQuery
    (encodeFinWords projectionCount tuple.projectionQuery [])

/-- The query word of a serialized tuple with the given counts: decode `bits` as a tuple and
take `primeFieldGeneratedTupleWordsQueryWord`; if `bits` does not decode, or has trailing data,
the result is `[]`. -/
def primeFieldGeneratedTupleQueryWord
    (projectionCount outputCount : ℕ) (bits : List Bool) : List Bool :=
  match decodePrimeFieldGeneratedTupleWords projectionCount outputCount bits with
  | some (tuple, []) => primeFieldGeneratedTupleWordsQueryWord tuple
  | _ => []

@[simp] theorem primeFieldGeneratedTupleQueryWord_nil
    (projectionCount outputCount : ℕ) :
    primeFieldGeneratedTupleQueryWord projectionCount outputCount [] = [] := by
  unfold primeFieldGeneratedTupleQueryWord decodePrimeFieldGeneratedTupleWords
  rfl

@[simp] theorem primeFieldGeneratedTupleQueryWord_encode
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    primeFieldGeneratedTupleQueryWord projectionCount outputCount
        (encodePrimeFieldGeneratedTupleWords tuple) =
      primeFieldGeneratedTupleWordsQueryWord tuple := by
  rw [show encodePrimeFieldGeneratedTupleWords tuple =
      encodePrimeFieldGeneratedTupleWords tuple ++ [] by simp]
  unfold primeFieldGeneratedTupleQueryWord
  rw [decodePrimeFieldGeneratedTupleWords_encode]

@[simp] theorem primeFieldGeneratedTupleQueryWord_encode_typed
    {p fieldBits answerWidth projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) :
    primeFieldGeneratedTupleQueryWord projectionCount outputCount
        (encodePrimeFieldGeneratedTuple fieldBits tuple) =
      primeFieldGeneratedTupleWordsQueryWord
        (primeFieldGeneratedTupleWords fieldBits tuple) := by
  rw [encodePrimeFieldGeneratedTuple_eq_words]
  exact primeFieldGeneratedTupleQueryWord_encode _

/-! ### Exact dynamic modular-composition query output -/

/--
The query word of the composed evaluator `dynamicPackedModularComposeGenerate`. The descriptor in
`bits` is decoded only to read the projection and output counts, and the evaluator's output is
then projected with `primeFieldGeneratedTupleQueryWord`. Every malformed input gives `[]`, as for
the evaluator itself.
-/
def dynamicPackedModularComposeGenerateQueryWord
    (outerPacked innerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (parameterBits, _) =>
      match decodeDynamicModularParameters? parameterBits with
      | none => []
      | some params =>
          primeFieldGeneratedTupleQueryWord
            (params.innerProjectionCount + (1 + params.outerProjectionCount))
            params.outerOutputCount
            (dynamicPackedModularComposeGenerate outerPacked innerPacked bits)

/-! ### Query projection of the splice stage -/

/-- The query word of the splice stage: for
`bits = pair innerResult (pair outerResult (pair parameterBits evaluatorInput))`, decode the
descriptor and project the splice output `dynamicPackedModularSpliceOutput bits` with the
decoded counts. -/
def dynamicPackedModularSpliceQueryWord (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (_, outerStage) =>
      match decodeWirePair? outerStage with
      | none => []
      | some (_, dynamicInput) =>
          match decodeWirePair? dynamicInput with
          | none => []
          | some (parameterBits, _) =>
              match decodeDynamicModularParameters? parameterBits with
              | none => []
              | some params =>
                  primeFieldGeneratedTupleQueryWord
                    (params.innerProjectionCount + (1 + params.outerProjectionCount))
                    params.outerOutputCount
                    (dynamicPackedModularSpliceOutput bits)

theorem dynamicPackedModularSpliceQueryWord_eq_nil_of_output_eq_nil
    (bits : List Bool) (houtput : dynamicPackedModularSpliceOutput bits = []) :
    dynamicPackedModularSpliceQueryWord bits = [] := by
  cases htop : decodeWirePair? bits with
  | none =>
      simp [dynamicPackedModularSpliceQueryWord, htop]
  | some top =>
      rcases top with ⟨parameterBits, evaluatorInput⟩
      cases houter : decodeWirePair? evaluatorInput with
      | none =>
          simp [dynamicPackedModularSpliceQueryWord, htop, houter]
      | some outerStage =>
          rcases outerStage with ⟨outerBits, dynamicInput⟩
          cases hdynamic : decodeWirePair? dynamicInput with
          | none =>
              simp [dynamicPackedModularSpliceQueryWord, htop, houter, hdynamic]
          | some dynamicStage =>
              rcases dynamicStage with ⟨parameterBits, inputBits⟩
              cases hp : decodeDynamicModularParameters? parameterBits with
              | none =>
                  simp [dynamicPackedModularSpliceQueryWord, htop, houter, hdynamic, hp]
              | some params =>
                  simp only [dynamicPackedModularSpliceQueryWord, htop, houter, hdynamic, hp]
                  rw [houtput]
                  exact primeFieldGeneratedTupleQueryWord_nil _ _

/-- The query word of the composed evaluator is the splice-stage query word applied after the
outer and inner stages. -/
theorem dynamicPackedModularComposeGenerateQueryWord_eq_stages
    (outerPacked innerPacked : List Bool → List Bool) :
    dynamicPackedModularComposeGenerateQueryWord outerPacked innerPacked =
      dynamicPackedModularSpliceQueryWord ∘
      dynamicPackedModularInnerStage innerPacked ∘
        dynamicPackedModularOuterStage outerPacked := by
  funext bits
  cases htop : decodeWirePair? bits with
  | none =>
      simp [dynamicPackedModularComposeGenerateQueryWord, dynamicPackedModularSpliceQueryWord,
        dynamicPackedModularInnerStage, dynamicPackedModularOuterStage, htop]
  | some top =>
      rcases top with ⟨parameterBits, evaluatorInput⟩
      cases hp : decodeDynamicModularParameters? parameterBits with
      | none =>
          simp [dynamicPackedModularComposeGenerateQueryWord, dynamicPackedModularSpliceQueryWord,
            dynamicPackedModularInnerStage, dynamicPackedModularOuterStage, htop, hp]
      | some params =>
          simp only [dynamicPackedModularComposeGenerateQueryWord, htop, hp]
          simp [dynamicPackedModularSpliceQueryWord, dynamicPackedModularInnerStage,
            dynamicPackedModularOuterStage, htop, hp,
            dynamicPackedModularComposeGenerate_eq_stages]

/-- On the encoding of typed parameters and an evaluator input, and when the packed outer and inner
evaluators compute the encodings of the decoders' generated tuples, the query word of the composed
evaluator is the query word of the spliced tuple `splicePrimeFieldGeneratedTupleWords …`.

The proof rewrites with `dynamicPackedModularComposeGenerate_ofTyped`,
`packedModularComposeGenerate_encode`, `primeFieldGeneratedTupleQueryWord_encode_typed` and
`primeFieldGeneratedTupleWords_splice`.
-/
theorem dynamicPackedModularComposeGenerateQueryWord_of_canonical
    {OuterMessage : Type*}
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ} [NeZero p]
    (outer : PrimeFieldCircuitDecoder (List Bool) OuterMessage (List Bool) (List Bool)
      p outerAnswerWidth outerProjectionCount outerOutputCount)
    (inner : PrimeFieldCircuitDecoder (List Bool) (Fin outerAnswerWidth → ZMod p)
      (List Bool) (List Bool) p innerAnswerWidth innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool)
    (hOuterPacked : ∀ x outerRand outerIndex,
      outerPacked (encodeDecoderGenerateInput x outerRand outerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits
          (outer.generate x outerRand outerIndex))
    (hInnerPacked : ∀ innerStatement innerRand innerIndex,
      innerPacked (encodeDecoderGenerateInput innerStatement innerRand innerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits
          (inner.generate innerStatement innerRand innerIndex))
    (input : PackedModularGenerateInput) :
    dynamicPackedModularComposeGenerateQueryWord outerPacked innerPacked
        (wirePair
          (encodeDynamicModularParameters
            (DynamicModularParameters.ofTyped outerProjectionCount innerProjectionCount
              outerOutputCount innerOutputCount consistencySlot outerProjectionSlot
              outerOutputSlot))
          (encodeModularGenerateInput input)) =
      primeFieldGeneratedTupleWordsQueryWord
        (splicePrimeFieldGeneratedTupleWords input.outerRand input.outerIndex input.innerIndex
          (primeFieldGeneratedTupleWords fieldBits
            (outer.generate input.statement input.outerRand input.outerIndex))
          (primeFieldGeneratedTupleWords fieldBits
            (inner.generate
              (primeFieldInnerStatementOfOuter fieldBits outer input.statement
                input.outerRand input.outerIndex)
              input.innerRand input.innerIndex))
          consistencySlot outerProjectionSlot outerOutputSlot) := by
  unfold dynamicPackedModularComposeGenerateQueryWord
  simp only [decodeWirePair?_wirePair, decodeDynamicModularParameters?_encode]
  have hcompose := dynamicPackedModularComposeGenerate_ofTyped
    outerProjectionCount innerProjectionCount
    outerOutputCount innerOutputCount consistencySlot outerProjectionSlot outerOutputSlot
    outerPacked innerPacked (encodeModularGenerateInput input)
  rw [hcompose]
  rw [packedModularComposeGenerate_encode consistencySlot outerProjectionSlot outerOutputSlot
    outerPacked innerPacked input
    (outer.generate input.statement input.outerRand input.outerIndex)
    (inner.generate
      (primeFieldInnerStatementOfOuter fieldBits outer input.statement
        input.outerRand input.outerIndex)
      input.innerRand input.innerIndex)
    (hOuterPacked input.statement input.outerRand input.outerIndex)
    (hInnerPacked
      (primeFieldInnerStatementOfOuter fieldBits outer input.statement
        input.outerRand input.outerIndex)
      input.innerRand input.innerIndex)]
  simp only [DynamicModularParameters.ofTyped]
  rw [primeFieldGeneratedTupleQueryWord_encode_typed]
  rw [primeFieldGeneratedTupleWords_splice]

/-! ### Length bounds for the query word -/

/-- If the main query and every projection query have length at most `bound`, the query word has
length at most `(projectionCount + 1) * (2 * bound + 2)`. -/
theorem primeFieldGeneratedTupleWordsQueryWord_length_le
    {projectionCount outputCount bound : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount)
    (hmain : tuple.mainQuery.length ≤ bound)
    (hprojection : ∀ i, (tuple.projectionQuery i).length ≤ bound) :
    (primeFieldGeneratedTupleWordsQueryWord tuple).length ≤
      (projectionCount + 1) * (2 * bound + 2) := by
  unfold primeFieldGeneratedTupleWordsQueryWord
  rw [wirePair_length, encodeFinWords_length]
  simp only [List.length_nil, Nat.add_zero]
  have hwords := encodeFinWordsLength_le tuple.projectionQuery hprojection
  calc
    2 * tuple.mainQuery.length + 2 + encodeFinWordsLength projectionCount
        tuple.projectionQuery ≤
      (2 * bound + 2) + encodeFinWordsLength projectionCount tuple.projectionQuery := by
        omega
    _ ≤ (2 * bound + 2) + projectionCount * (2 * bound + 2) :=
      Nat.add_le_add_left hwords _
    _ = (projectionCount + 1) * (2 * bound + 2) := by ring

theorem primeFieldGeneratedTupleWordsQueryWord_length_le_encode
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    (primeFieldGeneratedTupleWordsQueryWord tuple).length ≤
      (encodePrimeFieldGeneratedTupleWords tuple).length := by
  unfold primeFieldGeneratedTupleWordsQueryWord encodePrimeFieldGeneratedTupleWords
  simp only [wirePair_length,
    encodeFinWords_length, List.length_nil]
  omega

/-! ### Fixed-width addresses of query words -/

/-- Decodes a query word into its main query and its `projectionCount` projection queries;
`none` if the frame is malformed or followed by trailing bits. -/
def decodePrimeFieldGeneratedTupleWordsQueryWord?
    (projectionCount : ℕ) (bits : List Bool) :
    Option (List Bool × (Fin projectionCount → List Bool)) :=
  match decodeWirePair? bits with
  | none => none
  | some (mainQuery, projectionBits) =>
      match decodeFinWords projectionCount projectionBits with
      | some (projectionQuery, []) => some (mainQuery, projectionQuery)
      | _ => none

@[simp] theorem decodePrimeFieldGeneratedTupleWordsQueryWord?_encode
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    decodePrimeFieldGeneratedTupleWordsQueryWord? projectionCount
        (primeFieldGeneratedTupleWordsQueryWord tuple) =
      some (tuple.mainQuery, tuple.projectionQuery) := by
  unfold decodePrimeFieldGeneratedTupleWordsQueryWord?
    primeFieldGeneratedTupleWordsQueryWord
  simp only [decodeWirePair?_wirePair]
  rw [decodeFinWords_encode]

/-- The concatenated fixed-width addresses (`width + 1` bits each) of the main query and the
projection queries of a query word; `[]` if the query word does not decode. -/
def primeFieldGeneratedTupleWordsQueryAddressVector
    (width projectionCount : ℕ) (bits : List Bool) : List Bool :=
  match decodePrimeFieldGeneratedTupleWordsQueryWord? projectionCount bits with
  | none => []
  | some (mainQuery, projectionQuery) =>
      queryWordsAddressVector width (List.ofFn (Fin.cases mainQuery projectionQuery))

theorem primeFieldGeneratedTupleWordsQueryAddressVector_encode
    {projectionCount outputCount : ℕ} (width : ℕ)
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    primeFieldGeneratedTupleWordsQueryAddressVector width projectionCount
        (primeFieldGeneratedTupleWordsQueryWord tuple) =
      (List.ofFn (fun i : Fin (projectionCount + 1) =>
        queryWordAddressBits width
          (Fin.cases tuple.mainQuery tuple.projectionQuery i))).flatten := by
  unfold primeFieldGeneratedTupleWordsQueryAddressVector
  rw [decodePrimeFieldGeneratedTupleWordsQueryWord?_encode]
  simp only [queryWordsAddressVector]
  have h := congrArg List.flatten
    (List.map_ofFn (f := Fin.cases tuple.mainQuery tuple.projectionQuery)
      (g := queryWordAddressBits width))
  simpa only [List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq] using h

@[simp] theorem primeFieldGeneratedTupleWordsQueryAddressVector_length_encode
    {projectionCount outputCount : ℕ} (width : ℕ)
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    (primeFieldGeneratedTupleWordsQueryAddressVector width projectionCount
        (primeFieldGeneratedTupleWordsQueryWord tuple)).length =
      (projectionCount + 1) * (width + 1) := by
  rw [primeFieldGeneratedTupleWordsQueryAddressVector_encode]
  simp [List.length_flatten, queryWordAddressBits_length, List.sum_ofFn,
    Finset.sum_const]
  ring

theorem primeFieldGeneratedTupleWordsQueryAddressVector_eq_finVector
    {projectionCount outputCount : ℕ} (width : ℕ)
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    primeFieldGeneratedTupleWordsQueryAddressVector width projectionCount
        (primeFieldGeneratedTupleWordsQueryWord tuple) =
      finVector (fun i : Fin (projectionCount + 1) =>
        queryWordAddress width
          (Fin.cases tuple.mainQuery tuple.projectionQuery i)) := by
  rw [primeFieldGeneratedTupleWordsQueryAddressVector_encode]
  unfold finVector
  simp [fin_queryWordAddress_eq_queryWordAddressBits]

/-- The query addresses produced by the dynamic modular-composition query word on a canonical
input are the fixed-width encodings of the queries of the spliced tuple, in tuple order. This
combines `dynamicPackedModularComposeGenerateQueryWord_of_canonical` with the tuple-level
equation `primeFieldGeneratedTupleWordsQueryAddressVector_eq_finVector`. -/
theorem dynamicPackedModularComposeGenerateQueryAddressVector_of_canonical
    {OuterMessage : Type*}
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ} [NeZero p]
    (outer : PrimeFieldCircuitDecoder (List Bool) OuterMessage (List Bool) (List Bool)
      p outerAnswerWidth outerProjectionCount outerOutputCount)
    (inner : PrimeFieldCircuitDecoder (List Bool) (Fin outerAnswerWidth → ZMod p)
      (List Bool) (List Bool) p innerAnswerWidth innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool)
    (hOuterPacked : ∀ x outerRand outerIndex,
      outerPacked (encodeDecoderGenerateInput x outerRand outerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits
          (outer.generate x outerRand outerIndex))
    (hInnerPacked : ∀ innerStatement innerRand innerIndex,
      innerPacked (encodeDecoderGenerateInput innerStatement innerRand innerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits
          (inner.generate innerStatement innerRand innerIndex))
    (width : ℕ)
    (input : PackedModularGenerateInput) :
    let tuple :=
      splicePrimeFieldGeneratedTupleWords input.outerRand input.outerIndex input.innerIndex
        (primeFieldGeneratedTupleWords fieldBits
          (outer.generate input.statement input.outerRand input.outerIndex))
        (primeFieldGeneratedTupleWords fieldBits
          (inner.generate
            (primeFieldInnerStatementOfOuter fieldBits outer input.statement
              input.outerRand input.outerIndex)
            input.innerRand input.innerIndex))
        consistencySlot outerProjectionSlot outerOutputSlot
    primeFieldGeneratedTupleWordsQueryAddressVector width
        (innerProjectionCount + (1 + outerProjectionCount))
        (dynamicPackedModularComposeGenerateQueryWord outerPacked innerPacked
          (wirePair
            (encodeDynamicModularParameters
              (DynamicModularParameters.ofTyped outerProjectionCount innerProjectionCount
                outerOutputCount innerOutputCount consistencySlot outerProjectionSlot
                outerOutputSlot))
            (encodeModularGenerateInput input))) =
      finVector (fun i : Fin ((innerProjectionCount + (1 + outerProjectionCount)) + 1) =>
        queryWordAddress width (Fin.cases tuple.mainQuery tuple.projectionQuery i)) := by
  dsimp only
  rw [dynamicPackedModularComposeGenerateQueryWord_of_canonical
    outer inner consistencySlot outerProjectionSlot outerOutputSlot outerPacked innerPacked
    hOuterPacked hInnerPacked input]
  exact primeFieldGeneratedTupleWordsQueryAddressVector_eq_finVector width _

end Encoding
end PCP.DHK
