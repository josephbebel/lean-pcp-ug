import PCP.DHK.Machine.Splice.Bounds
import PCP.DHK.Machine.Splice.FrontierOuterCall

/-!
# Run-time parameters for the DHK modular-composition evaluator

The packed composition evaluator `packedModularComposeGenerate` of the Dinur–Harsha–Kindler
(DHK) modular composition takes its projection and output counts and three slot selections as
Lean parameters.  This file defines `dynamicPackedModularComposeGenerate`, one evaluator that
reads these parameters from its input instead.

## Main definitions and results

* `DynamicModularParameters`: the parameters as plain naturals, with the self-delimiting binary
  code `encodeDynamicModularParameters` / `decodeDynamicModularParameters?` and its round trip.
* `DynamicModularParameters.decodeSlots?`: the range check of the slot tables.
* `dynamicPackedModularComposeGenerate`: the evaluator, and
  `dynamicPackedModularComposeGenerate_eq_stages`, its decomposition into an outer stage, an
  inner stage and a splice stage, with quadratic length bounds on the inner-decoder input and the
  splice output.
* `dynamicPackedModularComposeGenerate_ofTyped`: on the encoding of fixed parameters it agrees
  with `packedModularComposeGenerate` at those parameters.
-/

namespace PCP.DHK
namespace Encoding

open UniqueGames.DKKMS

open PCP.HPS.QuadEq (unaryBits readUnary readUnary_eq_some_iff)

/-- The finite parameters of one modular-composition splice, as plain naturals: the outer and
inner projection counts, the outer and inner output counts, the inner-output index used for the
consistency check, and the inner-output indices selected for each outer projection and each
outer output.  `decodeSlots?` checks the ranges and lengths. -/
structure DynamicModularParameters where
  outerProjectionCount : ℕ
  innerProjectionCount : ℕ
  outerOutputCount : ℕ
  innerOutputCount : ℕ
  consistencySlot : ℕ
  outerProjectionSlots : List ℕ
  outerOutputSlots : List ℕ
  deriving DecidableEq

/-- Concatenate terminated-unary encodings of a list of naturals. -/
def encodeNatEntries : List ℕ → List Bool
  | [] => []
  | value :: values => unaryBits value ++ encodeNatEntries values

/-- Decode `count` consecutive `NatCode` fields, returning them and the unconsumed suffix. -/
def decodeNatEntries : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits => do
      let (value, rest) ← readUnary bits
      let (values, tail) ← decodeNatEntries count rest
      some (value :: values, tail)

/-- Decoding a concatenated natural list preserves the arbitrary following suffix. -/
@[simp] theorem decodeNatEntries_encode_append (values : List ℕ) (suffix : List Bool) :
    decodeNatEntries values.length (encodeNatEntries values ++ suffix) =
      some (values, suffix) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp [encodeNatEntries, decodeNatEntries, List.append_assoc, ih]

/-- Successful fixed-count decoding reconstructs the exact consumed natural fields. -/
theorem decodeNatEntries_eq_some_iff
    (count : ℕ) (bits : List Bool) (values : List ℕ) (suffix : List Bool) :
    decodeNatEntries count bits = some (values, suffix) ↔
      values.length = count ∧ bits = encodeNatEntries values ++ suffix := by
  induction count generalizing bits values suffix with
  | zero =>
      cases values <;> simp [decodeNatEntries, encodeNatEntries]
  | succ count ih =>
      constructor
      · intro h
        change Option.bind (readUnary bits) (fun field =>
          Option.bind (decodeNatEntries count field.2) (fun decoded =>
            some (field.1 :: decoded.1, decoded.2))) =
              some (values, suffix) at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨field, hfield, decoded, htail, hresult⟩ := h
        rcases field with ⟨value, rest⟩
        rcases decoded with ⟨tailValues, tail⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        have hrest := (ih rest tailValues tail).mp htail
        rcases hrest with ⟨hlength, hrest⟩
        have hbits :=
          (readUnary_eq_some_iff bits value rest).mp hfield
        constructor
        · simp [hlength]
        · simp [encodeNatEntries, hbits, hrest, List.append_assoc]
      · rintro ⟨hlength, hbits⟩
        cases values with
        | nil => simp at hlength
        | cons value values =>
            subst bits
            simpa [hlength] using
              decodeNatEntries_encode_append (value :: values) suffix

/-- Exact bit length of a concatenation of terminated-unary natural fields. -/
@[simp] theorem encodeNatEntries_length (values : List ℕ) :
    (encodeNatEntries values).length = values.sum + values.length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp [encodeNatEntries, unaryBits, ih]
      omega

/-- A self-delimiting natural list: its length followed by exactly that many fields. -/
def encodeNatList (values : List ℕ) : List Bool :=
  unaryBits values.length ++ encodeNatEntries values

/-- Parse one self-delimiting natural list and return its unconsumed suffix. -/
def decodeNatListPrefix? (bits : List Bool) : Option (List ℕ × List Bool) := do
  let (count, rest) ← readUnary bits
  decodeNatEntries count rest

/-- The natural-list codec has an exact prefix round trip. -/
@[simp] theorem decodeNatListPrefix?_encode_append
    (values : List ℕ) (suffix : List Bool) :
    decodeNatListPrefix? (encodeNatList values ++ suffix) = some (values, suffix) := by
  simp [decodeNatListPrefix?, encodeNatList, List.append_assoc]

/-- Successful self-delimiting list decoding reconstructs the exact consumed prefix. -/
theorem decodeNatListPrefix?_eq_some_iff
    (bits : List Bool) (values : List ℕ) (suffix : List Bool) :
    decodeNatListPrefix? bits = some (values, suffix) ↔
      bits = encodeNatList values ++ suffix := by
  constructor
  · intro h
    change Option.bind (readUnary bits) (fun field =>
      decodeNatEntries field.1 field.2) = some (values, suffix) at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨field, hfield, hentries⟩ := h
    rcases field with ⟨count, rest⟩
    have hentries' :=
      (decodeNatEntries_eq_some_iff count rest values suffix).mp hentries
    rcases hentries' with ⟨hlength, hrest⟩
    have hbits :=
      (readUnary_eq_some_iff bits count rest).mp hfield
    subst count
    simp [encodeNatList, hbits, hrest, List.append_assoc]
  · rintro rfl
    exact decodeNatListPrefix?_encode_append values suffix

/-- Exact bit length of a self-delimiting terminated-unary natural list. -/
@[simp] theorem encodeNatList_length (values : List ℕ) :
    (encodeNatList values).length = values.sum + 2 * values.length + 1 := by
  simp [encodeNatList, unaryBits, encodeNatEntries_length]
  omega

/-- The binary code of a descriptor: the five naturals in field order, then the two slot lists as
self-delimiting lists (`encodeNatList`). -/
def encodeDynamicModularParameters (params : DynamicModularParameters) : List Bool :=
  unaryBits params.outerProjectionCount ++
    unaryBits params.innerProjectionCount ++
    unaryBits params.outerOutputCount ++
    unaryBits params.innerOutputCount ++
    unaryBits params.consistencySlot ++
    encodeNatList params.outerProjectionSlots ++
    encodeNatList params.outerOutputSlots

/-- Decode a descriptor from a prefix of `bits`, returning it and the unconsumed suffix. -/
def decodeDynamicModularParametersPrefix? (bits : List Bool) :
    Option (DynamicModularParameters × List Bool) := do
  let (outerProjectionCount, rest₁) ← readUnary bits
  let (innerProjectionCount, rest₂) ← readUnary rest₁
  let (outerOutputCount, rest₃) ← readUnary rest₂
  let (innerOutputCount, rest₄) ← readUnary rest₃
  let (consistencySlot, rest₅) ← readUnary rest₄
  let (outerProjectionSlots, rest₆) ← decodeNatListPrefix? rest₅
  let (outerOutputSlots, tail) ← decodeNatListPrefix? rest₆
  some
    ({ outerProjectionCount
       innerProjectionCount
       outerOutputCount
       innerOutputCount
       consistencySlot
       outerProjectionSlots
       outerOutputSlots }, tail)

/-- Decode one complete dynamic parameter word, rejecting trailing bits. -/
def decodeDynamicModularParameters? (bits : List Bool) : Option DynamicModularParameters :=
  match decodeDynamicModularParametersPrefix? bits with
  | some (params, []) => some params
  | _ => none

/-- The dynamic parameter prefix codec round-trips in front of an arbitrary suffix. -/
@[simp] theorem decodeDynamicModularParametersPrefix?_encode_append
    (params : DynamicModularParameters) (suffix : List Bool) :
    decodeDynamicModularParametersPrefix?
        (encodeDynamicModularParameters params ++ suffix) =
      some (params, suffix) := by
  simp [decodeDynamicModularParametersPrefix?, encodeDynamicModularParameters,
    List.append_assoc]

/-- Prefix decoding succeeds with `(params, suffix)` exactly when `bits` is the code of `params`
followed by `suffix`. -/
theorem decodeDynamicModularParametersPrefix?_eq_some_iff
    (bits : List Bool) (params : DynamicModularParameters) (suffix : List Bool) :
    decodeDynamicModularParametersPrefix? bits = some (params, suffix) ↔
      bits = encodeDynamicModularParameters params ++ suffix := by
  constructor
  · intro h
    change Option.bind (readUnary bits) (fun f₁ =>
      Option.bind (readUnary f₁.2) (fun f₂ =>
      Option.bind (readUnary f₂.2) (fun f₃ =>
      Option.bind (readUnary f₃.2) (fun f₄ =>
      Option.bind (readUnary f₄.2) (fun f₅ =>
      Option.bind (decodeNatListPrefix? f₅.2) (fun f₆ =>
      Option.bind (decodeNatListPrefix? f₆.2) (fun f₇ =>
        some
          ({ outerProjectionCount := f₁.1
             innerProjectionCount := f₂.1
             outerOutputCount := f₃.1
             innerOutputCount := f₄.1
             consistencySlot := f₅.1
             outerProjectionSlots := f₆.1
             outerOutputSlots := f₇.1 }, f₇.2)))))))) =
        some (params, suffix) at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, f₄, hf₄, f₅, hf₅,
      f₆, hf₆, f₇, hf₇, hresult⟩ := h
    rcases f₁ with ⟨outerProjectionCount, rest₁⟩
    rcases f₂ with ⟨innerProjectionCount, rest₂⟩
    rcases f₃ with ⟨outerOutputCount, rest₃⟩
    rcases f₄ with ⟨innerOutputCount, rest₄⟩
    rcases f₅ with ⟨consistencySlot, rest₅⟩
    rcases f₆ with ⟨outerProjectionSlots, rest₆⟩
    rcases f₇ with ⟨outerOutputSlots, tail⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hresult
    rcases hresult with ⟨hparams, htail⟩
    subst params
    subst suffix
    have h₁ := (readUnary_eq_some_iff bits
      outerProjectionCount rest₁).mp hf₁
    have h₂ := (readUnary_eq_some_iff rest₁
      innerProjectionCount rest₂).mp hf₂
    have h₃ := (readUnary_eq_some_iff rest₂
      outerOutputCount rest₃).mp hf₃
    have h₄ := (readUnary_eq_some_iff rest₃
      innerOutputCount rest₄).mp hf₄
    have h₅ := (readUnary_eq_some_iff rest₄
      consistencySlot rest₅).mp hf₅
    have h₆ :=
      (decodeNatListPrefix?_eq_some_iff rest₅ outerProjectionSlots rest₆).mp hf₆
    have h₇ :=
      (decodeNatListPrefix?_eq_some_iff rest₆ outerOutputSlots tail).mp hf₇
    simp [encodeDynamicModularParameters, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      List.append_assoc]
  · rintro rfl
    exact decodeDynamicModularParametersPrefix?_encode_append params suffix

/-- The complete dynamic parameter codec has an exact left inverse. -/
@[simp] theorem decodeDynamicModularParameters?_encode
    (params : DynamicModularParameters) :
    decodeDynamicModularParameters? (encodeDynamicModularParameters params) = some params := by
  unfold decodeDynamicModularParameters?
  rw [show encodeDynamicModularParameters params =
    encodeDynamicModularParameters params ++ [] by simp]
  rw [decodeDynamicModularParametersPrefix?_encode_append]

/-- Complete decoding succeeds with `params` exactly when `bits` is the code of `params`. -/
theorem decodeDynamicModularParameters?_eq_some_iff
    (bits : List Bool) (params : DynamicModularParameters) :
    decodeDynamicModularParameters? bits = some params ↔
      bits = encodeDynamicModularParameters params := by
  constructor
  · intro h
    cases hprefix : decodeDynamicModularParametersPrefix? bits with
    | none => simp [decodeDynamicModularParameters?, hprefix] at h
    | some decoded =>
        rcases decoded with ⟨decodedParams, suffix⟩
        cases suffix with
        | nil =>
            simp only [decodeDynamicModularParameters?, hprefix,
              Option.some.injEq] at h
            subst decodedParams
            simpa using
              (decodeDynamicModularParametersPrefix?_eq_some_iff
                bits params []).mp hprefix
        | cons bit suffix =>
            simp [decodeDynamicModularParameters?, hprefix] at h
  · rintro rfl
    exact decodeDynamicModularParameters?_encode params

/-- The length of the code of `params`, as an explicit sum over its fields.  Every count, the
consistency slot and both slot-list lengths are below it
(`dynamicModularParameters_fields_lt_encodedLength`). -/
def dynamicModularParametersEncodedLength
    (params : DynamicModularParameters) : ℕ :=
  (params.outerProjectionCount + 1) +
  (params.innerProjectionCount + 1) +
  (params.outerOutputCount + 1) +
  (params.innerOutputCount + 1) +
  (params.consistencySlot + 1) +
  (params.outerProjectionSlots.sum + 2 * params.outerProjectionSlots.length + 1) +
  (params.outerOutputSlots.sum + 2 * params.outerOutputSlots.length + 1)

/-- The code of `params` has length `dynamicModularParametersEncodedLength params`. -/
@[simp] theorem encodeDynamicModularParameters_length
    (params : DynamicModularParameters) :
    (encodeDynamicModularParameters params).length =
      dynamicModularParametersEncodedLength params := by
  simp [encodeDynamicModularParameters, dynamicModularParametersEncodedLength,
    unaryBits, encodeNatList_length]
  omega

/-- Every count, the consistency slot and both slot-list lengths of `params` are less than the
length of its code. -/
theorem dynamicModularParameters_fields_lt_encodedLength
    (params : DynamicModularParameters) :
    params.outerProjectionCount < dynamicModularParametersEncodedLength params ∧
    params.innerProjectionCount < dynamicModularParametersEncodedLength params ∧
    params.outerOutputCount < dynamicModularParametersEncodedLength params ∧
    params.innerOutputCount < dynamicModularParametersEncodedLength params ∧
    params.consistencySlot < dynamicModularParametersEncodedLength params ∧
    params.outerProjectionSlots.length <
      dynamicModularParametersEncodedLength params ∧
    params.outerOutputSlots.length <
      dynamicModularParametersEncodedLength params := by
  unfold dynamicModularParametersEncodedLength
  omega

/-- Read a list of naturals as a vector `Fin count → Fin bound`: `some` when the list has length
`count` and every entry is below `bound`, `none` otherwise. -/
def finVectorOfList? (bound count : ℕ) (values : List ℕ) :
    Option (Fin count → Fin bound) :=
  if hlength : values.length = count then
    let valueAt : Fin count → ℕ := fun i => values.get ⟨i.val, by omega⟩
    if hbound : ∀ i, valueAt i < bound then
      some fun i => ⟨valueAt i, hbound i⟩
    else
      none
  else
    none

/-- Converting a vector `Fin count → Fin bound` to its list of values and back with
`finVectorOfList?` returns the vector. -/
@[simp] theorem finVectorOfList?_ofFn {bound count : ℕ}
    (values : Fin count → Fin bound) :
    finVectorOfList? bound count (List.ofFn fun i => (values i).val) = some values := by
  simp only [finVectorOfList?, List.length_ofFn, ↓dite_true]
  have hbound : ∀ i : Fin count,
      (List.ofFn fun j => (values j).val).get ⟨i.val, by simp⟩ < bound := by
    intro i
    simp
  rw [dite_eq_left hbound]
  congr
  funext i
  simp

/-- Range-checked slot selections for `params`: the consistency slot and the slot maps of the
outer projections and outer outputs, all with values in `Fin params.innerOutputCount`. -/
structure DynamicModularSlots (params : DynamicModularParameters) where
  consistencySlot : Fin params.innerOutputCount
  outerProjectionSlot :
    Fin params.outerProjectionCount → Fin params.innerOutputCount
  outerOutputSlot : Fin params.outerOutputCount → Fin params.innerOutputCount

/-- Check that the consistency slot is below `innerOutputCount` and that both slot lists have the
right lengths and in-range entries, returning them as `DynamicModularSlots`; `none` otherwise. -/
def DynamicModularParameters.decodeSlots? (params : DynamicModularParameters) :
    Option (DynamicModularSlots params) :=
  if hconsistency : params.consistencySlot < params.innerOutputCount then
    match finVectorOfList? params.innerOutputCount params.outerProjectionCount
        params.outerProjectionSlots with
    | none => none
    | some outerProjectionSlot =>
        match finVectorOfList? params.innerOutputCount params.outerOutputCount
            params.outerOutputSlots with
        | none => none
        | some outerOutputSlot =>
            some
              { consistencySlot := ⟨params.consistencySlot, hconsistency⟩
                outerProjectionSlot
                outerOutputSlot }
  else
    none

/-- The descriptor of fixed parameters, as taken by `packedModularComposeGenerate`: the counts
unchanged, each slot as its value, and each slot map as the list of its values. -/
def DynamicModularParameters.ofTyped
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount) :
    DynamicModularParameters where
  outerProjectionCount := outerProjectionCount
  innerProjectionCount := innerProjectionCount
  outerOutputCount := outerOutputCount
  innerOutputCount := innerOutputCount
  consistencySlot := consistencySlot.val
  outerProjectionSlots := List.ofFn fun i => (outerProjectionSlot i).val
  outerOutputSlots := List.ofFn fun i => (outerOutputSlot i).val

/-- The descriptor of fixed parameters passes `decodeSlots?` and gives back the same slots. -/
@[simp] theorem DynamicModularParameters.decodeSlots?_ofTyped
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount) :
    (DynamicModularParameters.ofTyped outerProjectionCount innerProjectionCount
        outerOutputCount innerOutputCount consistencySlot outerProjectionSlot
        outerOutputSlot).decodeSlots? =
      some
        { consistencySlot := consistencySlot
          outerProjectionSlot := outerProjectionSlot
          outerOutputSlot := outerOutputSlot } := by
  simp [DynamicModularParameters.decodeSlots?, DynamicModularParameters.ofTyped]

/-- The outer-decoder input: for `bits = pair parameterBits evaluatorInput`, the word
`packedModularOuterCallInput evaluatorInput`; `[]` if `bits` is not a pair. -/
def dynamicPackedModularOuterCallInput (bits : List Bool) : List Bool :=
  match UniqueGames.DKKMS.decodeWirePair? bits with
  | none => []
  | some (_, evaluatorInput) => packedModularOuterCallInput evaluatorInput

open Turing.MultiTapeTM in
/-- Remove the dynamic descriptor and prepare the outer-decoder input in polynomial time. -/
theorem dynamicPackedModularOuterCallInput_computableInPolyTime :
    ComputableInPolyTime dynamicPackedModularOuterCallInput encBits encBits := by
  apply (packedModularOuterCallInput_computableInPolyTime.comp
    wirePairSuffix_computableInPolyTime).of_enc_eq
  intro bits
  cases h : decodeWirePair? bits with
  | none =>
      simp only [dynamicPackedModularOuterCallInput, wirePairSuffix, h, encBits_apply,
        Function.comp_apply, Option.elim_none]
      rfl
  | some p =>
      rcases p with ⟨descriptor, input⟩
      simp [dynamicPackedModularOuterCallInput, wirePairSuffix, h]

/--
The inner-decoder input: from `pair outerResult (pair parameterBits evaluatorInput)`, decode the
descriptor and form `packedModularInnerCallInput` with its outer projection and output counts;
`[]` if any decoding step fails.  The counts are read from the input, not fixed in advance.
-/
def dynamicPackedModularInnerCallInput (bits : List Bool) : List Bool :=
  match UniqueGames.DKKMS.decodeWirePair? bits with
  | none => []
  | some (outerResult, dynamicInput) =>
      match UniqueGames.DKKMS.decodeWirePair? dynamicInput with
      | none => []
      | some (parameterBits, evaluatorInput) =>
          match decodeDynamicModularParameters? parameterBits with
          | none => []
          | some params =>
              packedModularInnerCallInput params.outerProjectionCount
                params.outerOutputCount (UniqueGames.DKKMS.wirePair outerResult evaluatorInput)

/-- If every component word of `tuple` has length at most `bound`, its inner-statement code
`encodePrimeFieldInnerStatementWords tuple` has length at most
`(projectionCount + outputCount + 1) * (2 * bound + 2)`. -/
theorem encodePrimeFieldInnerStatementWords_length_le
    {projectionCount outputCount bound : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount)
    (htuple : PrimeFieldGeneratedTupleWordsComponentLengthLE bound tuple) :
    (encodePrimeFieldInnerStatementWords tuple).length ≤
      (projectionCount + outputCount + 1) * (2 * bound + 2) := by
  rcases htuple with ⟨hmain, hprojection, hpredicate, hproject, houtput⟩
  unfold encodePrimeFieldInnerStatementWords
  simp only [UniqueGames.DKKMS.wirePair_length, encodeFinWords_length, List.length_nil,
    Nat.add_zero]
  have hprojects := encodeFinWordsLength_le tuple.projectWord hproject
  have houtputs := encodeFinWordsLength_le tuple.outputWord houtput
  nlinarith

/-- The inner-decoder input has length at most `50 * (bits.length + 1) ^ 2`, whatever counts
are decoded. -/
theorem dynamicPackedModularInnerCallInput_length_le (bits : List Bool) :
    (dynamicPackedModularInnerCallInput bits).length ≤
      50 * (bits.length + 1) ^ 2 := by
  unfold dynamicPackedModularInnerCallInput
  cases htop : decodeWirePair? bits with
  | none => simp
  | some top =>
      rcases top with ⟨outerResult, dynamicInput⟩
      cases hdynamic : decodeWirePair? dynamicInput with
      | none => simp [hdynamic]
      | some dynamicParts =>
          rcases dynamicParts with ⟨parameterBits, evaluatorInput⟩
          cases hparams : decodeDynamicModularParameters? parameterBits with
          | none => simp [hdynamic, hparams]
          | some params =>
              simp only [hdynamic, hparams]
              unfold packedModularInnerCallInput
              simp only [decodeWirePair?_wirePair]
              cases hinput : decodeModularGenerateInput evaluatorInput with
              | none => simp
              | some input =>
                  simp only
                  cases houter : decodePrimeFieldGeneratedTupleWords
                      params.outerProjectionCount params.outerOutputCount outerResult with
                  | none => simp
                  | some decoded =>
                      rcases decoded with ⟨outerTuple, suffix⟩
                      cases suffix with
                      | cons bit suffix => simp
                      | nil =>
                          simp only
                          have htopLength := decodeWirePair_parts_length_le htop
                          have hdynamicLength := decodeWirePair_parts_length_le hdynamic
                          have hparameter :=
                            (decodeDynamicModularParameters?_eq_some_iff
                              parameterBits params).mp hparams
                          have hfields :=
                            dynamicModularParameters_fields_lt_encodedLength params
                          have houterProjection :
                              params.outerProjectionCount ≤ bits.length := by
                            rw [hparameter, encodeDynamicModularParameters_length] at hdynamicLength
                            omega
                          have houterOutput :
                              params.outerOutputCount ≤ bits.length := by
                            rw [hparameter, encodeDynamicModularParameters_length] at hdynamicLength
                            omega
                          have htuple :=
                            primeFieldGeneratedTupleWords_components_le_of_decode_eq_some houter
                          have htuple' :
                              PrimeFieldGeneratedTupleWordsComponentLengthLE
                                bits.length outerTuple :=
                            htuple.mono htopLength.1
                          have hstatement :=
                            encodePrimeFieldInnerStatementWords_length_le outerTuple htuple'
                          have hinputCanonical :=
                            eq_encodeModularGenerateInput_of_decode_eq_some hinput
                          have hinnerRand :
                              input.innerRand.length ≤ bits.length := by
                            rw [hinputCanonical] at hdynamicLength
                            simp only [encodeModularGenerateInput_length] at hdynamicLength
                            omega
                          have hinnerIndex :
                              input.innerIndex.length ≤ bits.length := by
                            rw [hinputCanonical] at hdynamicLength
                            simp only [encodeModularGenerateInput_length] at hdynamicLength
                            omega
                          simp only [encodeDecoderGenerateInput_length]
                          nlinarith [Nat.zero_le bits.length,
                            Nat.zero_le params.outerProjectionCount,
                            Nat.zero_le params.outerOutputCount]

/--
The splice stage: from `pair innerResult (pair outerResult (pair parameterBits evaluatorInput))`,
decode the descriptor, validate its slot tables, and apply `packedModularSpliceOutput` with the
decoded counts and slots.  Invalid descriptors, slot tables or pair framing give `[]`.
-/
def dynamicPackedModularSpliceOutput (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (innerResult, outerStage) =>
      match decodeWirePair? outerStage with
      | none => []
      | some (outerResult, dynamicInput) =>
          match decodeWirePair? dynamicInput with
          | none => []
          | some (parameterBits, evaluatorInput) =>
              match decodeDynamicModularParameters? parameterBits with
              | none => []
              | some params =>
                  match params.decodeSlots? with
                  | none => []
                  | some slots =>
                      packedModularSpliceOutput params.outerProjectionCount
                        params.innerProjectionCount params.outerOutputCount
                        params.innerOutputCount slots.consistencySlot
                        slots.outerProjectionSlot slots.outerOutputSlot
                        (wirePair innerResult
                          (wirePair outerResult evaluatorInput))

/--
The splice stage has output length at most `200 * (bits.length + 1) ^ 2`, whatever counts are
decoded: each count is bounded by the unary descriptor, and the component words by the pairs that
contain them.
-/
theorem dynamicPackedModularSpliceOutput_length_le (bits : List Bool) :
    (dynamicPackedModularSpliceOutput bits).length ≤
      200 * (bits.length + 1) ^ 2 := by
  unfold dynamicPackedModularSpliceOutput
  cases htop : decodeWirePair? bits with
  | none => simp
  | some top =>
      rcases top with ⟨innerResult, outerStage⟩
      cases hstage : decodeWirePair? outerStage with
      | none => simp [hstage]
      | some stage =>
          rcases stage with ⟨outerResult, dynamicInput⟩
          cases hdynamic : decodeWirePair? dynamicInput with
          | none => simp [hstage, hdynamic]
          | some dynamicParts =>
              rcases dynamicParts with ⟨parameterBits, evaluatorInput⟩
              cases hparams : decodeDynamicModularParameters? parameterBits with
              | none => simp [hstage, hdynamic, hparams]
              | some params =>
                  cases hslots : params.decodeSlots? with
                  | none => simp [hstage, hdynamic, hparams, hslots]
                  | some slots =>
                      simp only [hstage, hdynamic, hparams, hslots]
                      have htopLength := decodeWirePair_parts_length_le htop
                      have hstageLength := decodeWirePair_parts_length_le hstage
                      have hdynamicLength := decodeWirePair_parts_length_le hdynamic
                      have hparameter :=
                        (decodeDynamicModularParameters?_eq_some_iff
                          parameterBits params).mp hparams
                      have hfields :=
                        dynamicModularParameters_fields_lt_encodedLength params
                      have houterProjection :
                          params.outerProjectionCount ≤ bits.length := by
                        rw [hparameter, encodeDynamicModularParameters_length] at hdynamicLength
                        omega
                      have hinnerProjection :
                          params.innerProjectionCount ≤ bits.length := by
                        rw [hparameter, encodeDynamicModularParameters_length] at hdynamicLength
                        omega
                      have houterOutput :
                          params.outerOutputCount ≤ bits.length := by
                        rw [hparameter, encodeDynamicModularParameters_length] at hdynamicLength
                        omega
                      have hstripped :
                          (wirePair innerResult
                            (wirePair outerResult evaluatorInput)).length ≤
                              5 * bits.length + 4 := by
                        simp only [wirePair_length]
                        omega
                      have hfixed := packedModularSpliceOutput_length_le
                        params.outerProjectionCount params.innerProjectionCount
                        params.outerOutputCount params.innerOutputCount
                        slots.consistencySlot slots.outerProjectionSlot
                        slots.outerOutputSlot
                        (wirePair innerResult
                          (wirePair outerResult evaluatorInput))
                      apply hfixed.trans
                      unfold splicePrimeFieldGeneratedTupleLengthBound
                      dsimp only
                      nlinarith [Nat.zero_le bits.length,
                        Nat.zero_le params.innerProjectionCount,
                        Nat.zero_le params.outerProjectionCount,
                        Nat.zero_le params.outerOutputCount]

/-- The outer stage: the outer-decoder result paired with the whole input `bits`. -/
def dynamicPackedModularOuterStage
    (outerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  wirePair (outerPacked (dynamicPackedModularOuterCallInput bits)) bits

open Turing.MultiTapeTM in
theorem dynamicPackedModularOuterStage_computableInPolyTime
    {outerPacked : List Bool → List Bool} (houter : ComputableInPolyTime outerPacked encBits encBits) :
    ComputableInPolyTime (dynamicPackedModularOuterStage outerPacked) encBits encBits :=
  wirePair_computableInPolyTime.comp
    ((houter.comp dynamicPackedModularOuterCallInput_computableInPolyTime).prod .id')

/-- The inner stage: the inner-decoder result paired with its whole input, which is the output of
the outer stage. -/
def dynamicPackedModularInnerStage
    (innerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  wirePair (innerPacked (dynamicPackedModularInnerCallInput bits)) bits

/--
Modular composition with run-time parameters: for `bits = pair parameterBits evaluatorInput`,
decode the descriptor, validate its slots, and run `packedModularComposeGenerate` with those
counts and slots on `evaluatorInput`.  Malformed parameter words, out-of-range slots or a
malformed outer pair give `[]`.
-/
def dynamicPackedModularComposeGenerate
    (outerPacked innerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (parameterBits, evaluatorInput) =>
      match decodeDynamicModularParameters? parameterBits with
      | none => []
      | some params =>
          match params.decodeSlots? with
          | none => []
          | some slots =>
              packedModularComposeGenerate params.outerProjectionCount
                params.innerProjectionCount params.outerOutputCount params.innerOutputCount
                slots.consistencySlot slots.outerProjectionSlot slots.outerOutputSlot
                outerPacked innerPacked evaluatorInput

/--
`dynamicPackedModularComposeGenerate` is the composite of the outer stage, the inner stage and
the splice stage.  The equality holds on every input, including malformed pairs, descriptors,
slot tables and tuple frames.
-/
theorem dynamicPackedModularComposeGenerate_eq_stages
    (outerPacked innerPacked : List Bool → List Bool) :
    dynamicPackedModularComposeGenerate outerPacked innerPacked =
      dynamicPackedModularSpliceOutput ∘
      dynamicPackedModularInnerStage innerPacked ∘
      dynamicPackedModularOuterStage outerPacked := by
  funext bits
  simp only [Function.comp_apply]
  unfold dynamicPackedModularComposeGenerate
  unfold dynamicPackedModularOuterStage dynamicPackedModularInnerStage
    dynamicPackedModularOuterCallInput dynamicPackedModularInnerCallInput
    dynamicPackedModularSpliceOutput
  cases htop : decodeWirePair? bits with
  | none => simp [htop]
  | some top =>
      obtain ⟨parameterBits, evaluatorInput⟩ := top
      simp only [htop, decodeWirePair?_wirePair]
      cases hparams : decodeDynamicModularParameters? parameterBits with
      | none => simp
      | some params =>
          simp only
          cases hslots : params.decodeSlots? with
          | none => simp
          | some slots =>
              simp only
              have hfixed := congrFun
                (packedModularComposeGenerate_eq_stages
                  params.outerProjectionCount params.innerProjectionCount
                  params.outerOutputCount params.innerOutputCount
                  slots.consistencySlot slots.outerProjectionSlot slots.outerOutputSlot
                  outerPacked innerPacked) evaluatorInput
              simpa [Function.comp_apply, packedModularOuterStage,
                packedModularInnerStage, htop, hparams] using hfixed

/-- On the code of fixed parameters (`DynamicModularParameters.ofTyped`) paired with `bits`, the
run-time-parameter evaluator agrees with `packedModularComposeGenerate` at those parameters. -/
@[simp] theorem dynamicPackedModularComposeGenerate_ofTyped
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool) (bits : List Bool) :
    dynamicPackedModularComposeGenerate outerPacked innerPacked
        (wirePair
          (encodeDynamicModularParameters
            (DynamicModularParameters.ofTyped outerProjectionCount innerProjectionCount
              outerOutputCount innerOutputCount consistencySlot outerProjectionSlot
              outerOutputSlot)) bits) =
      packedModularComposeGenerate outerProjectionCount innerProjectionCount
        outerOutputCount innerOutputCount consistencySlot outerProjectionSlot
        outerOutputSlot outerPacked innerPacked bits := by
  unfold dynamicPackedModularComposeGenerate
  simp only [decodeWirePair?_wirePair, decodeDynamicModularParameters?_encode]
  rw [DynamicModularParameters.decodeSlots?_ofTyped]
  simp [DynamicModularParameters.ofTyped]

end Encoding
end PCP.DHK
