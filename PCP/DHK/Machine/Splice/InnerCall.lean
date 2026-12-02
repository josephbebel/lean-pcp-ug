import PCP.DHK.Machine.Splice.Packed

/-!
# The packed DHK inner-call scanner

Part of the machine-level formalization of the algorithmic clause of the Composition Theorem of
Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via modular
composition*. After the outer decoder call, the packed composition evaluator holds
`pair outerResult originalInput`, where `outerResult` encodes the outer generated tuple and
`originalInput` is `pair statement (pair outerRand (pair outerIndex (pair innerRand innerIndex)))`.
The next step, `packedModularInnerCallInput`, forms the input of the inner decoder: it checks the
framing of `outerResult` as a generated tuple, takes its predicate, projection-circuit and
output-circuit words as the inner statement, takes `innerRand` and `innerIndex` from
`originalInput`, and emits `encodeDecoderGenerateInput innerStatement innerRand innerIndex`.

The scanner checks the doubled-bit framing and fixed slot counts, treating circuit words as
opaque bits. It computes `packedModularInnerCallInput` on every input and provides the reference
semantics for the dynamic measured path.
-/

namespace PCP.DHK
namespace Encoding

open UniqueGames.DKKMS

noncomputable section

theorem readWirePair_acc (reversed bits : List Bool) :
    readWirePair reversed bits =
      (decodeWirePair? bits).map (fun q => (reversed.reverse ++ q.1, q.2)) := by
  have h (a b bits : List Bool) :
      readWirePair (a ++ b) bits =
        (readWirePair a bits).map (fun q => (b.reverse ++ q.1, q.2)) := by
    induction bits using List.twoStepInduction generalizing a with
    | nil => rfl
    | singleton x => rfl
    | cons_cons x y rest ih _ =>
      by_cases he : x = y
      · subst y
        simpa only [readWirePair, ite_true, List.cons_append] using ih (x :: a)
      · cases x <;> cases y <;> simp [readWirePair, List.reverse_append] at he ⊢
  exact h [] reversed bits

theorem decodeWirePair_step (x y : Bool) (rest : List Bool) :
    decodeWirePair? (x :: y :: rest) =
      if x = y then (decodeWirePair? rest).map (fun q => (x :: q.1, q.2))
      else if x then none else some ([], rest) := by
  change readWirePair [] (x :: y :: rest) = _
  simp [readWirePair, readWirePair_acc]

theorem wirePair_step (b : Bool) (x y : List Bool) :
    wirePair (b :: x) y = b :: b :: wirePair x y := rfl

@[simp] theorem decodeWirePair_empty : decodeWirePair? [] = none := rfl

@[simp] theorem decodeWirePair_single (b : Bool) : decodeWirePair? [b] = none := rfl

/-! ### Finite parser state -/

/-- Number of words in a generated tuple: the main query, `projectionCount` projection queries,
the predicate circuit, `projectionCount` projection circuits and `outputCount` output
circuits. -/
def innerCallTupleFieldCount (projectionCount outputCount : ℕ) : ℕ :=
  2 * projectionCount + outputCount + 2

/-- A field position, plus the final position just after the last output word. -/
abbrev InnerCallTupleField (projectionCount outputCount : ℕ) :=
  Fin (innerCallTupleFieldCount projectionCount outputCount + 1)

/-- The first field position, the main query. -/
def innerCallTupleFieldStart (projectionCount outputCount : ℕ) :
    InnerCallTupleField projectionCount outputCount :=
  ⟨0, by simp [innerCallTupleFieldCount]⟩

/-- The terminal position, just after all tuple fields. -/
def innerCallTupleFieldDone (projectionCount outputCount : ℕ) :
    InnerCallTupleField projectionCount outputCount :=
  ⟨innerCallTupleFieldCount projectionCount outputCount, Nat.lt_succ_self _⟩

/-- Advance after one successfully parsed field; the terminal position cannot advance. -/
def innerCallTupleFieldNext
    {projectionCount outputCount : ℕ}
    (field : InnerCallTupleField projectionCount outputCount) :
    Option (InnerCallTupleField projectionCount outputCount) :=
  if h : field.val < innerCallTupleFieldCount projectionCount outputCount then
    some ⟨field.val + 1, by omega⟩
  else none

/-- Parser state for the bits of `outerResult`: the field being read, and whether the first bit
of the current two-bit block has been read (and its value). -/
inductive InnerCallTupleScan (projectionCount outputCount : ℕ) where
  | first (field : InnerCallTupleField projectionCount outputCount)
  | afterFalse (field : InnerCallTupleField projectionCount outputCount)
  | afterTrue (field : InnerCallTupleField projectionCount outputCount)
  deriving DecidableEq, Fintype

/-- The tuple field currently being parsed. -/
def InnerCallTupleScan.field
    {projectionCount outputCount : ℕ} :
    InnerCallTupleScan projectionCount outputCount →
      InnerCallTupleField projectionCount outputCount
  | .first field | .afterFalse field | .afterTrue field => field

/-- Feed one bit of `outerResult` to the tuple parser. The block `false, true` ends the current
field; the terminal position accepts no further bits. -/
def innerCallTupleScanStep
    {projectionCount outputCount : ℕ} :
    InnerCallTupleScan projectionCount outputCount → Bool →
      Option (InnerCallTupleScan projectionCount outputCount)
  | .first field, false =>
      if field = innerCallTupleFieldDone projectionCount outputCount then none
      else some (.afterFalse field)
  | .first field, true =>
      if field = innerCallTupleFieldDone projectionCount outputCount then none
      else some (.afterTrue field)
  | .afterFalse field, false => some (.first field)
  | .afterFalse field, true =>
      (innerCallTupleFieldNext field).map InnerCallTupleScan.first
  | .afterTrue _, false => none
  | .afterTrue field, true => some (.first field)

/-- Whether the current field is copied to the output: the fields from the predicate circuit on
form the inner statement. -/
def innerCallTupleShouldCopy
    {projectionCount outputCount : ℕ}
    (scan : InnerCallTupleScan projectionCount outputCount) : Bool :=
  projectionCount + 1 ≤ scan.field.val

/-- The four `pair`-framed fields of the original input
`pair statement (pair outerRand (pair outerIndex (pair innerRand innerIndex)))`; the last word
`innerIndex` is the unframed tail. -/
inductive InnerCallOriginalField where
  | statement
  | outerRand
  | outerIndex
  | innerRand
  deriving DecidableEq

instance : Fintype InnerCallOriginalField where
  elems := {.statement, .outerRand, .outerIndex, .innerRand}
  complete := fun field => by cases field <;> simp

/-- The next framed field of the original input; after `innerRand` comes the tail
`innerIndex`. -/
def innerCallOriginalNext : InnerCallOriginalField → Option InnerCallOriginalField
  | .statement => some .outerRand
  | .outerRand => some .outerIndex
  | .outerIndex => some .innerRand
  | .innerRand => none

/-- Of the framed original-input fields only `innerRand` is copied; together with the tail this
copies `pair innerRand innerIndex`. -/
def innerCallOriginalShouldCopy : InnerCallOriginalField → Bool
  | .statement | .outerRand | .outerIndex => false
  | .innerRand => true

/-- Phases of the input scan: inside the doubled `outerResult` (with the tuple parser state and
the first bit of the current two-bit block), inside a framed field of the original input, or in
its unframed tail. -/
inductive InnerCallScanPhase (projectionCount outputCount : ℕ) where
  | outerFirst (tuple : InnerCallTupleScan projectionCount outputCount)
  | outerAfterFalse (tuple : InnerCallTupleScan projectionCount outputCount)
  | outerAfterTrue (tuple : InnerCallTupleScan projectionCount outputCount)
  | originalFirst (field : InnerCallOriginalField)
  | originalAfterFalse (field : InnerCallOriginalField)
  | originalAfterTrue (field : InnerCallOriginalField)
  | originalTail
  deriving DecidableEq, Fintype

/-- Initial scan phase, at the first input bit. -/
def innerCallScanStart (projectionCount outputCount : ℕ) :
    InnerCallScanPhase projectionCount outputCount :=
  .outerFirst (.first (innerCallTupleFieldStart projectionCount outputCount))

/-- One input-bit transition, together with whether that bit is copied to the work-tape
buffer. -/
def innerCallScanStep
    {projectionCount outputCount : ℕ} :
    InnerCallScanPhase projectionCount outputCount → Bool →
      Option (InnerCallScanPhase projectionCount outputCount × Bool)
  | .outerFirst tuple, false =>
      some (.outerAfterFalse tuple, innerCallTupleShouldCopy tuple)
  | .outerFirst tuple, true =>
      some (.outerAfterTrue tuple, innerCallTupleShouldCopy tuple)
  | .outerAfterFalse tuple, false =>
      (innerCallTupleScanStep tuple false).map fun next =>
        (.outerFirst next, innerCallTupleShouldCopy tuple)
  | .outerAfterFalse (.first field), true =>
      if field = innerCallTupleFieldDone projectionCount outputCount then
        some (.originalFirst .statement, true)
      else none
  | .outerAfterFalse (.afterFalse _), true => none
  | .outerAfterFalse (.afterTrue _), true => none
  | .outerAfterTrue tuple, true =>
      (innerCallTupleScanStep tuple true).map fun next =>
        (.outerFirst next, innerCallTupleShouldCopy tuple)
  | .outerAfterTrue _, false => none
  | .originalFirst field, false =>
      some (.originalAfterFalse field, innerCallOriginalShouldCopy field)
  | .originalFirst field, true =>
      some (.originalAfterTrue field, innerCallOriginalShouldCopy field)
  | .originalAfterFalse field, false =>
      some (.originalFirst field, innerCallOriginalShouldCopy field)
  | .originalAfterFalse field, true =>
      match innerCallOriginalNext field with
      | some next => some (.originalFirst next, innerCallOriginalShouldCopy field)
      | none => some (.originalTail, true)
  | .originalAfterTrue field, true =>
      some (.originalFirst field, innerCallOriginalShouldCopy field)
  | .originalAfterTrue _, false => none
  | .originalTail, _ => some (.originalTail, true)

/-- End of input is accepted exactly in the tail phase, after the `innerRand` field. -/
def innerCallScanAccepts
    {projectionCount outputCount : ℕ} :
    InnerCallScanPhase projectionCount outputCount → Bool
  | .originalTail => true
  | _ => false

/-- Reference semantics of the scan: the buffer extended by the input bits selected for output,
or `none` if the input is rejected. -/
def innerCallScan
    {projectionCount outputCount : ℕ} :
    InnerCallScanPhase projectionCount outputCount → List Bool → List Bool →
      Option (List Bool)
  | phase, [], buffer => if innerCallScanAccepts phase then some buffer else none
  | phase, bit :: rest, buffer =>
      match innerCallScanStep phase bit with
      | none => none
      | some (next, keep) =>
          innerCallScan next rest (if keep then buffer ++ [bit] else buffer)

/-! ### The scan on canonical inputs -/

/-- Bit doubling, the encoding of the left component of a wire pair. -/
def innerCallDouble (bits : List Bool) : List Bool :=
  bits.flatMap fun bit => [bit, bit]

@[simp] theorem innerCallDouble_nil : innerCallDouble [] = [] := rfl

@[simp] theorem innerCallDouble_cons (bit : Bool) (bits : List Bool) :
    innerCallDouble (bit :: bits) = bit :: bit :: innerCallDouble bits := rfl

theorem innerCallDouble_append (left right : List Bool) :
    innerCallDouble (left ++ right) = innerCallDouble left ++ innerCallDouble right := by
  simp [innerCallDouble]

theorem innerCallPair_nil (word : List Bool) :
    wirePair word [] = innerCallDouble word ++ [false, true] := by
  simp [wirePair, innerCallDouble]

/-- Doubling `pair word suffix` gives `word` with every bit repeated four times, the doubled
separator `false, false, true, true`, and the doubled suffix. -/
theorem innerCallDouble_pair (word suffix : List Bool) :
    innerCallDouble (wirePair word suffix) =
      innerCallDouble (innerCallDouble word) ++
        [false, false, true, true] ++ innerCallDouble suffix := by
  simp [wirePair, innerCallDouble, List.append_assoc]

/-- Inside a tuple field, a word whose bits appear four times in the input (doubled once by the
tuple's own pairing and once by the outer pair) is read without changing the field, and is
copied if the field is copied. -/
theorem innerCallScan_outer_word
    {projectionCount outputCount : ℕ}
    {field : InnerCallTupleField projectionCount outputCount}
    (hfield : field ≠ innerCallTupleFieldDone projectionCount outputCount)
    (word rest buffer : List Bool) :
    innerCallScan (.outerFirst (.first field))
        (innerCallDouble (innerCallDouble word) ++ rest) buffer =
      innerCallScan (.outerFirst (.first field)) rest
        (if innerCallTupleShouldCopy (.first field) then
          buffer ++ innerCallDouble (innerCallDouble word)
        else buffer) := by
  induction word generalizing buffer with
  | nil => simp
  | cons bit word ih =>
      have hcopyFalse :
          innerCallTupleShouldCopy (InnerCallTupleScan.afterFalse field) =
            innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
      have hcopyTrue :
          innerCallTupleShouldCopy (InnerCallTupleScan.afterTrue field) =
            innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
      cases bit <;>
        cases hcopy : innerCallTupleShouldCopy
          (InnerCallTupleScan.first field) <;>
        simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep, hfield,
          hcopyFalse, hcopyTrue, hcopy, ih, List.append_assoc]

/-- A complete tuple field `pair word suffix`, doubled by the outer pair, advances the tuple
parser by one field, copying the doubled `pair word []` if the field is copied. -/
theorem innerCallScan_outer_field
    {projectionCount outputCount : ℕ}
    {field next : InnerCallTupleField projectionCount outputCount}
    (hnext : innerCallTupleFieldNext field = some next)
    (word suffix rest buffer : List Bool) :
    innerCallScan (.outerFirst (.first field))
        (innerCallDouble (wirePair word suffix) ++ rest) buffer =
      innerCallScan (.outerFirst (.first next))
        (innerCallDouble suffix ++ rest)
        (if innerCallTupleShouldCopy (.first field) then
          buffer ++ innerCallDouble (wirePair word [])
        else buffer) := by
  have hfield : field ≠ innerCallTupleFieldDone projectionCount outputCount := by
    intro h
    subst field
    simp [innerCallTupleFieldNext, innerCallTupleFieldDone] at hnext
  have hcopyFalse :
      innerCallTupleShouldCopy (InnerCallTupleScan.afterFalse field) =
        innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
  have hcopyTrue :
      innerCallTupleShouldCopy (InnerCallTupleScan.afterTrue field) =
        innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
  rw [innerCallDouble_pair, List.append_assoc, List.append_assoc]
  rw [innerCallScan_outer_word hfield]
  have hcopyFalse :
      innerCallTupleShouldCopy (InnerCallTupleScan.afterFalse field) =
        innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
  cases hcopy : innerCallTupleShouldCopy (InnerCallTupleScan.first field) <;>
    simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep, hfield,
      hcopyFalse, hnext, hcopy, innerCallDouble_pair,
      List.append_assoc]

/-- The tuple-parser field at a numerical position known to lie before or at the terminal slot. -/
def innerCallTupleFieldAt
    {projectionCount outputCount : ℕ} (position : ℕ)
    (hposition : position ≤ innerCallTupleFieldCount projectionCount outputCount) :
    InnerCallTupleField projectionCount outputCount :=
  ⟨position, Nat.lt_succ_iff.mpr hposition⟩

@[simp] theorem innerCallTupleFieldAt_val
    {projectionCount outputCount position : ℕ}
    (hposition : position ≤ innerCallTupleFieldCount projectionCount outputCount) :
    (innerCallTupleFieldAt position hposition : ℕ) = position := rfl

theorem innerCallTupleFieldNext_at
    {projectionCount outputCount position : ℕ}
    (hposition : position < innerCallTupleFieldCount projectionCount outputCount) :
    innerCallTupleFieldNext
        (innerCallTupleFieldAt position (Nat.le_of_lt hposition)) =
      some (innerCallTupleFieldAt (position + 1) (Nat.succ_le_of_lt hposition)) := by
  simp [innerCallTupleFieldNext, innerCallTupleFieldAt, hposition]

theorem innerCallTupleShouldCopy_at_false
    {projectionCount outputCount position : ℕ}
    (hposition : position ≤ innerCallTupleFieldCount projectionCount outputCount)
    (hskip : position < projectionCount + 1) :
    innerCallTupleShouldCopy
        (.first (innerCallTupleFieldAt position hposition)) = false := by
  simp [innerCallTupleShouldCopy, InnerCallTupleScan.field]
  omega

theorem innerCallTupleShouldCopy_at_true
    {projectionCount outputCount position : ℕ}
    (hposition : position ≤ innerCallTupleFieldCount projectionCount outputCount)
    (hcopy : projectionCount + 1 ≤ position) :
    innerCallTupleShouldCopy
        (.first (innerCallTupleFieldAt position hposition)) = true := by
  simp [innerCallTupleShouldCopy, InnerCallTupleScan.field]
  omega

/-- A consecutive family of fields before the predicate is validated without changing the
buffer. -/
theorem innerCallScan_outer_fields_skip :
    ∀ {projectionCount outputCount : ℕ}
      (count : ℕ) (words : Fin count → List Bool) (start : ℕ)
      (hbound : start + count ≤
        innerCallTupleFieldCount projectionCount outputCount)
      (_hskip : start + count ≤ projectionCount + 1)
      (suffix rest buffer : List Bool),
      innerCallScan
          (.outerFirst (.first (innerCallTupleFieldAt
            (projectionCount := projectionCount) (outputCount := outputCount)
            start (by omega))))
          (innerCallDouble (encodeFinWords count words suffix) ++ rest) buffer =
        innerCallScan
          (.outerFirst (.first (innerCallTupleFieldAt
            (projectionCount := projectionCount) (outputCount := outputCount)
            (start + count) hbound)))
          (innerCallDouble suffix ++ rest) buffer := by
  intro projectionCount outputCount count
  induction count with
  | zero =>
      intro words start hbound _hskip suffix rest buffer
      simp [encodeFinWords, innerCallTupleFieldAt]
  | succ count ih =>
      intro words start hbound hskip suffix rest buffer
      have hcurrent : start < innerCallTupleFieldCount projectionCount outputCount := by
        omega
      have hstart : start ≤ innerCallTupleFieldCount projectionCount outputCount := by
        omega
      have hnotCopy : start < projectionCount + 1 := by omega
      rw [show encodeFinWords (count + 1) words suffix =
        wirePair (words 0)
          (encodeFinWords count (fun i => words i.succ) suffix) by rfl]
      rw [innerCallScan_outer_field
        (innerCallTupleFieldNext_at hcurrent)]
      rw [innerCallTupleShouldCopy_at_false hstart hnotCopy]
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, Nat.one_add] using
        ih (fun i => words i.succ) (start + 1) (by omega) (by omega)
          suffix rest buffer

/-- A consecutive family of fields from the predicate on is copied exactly, including each
nested pair separator. -/
theorem innerCallScan_outer_fields_copy :
    ∀ {projectionCount outputCount : ℕ}
      (count : ℕ) (words : Fin count → List Bool) (start : ℕ)
      (hbound : start + count ≤
        innerCallTupleFieldCount projectionCount outputCount)
      (_hcopy : projectionCount + 1 ≤ start)
      (suffix rest buffer : List Bool),
      innerCallScan
          (.outerFirst (.first (innerCallTupleFieldAt
            (projectionCount := projectionCount) (outputCount := outputCount)
            start (by omega))))
          (innerCallDouble (encodeFinWords count words suffix) ++ rest) buffer =
        innerCallScan
          (.outerFirst (.first (innerCallTupleFieldAt
            (projectionCount := projectionCount) (outputCount := outputCount)
            (start + count) hbound)))
          (innerCallDouble suffix ++ rest)
          (buffer ++ innerCallDouble (encodeFinWords count words [])) := by
  intro projectionCount outputCount count
  induction count with
  | zero =>
      intro words start hbound _hcopy suffix rest buffer
      simp [encodeFinWords, innerCallTupleFieldAt]
  | succ count ih =>
      intro words start hbound hcopy suffix rest buffer
      have hcurrent : start < innerCallTupleFieldCount projectionCount outputCount := by
        omega
      have hstart : start ≤ innerCallTupleFieldCount projectionCount outputCount := by
        omega
      rw [show encodeFinWords (count + 1) words suffix =
        wirePair (words 0)
          (encodeFinWords count (fun i => words i.succ) suffix) by rfl]
      rw [innerCallScan_outer_field
        (innerCallTupleFieldNext_at hcurrent)]
      rw [innerCallTupleShouldCopy_at_true hstart hcopy]
      simpa only [Bool.true_eq, ↓reduceIte, Nat.add_assoc, Nat.one_add,
        encodeFinWords, innerCallDouble_pair, innerCallDouble_nil,
        List.append_nil, List.append_assoc] using
        ih (fun i => words i.succ) (start + 1) (by omega) (by omega)
          suffix rest (buffer ++ innerCallDouble (wirePair (words 0) []))

/-- The tuple encoding is its main/projection-query prefix followed by the exact inner statement. -/
theorem encodePrimeFieldGeneratedTupleWords_split
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    encodePrimeFieldGeneratedTupleWords tuple =
      encodeFinWords (projectionCount + 1)
        (Fin.cases tuple.mainQuery tuple.projectionQuery)
        (encodePrimeFieldInnerStatementWords tuple) := by
  rfl

/-- The inner statement is its predicate/project prefix followed by the output-word family. -/
theorem encodePrimeFieldInnerStatementWords_split
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) :
    encodePrimeFieldInnerStatementWords tuple =
      encodeFinWords (projectionCount + 1)
        (Fin.cases tuple.predicateWord tuple.projectWord)
        (encodeFinWords outputCount tuple.outputWord []) := by
  rfl

/-- On `pair (encodePrimeFieldGeneratedTupleWords tuple) original`, the scan reads the whole
outer result and appends `pair (encodePrimeFieldInnerStatementWords tuple) []` to the buffer. -/
theorem innerCallScan_outer_valid
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount)
    (original buffer : List Bool) :
    innerCallScan (innerCallScanStart projectionCount outputCount)
        (wirePair (encodePrimeFieldGeneratedTupleWords tuple) original) buffer =
      innerCallScan (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst .statement) original
        (buffer ++ wirePair (encodePrimeFieldInnerStatementWords tuple) []) := by
  have hstart : innerCallScanStart projectionCount outputCount =
      .outerFirst (.first (innerCallTupleFieldAt
        (projectionCount := projectionCount) (outputCount := outputCount)
        0 (by simp [innerCallTupleFieldCount]))) := by
    rfl
  have hskipBound : 0 + (projectionCount + 1) ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have hcopyBound : projectionCount + 1 + (projectionCount + 1) ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have houtputBound : 2 * projectionCount + 2 + outputCount ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have hmidBound : 2 * projectionCount + 2 ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  rw [hstart]
  rw [show wirePair (encodePrimeFieldGeneratedTupleWords tuple) original =
    innerCallDouble (encodePrimeFieldGeneratedTupleWords tuple) ++
      [false, true] ++ original by rfl]
  rw [List.append_assoc]
  rw [encodePrimeFieldGeneratedTupleWords_split]
  rw [innerCallScan_outer_fields_skip
    (projectionCount + 1) (Fin.cases tuple.mainQuery tuple.projectionQuery) 0
    hskipBound (by omega)]
  simp only [Nat.zero_add]
  rw [encodePrimeFieldInnerStatementWords_split]
  rw [innerCallScan_outer_fields_copy
    (projectionCount + 1) (Fin.cases tuple.predicateWord tuple.projectWord)
    (projectionCount + 1) hcopyBound (by omega)]
  have hmidField : innerCallTupleFieldAt
      (projectionCount := projectionCount) (outputCount := outputCount)
      (projectionCount + 1 + (projectionCount + 1)) hcopyBound =
    innerCallTupleFieldAt (2 * projectionCount + 2) hmidBound := by
    apply Fin.ext
    simp only [innerCallTupleFieldAt_val]
    omega
  rw [hmidField]
  rw [innerCallScan_outer_fields_copy outputCount tuple.outputWord
    (2 * projectionCount + 2) houtputBound (by omega)]
  have hdonePosition : 2 * projectionCount + 2 + outputCount =
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have hcopyFieldCount : projectionCount <
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have hinnerConcat :
      innerCallDouble
          (encodeFinWords (projectionCount + 1)
            (Fin.cases tuple.predicateWord tuple.projectWord)
            (encodeFinWords outputCount tuple.outputWord [])) =
        innerCallDouble
            (encodeFinWords (projectionCount + 1)
              (Fin.cases tuple.predicateWord tuple.projectWord) []) ++
          innerCallDouble (encodeFinWords outputCount tuple.outputWord []) := by
    rw [← innerCallDouble_append, encodeFinWords_append]
    rfl
  simp [innerCallScan, innerCallScanStep, innerCallTupleFieldAt,
    innerCallTupleFieldDone, innerCallTupleShouldCopy, InnerCallTupleScan.field,
    hdonePosition, hcopyFieldCount, innerCallPair_nil,
    List.append_assoc]
  rw [hinnerConcat]
  simp [List.append_assoc]

/-- The phase following one complete original-input field. -/
def innerCallOriginalAfter
    {projectionCount outputCount : ℕ} (field : InnerCallOriginalField) :
    InnerCallScanPhase projectionCount outputCount :=
  match innerCallOriginalNext field with
  | some next => .originalFirst next
  | none => .originalTail

/-- A doubled original-input word is read without changing the field, and is copied if the field
is copied. -/
theorem innerCallScan_original_word
    {projectionCount outputCount : ℕ}
    (field : InnerCallOriginalField) (word rest buffer : List Bool) :
    innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst field) (innerCallDouble word ++ rest) buffer =
      innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst field) rest
        (if innerCallOriginalShouldCopy field then
          buffer ++ innerCallDouble word
        else buffer) := by
  induction word generalizing buffer with
  | nil => simp
  | cons bit word ih =>
      cases bit <;>
        cases hcopy : innerCallOriginalShouldCopy field <;>
        simp [innerCallScan, innerCallScanStep, hcopy, ih,
          List.append_assoc]

/-- One complete original-input field advances to the next field, copying the framed word if
the field is copied. -/
theorem innerCallScan_original_field
    {projectionCount outputCount : ℕ}
    (field : InnerCallOriginalField) (word suffix buffer : List Bool) :
    innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst field) (wirePair word suffix) buffer =
      innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (innerCallOriginalAfter
          (projectionCount := projectionCount) (outputCount := outputCount) field) suffix
        (if innerCallOriginalShouldCopy field then
          buffer ++ wirePair word []
        else buffer) := by
  rw [show wirePair word suffix =
    innerCallDouble word ++ [false, true] ++ suffix by rfl]
  rw [List.append_assoc]
  rw [innerCallScan_original_word]
  cases field <;>
    simp [innerCallScan, innerCallScanStep, innerCallOriginalAfter,
      innerCallOriginalNext, innerCallOriginalShouldCopy, wirePair,
      innerCallDouble, List.append_assoc]

/-- In the unframed tail every remaining input bit (the bits of `innerIndex`) is copied. -/
theorem innerCallScan_original_tail
    {projectionCount outputCount : ℕ} (tail buffer : List Bool) :
    innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        .originalTail tail buffer = some (buffer ++ tail) := by
  induction tail generalizing buffer with
  | nil => simp [innerCallScan, innerCallScanAccepts]
  | cons bit tail ih =>
      simp [innerCallScan, innerCallScanStep, ih,
        List.append_assoc]

/-- The canonical five-word original input contributes exactly `pair innerRand innerIndex`. -/
theorem innerCallScan_original_valid
    {projectionCount outputCount : ℕ}
    (input : PackedModularGenerateInput) (buffer : List Bool) :
    innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst .statement) (encodeModularGenerateInput input) buffer =
      some (buffer ++ wirePair input.innerRand input.innerIndex) := by
  simp only [encodeModularGenerateInput]
  rw [innerCallScan_original_field .statement]
  simp only [innerCallOriginalAfter, innerCallOriginalNext,
    innerCallOriginalShouldCopy, Bool.false_eq_true, ↓reduceIte]
  rw [innerCallScan_original_field .outerRand]
  simp only [innerCallOriginalAfter, innerCallOriginalNext,
    innerCallOriginalShouldCopy, Bool.false_eq_true, ↓reduceIte]
  rw [innerCallScan_original_field .outerIndex]
  simp only [innerCallOriginalAfter, innerCallOriginalNext,
    innerCallOriginalShouldCopy, Bool.false_eq_true, ↓reduceIte]
  rw [innerCallScan_original_field .innerRand]
  simp only [innerCallOriginalAfter, innerCallOriginalNext,
    innerCallOriginalShouldCopy, ↓reduceIte]
  rw [innerCallScan_original_tail]
  simp [wirePair, List.append_assoc]

/-- On canonically encoded data the scan produces the inner decoder input
`encodeDecoderGenerateInput (encodePrimeFieldInnerStatementWords tuple) innerRand innerIndex`. -/
theorem innerCallScan_valid
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount)
    (input : PackedModularGenerateInput) :
    innerCallScan (innerCallScanStart projectionCount outputCount)
        (wirePair (encodePrimeFieldGeneratedTupleWords tuple)
          (encodeModularGenerateInput input)) [] =
      some (encodeDecoderGenerateInput
        (encodePrimeFieldInnerStatementWords tuple) input.innerRand input.innerIndex) := by
  rw [innerCallScan_outer_valid]
  rw [innerCallScan_original_valid]
  simp [encodeDecoderGenerateInput, wirePair]

/-! ### Total parser/decoder agreement -/

/-- The original-input phases implement one native frame-decoding step on every bitstring,
not only on canonical inputs. -/
theorem innerCallScan_original_eq_unpair
    {projectionCount outputCount : ℕ}
    (field : InnerCallOriginalField) (bits buffer : List Bool) :
    innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst field) bits buffer =
      match decodeWirePair? bits with
      | none => none
      | some (word, suffix) =>
          innerCallScan
            (innerCallOriginalAfter
              (projectionCount := projectionCount) (outputCount := outputCount) field)
            suffix
            (if innerCallOriginalShouldCopy field then
              buffer ++ wirePair word []
            else buffer) := by
  induction hlength : bits.length using Nat.strong_induction_on generalizing bits buffer with
  | ind length ih =>
      cases bits with
      | nil =>
          cases field <;> simp [innerCallScan, innerCallScanAccepts]
      | cons first tail =>
          cases tail with
          | nil =>
              cases field <;> cases first <;>
                simp [innerCallScan, innerCallScanStep, innerCallScanAccepts]
          | cons second rest =>
              have hrest : rest.length < length := by
                rw [← hlength]
                simp
              cases first <;> cases second
              · cases hcopy : innerCallOriginalShouldCopy field
                · have hrec := ih rest.length hrest rest buffer rfl
                  simp [innerCallScan, innerCallScanStep, decodeWirePair_step, hcopy]
                    at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;> simp
                · have hrec := ih rest.length hrest rest
                    (buffer ++ [false, false]) rfl
                  simp [innerCallScan, innerCallScanStep, decodeWirePair_step, hcopy]
                    at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;>
                    simp [wirePair_step]
              · cases field <;>
                  simp [innerCallScan, innerCallScanStep,
                    innerCallOriginalAfter, innerCallOriginalNext,
                    innerCallOriginalShouldCopy, decodeWirePair_step, wirePair]
              · cases field <;>
                  simp [innerCallScan, innerCallScanStep,
                    innerCallOriginalShouldCopy, decodeWirePair_step]
              · cases hcopy : innerCallOriginalShouldCopy field
                · have hrec := ih rest.length hrest rest buffer rfl
                  simp [innerCallScan, innerCallScanStep, decodeWirePair_step, hcopy]
                    at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;> simp
                · have hrec := ih rest.length hrest rest
                    (buffer ++ [true, true]) rfl
                  simp [innerCallScan, innerCallScanStep, decodeWirePair_step, hcopy]
                    at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;>
                    simp [wirePair_step]

/-- The original-input phases agree with the decoder `decodeModularGenerateInput` on every
input. -/
theorem innerCallScan_original_eq_decode
    {projectionCount outputCount : ℕ} (bits buffer : List Bool) :
    innerCallScan
        (projectionCount := projectionCount) (outputCount := outputCount)
        (.originalFirst .statement) bits buffer =
      match decodeModularGenerateInput bits with
      | none => none
      | some input =>
          some (buffer ++ wirePair input.innerRand input.innerIndex) := by
  rw [innerCallScan_original_eq_unpair .statement]
  cases hstatement : decodeWirePair? bits with
  | none => simp [decodeModularGenerateInput, hstatement]
  | some statementDecoded =>
      obtain ⟨statement, rest₁⟩ := statementDecoded
      simp only [innerCallOriginalAfter, innerCallOriginalNext,
        innerCallOriginalShouldCopy, Bool.false_eq_true, ↓reduceIte]
      rw [innerCallScan_original_eq_unpair .outerRand]
      cases houterRand : decodeWirePair? rest₁ with
      | none => simp [decodeModularGenerateInput, hstatement, houterRand]
      | some outerRandDecoded =>
          obtain ⟨outerRand, rest₂⟩ := outerRandDecoded
          simp only [innerCallOriginalAfter, innerCallOriginalNext,
            innerCallOriginalShouldCopy, Bool.false_eq_true, ↓reduceIte]
          rw [innerCallScan_original_eq_unpair .outerIndex]
          cases houterIndex : decodeWirePair? rest₂ with
          | none =>
              simp [decodeModularGenerateInput, hstatement, houterRand, houterIndex]
          | some outerIndexDecoded =>
              obtain ⟨outerIndex, rest₃⟩ := outerIndexDecoded
              simp only [innerCallOriginalAfter, innerCallOriginalNext,
                innerCallOriginalShouldCopy, Bool.false_eq_true, ↓reduceIte]
              rw [innerCallScan_original_eq_unpair .innerRand]
              cases hinnerRand : decodeWirePair? rest₃ with
              | none =>
                  simp [decodeModularGenerateInput, hstatement, houterRand, houterIndex,
                    hinnerRand]
              | some innerRandDecoded =>
                  obtain ⟨innerRand, innerIndex⟩ := innerRandDecoded
                  simp only [innerCallOriginalAfter, innerCallOriginalNext,
                    innerCallOriginalShouldCopy, ↓reduceIte]
                  rw [innerCallScan_original_tail]
                  simp [decodeModularGenerateInput, hstatement, houterRand, houterIndex,
                    hinnerRand, wirePair, List.append_assoc]

/-- The scan expressed directly on the bits of `outerResult` (with the outer pair undone):
it runs the tuple parser, copying each selected bit twice. When the bits of `outerResult` run out
at the terminal position, it appends the separator `false, true` and continues with the
original-input scan on `original`; at any other position it rejects. -/
def innerCallTupleRun
    {projectionCount outputCount : ℕ} :
    InnerCallTupleScan projectionCount outputCount →
      List Bool → List Bool → List Bool → Option (List Bool)
  | scan, [], original, buffer =>
      if scan = .first (innerCallTupleFieldDone projectionCount outputCount) then
        innerCallScan
          (projectionCount := projectionCount) (outputCount := outputCount)
          (.originalFirst .statement) original (buffer ++ [false, true])
      else none
  | scan, bit :: rest, original, buffer =>
      match innerCallTupleScanStep scan bit with
      | none => none
      | some next =>
          innerCallTupleRun next rest original
            (if innerCallTupleShouldCopy scan then buffer ++ [bit, bit] else buffer)

/-- Two equal input bits implement one tuple-parser transition on one bit of
`outerResult`. -/
theorem innerCallScan_outer_virtual_step
    {projectionCount outputCount : ℕ}
    (scan : InnerCallTupleScan projectionCount outputCount)
    (bit : Bool) (rest buffer : List Bool) :
    innerCallScan (.outerFirst scan) (bit :: bit :: rest) buffer =
      match innerCallTupleScanStep scan bit with
      | none => none
      | some next =>
          innerCallScan (.outerFirst next) rest
            (if innerCallTupleShouldCopy scan then
              buffer ++ [bit, bit]
            else buffer) := by
  cases bit with
  | false =>
      cases scan with
      | first field =>
          by_cases hfield : field =
              innerCallTupleFieldDone projectionCount outputCount <;>
            cases hcopy : innerCallTupleShouldCopy (InnerCallTupleScan.first field) <;>
            simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep,
              hfield, hcopy, List.append_assoc]
      | afterFalse field =>
          cases hcopy : innerCallTupleShouldCopy (InnerCallTupleScan.afterFalse field) <;>
            simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep,
              hcopy, List.append_assoc]
      | afterTrue field =>
          simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep]
  | true =>
      cases scan with
      | first field =>
          by_cases hfield : field =
              innerCallTupleFieldDone projectionCount outputCount <;>
            cases hcopy : innerCallTupleShouldCopy (InnerCallTupleScan.first field) <;>
            simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep,
              hfield, hcopy, List.append_assoc]
      | afterFalse field =>
          cases hnext : innerCallTupleFieldNext field <;>
            cases hcopy : innerCallTupleShouldCopy (InnerCallTupleScan.afterFalse field) <;>
            simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep,
              hnext, hcopy, List.append_assoc]
      | afterTrue field =>
          cases hcopy : innerCallTupleShouldCopy (InnerCallTupleScan.afterTrue field) <;>
            simp [innerCallScan, innerCallScanStep, innerCallTupleScanStep,
              hcopy, List.append_assoc]

/-- The separator `false, true` of the outer pair is accepted exactly at the terminal tuple
position. -/
theorem innerCallScan_outer_separator
    {projectionCount outputCount : ℕ}
    (scan : InnerCallTupleScan projectionCount outputCount)
    (original buffer : List Bool) :
    innerCallScan (.outerFirst scan) (false :: true :: original) buffer =
      innerCallTupleRun scan [] original buffer := by
  cases scan with
  | first field =>
      by_cases hfield : field = innerCallTupleFieldDone projectionCount outputCount
      · subst field
        have hcopy : innerCallTupleShouldCopy
            (InnerCallTupleScan.first
              (innerCallTupleFieldDone projectionCount outputCount)) = true := by
          simp [innerCallTupleShouldCopy, InnerCallTupleScan.field,
            innerCallTupleFieldDone, innerCallTupleFieldCount]
          omega
        simp [innerCallScan, innerCallScanStep, innerCallTupleRun, hcopy,
          List.append_assoc]
      · simp [innerCallScan, innerCallScanStep, innerCallTupleRun, hfield]
  | afterFalse field =>
      simp [innerCallScan, innerCallScanStep, innerCallTupleRun]
  | afterTrue field =>
      simp [innerCallScan, innerCallScanStep, innerCallTupleRun]

/-- On a canonical outer pair, the scan equals `innerCallTupleRun` on the bits of
`outerResult`. -/
theorem innerCallScan_outer_pair
    {projectionCount outputCount : ℕ}
    (scan : InnerCallTupleScan projectionCount outputCount)
    (bits original buffer : List Bool) :
    innerCallScan (.outerFirst scan) (wirePair bits original) buffer =
      innerCallTupleRun scan bits original buffer := by
  induction bits generalizing scan buffer with
  | nil =>
      simpa [wirePair] using
        innerCallScan_outer_separator scan original buffer
  | cons bit bits ih =>
      rw [wirePair_step]
      rw [innerCallScan_outer_virtual_step]
      unfold innerCallTupleRun
      cases hstep : innerCallTupleScanStep scan bit with
      | none => simp
      | some next =>
          simp only
          exact ih next
            (if innerCallTupleShouldCopy scan then buffer ++ [bit, bit] else buffer)

/-- The outer phases of the scan agree with the outer frame decoder on every
bitstring. -/
theorem innerCallScan_outer_eq_unpair
    {projectionCount outputCount : ℕ}
    (scan : InnerCallTupleScan projectionCount outputCount)
    (bits buffer : List Bool) :
    innerCallScan (.outerFirst scan) bits buffer =
      match decodeWirePair? bits with
      | none => none
      | some (outerResult, original) =>
          innerCallTupleRun scan outerResult original buffer := by
  induction hlength : bits.length using Nat.strong_induction_on
      generalizing bits scan buffer with
  | ind length ih =>
      cases bits with
      | nil =>
          cases scan <;>
            simp [innerCallScan, innerCallScanAccepts]
      | cons first tail =>
          cases tail with
          | nil =>
              cases first <;> cases scan <;>
                simp [innerCallScan, innerCallScanStep, innerCallScanAccepts]
          | cons second rest =>
              have hrest : rest.length < length := by
                rw [← hlength]
                simp
              cases first <;> cases second
              · rw [innerCallScan_outer_virtual_step]
                cases hstep : innerCallTupleScanStep scan false with
                | none =>
                    cases hpair : decodeWirePair? rest <;>
                      simp [decodeWirePair_step, hpair, innerCallTupleRun, hstep]
                | some next =>
                    let nextBuffer := if innerCallTupleShouldCopy scan then
                      buffer ++ [false, false]
                    else buffer
                    have hrec := ih rest.length hrest next rest nextBuffer rfl
                    cases hpair : decodeWirePair? rest <;>
                      simp [decodeWirePair_step, hstep, hpair, innerCallTupleRun,
                        nextBuffer] at hrec ⊢ <;>
                      exact hrec
              · rw [innerCallScan_outer_separator]
                simp [decodeWirePair_step]
              · cases scan <;>
                  simp [innerCallScan, innerCallScanStep, decodeWirePair_step]
              · rw [innerCallScan_outer_virtual_step]
                cases hstep : innerCallTupleScanStep scan true with
                | none =>
                    cases hpair : decodeWirePair? rest <;>
                      simp [decodeWirePair_step, hpair, innerCallTupleRun, hstep]
                | some next =>
                    let nextBuffer := if innerCallTupleShouldCopy scan then
                      buffer ++ [true, true]
                    else buffer
                    have hrec := ih rest.length hrest next rest nextBuffer rfl
                    cases hpair : decodeWirePair? rest <;>
                      simp [decodeWirePair_step, hstep, hpair, innerCallTupleRun,
                        nextBuffer] at hrec ⊢ <;>
                      exact hrec

/-- At every nonterminal tuple position, `innerCallTupleRun` implements one nested frame decoder. -/
theorem innerCallTupleRun_eq_unpair
    {projectionCount outputCount : ℕ}
    {field next : InnerCallTupleField projectionCount outputCount}
    (hnext : innerCallTupleFieldNext field = some next)
    (bits original buffer : List Bool) :
    innerCallTupleRun (.first field) bits original buffer =
      match decodeWirePair? bits with
      | none => none
      | some (word, suffix) =>
          innerCallTupleRun (.first next) suffix original
            (if innerCallTupleShouldCopy (.first field) then
              buffer ++ innerCallDouble (wirePair word [])
            else buffer) := by
  have hfield : field ≠ innerCallTupleFieldDone projectionCount outputCount := by
    intro h
    subst field
    simp [innerCallTupleFieldNext, innerCallTupleFieldDone] at hnext
  have hcopyFalse :
      innerCallTupleShouldCopy (InnerCallTupleScan.afterFalse field) =
        innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
  have hcopyTrue :
      innerCallTupleShouldCopy (InnerCallTupleScan.afterTrue field) =
        innerCallTupleShouldCopy (InnerCallTupleScan.first field) := rfl
  induction hlength : bits.length using Nat.strong_induction_on generalizing bits buffer with
  | ind length ih =>
      cases bits with
      | nil => simp [innerCallTupleRun, hfield]
      | cons first tail =>
          cases tail with
          | nil =>
              cases first <;>
                simp [innerCallTupleRun, innerCallTupleScanStep, hfield]
          | cons second rest =>
              have hrest : rest.length < length := by
                rw [← hlength]
                simp
              cases first <;> cases second
              · cases hcopy : innerCallTupleShouldCopy
                    (InnerCallTupleScan.first field)
                · have hrec := ih rest.length hrest rest buffer rfl
                  simp [innerCallTupleRun, innerCallTupleScanStep, decodeWirePair_step,
                    hfield, hcopyFalse, hcopy] at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;> simp

                · have hrec := ih rest.length hrest rest
                    (buffer ++ [false, false, false, false]) rfl
                  simp [innerCallTupleRun, innerCallTupleScanStep, decodeWirePair_step,
                    hfield, hcopyFalse, hcopy] at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;>
                    simp [wirePair_step, innerCallDouble]

              · cases hcopy : innerCallTupleShouldCopy
                    (InnerCallTupleScan.first field) <;>
                  simp [innerCallTupleRun, innerCallTupleScanStep, decodeWirePair_step,
                    hfield, hcopyFalse, hnext, hcopy,
                    innerCallDouble, wirePair,
                    List.append_assoc]
              · simp [innerCallTupleRun, innerCallTupleScanStep, decodeWirePair_step,
                  hfield]
              · cases hcopy : innerCallTupleShouldCopy
                    (InnerCallTupleScan.first field)
                · have hrec := ih rest.length hrest rest buffer rfl
                  simp [innerCallTupleRun, innerCallTupleScanStep, decodeWirePair_step,
                    hfield, hcopyTrue, hcopy] at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest <;> simp
                · have hrec := ih rest.length hrest rest
                    (buffer ++ [true, true, true, true]) rfl
                  simp [innerCallTupleRun, innerCallTupleScanStep, decodeWirePair_step,
                    hfield, hcopyTrue, hcopy] at hrec ⊢
                  rw [hrec]
                  cases hpair : decodeWirePair? rest with
                  | none => simp
                  | some decoded =>
                      simp [wirePair_step, innerCallDouble]

/-- A decoded family of fields before the predicate advances `innerCallTupleRun` without
changing its buffer, on every input. -/
theorem innerCallTupleRun_fields_skip :
    ∀ {projectionCount outputCount : ℕ}
      (count start : ℕ)
      (hbound : start + count ≤
        innerCallTupleFieldCount projectionCount outputCount)
      (_hskip : start + count ≤ projectionCount + 1)
      (bits original buffer : List Bool),
      innerCallTupleRun
          (.first (innerCallTupleFieldAt
            (projectionCount := projectionCount) (outputCount := outputCount)
            start (by omega)))
          bits original buffer =
        match decodeFinWords count bits with
        | none => none
        | some (_, suffix) =>
            innerCallTupleRun
              (.first (innerCallTupleFieldAt
                (projectionCount := projectionCount) (outputCount := outputCount)
                (start + count) hbound))
              suffix original buffer := by
  intro projectionCount outputCount count
  induction count with
  | zero =>
      intro start hbound _hskip bits original buffer
      simp [decodeFinWords, innerCallTupleFieldAt]
  | succ count ih =>
      intro start hbound hskip bits original buffer
      have hcurrent : start < innerCallTupleFieldCount projectionCount outputCount := by
        omega
      have hstart : start ≤ innerCallTupleFieldCount projectionCount outputCount := by
        omega
      have hnotCopy : start < projectionCount + 1 := by omega
      rw [innerCallTupleRun_eq_unpair (innerCallTupleFieldNext_at hcurrent)]
      rw [innerCallTupleShouldCopy_at_false hstart hnotCopy]
      cases hpair : decodeWirePair? bits with
      | none => simp [decodeFinWords, hpair]
      | some decoded =>
          obtain ⟨word, rest⟩ := decoded
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih (start + 1) (by omega) (by omega) rest original buffer]
          cases htail : decodeFinWords count rest with
          | none => simp [decodeFinWords, hpair, htail]
          | some decoded =>
              have hindex : start + 1 + count = start + (count + 1) := by omega
              simp only [decodeFinWords, hpair, htail]
              simp only [hindex]

/-- A decoded family of fields from the predicate on is copied exactly into the buffer of
`innerCallTupleRun`, on every input. -/
theorem innerCallTupleRun_fields_copy :
    ∀ {projectionCount outputCount : ℕ}
      (count start : ℕ)
      (hbound : start + count ≤
        innerCallTupleFieldCount projectionCount outputCount)
      (_hcopy : projectionCount + 1 ≤ start)
      (bits original buffer : List Bool),
      innerCallTupleRun
          (.first (innerCallTupleFieldAt
            (projectionCount := projectionCount) (outputCount := outputCount)
            start (by omega)))
          bits original buffer =
        match decodeFinWords count bits with
        | none => none
        | some (words, suffix) =>
            innerCallTupleRun
              (.first (innerCallTupleFieldAt
                (projectionCount := projectionCount) (outputCount := outputCount)
                (start + count) hbound))
              suffix original
              (buffer ++ innerCallDouble (encodeFinWords count words [])) := by
  intro projectionCount outputCount count
  induction count with
  | zero =>
      intro start hbound _hcopy bits original buffer
      simp [decodeFinWords, encodeFinWords, innerCallTupleFieldAt]
  | succ count ih =>
      intro start hbound hcopy bits original buffer
      have hcurrent : start < innerCallTupleFieldCount projectionCount outputCount := by
        omega
      have hstart : start ≤ innerCallTupleFieldCount projectionCount outputCount := by
        omega
      rw [innerCallTupleRun_eq_unpair (innerCallTupleFieldNext_at hcurrent)]
      rw [innerCallTupleShouldCopy_at_true hstart hcopy]
      cases hpair : decodeWirePair? bits with
      | none => simp [decodeFinWords, hpair]
      | some decoded =>
          obtain ⟨word, rest⟩ := decoded
          simp only [↓reduceIte]
          rw [ih (start + 1) (by omega) (by omega) rest original
            (buffer ++ innerCallDouble (wirePair word []))]
          cases htail : decodeFinWords count rest with
          | none => simp [decodeFinWords, hpair, htail]
          | some decodedTail =>
              obtain ⟨words, suffix⟩ := decodedTail
              simp only [decodeFinWords, hpair, htail]
              rw [show encodeFinWords (count + 1) (Fin.cases word words) [] =
                wirePair word (encodeFinWords count words []) by rfl]
              simp only [innerCallDouble_pair, innerCallDouble_nil, List.append_nil,
                List.append_assoc]
              congr 1
              congr 1
              apply Fin.ext
              simp only [innerCallTupleFieldAt_val]
              omega

/-- `innerCallTupleRun` agrees with the tuple decoder `decodePrimeFieldGeneratedTupleWords`,
including rejection of malformed fields and of a nonempty suffix after the tuple. -/
theorem innerCallTupleRun_eq_decode
    (projectionCount outputCount : ℕ) (bits original buffer : List Bool) :
    innerCallTupleRun
        (.first (innerCallTupleFieldStart projectionCount outputCount))
        bits original buffer =
      match decodePrimeFieldGeneratedTupleWords projectionCount outputCount bits with
      | some (tuple, []) =>
          innerCallScan
            (projectionCount := projectionCount) (outputCount := outputCount)
            (.originalFirst .statement) original
            (buffer ++ wirePair (encodePrimeFieldInnerStatementWords tuple) [])
      | _ => none := by
  have hskipBound : 0 + (projectionCount + 1) ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have hcopyBound : projectionCount + 1 + (projectionCount + 1) ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have hmidBound : 2 * projectionCount + 2 ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  have houtputBound : 2 * projectionCount + 2 + outputCount ≤
      innerCallTupleFieldCount projectionCount outputCount := by
    unfold innerCallTupleFieldCount
    omega
  change innerCallTupleRun
      (.first (innerCallTupleFieldAt
        (projectionCount := projectionCount) (outputCount := outputCount)
        0 (by omega))) bits original buffer = _
  rw [innerCallTupleRun_fields_skip (projectionCount + 1) 0 hskipBound (by omega)]
  cases hmain : decodeWirePair? bits with
  | none => simp [decodeFinWords, decodePrimeFieldGeneratedTupleWords, hmain]
  | some mainDecoded =>
      obtain ⟨mainQuery, rest₁⟩ := mainDecoded
      cases hprojection : decodeFinWords projectionCount rest₁ with
      | none =>
          simp [decodeFinWords, decodePrimeFieldGeneratedTupleWords, hmain, hprojection]
      | some projectionDecoded =>
          obtain ⟨projectionQuery, rest₂⟩ := projectionDecoded
          simp only [decodeFinWords, hmain, hprojection, Nat.zero_add]
          rw [innerCallTupleRun_fields_copy (projectionCount + 1)
            (projectionCount + 1) hcopyBound (by omega)]
          cases hpredicate : decodeWirePair? rest₂ with
          | none =>
              simp [decodeFinWords, decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                hpredicate]
          | some predicateDecoded =>
              obtain ⟨predicateWord, rest₃⟩ := predicateDecoded
              cases hproject : decodeFinWords projectionCount rest₃ with
              | none =>
                  simp [decodeFinWords, decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                    hpredicate, hproject]
              | some projectDecoded =>
                  obtain ⟨projectWord, rest₄⟩ := projectDecoded
                  simp only [decodeFinWords, 
                    hpredicate, hproject]
                  have hmidField : innerCallTupleFieldAt
                      (projectionCount := projectionCount) (outputCount := outputCount)
                      (projectionCount + 1 + (projectionCount + 1)) hcopyBound =
                    innerCallTupleFieldAt (2 * projectionCount + 2) hmidBound := by
                    apply Fin.ext
                    simp only [innerCallTupleFieldAt_val]
                    omega
                  rw [hmidField]
                  rw [innerCallTupleRun_fields_copy outputCount
                    (2 * projectionCount + 2) houtputBound (by omega)]
                  cases houtput : decodeFinWords outputCount rest₄ with
                  | none =>
                      simp [decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                        hpredicate, hproject, houtput]
                  | some outputDecoded =>
                      obtain ⟨outputWord, tail⟩ := outputDecoded
                      simp only
                      have hdonePosition : 2 * projectionCount + 2 + outputCount =
                          innerCallTupleFieldCount projectionCount outputCount := by
                        unfold innerCallTupleFieldCount
                        omega
                      have hdoneField : innerCallTupleFieldAt
                          (projectionCount := projectionCount) (outputCount := outputCount)
                          (2 * projectionCount + 2 + outputCount) houtputBound =
                        innerCallTupleFieldDone projectionCount outputCount := by
                        apply Fin.ext
                        simp only [innerCallTupleFieldAt_val, innerCallTupleFieldDone]
                        exact hdonePosition
                      rw [hdoneField]
                      cases tail with
                      | nil =>
                          have hinnerConcat :
                              innerCallDouble
                                  (encodeFinWords (projectionCount + 1)
                                    (Fin.cases predicateWord projectWord)
                                    (encodeFinWords outputCount outputWord [])) =
                                innerCallDouble
                                    (encodeFinWords (projectionCount + 1)
                                      (Fin.cases predicateWord projectWord) []) ++
                                  innerCallDouble
                                    (encodeFinWords outputCount outputWord []) := by
                            rw [← innerCallDouble_append, encodeFinWords_append]
                            rfl
                          simp [innerCallTupleRun, innerCallTupleFieldDone,
                            decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                            hpredicate, hproject, houtput,
                            encodePrimeFieldInnerStatementWords_split,
                            innerCallPair_nil, List.append_assoc]
                          rw [hinnerConcat]
                          simp [List.append_assoc]
                      | cons bit tail =>
                          cases bit <;>
                            simp [innerCallTupleRun, innerCallTupleScanStep,
                              innerCallTupleFieldDone,
                              decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                              hpredicate, hproject, houtput]

/-- The scan computes `packedModularInnerCallInput` on every input, with both returning the
empty word on malformed input. -/
theorem innerCallScan_eq_packedModularInnerCallInput
    (projectionCount outputCount : ℕ) (bits : List Bool) :
    (innerCallScan (innerCallScanStart projectionCount outputCount) bits []).getD [] =
      packedModularInnerCallInput projectionCount outputCount bits := by
  change (innerCallScan
    (.outerFirst (.first (innerCallTupleFieldStart projectionCount outputCount)))
    bits []).getD [] = _
  rw [innerCallScan_outer_eq_unpair]
  cases houter : decodeWirePair? bits with
  | none => simp [packedModularInnerCallInput, houter]
  | some outerDecoded =>
      obtain ⟨outerResult, original⟩ := outerDecoded
      simp only
      rw [innerCallTupleRun_eq_decode]
      cases htuple : decodePrimeFieldGeneratedTupleWords
          projectionCount outputCount outerResult with
      | none =>
          cases horiginal : decodeModularGenerateInput original <;>
            simp [packedModularInnerCallInput, houter, htuple, horiginal]
      | some tupleDecoded =>
          obtain ⟨tuple, suffix⟩ := tupleDecoded
          cases suffix with
          | nil =>
              simp only [List.nil_append]
              rw [innerCallScan_original_eq_decode]
              cases horiginal : decodeModularGenerateInput original with
              | none =>
                  simp [packedModularInnerCallInput, houter, horiginal]
              | some input =>
                  simp [packedModularInnerCallInput, houter, htuple, horiginal,
                    encodeDecoderGenerateInput, wirePair]
          | cons bit suffix =>
              cases horiginal : decodeModularGenerateInput original with
              | none => simp [packedModularInnerCallInput, houter, horiginal]
              | some input =>
                  unfold packedModularInnerCallInput
                  simp only [houter, horiginal, htuple]
                  rfl

/-- The delayed output selected by a successful scan is no longer than its initial buffer followed
by the scanned input. -/
theorem innerCallScan_result_length
    {projectionCount outputCount : ℕ}
    {phase : InnerCallScanPhase projectionCount outputCount}
    {bits buffer result : List Bool}
    (hscan : innerCallScan phase bits buffer = some result) :
    result.length ≤ buffer.length + bits.length := by
  induction bits generalizing phase buffer with
  | nil =>
      cases haccept : innerCallScanAccepts phase <;>
        simp [innerCallScan, haccept] at hscan
      subst result
      simp
  | cons bit rest ih =>
      cases hnext : innerCallScanStep phase bit with
      | none => simp [innerCallScan, hnext] at hscan
      | some transition =>
          obtain ⟨next, keep⟩ := transition
          have htail : innerCallScan next rest
              (if keep then buffer ++ [bit] else buffer) = some result := by
            simpa [innerCallScan, hnext] using hscan
          have hlength := ih htail
          cases keep <;> simp at hlength ⊢ <;> omega

end

end Encoding
end PCP.DHK
