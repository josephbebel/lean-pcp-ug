import Mathlib.Data.List.Basic

/-!
# Self-delimiting optional Boolean words

This is the record format used by the ordered raw KMS stream. A `00` record
denotes an absent word. A present word starts with `11`, codes each payload
bit as a pair `1b`, and ends with `00`. The decoder returns the unread suffix
and rejects a malformed or incomplete record.
-/

namespace Codes.OptionalWords

/-- Prefix each payload bit with its continuation marker. -/
def encodePayload (word : List Bool) : List Bool :=
  word.flatMap fun bit => [true, bit]

/-- Frame one optional word. -/
def encodeRecord : Option (List Bool) → List Bool
  | none => [false, false]
  | some word => [true, true] ++ encodePayload word ++ [false, false]

/-- Read payload pairs up to the first terminator pair. -/
def decodePayload : List Bool → Option (List Bool × List Bool)
  | false :: false :: rest => some ([], rest)
  | true :: bit :: rest => (decodePayload rest).map fun (word, suffix) =>
      (bit :: word, suffix)
  | _ => none

/-- Read one optional word and leave the suffix untouched. -/
def decodeRecord : List Bool → Option (Option (List Bool) × List Bool)
  | false :: false :: rest => some (none, rest)
  | true :: true :: rest => (decodePayload rest).map fun (word, suffix) =>
      (some word, suffix)
  | _ => none

theorem decodePayload_encodePayload_append (word suffix : List Bool) :
    decodePayload (encodePayload word ++ [false, false] ++ suffix) =
      some (word, suffix) := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    change (decodePayload (encodePayload word ++ [false, false] ++ suffix)).map
      (fun (tail, rest) => (bit :: tail, rest)) = some (bit :: word, suffix)
    rw [ih]
    rfl

theorem decodeRecord_encodeRecord_append (word : Option (List Bool)) (suffix : List Bool) :
    decodeRecord (encodeRecord word ++ suffix) = some (word, suffix) := by
  cases word with
  | none => rfl
  | some word =>
    change (decodePayload (encodePayload word ++ [false, false] ++ suffix)).map
      (fun (tail, rest) => (some tail, rest)) = some (some word, suffix)
    rw [decodePayload_encodePayload_append]
    rfl

/-- A successful payload parse determines exactly the consumed prefix. -/
theorem eq_of_decodePayload_eq_some {bits word suffix : List Bool}
    (h : decodePayload bits = some (word, suffix)) :
    bits = encodePayload word ++ [false, false] ++ suffix := by
  match bits with
  | [] | [_] => simp [decodePayload] at h
  | false :: false :: rest =>
    simp only [decodePayload, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | false :: true :: _ => simp [decodePayload] at h
  | true :: bit :: rest =>
    cases hr : decodePayload rest with
    | none => simp [decodePayload, hr] at h
    | some parsed =>
      obtain ⟨tail, remaining⟩ := parsed
      simp only [decodePayload, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      change true :: bit :: rest = true :: bit :: (encodePayload tail ++ [false, false] ++ remaining)
      rw [eq_of_decodePayload_eq_some hr]

theorem decodeRecord_eq_some_iff {bits suffix : List Bool} {word : Option (List Bool)} :
    decodeRecord bits = some (word, suffix) ↔ bits = encodeRecord word ++ suffix := by
  refine ⟨?_, fun h => h ▸ decodeRecord_encodeRecord_append word suffix⟩
  intro h
  match bits with
  | [] | [_] => simp [decodeRecord] at h
  | false :: false :: rest =>
    simp only [decodeRecord, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | false :: true :: _ | true :: false :: _ => simp [decodeRecord] at h
  | true :: true :: rest =>
    cases hr : decodePayload rest with
    | none => simp [decodeRecord, hr] at h
    | some parsed =>
      obtain ⟨tail, remaining⟩ := parsed
      simp only [decodeRecord, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      change true :: true :: rest = true :: true :: (encodePayload tail ++ [false, false] ++ remaining)
      rw [eq_of_decodePayload_eq_some hr]

/-- A record's encoding cannot be a proper prefix of another record's encoding. -/
theorem encodeRecord_prefix {left right : Option (List Bool)} {suffix : List Bool}
    (h : encodeRecord left ++ suffix = encodeRecord right) :
    left = right ∧ suffix = [] := by
  have he := decodeRecord_encodeRecord_append left suffix
  rw [h] at he
  have hr := decodeRecord_encodeRecord_append right []
  rw [List.append_nil, he] at hr
  simpa using hr

/-- Concatenate the frames of an ordered record stream. -/
def encodeStream (words : List (Option (List Bool))) : List Bool :=
  words.flatMap encodeRecord

/-- Read exactly the requested number of complete records. -/
def decodeStream : ℕ → List Bool → Option (List (Option (List Bool)) × List Bool)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
    let (word, rest) ← decodeRecord bits
    let (words, suffix) ← decodeStream n rest
    pure (word :: words, suffix)

theorem decodeStream_encodeStream_append (words : List (Option (List Bool)))
    (suffix : List Bool) :
    decodeStream words.length (encodeStream words ++ suffix) = some (words, suffix) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    change decodeStream (words.length + 1) ((encodeRecord word ++ encodeStream words) ++ suffix) =
      some (word :: words, suffix)
    rw [List.append_assoc, decodeStream, decodeRecord_encodeRecord_append]
    change (do
      let (tail, rest) ← decodeStream words.length (encodeStream words ++ suffix)
      pure (word :: tail, rest)) = some (word :: words, suffix)
    rw [ih]
    rfl

end Codes.OptionalWords
