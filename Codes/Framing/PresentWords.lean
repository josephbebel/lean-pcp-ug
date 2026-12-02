import Codes.Framing.OptionalWords

/-!
# Removing absent records from a framed stream

The filter makes one pass over the paired markers. On a stream of encoded
records it preserves exactly the frames of the present words, in order.
-/

namespace Codes.OptionalWords

mutual
  /-- Copy payload pairs and return to record filtering at the terminator. -/
  def copyPayload : List Bool → List Bool
    | [] => []
    | false :: false :: rest => [false, false] ++ retainPresent rest
    | false :: _ => [false]
    | true :: [] => [true]
    | true :: false :: rest => [true, false] ++ copyPayload rest
    | true :: true :: rest => [true, true] ++ copyPayload rest

  /-- Keep present frames and skip absent records. -/
  def retainPresent : List Bool → List Bool
    | [] => []
    | false :: false :: rest => retainPresent rest
    | false :: _ => []
    | true :: [] => [true]
    | true :: false :: _ => [true]
    | true :: true :: rest => [true, true] ++ copyPayload rest
end

theorem copyPayload_some
    (word : List Bool) :
    copyPayload
        (encodePayload word ++ [false, false]) =
      encodePayload word ++ [false, false] := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
      simp only [encodePayload] at ih
      cases bit <;>
        simp only [encodePayload, List.flatMap_cons, List.cons_append, List.nil_append,
          copyPayload, ih]

theorem copyPayload_some_append
    (word suffix : List Bool) :
    copyPayload
        (encodePayload word ++ [false, false] ++ suffix) =
      encodePayload word ++ [false, false] ++
        retainPresent suffix := by
  induction word generalizing suffix with
  | nil => rfl
  | cons bit word ih =>
      simp only [encodePayload] at ih
      cases bit <;>
        simp only [encodePayload, List.flatMap_cons, List.cons_append, List.nil_append,
          copyPayload]
      · rw [ih]
      · rw [ih]

theorem retainPresent_some_append
    (word suffix : List Bool) :
    retainPresent
        (encodeRecord (some word) ++ suffix) =
      encodeRecord (some word) ++
        retainPresent suffix := by
  change [true, true] ++
      copyPayload
        (encodePayload word ++ [false, false] ++ suffix) = _
  rw [copyPayload_some_append]
  rfl

theorem retainPresent_record_append
    (record : Option (List Bool)) (suffix : List Bool) :
    retainPresent (encodeRecord record ++ suffix) =
      retainPresent (encodeRecord record) ++
        retainPresent suffix := by
  cases record with
  | none => simp [encodeRecord, retainPresent]
  | some word =>
      have hrecord :
          retainPresent (encodeRecord (some word)) =
            encodeRecord (some word) := by
        simpa [retainPresent] using
          (retainPresent_some_append word [])
      rw [retainPresent_some_append, hrecord]

theorem retainPresent_record
    (record : Option (List Bool)) :
    retainPresent (encodeRecord record) =
      Option.elim record [] (fun word => encodeRecord (some word)) := by
  cases record with
  | none => rfl
  | some word =>
      simpa [retainPresent] using retainPresent_some_append word []

theorem retainPresent_encodeStream
    (options : List (Option (List Bool))) :
    retainPresent (encodeStream options) =
      (options.filterMap id).flatMap
        (fun word => encodeRecord (some word)) := by
  induction options with
  | nil => rfl
  | cons record options ih =>
      change retainPresent
          (encodeRecord record ++ encodeStream options) = _
      rw [retainPresent_record_append, ih]
      rw [retainPresent_record]
      cases record <;> simp

end Codes.OptionalWords
