import Codes.Framing.PresentWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Finite-state processing of optional Boolean words

The same parser recognizes record headers, payload bits, and terminators.
It can copy present records in the original framing or convert them to
CSLib Frontier's framed list encoding. Both modes skip absent records.
-/

namespace Codes.OptionalWords

open Turing.MultiTapeTM

/-- State of the parser at one position of a record stream. -/
inductive StreamState where
  | recordStart
  | absentEnd
  | presentStart
  | payloadStart
  | payloadBit
  | payloadEnd
  | rejected
  deriving DecidableEq

instance : Fintype StreamState where
  elems := {.recordStart, .absentEnd, .presentStart, .payloadStart, .payloadBit,
    .payloadEnd, .rejected}
  complete q := by cases q <;> simp

/-- In Frontier mode, a present record discards its header and uses only
one false terminator. Both formats use the same payload pairs. -/
def streamStep (keepOriginalFrame : Bool) : StreamState → Bool → StreamState × List Bool
  | .recordStart, false => (.absentEnd, [])
  | .recordStart, true => (.presentStart, if keepOriginalFrame then [true] else [])
  | .absentEnd, false => (.recordStart, [])
  | .presentStart, true => (.payloadStart, if keepOriginalFrame then [true] else [])
  | .payloadStart, true => (.payloadBit, [true])
  | .payloadStart, false => (.payloadEnd, [false])
  | .payloadBit, bit => (.payloadStart, [bit])
  | .payloadEnd, false => (.recordStart, if keepOriginalFrame then [false] else [])
  | _, _ => (.rejected, [])

/-- Parse a stream by consuming one input bit per step and emitting up
to one bit. An invalid marker discards the rest of the input. -/
def streamTransducer (keepOriginalFrame : Bool) : Transducer Bool StreamState where
  q₀ := .recordStart
  step := streamStep keepOriginalFrame
  final := fun _ => []
  length_step_le q a := by
    cases keepOriginalFrame <;> cases q <;> cases a <;> decide
  length_final_le _ := by decide

@[simp]
theorem streamTransducer_step (keepOriginalFrame : Bool) (q : StreamState) (bit : Bool) :
    (streamTransducer keepOriginalFrame).step q bit = streamStep keepOriginalFrame q bit := rfl

theorem streamTransducer_run_rejected (keepOriginalFrame : Bool) (input : List Bool) :
    (streamTransducer keepOriginalFrame).run .rejected input = [] := by
  induction input with
  | nil => rfl
  | cons bit rest ih =>
    cases bit <;> simp [streamStep, ih]

/-- The retained-frame mode implements the existing filter on every input,
including incomplete or invalid records. -/
theorem streamTransducer_run_retainPresent (input : List Bool) :
    (streamTransducer true).run .recordStart input = retainPresent input ∧
      (streamTransducer true).run .payloadStart input = copyPayload input := by
  match input with
  | [] => exact ⟨rfl, rfl⟩
  | [bit] => cases bit <;> exact ⟨rfl, rfl⟩
  | first :: second :: rest =>
    have h := streamTransducer_run_retainPresent rest
    cases first <;> cases second <;>
      simp [streamStep, retainPresent,
        copyPayload, streamTransducer_run_rejected, h.1, h.2]

/-- Convert the present records to Frontier's framed list wire. Invalid
input can leave the last output frame incomplete. -/
def toFrontierFrames (input : List Bool) : List Bool :=
  (streamTransducer false).run .recordStart input

theorem streamTransducer_run_payloadStart (word suffix : List Bool) :
    (streamTransducer false).run .payloadStart (encodePayload word ++ [false, false] ++ suffix) =
      frame word ++ toFrontierFrames suffix := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    change true :: bit :: (streamTransducer false).run .payloadStart
        (encodePayload rest ++ [false, false] ++ suffix) =
      true :: bit :: (frame rest ++ toFrontierFrames suffix)
    rw [ih]

/-- The transducer emits precisely the Frontier encoding of the present
words, in their original order. -/
theorem toFrontierFrames_encodeStream (words : List (Option (List Bool))) :
    toFrontierFrames (encodeStream words) = encList encBits (words.filterMap id) := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    cases word with
    | none => exact ih
    | some word =>
      change (streamTransducer false).run .payloadStart
          (encodePayload word ++ [false, false] ++ encodeStream rest) =
        frame word ++ encList encBits (rest.filterMap id)
      rw [streamTransducer_run_payloadStart, ih]

end Codes.OptionalWords
