import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.List.Counting

/-!
# One-pass checks of delimited bit records

Each payload bit is encoded as `0b`. The delimiter `10` commits the
verdict of the current record and resets its parser. The code `11`
and a final half-token cause rejection. Each application chooses the
verdict for an empty record.
-/

namespace ForMathlib.DelimitedBitStream

open Turing.MultiTapeTM

def encodeRecord (payload : List Bool) : List Bool :=
  payload.flatMap (fun b => [false, b]) ++ [true, false]

theorem encodeRecord_length (payload : List Bool) :
    (encodeRecord payload).length = 2 * payload.length + 2 := by
  unfold encodeRecord
  rw [List.length_append, List.length_flatMap_of_forall_length_eq
    (f := fun b : Bool => [false, b]) (k := 2) (fun _ _ => rfl)]
  simp [Nat.mul_comm]

open ComputableInPolyTime in
theorem encodeRecord_computableInPolyTime : ComputableInPolyTime encodeRecord encBits encBits := by
  exact bitsAppend (flatMapToBitsWithInput bitsToList
    ((of_finite (fun b : Bool => [false, b]) (encIn := encBool)).comp (snd encBits encBool)))
    (const [true, false])

/-- A parser for the contents of a single record. -/
structure Parser (σ : Type) where
  start : σ
  step : σ → Bool → σ
  accept : σ → Bool
  acceptEmpty : Bool

/-- A bit-level state includes the current record parser, the previous
verdicts, and whether a bit has been read in the current record. -/
inductive State (σ : Type) where
  | scan (parser : σ) (valid seen : Bool)
  | pending (parser : σ) (valid seen first : Bool)
  deriving DecidableEq, Fintype

variable {σ : Type}

def Parser.next (p : Parser σ) : State σ → Bool → State σ
  | .scan parser valid seen, bit => .pending parser valid seen bit
  | .pending parser valid seen first, bit =>
      if first then
        .scan p.start (!bit && valid && (if seen then p.accept parser else p.acceptEmpty)) false
      else
        .scan (p.step parser bit) valid true

def Parser.finish (p : Parser σ) : State σ → Bool
  | .scan parser valid seen => valid && (!seen || p.accept parser)
  | .pending _ _ _ _ => false

def Parser.verdict (p : Parser σ) (word : List Bool) : Bool :=
  p.finish (word.foldl p.next (.scan p.start true false))

def Parser.recordVerdict (p : Parser σ) (payload : List Bool) : Bool :=
  if payload.isEmpty then p.acceptEmpty else p.accept (payload.foldl p.step p.start)

theorem Parser.foldl_bits (p : Parser σ) (payload : List Bool) (s : σ) (valid seen : Bool) :
    (payload.flatMap (fun b => [false, b])).foldl p.next (.scan s valid seen) =
      .scan (payload.foldl p.step s) valid (seen || !payload.isEmpty) := by
  induction payload generalizing s seen with
  | nil => cases seen <;> rfl
  | cons b payload ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Parser.next, Bool.false_eq_true, ite_false, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      simpa only [Bool.true_or] using ih (p.step s b) true

theorem Parser.foldl_record (p : Parser σ) (payload : List Bool) (valid : Bool) :
    (encodeRecord payload).foldl p.next (.scan p.start valid false) =
      .scan p.start (valid && p.recordVerdict payload) false := by
  cases payload <;> simp [encodeRecord, List.foldl_append, p.foldl_bits,
    Parser.next, Parser.recordVerdict]

theorem Parser.foldl_records (p : Parser σ) (payloads : List (List Bool)) (valid : Bool) :
    (payloads.flatMap encodeRecord).foldl p.next (.scan p.start valid false) =
      .scan p.start (valid && payloads.all p.recordVerdict) false := by
  induction payloads generalizing valid with
  | nil => simp
  | cons payload payloads ih =>
      rw [List.flatMap_cons, List.foldl_append, p.foldl_record, ih]
      simp only [List.all_cons, Bool.and_assoc]

theorem Parser.verdict_records (p : Parser σ) (payloads : List (List Bool)) :
    p.verdict (payloads.flatMap encodeRecord) = payloads.all p.recordVerdict := by
  rw [Parser.verdict, p.foldl_records]
  simp [Parser.finish]

/-- Read a raw word with a finite state transition and a Boolean final test. -/
theorem finiteFoldVerdict_computableInO [Finite σ]
    (step : σ → Bool → σ) (start : σ) (accept : σ → Bool) :
    ComputableInO (fun word => accept (word.foldl step start))
      encBits encBool List.length (fun _ => 0) := by
  let enc := encFinite σ
  have hf := (ComputableInDegree.of_finite (encIn := enc) (encMid := encBool) accept).inO_one
  exact hf.comp_linear (ComputableInO.foldl_bits_finite enc step start)

/-- A fixed finite record parser checks the whole stream in linear time
and constant workspace. The delimiter can reset arbitrarily many records. -/
theorem Parser.verdict_computableInO [Finite σ] (p : Parser σ) :
    ComputableInO p.verdict encBits encBool List.length (fun _ => 0) := by
  let := Fintype.ofFinite σ
  exact finiteFoldVerdict_computableInO p.next (.scan p.start true false) p.finish

end ForMathlib.DelimitedBitStream
