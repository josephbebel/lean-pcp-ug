import UniqueGames.KMS.SourceCheck.Thinness.FrontierPairRecord

/-!
# A one-pass reader for the thinness pair stream

The separator conjoins the current pair verdict and resets the parser.
The state stays finite even when the number and length of records grow.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding (SourceBitString)
open ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM
open ForMathlib.DelimitedBitStream

noncomputable section

def rawSourceThinPairParser : Parser RawSourcePairInterleavedState where
  start := .left (.first .zero)
  step := rawSourcePairInterleavedStep
  accept := RawSourcePairInterleavedState.accepted
  acceptEmpty := true

abbrev RawSourceThinStreamState := State RawSourcePairInterleavedState

def rawSourceThinStreamInitial : RawSourceThinStreamState :=
  .scan (.left (.first .zero)) true false

def rawSourceThinStreamStep : RawSourceThinStreamState → Bool → RawSourceThinStreamState :=
  rawSourceThinPairParser.next

def RawSourceThinStreamState.verdict : RawSourceThinStreamState → Bool :=
  rawSourceThinPairParser.finish

def rawSourceThinStreamVerdict (word : List Bool) : Bool :=
  rawSourceThinPairParser.verdict word

/-- The finite-state reader takes linear time and bounded workspace, even on
input words outside the image of the pair-stream encoder. -/
theorem rawSourceThinStreamVerdict_computableInO :
    ComputableInO rawSourceThinStreamVerdict encBits encBool List.length (fun _ => 0) :=
  rawSourceThinPairParser.verdict_computableInO

def rawSourceThinRecordVerdict (payload : List Bool) : Bool :=
  rawSourceThinPairParser.recordVerdict payload

theorem rawSourceThinStream_foldl_bits (payload : List Bool)
    (parser : RawSourcePairInterleavedState) (valid seen : Bool) :
    (payload.flatMap (fun b => [false, b])).foldl rawSourceThinStreamStep (.scan parser valid seen) =
    .scan (payload.foldl rawSourcePairInterleavedStep parser) valid (seen || !payload.isEmpty) :=
  rawSourceThinPairParser.foldl_bits payload parser valid seen

/-- A complete record leaves the parser ready for the next record and
preserves the conjunction of all verdicts seen so far. -/
theorem rawSourceThinStream_foldl_record (payload : List Bool) (valid : Bool) :
    (rawSourceThinEncodeRecord payload).foldl rawSourceThinStreamStep
        (.scan (.left (.first .zero)) valid false) =
      .scan (.left (.first .zero)) (valid && rawSourceThinRecordVerdict payload) false :=
  rawSourceThinPairParser.foldl_record payload valid

theorem rawSourceThinStream_foldl_records (payloads : List (List Bool)) (valid : Bool) :
    (payloads.flatMap rawSourceThinEncodeRecord).foldl rawSourceThinStreamStep
        (.scan (.left (.first .zero)) valid false) =
      .scan (.left (.first .zero)) (valid && payloads.all rawSourceThinRecordVerdict) false :=
  rawSourceThinPairParser.foldl_records payloads valid

theorem rawSourceThinRecordVerdict_pair {n m : ℕ} (bits : SourceBitString n m)
    (e f : Fin m) :
    rawSourceThinRecordVerdict (rawSourceThinPairPayload bits (e, f)) =
      if e.val == f.val then true else Nat.ble (sourceRowsShareCount bits e f) 1 := by
  by_cases h : e.val == f.val
  · simp [rawSourceThinPairPayload, rawSourceThinRecordVerdict, Parser.recordVerdict,
      rawSourceThinPairParser, h]
  · have hne (i : Fin m) : rawSourceThinTerminatedRow bits i ≠ [] := by
      intro he
      have hw := rawSourceThinTerminatedRow_length bits i
      rw [he, List.length_nil] at hw
      omega
    have hnonempty : (rawSourcePairInterleave (rawSourceThinTerminatedRow bits e)
        (rawSourceThinTerminatedRow bits f)).isEmpty = false := by
      cases he : rawSourceThinTerminatedRow bits e with
      | nil => exact (hne e he).elim
      | cons b bs =>
          cases hf : rawSourceThinTerminatedRow bits f with
          | nil => exact (hne f hf).elim
          | cons c cs => rfl
    simp [rawSourceThinPairPayload, rawSourceThinRecordVerdict, Parser.recordVerdict,
      rawSourceThinPairParser, h, hnonempty,
      rawSourcePairInterleaved_terminatedRows_accepted]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, Nat.ble_eq])

theorem rawSourceThinStreamVerdict_sourceBits {n m : ℕ} (bits : SourceBitString n m) :
    rawSourceThinStreamVerdict (rawSourceThinPairStreamInput bits) = sourcePairwiseThin? bits := by
  unfold rawSourceThinStreamVerdict rawSourceThinPairStreamInput rawSourceThinEncodeRecord
  rw [← List.flatMap_map, Parser.verdict_records]
  simp only [List.all_map, Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  rw [rawSourceThinIndexPairs_all_eq_true_iff, rawSourcePairwiseThin_all_eq_true_iff]
  simp_rw [show rawSourceThinPairParser.recordVerdict = rawSourceThinRecordVerdict from rfl,
    rawSourceThinRecordVerdict_pair]

end

end UniqueGames.KMS.ComputationalEncoding
