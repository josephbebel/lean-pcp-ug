import Codes.Framing.StreamTransducer
import Codes.Framing.StableDedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

/-!
# Machine bounds for optional-word streams

Removing absent records and changing the frame format take linear time
and no work tapes. The resulting word list can be deduplicated in
polynomial time and flattened into an output bit string.
-/

namespace Codes.OptionalWords

open Turing.MultiTapeTM

theorem computableInTimeAndSpace_retainPresent :
    ComputableInTimeAndSpace retainPresent encBits encBits
      (fun input => 4 * input.length + 8) (fun _ => 0) :=
  (streamTransducer true).computableInTimeAndSpace
    fun input => (streamTransducer_run_retainPresent input).1.symm

theorem computableInTimeAndSpace_toFrontierFrames :
    ComputableInTimeAndSpace toFrontierFrames encBits encBits
      (fun input => 4 * input.length + 8) (fun _ => 0) :=
  (streamTransducer false).computableInTimeAndSpace fun _ => rfl

theorem computableInPolyTime_toFrontierFrames :
    ComputableInPolyTime toFrontierFrames encBits encBits :=
  computableInTimeAndSpace_toFrontierFrames.computableInPolyTime
    (t := fun n => 4 * n + 8) (by fun_prop)

/-- Skip absent records and flatten the present words, keeping only their
last occurrences. On incomplete input the Frontier decoder closes a final
unfinished frame. -/
def dedupPayloads (input : List Bool) : List Bool :=
  (frames (toFrontierFrames input)).dedup.flatten

theorem dedupPayloads_encodeStream (words : List (Option (List Bool))) :
    dedupPayloads (encodeStream words) = (words.filterMap id).dedup.flatten := by
  rw [dedupPayloads, toFrontierFrames_encodeStream, frames_encList]
  change ((words.filterMap id).map id).dedup.flatten = _
  rw [List.map_id]

/-- A Frontier machine for the ordered deduplication and serialization stage. -/
theorem computableInPolyTime_dedupPayloads :
    ComputableInPolyTime dedupPayloads encBits encBits :=
  ComputableInPolyTime.bitsFlatten (Codes.computableInPolyTime_dedup
    (computableInPolyTime_frames.comp computableInPolyTime_toFrontierFrames))

end Codes.OptionalWords
