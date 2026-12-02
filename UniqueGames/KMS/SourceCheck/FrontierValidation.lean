import UniqueGames.KMS.SourceCheck.Card.FrontierStream
import UniqueGames.KMS.SourceCheck.Degree.FrontierStream
import UniqueGames.KMS.SourceCheck.Thinness.FrontierPairStream

/-!
# Source validation through three certified streams

The source parser supplies the dimensions and payload. The three writers
produce binary streams for checking row cardinality, pairwise thinness,
and variable degree. Each check on an emitted stream uses a fixed finite
scanner. The combined flag agrees on all inputs with the source check
used by the existing Frontier reduction.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem frontierThinPairStream_verdict (p : SourcePayload) :
    rawSourceThinStreamVerdict (frontierThinPairStream p) = frontierSourcePairwiseThin p := by
  obtain ⟨n, m, source⟩ := p
  rw [frontierThinPairStream_eq, rawSourceThinStreamVerdict_sourceBits, frontierSourcePairwiseThin_eq]

/-- Validate a source using the tagged row tape, pair records and degree records. -/
def frontierCheckedSourceStreaming (word : List Bool) : Bool × SourcePayload :=
  let parsed := frontierSourceParse word
  let p := parsed.2
  (parsed.1 && decide (p.2.2.length = p.2.1 * (p.1 + 1)) &&
    rawSourceCardStreamVerdict (frontierSourceRowsWord p) &&
    rawSourceThinStreamVerdict (frontierThinPairStream p) &&
    rawSourceDegreeParser.verdict (frontierDegreeStream p), p)

theorem frontierCheckedSourceStreaming_eq (word : List Bool) :
    frontierCheckedSourceStreaming word = frontierCheckedSource word := by
  simp only [frontierCheckedSourceStreaming, frontierCheckedSource, frontierSourceRowsWord_verdict_card,
    frontierThinPairStream_verdict, frontierDegreeStream_verdict]

/-- Compose the actual writer and reader certificates for each check. -/
theorem frontierCheckedSourceStreaming_computableInPolyTime :
    ComputableInPolyTime frontierCheckedSourceStreaming encBits
      (encPair encBool (encPair encUnary (encPair encUnary encBits))) := by
  have h := frontierSourceParse_computableInPolyTime
  have hp := h.snd'
  have hsize := unary_eq' (length_bits.comp hp.snd'.snd')
    (unary_mul' hp.snd'.fst' (unary_add' hp.fst' (const 1)))
  have hcard := (rawSourceCardStreamVerdict_computableInO.computableInPolyTime .self (.const 0)).comp
    (frontierSourceRowsWord_computableInPolyTime.comp hp)
  have hthin := (rawSourceThinStreamVerdict_computableInO.computableInPolyTime .self (.const 0)).comp
    (frontierThinPairStream_computableInPolyTime.comp hp)
  have hdegree := (rawSourceDegreeParser.verdict_computableInO.computableInPolyTime .self (.const 0)).comp
    (frontierDegreeStream_computableInPolyTime.comp hp)
  exact (bool_and' (bool_and' (bool_and' (bool_and' h.fst' hsize) hcard) hthin) hdegree).prod hp

end UniqueGames.KMS.ComputationalEncoding
