import PCP.HarshaSudan.Encoded.Composition.FrontierAnswers
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Check agreement of the field, curve, and plane answers at the sampled point. -/
def frontierPrimePointCheck (bits : List Bool) : Bool :=
  let config := wirePairPrefix bits
  let q := (wirePairPrefix config).length
  let d := (wirePairPrefix (wirePairSuffix config)).length
  let D := (wirePairSuffix (wirePairSuffix config)).length
  let frame := wirePairPrefix (wirePairSuffix bits)
  let coords := wirePairPrefix frame
  let t := frontierPrimeDecodeValue q (wirePairSuffix frame)
  let answers := wirePairSuffix (wirePairSuffix bits)
  let alpha := frontierPrimeAnswerFieldValue q (wirePairPrefix answers)
  let plane := wirePairPrefix (wirePairSuffix answers)
  let curve := wirePairSuffix (wirePairSuffix answers)
  decide (alpha=frontierPrimeAnswerCurveValue q D curve t ∧
      alpha=frontierPrimeAnswerPlaneValue q d plane (frontierPrimeCoordinateValue q coords 0) (frontierPrimeCoordinateValue q coords 1)
)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierPrimePointCheck_computableInPolyTime :
    ComputableInPolyTime frontierPrimePointCheck encBits encBool := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hconfigTail := tail.comp head
  have hq := length_bits.comp (head.comp head)
  have hd := length_bits.comp (head.comp hconfigTail)
  have hD := length_bits.comp (tail.comp hconfigTail)
  have hframe := head.comp tail
  have hcoords := head.comp hframe
  have ht := frontierPrimeDecodeValue_computableInPolyTime hq (tail.comp hframe)
  have hanswers := tail.comp tail
  have halpha := frontierPrimeAnswerFieldValue_computableInPolyTime hq (head.comp hanswers)
  have hcurve := frontierPrimeAnswerCurveValue_computableInPolyTime hq hD ht (tail.comp (tail.comp hanswers))
  have hx := frontierPrimeCoordinateValue_computableInPolyTime hq (const 0) hcoords
  have hy := frontierPrimeCoordinateValue_computableInPolyTime hq (const 1) hcoords
  have hplane := frontierPrimeAnswerPlaneValue_computableInPolyTime hq hd hx hy (head.comp (tail.comp hanswers))
  exact (bool_and' (decide_eq' halpha hcurve) (decide_eq' halpha hplane)).of_enc_eq fun _ => by
    simp [frontierPrimePointCheck, Function.comp_def]

end PCP.HarshaSudan
