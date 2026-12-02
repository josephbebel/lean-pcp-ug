import PCP.HarshaSudan.Encoded.Composition.FrontierAnswers
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The encoded values of the decoded curve polynomial at the `count` points
`start + 1, …, start + count` of `ZMod q`. The input is `pair q (pair D curveAnswer)`, with `q`
and `D` given as lengths. -/
def frontierPrimeForcedCurveValuesProgram (count start : ℕ) (bits : List Bool) : List Bool :=
  let q := (wirePairPrefix bits).length
  let D := (wirePairPrefix (wirePairSuffix bits)).length
  let curve := wirePairSuffix (wirePairSuffix bits)
  (List.range count).flatMap fun i => frontierPrimeEncodeValue q
    (frontierPrimeAnswerCurveValue q D curve ((start+i+1)%(max 2 q)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierPrimeForcedCurveValuesProgram_computableInPolyTime (count start : ℕ) :
    ComputableInPolyTime (frontierPrimeForcedCurveValuesProgram count start) encBits encBits := by
  have arg := fst encBits Turing.MultiTapeTM.encUnary
  have hi := snd encBits Turing.MultiTapeTM.encUnary
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hq := length_bits.comp (head.comp arg)
  have hD := length_bits.comp (head.comp (tail.comp arg))
  have hc := tail.comp (tail.comp arg)
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq)
  have hx := binary_mod' (unary_to_binary.comp (unary_add' (unary_add' (const start) hi) (const 1))) hQ
  have hv := frontierPrimeEncodeValue_computableInPolyTime hq
    (frontierPrimeAnswerCurveValue_computableInPolyTime hq hD hx hc)
  have h := flatMapToBitsWithInput
    (f := fun w i => frontierPrimeEncodeValue (wirePairPrefix w).length
      (frontierPrimeAnswerCurveValue (wirePairPrefix w).length (wirePairPrefix (wirePairSuffix w)).length
        (wirePairSuffix (wirePairSuffix w)) ((start + i + 1) % max 2 (wirePairPrefix w).length)))
    (const (encIn := encBits) (encOut := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
      (List.range count)) hv
  exact h.of_enc_eq fun _ => rfl

end PCP.HarshaSudan
