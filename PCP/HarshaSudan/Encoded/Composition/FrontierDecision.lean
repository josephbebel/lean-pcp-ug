import PCP.HarshaSudan.Encoded.Composition.FrontierBlockChecks
import PCP.HarshaSudan.Encoded.Composition.FrontierPointChecks
import PCP.HarshaSudan.Encoded.Cube.FrontierDecision
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Check the block, point, and cube constraints on a framed context and its answers. -/
def frontierComposedContextDecision (bits : List Bool) : Bool :=
  let context := wirePairPrefix bits
  let answers := wirePairSuffix bits
  let config := wirePairPrefix context
  let qword := wirePairPrefix config
  let dword := wirePairPrefix (wirePairSuffix config)
  let Dword := wirePairSuffix (wirePairSuffix config)
  let frame := wirePairPrefix (wirePairSuffix context)
  let cubeContext := wirePairSuffix (wirePairSuffix context)
  let point := primeAnswerAt qword.length dword.length Dword.length answers 3
  let plane := primeAnswerAt qword.length dword.length Dword.length answers 4
  let curve := primeAnswerAt qword.length dword.length Dword.length answers 5
  let pointCheck := frontierPrimePointCheck (wirePair config (wirePair frame (wirePair point (wirePair plane curve))))
  let blockCheck := frontierPrimeBlockCheck 3 (wirePair config answers)
  let cubeAnswers := frontierPrimeForcedCurveValuesProgram 5 0 (wirePair qword (wirePair Dword curve))
  let cubeCheck := frontierPrimeCubeDecision (wirePair cubeContext cubeAnswers)
  blockCheck && (pointCheck && cubeCheck)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierComposedContextDecision_computableInPolyTime :
    ComputableInPolyTime frontierComposedContextDecision encBits encBool := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hconfig := head.comp head
  have hqword := head.comp hconfig
  have hd := length_bits.comp (head.comp (tail.comp hconfig))
  have hDword := tail.comp (tail.comp hconfig)
  have hanswer (i : ℕ) := primeAnswerAt_computableInPolyTime (length_bits.comp hqword)
    hd (length_bits.comp hDword) (const i) tail
  have hframe := head.comp (tail.comp head)
  have hpointAnswers := pack.comp ((hanswer 3).prod (pack.comp ((hanswer 4).prod (hanswer 5))))
  have hpoint := frontierPrimePointCheck_computableInPolyTime.comp
    (pack.comp (hconfig.prod (pack.comp (hframe.prod hpointAnswers))))
  have hblock := (frontierPrimeBlockCheck_computableInPolyTime 3).comp
    (pack.comp (hconfig.prod tail))
  have hcubeAnswers := (frontierPrimeForcedCurveValuesProgram_computableInPolyTime 5 0).comp
    (pack.comp (hqword.prod (pack.comp (hDword.prod (hanswer 5)))))
  have hcube := frontierPrimeCubeDecision_computableInPolyTime.comp
    (pack.comp ((tail.comp (tail.comp head)).prod hcubeAnswers))
  exact (bool_and' hblock (bool_and' hpoint hcube)).of_enc_eq fun _ => by
    simp only [frontierComposedContextDecision, Function.comp_def]

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM in
/-- Compile the second compression decision with Frontier's uniform circuit construction. -/
theorem exists_frontierComposedContextDecisionCircuits :
    ∃ circuits : (n : ℕ) → Circuit signature n 1,
      ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode ∧
      ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 =
        frontierComposedContextDecision w :=
  Cslib.Complexity.CircuitValue.exists_uniformCircuits
    frontierComposedContextDecision_computableInPolyTime

end PCP.HarshaSudan
