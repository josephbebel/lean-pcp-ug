import PCP.HarshaSudan.Encoded.Recompression.FrontierSampler
import PCP.HarshaSudan.Encoded.Recompression.FrontierCube
import PCP.HarshaSudan.Encoded.Composition.FrontierCubeContext
import PCP.HarshaSudan.Encoded.Composition.FrontierBlockChecks
import PCP.HarshaSudan.Encoded.Composition.FrontierPointChecks
import PCP.HarshaSudan.Encoded.Cube.FrontierDecision

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- The decision of the second compression on input `pair source (pair tape answers)`: the
conjunction of the six block checks, the point checks, and the cube-circuit check. -/
noncomputable def frontierRecompressedDecisionWithCube (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let tape := wirePairPrefix (wirePairSuffix bits)
  let answers := wirePairSuffix (wirePairSuffix bits)
  let config := frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let qword := wirePairPrefix config
  let cap := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))
  let degrees := frontierRecompressedDegreeProgram C scale u z floor c₀ c₁ ρ z₂ floor₂ source
  let dword := wirePairPrefix (wirePairPrefix degrees)
  let Dword := wirePairSuffix (wirePairPrefix degrees)
  let decisionConfig := wirePair qword (wirePair dword Dword)
  let sample := frontierComposedSampler 6 5 (t₂ + 1) config tape
  let outer := wirePairPrefix sample
  let inner := wirePairPrefix (wirePairSuffix sample)
  let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let param := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let pointAnswer := primeAnswerAt qword.length dword.length Dword.length answers 6
  let planeAnswer := primeAnswerAt qword.length dword.length Dword.length answers 7
  let curveAnswer := primeAnswerAt qword.length dword.length Dword.length answers 8
  let pointCheck := frontierPrimePointCheck (wirePair decisionConfig
    (wirePair (wirePair coords param) (wirePair pointAnswer (wirePair planeAnswer curveAnswer))))
  let blockCheck := frontierPrimeBlockCheck 6 (wirePair decisionConfig answers)
  let innerPoint := frontierPrimePointSampler t₂ qword (wirePairSuffix degrees) cap inner
  let cubeAnswers := frontierPrimeForcedCurveValuesProgram 5 0 (wirePair qword (wirePair Dword curveAnswer))
  let cubeCheck := cube (wirePair (wirePair source outer) (wirePair innerPoint cubeAnswers))
  [blockCheck && (pointCheck && decide (cubeCheck = [true]))]

attribute [local irreducible] frontierRecompressedConfig frontierRecompressedDegreeProgram
  frontierComposedSampler primeAnswerAt frontierPrimePointCheck frontierPrimeBlockCheck
  frontierPrimeForcedCurveValuesProgram

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierRecompressedDecisionWithCube_computableInPolyTime
    (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hcube : ComputableInPolyTime cube encBits encBits) :
    ComputableInPolyTime
      (frontierRecompressedDecisionWithCube cube C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hpack := wirePair_computableInPolyTime
  have htape := head.comp tail
  have hanswers := tail.comp tail
  have hc := (frontierRecompressedConfig_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp head
  have hqword := head.comp hc
  have hcap := tail.comp (tail.comp (tail.comp (tail.comp hc)))
  have hdegrees := (frontierRecompressedDegreeProgram_computableInPolyTime
    C scale u z floor c₀ c₁ ρ z₂ floor₂).comp head
  have hdword := head.comp (head.comp hdegrees)
  have hDword := tail.comp (head.comp hdegrees)
  have hNword := tail.comp hdegrees
  have hconfig := hpack.comp (hqword.prod (hpack.comp (hdword.prod hDword)))
  have hsample := (frontierComposedSampler_computableInPolyTime 6 5 (t₂ + 1)).comp (hc.prod htape)
  have hout := head.comp hsample
  have hin := head.comp (tail.comp hsample)
  have hframe := tail.comp (tail.comp (tail.comp (tail.comp hsample)))
  have hframePacket := hpack.comp ((head.comp hframe).prod (tail.comp hframe))
  have hanswer (i : ℕ) := primeAnswerAt_computableInPolyTime
    (length_bits.comp hqword) (length_bits.comp hdword) (length_bits.comp hDword) (const i) hanswers
  have hpointCheck := frontierPrimePointCheck_computableInPolyTime.comp (hpack.comp
    (hconfig.prod (hpack.comp (hframePacket.prod (hpack.comp ((hanswer 6).prod
      (hpack.comp ((hanswer 7).prod (hanswer 8)))))))))
  have hblockCheck := (frontierPrimeBlockCheck_computableInPolyTime 6).comp
    (hpack.comp (hconfig.prod hanswers))
  have hpoint := frontierPrimePointSampler_computableInPolyTime t₂ hqword hNword hcap hin
  have hcubeAnswers := (frontierPrimeForcedCurveValuesProgram_computableInPolyTime 5 0).comp
    (hpack.comp (hqword.prod (hpack.comp (hDword.prod (hanswer 8)))))
  have hcubeCheck := hcube.comp (hpack.comp
    ((hpack.comp (head.prod hout)).prod (hpack.comp (hpoint.prod hcubeAnswers))))
  have h := ComputableInPolyTime.ite'
    (bool_and' hblockCheck (bool_and' hpointCheck (decide_eq' hcubeCheck (const [true]))))
    (const (encOut := encBits) [true]) (const [false])
  apply h.of_enc_eq
  intro a
  simp only [frontierRecompressedDecisionWithCube, Function.comp_def]
  have singleton (b : Bool) : [b] = (if b then [true] else [false]) := by
    cases b <;> rfl
  exact congrArg encBits (singleton _)

open Cslib.Circuits.Boolean in
/-- Run the recompressed decision with native circuits at both compression stages. -/
noncomputable def frontierNativeRecompressedDecision
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    List Bool → List Bool :=
  frontierRecompressedDecisionWithCube
    (frontierNativeRecompressedCube
      (frontierNativeComposedCircuitCode sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ)
      C scale u z floor c₀ c₁ ρ z₂ floor₂ c₂₀ c₂₁ ρ₂)
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂

open Cslib.Circuits.Boolean Turing.MultiTapeTM in
theorem frontierNativeRecompressedDecision_computableInPolyTime
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hs : ComputableInPolyTime (fun n => (sourceCircuits n).code) encUnary encCode)
    (hd : ComputableInPolyTime (fun n => (decisionCircuits n).code) encUnary encCode) :
    ComputableInPolyTime (frontierNativeRecompressedDecision sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encBits := by
  have hemit := frontierNativeComposedCircuitCode_computableInPolyTime
    sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ hs hd
  have hcube := frontierNativeRecompressedCube_computableInPolyTime _
    C scale u z floor c₀ c₁ ρ z₂ floor₂ c₂₀ c₂₁ ρ₂ hemit
  exact frontierRecompressedDecisionWithCube_computableInPolyTime _
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hcube

end PCP.HarshaSudan.BinaryPolynomial
