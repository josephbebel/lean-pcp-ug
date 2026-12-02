import PCP.HarshaSudan.Encoded.Cube.FrontierCoefficients
import PCP.HarshaSudan.Encoded.Composition.FrontierSourceSampler
import PCP.HarshaSudan.Encoded.Cube.FrontierSchedule
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCircuitEmitter

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Precompute the cube checks from the answer-only gate stream emitted at a source tape. -/
noncomputable def frontierHSCubeContextWithCode (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (bits : List Bool)
    (reader : Fin 3 → List Bool → List Bool := frontierCubeLiteral) : List Bool :=
  let sourceTape := wirePairPrefix bits
  let width := frontierHSPaddedAnswerWidth C scale u (wirePairPrefix sourceTape)
  let code := emit sourceTape
  frontierCubeContext (frontierCubePacket 3 z floor c₀ c₁ ρ width code (wirePairSuffix bits)) reader

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSCubeContextWithCode_withReader_computableInPolyTime (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (hemit : ComputableInPolyTime emit encBits encBits) {reader : Fin 3 → List Bool → List Bool}
    (hreader : ∀ j, ComputableInPolyTime (reader j) encBits encBits) :
    ComputableInPolyTime (fun bits => frontierHSCubeContextWithCode emit C scale u z floor c₀ c₁ ρ bits reader)
      encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have hw := (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp (head.comp head)
  have hc := hemit.comp head
  exact ((frontierCubeContext_withReader_computableInPolyTime hreader).comp
    (frontierCubePacket_computableInPolyTime 3 z floor c₀ c₁ ρ hw hc
      wirePairSuffix_computableInPolyTime)).of_enc_eq fun _ => by
    simp only [frontierHSCubeContextWithCode, Function.comp_def]

open Turing.MultiTapeTM in
theorem frontierHSCubeContextWithCode_computableInPolyTime (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (hemit : ComputableInPolyTime emit encBits encBits) :
    ComputableInPolyTime (frontierHSCubeContextWithCode emit C scale u z floor c₀ c₁ ρ)
      encBits encBits :=
  frontierHSCubeContextWithCode_withReader_computableInPolyTime emit C scale u z floor c₀ c₁ ρ
    hemit frontierCubeLiteral_computableInPolyTime

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Build the cube context from a verifier circuit hardwired by CSLib. -/
noncomputable def frontierHSAnswerCubeContext
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) : List Bool → List Bool :=
  fun bits => frontierHSCubeContextWithCode (frontierHSAnswerCircuitEmitter circuits C scale u)
    C scale u z floor c₀ c₁ ρ bits frontierNativeCubeLiteral

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
attribute [local irreducible] frontierHSAnswerCircuitBits in
theorem frontierHSAnswerCubeContext_computableInPolyTime
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ComputableInPolyTime (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
      encBits encBits := by
  have hemit : ComputableInPolyTime (fun bits => frontierHSAnswerCircuitBits circuits C scale u
      (wirePairPrefix bits) (wirePairSuffix bits)) encBits encBits :=
    ((frontierHSAnswerCircuitBits_computableInPolyTime circuits C scale u h).comp
      (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)).of_enc_eq
        fun _ => rfl
  unfold frontierHSAnswerCubeContext
  exact frontierHSCubeContextWithCode_withReader_computableInPolyTime _ C scale u z floor c₀ c₁ ρ
    hemit frontierNativeCubeLiteral_computableInPolyTime

/-- Build the context for the composed decision from the source and tape. -/
noncomputable def frontierComposedContextWithCube (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let config := frontierComposedConfig C scale u z floor c₀ c₁ t ρ source
  let qword := wirePairPrefix config
  let cap := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))
  let degrees := frontierComposedDegreeProgram C scale u z floor source
  let dword := wirePairPrefix (wirePairPrefix degrees)
  let Dword := wirePairSuffix (wirePairPrefix degrees)
  let sample := frontierComposedSampler 3 5 (t + 1) config (wirePairSuffix bits)
  let outer := wirePairPrefix sample
  let inner := wirePairPrefix (wirePairSuffix sample)
  let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let param := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let innerPoint := frontierPrimePointSampler t qword (wirePairSuffix degrees) cap inner
  let cubeContext := cube (wirePair (wirePair source outer) innerPoint)
  wirePair (wirePair qword (wirePair dword Dword)) (wirePair (wirePair coords param) cubeContext)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in

theorem frontierComposedContextWithCube_computableInPolyTime (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hcube : ComputableInPolyTime cube encBits encBits) :
    ComputableInPolyTime (frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ)
      encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hconfig := (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp head
  have hq := head.comp hconfig
  have hcap := tail.comp (tail.comp (tail.comp (tail.comp hconfig)))
  have hdegrees := (frontierComposedDegreeProgram_computableInPolyTime C scale u z floor).comp head
  have hd := head.comp (head.comp hdegrees)
  have hD := tail.comp (head.comp hdegrees)
  have hsample := (frontierComposedSampler_computableInPolyTime 3 5 (t + 1)).comp (hconfig.prod tail)
  have hout := head.comp hsample
  have hin := head.comp (tail.comp hsample)
  have hframe := tail.comp (tail.comp (tail.comp (tail.comp hsample)))
  have hpoint := frontierPrimePointSampler_computableInPolyTime t hq (tail.comp hdegrees) hcap hin
  have hctx := hcube.comp
    (pack.comp ((pack.comp (head.prod hout)).prod hpoint))
  have h := pack.comp ((pack.comp (hq.prod (pack.comp (hd.prod hD)))).prod
    (pack.comp ((pack.comp ((head.comp hframe).prod (tail.comp hframe))).prod hctx)))
  exact h.of_enc_eq fun _ => by
    simp only [frontierComposedContextWithCube, Function.comp_def]

open Cslib.Circuits.Boolean in
/-- Emit the composed verifier circuit with native Tseitin coefficients. -/
noncomputable def frontierNativeComposedCircuitCode
    (circuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool) : List Bool :=
  let cube := frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ
  let context := frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ bits
  let fixed := wirePair context []
  let live := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ (wirePairPrefix bits)
  frontierCircuitBits (live, prefixCode fixed live (decisionCircuits (fixed.length + live)).code)

open Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierNativeComposedCircuitCode_computableInPolyTime
    (circuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hs : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode)
    (hd : ComputableInPolyTime (fun n => (decisionCircuits n).code) encUnary encCode) :
    ComputableInPolyTime
      (frontierNativeComposedCircuitCode circuits decisionCircuits C scale u z floor c₀ c₁ t ρ)
      encBits encBits := by
  have hcontext := frontierComposedContextWithCube_computableInPolyTime _ C scale u z floor c₀ c₁ t ρ
    (frontierHSAnswerCubeContext_computableInPolyTime circuits C scale u z floor c₀ c₁ ρ hs)
  have hfixed := wirePair_computableInPolyTime.comp (hcontext.prod (const []))
  have hw := (frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ).comp
    wirePairPrefix_computableInPolyTime
  have hlive := unary_mul' (const 6) hw
  have hcode := hd.comp (unary_add' (length_bits.comp hfixed) hlive)
  have hbound := computableInPolyTime_prefixCode hfixed (unary_to_binary.comp hlive) hcode
  apply (frontierCircuitBits_computableInPolyTime.comp (hlive.prod hbound)).of_enc_eq
  intro bits
  simp only [frontierNativeComposedCircuitCode, Function.comp_def]

open Cslib.Circuits.Boolean in
/-- The typed circuit represented by the native second-stage emitter. -/
noncomputable def frontierNativeComposedCircuit
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool) :
    Cslib.Circuits.Circuit signature
      (6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ (wirePairPrefix bits)) 1 :=
  let cube := frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ
  let fixed := wirePair (frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ bits) []
  let live := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ (wirePairPrefix bits)
  prefixCircuit fixed (decisionCircuits (fixed.length + live))

open Cslib.Circuits.Boolean in
theorem frontierNativeComposedCircuit_bits
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool) :
    let live := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ (wirePairPrefix bits)
    let c := frontierNativeComposedCircuit sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ bits
    frontierCircuitBits (live, c.code) =
      frontierNativeComposedCircuitCode sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ bits := by
  simp only [frontierNativeComposedCircuit, frontierNativeComposedCircuitCode, code_prefixCircuit]

open Cslib.Circuits.Boolean in
/-- The hardwired second-stage circuit with the live width indexed by its source word. -/
noncomputable def frontierNativeComposedCircuitAtTape
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool) :
    Cslib.Circuits.Circuit signature
      (6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source) 1 :=
  let cube := frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ
  let fixed := wirePair (frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ
    (wirePair source tape)) []
  let live := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
  prefixCircuit fixed (decisionCircuits (fixed.length + live))

open Cslib.Circuits.Boolean in
theorem frontierNativeComposedCircuitAtTape_bits
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool) :
    let live := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
    let c := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ source tape
    frontierNativeComposedCircuitCode sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ
      (wirePair source tape) = frontierCircuitBits (live, c.code) := by
  unfold frontierNativeComposedCircuitCode frontierNativeComposedCircuitAtTape
  simp only [code_prefixCircuit]
  let fixed := wirePair (frontierComposedContextWithCube
    (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
    C scale u z floor c₀ c₁ t ρ (wirePair source tape)) []
  exact congrArg (fun word =>
    let n := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ word
    frontierCircuitBits (n, prefixCode fixed n (decisionCircuits (fixed.length + n)).code))
    (wirePairPrefix_wirePair source tape)

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem prefixCircuit_eval_wirePair
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (context : List Bool) {live : ℕ} (answers : Fin live → Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 = f w) :
    let fixed := wirePair context []
    (prefixCircuit fixed (circuits (fixed.length + live))).eval interpretation answers 0 =
      f (wirePair context (List.ofFn answers)) := by
  let fixed := wirePair context []
  change (prefixCircuit fixed (circuits (fixed.length + live))).eval interpretation answers 0 =
    f (wirePair context (List.ofFn answers))
  rw [eval_prefixCircuit]
  have hlen : (fixed ++ List.ofFn answers).length = fixed.length + live := by simp
  have hcast (w : List Bool) (n : ℕ) (hn : w.length = n) :
      (circuits n).eval interpretation (fun i => w[(Fin.cast hn.symm i).val]) 0 = f w := by
    subst n
    exact hf w
  have hget : (fun i : Fin (fixed.length + live) =>
      (fixed ++ List.ofFn answers)[(Fin.cast hlen.symm i).val]) =
      Fin.append (fun i => fixed[i.val]) answers := by
    funext i
    simpa only [Fin.val_cast] using getElem_append_ofFn_eq_finAppend fixed answers i
  have hframe : fixed ++ List.ofFn answers = wirePair context (List.ofFn answers) := by
    simp only [fixed, wirePair, List.append_nil, List.append_assoc]
  calc
    _ = (circuits (fixed.length + live)).eval interpretation
        (fun i => (fixed ++ List.ofFn answers)[(Fin.cast hlen.symm i).val]) 0 :=
      congrArg (fun inputs => (circuits (fixed.length + live)).eval interpretation inputs 0) hget.symm
    _ = f (fixed ++ List.ofFn answers) := hcast _ _ hlen
    _ = f (wirePair context (List.ofFn answers)) := congrArg f hframe

open Cslib.Circuits.Boolean in
theorem frontierNativeComposedCircuit_eval
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool)
    (f : List Bool → Bool)
    (hf : ∀ w : List Bool, (decisionCircuits w.length).eval interpretation (fun i => w[i]) 0 = f w)
    (answers : Fin (6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ
      (wirePairPrefix bits)) → Bool) :
    let cube := frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ
    let context := frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ bits
    (frontierNativeComposedCircuit sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ bits).eval
      interpretation answers 0 = f (wirePair context (List.ofFn answers)) := by
  exact prefixCircuit_eval_wirePair decisionCircuits _ answers f hf

open Cslib.Circuits.Boolean in
theorem frontierNativeComposedCircuitAtTape_eval
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool)
    (f : List Bool → Bool)
    (hf : ∀ w : List Bool, (decisionCircuits w.length).eval interpretation (fun i => w[i]) 0 = f w)
    (answers : Fin (6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source) → Bool) :
    let cube := frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ
    let context := frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ (wirePair source tape)
    (frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ
      source tape).eval interpretation answers 0 = f (wirePair context (List.ofFn answers)) := by
  exact prefixCircuit_eval_wirePair decisionCircuits _ answers f hf

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierNativeComposedCircuitCode_eval
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool)
    (answers : Fin (6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source) → Bool) :
    let cube := frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ
    let context := frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ
      (wirePair source tape)
    let fixed := wirePair context []
    let live := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
    let c := decisionCircuits (fixed.length + live)
    let code := prefixCode fixed live c.code
    frontierNativeComposedCircuitCode sourceCircuits decisionCircuits
        C scale u z floor c₀ c₁ t ρ (wirePair source tape) = frontierCircuitBits (live, code) ∧
      code.2.map (evalOutput (List.ofFn answers) code.1) =
        [c.eval interpretation (Fin.append (fun i => fixed[i.val]) answers) 0] := by
  dsimp only
  constructor
  · unfold frontierNativeComposedCircuitCode
    let fixed := wirePair (frontierComposedContextWithCube
      (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
      C scale u z floor c₀ c₁ t ρ (wirePair source tape)) []
    exact congrArg (fun word =>
      let n := 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ word
      frontierCircuitBits (n, prefixCode fixed n (decisionCircuits (fixed.length + n)).code))
      (wirePairPrefix_wirePair source tape)
  · rw [evalOutputs_prefixCode]
    rfl

end PCP.HarshaSudan.BinaryPolynomial
