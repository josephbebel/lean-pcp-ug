import PCP.HarshaSudan.Encoded.Composition.FrontierDecision
import PCP.HarshaSudan.Encoded.Composition.FrontierCubeContext
import PCP.HarshaSudan.Encoded.Cube.Context
import PCP.HarshaSudan.Encoded.Composition.Decision

/-!
# The composed decision through an answer-independent context

The first answer compression applies Arora–Sudan's Lemma 31 (Harsha–Sudan Lemma 5) to the
three-prover verifier. The context is computed from the source and tape alone.
`composedContextDecisionProgram` evaluates the decision from that context and the six answers.
`composedContextLength_le_answer` bounds the context length by a polynomial in the answer bit
budget. This bound supports hard-wiring the context into the native Frontier verifier circuit.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The composed decision evaluated from a precomputed context. The input is
`wirePair context answers` with
`context = wirePair (wirePair qword (wirePair dword Dword)) (wirePair frame cubeContext)`. The output is `[true]`
exactly when the block/curve comparisons (`primeBlockChecksProgram`), the point checks against the
plane and curve answers (`primePointChecksProgram`), and the cube decision
(`primeCubeDecisionProgram`) on the curve's values at the five forced nodes all accept. -/
def composedContextDecisionProgram (bits : List Bool) : List Bool :=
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
  let pointCheck := primePointChecksProgram (wirePair config (wirePair frame (wirePair point (wirePair plane curve))))
  let blockCheck := primeBlockChecksProgram 3 (wirePair config answers)
  let cubeAnswers := primeForcedCurveValuesProgram 5 0 (wirePair qword (wirePair Dword curve))
  let cubeCheck := primeCubeDecisionProgram (wirePair cubeContext cubeAnswers)
  [decide (blockCheck = [true] ∧ pointCheck = [true] ∧ cubeCheck = [true])]

attribute [local irreducible] primePointChecksProgram primeBlockChecksProgram
  primeForcedCurveValuesProgram primeCubeDecisionProgram primeAnswerAt

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedContextDecisionProgram_computableInPolyTime :
    ComputableInPolyTime composedContextDecisionProgram encBits encBits := by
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
  have hpoint := primePointChecksProgram_computableInPolyTime.comp
    (pack.comp (hconfig.prod (pack.comp (hframe.prod hpointAnswers))))
  have hblock := (primeBlockChecksProgram_computableInPolyTime 3).comp
    (pack.comp (hconfig.prod tail))
  have hcubeAnswers := (primeForcedCurveValuesProgram_computableInPolyTime 5 0).comp
    (pack.comp (hqword.prod (pack.comp (hDword.prod (hanswer 5)))))
  have hcube := primeCubeDecisionProgram_computableInPolyTime.comp
    (pack.comp ((tail.comp (tail.comp head)).prod hcubeAnswers))
  have h := ComputableInPolyTime.ite'
    (bool_and' (decide_eq' hblock (const [true]))
      (bool_and' (decide_eq' hpoint (const [true])) (decide_eq' hcube (const [true]))))
    (const (encOut := encBits) [true]) (const [false])
  have combine (b p c : List Bool) :
      [decide (b = [true] ∧ p = [true] ∧ c = [true])] =
        (if b = [true] ∧ p = [true] ∧ c = [true] then [true] else [false]) := by
    split <;> simp_all
  apply h.of_enc_eq
  intro a
  simp only [composedContextDecisionProgram, Function.comp_def,
    Bool.and_eq_true, decide_eq_true_eq, combine]

open UniqueGames.DKKMS in
theorem frontierComposedContextDecision_eq_bit (bits : List Bool) :
    frontierComposedContextDecision bits = (composedContextDecisionProgram bits).getD 0 false := by
  simp only [frontierComposedContextDecision, composedContextDecisionProgram,
    frontierPrimeForcedCurveValuesProgram_eq_program, ← frontierPrimeBlockCheck_eq_program,
    ← frontierPrimePointCheck_eq_program, ← frontierPrimeCubeDecision_eq_program]
  generalize frontierPrimeBlockCheck 3 _ = b
  generalize frontierPrimePointCheck _ = p
  generalize frontierPrimeCubeDecision _ = c
  cases b <;> cases p <;> cases c <;> rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The Boolean decision compiled by the second uniform circuit family. -/
theorem composedContextDecisionBit_computableInPolyTime :
    ComputableInPolyTime (fun w => (composedContextDecisionProgram w).getD 0 false)
      encBits encBool :=
  frontierComposedContextDecision_computableInPolyTime.of_enc_eq fun w =>
    congrArg encBool (frontierComposedContextDecision_eq_bit w).symm

namespace BinaryPolynomial

/-- The context of the cube decision, computed from `wirePair sourceTape point`: the answer width, the
compression geometry and prime field, the grid cap and the code of the source's answer-only
circuit, packed with the sampled point by `cubeDecisionContextProgram`. By
`sourceHSCubeContextProgram_factor`, `primeCubeDecisionProgram` on this context and five answers
agrees with `sourceHSCubeDecisionProgram`. -/
noncomputable def sourceHSCubeContextWithCode (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (bits : List Bool) : List Bool :=
  let sourceTape := wirePairPrefix bits
  let a := (sourceHSAnswerWidthProgram C scale u true (wirePairPrefix sourceTape)).length
  frontierCubeContext (frontierCubePacket 3 z floor c₀ c₁ ρ a (emit sourceTape) (wirePairSuffix bits))

attribute [local irreducible] sourceHSAnswerWidthProgram compressionGeometryProgram
  compressionCubeFieldProgram compressionGridCapProgram cubeDecisionContextProgram

open UniqueGames.DKKMS in
theorem frontierHSCubeContextWithCode_eq_source (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) :
    frontierHSCubeContextWithCode emit C scale u z floor c₀ c₁ ρ =
      sourceHSCubeContextWithCode emit C scale u z floor c₀ c₁ ρ := by
  funext bits
  simp only [frontierHSCubeContextWithCode, sourceHSCubeContextWithCode, frontierHSPaddedAnswerWidth_eq_source]

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierHSAnswerCubeContext_packet
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (source tape point : List Bool) :
    frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ
      (wirePair (wirePair source tape) point) =
      frontierCubeContext (frontierCubePacket 3 z floor c₀ c₁ ρ
        (frontierHSPaddedAnswerWidth C scale u source)
        (BinaryPolynomial.frontierCircuitBits (3 * frontierHSPaddedAnswerWidth C scale u source,
          (frontierHSAnswerCircuit circuits C scale u source tape).code)) point)
        frontierNativeCubeLiteral := by
  simp only [frontierHSAnswerCubeContext, frontierHSCubeContextWithCode,
    frontierHSAnswerCircuitEmitter, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierHSAnswerCircuit_bits]

theorem frontierCubePacket_cap_enough (z floor a : ℕ) (hfloor : 4 ≤ floor) :
    let M := max floor (Nat.clog 2 (a + 2))
    let b := Nat.clog 2 M
    let d := (z + 6) * (M / b)
    let k := 2 ^ (b + 1)
    k ^ (4 * (d + 1)) ≤ (compressionGridCapProgram z floor (List.replicate a false)).length := by
  simpa only [compressionGridCapProgram, List.length_replicate] using
    compressionGrid_card_le_polynomial z floor a hfloor

open UniqueGames.DKKMS in
theorem frontierCubeContext_length_withReader (packet : List Bool)
    (reader : Fin 3 → List Bool → List Bool) :
    (frontierCubeContext packet reader).length = (frontierCubeContext packet).length := by
  simp only [frontierCubeContext, wirePair_length, List.length_append,
    frontierCubeExtension, frontierPrimeEncodeValue_eq, primeEncodeValue_length]

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierHSAnswerCubeContext_length
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (bits : List Bool) :
    let source := wirePairPrefix (wirePairPrefix bits)
    let a := frontierHSPaddedAnswerWidth C scale u source
    let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
    (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ bits).length =
      2*qword.length+9*Nat.clog 2 (max 2 qword.length)+4 := by
  simp only [frontierHSAnswerCubeContext, frontierHSCubeContextWithCode,
    frontierCubeContext_length_withReader, frontierCubeContext_eq_program,
    cubeDecisionContextProgram_length, frontierCubePacket,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeScheduledCube_acceptTuple
    {p a q k d : ℕ} [Fact q.Prime] [NeZero (p * a)]
    (z floor c₀ c₁ : ℕ) (ρ : ℝ) (hfloor : 4 ≤ floor)
    (hk : 2 ^ (Nat.clog 2 (max floor (Nat.clog 2 (a + 2))) + 1) = k)
    (hd : (z + 6) * (max floor (Nat.clog 2 (a + 2)) /
      Nat.clog 2 (max floor (Nat.clog 2 (a + 2)))) = d)
    (hq : (compressionCubeFieldProgram p z floor c₀ c₁ ρ (List.replicate a false)).length = q)
    (hcap : k ≤ q) (hgrid : (primeCubeGrid q k hcap).Nonempty)
    (hp : p < k) (haa : a ≤ k ^ d)
    (c : Cslib.Circuits.Circuit signature (p * a) 1) (hW : p * a + c.code.1.length ≤ k ^ d)
    (x : Fin (4 * (d + 1)) → ZMod q) (y : Fin 5 → ZMod q) :
    let H := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let clause (addr : Cube.Addr H (d + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (d + 1) addr).val
    let lit : Fin 3 → Cube.Addr H (d + 1) → Cube.Addr H (d + 1) :=
      fun j addr => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause addr))
    let pol : Fin 3 → Cube.Addr H (d + 1) → ZMod q :=
      fun j addr => polVal ((frontierCircuitThreeCNF c).pol j (clause addr))
    let packet := frontierCubePacket p z floor c₀ c₁ ρ a
      (frontierCircuitBits (p * a, c.code)) (primeVectorBits x)
    primeCubeDecisionProgram (wirePair (frontierCubeContext packet frontierNativeCubeLiteral)
      (primeVectorBits y)) = [true] ↔ (cubeCircuit H hgrid (d + 1) lit pol).acceptTuple x y := by
  have hsize := frontierCubePacket_cap_enough z floor a hfloor
  dsimp only at hsize
  rw [hk, hd] at hsize
  dsimp only
  simp only [frontierCubePacket, hk, hd, ← frontierPrimeCubeDecision_eq_program]
  rw [show ∀ b : Bool, ((if b then [true] else [false]) = [true]) ↔ b = true from
    fun b => by cases b <;> decide]
  exact frontierNativeCubeDecision_primeCube hcap _ hq hp haa c hW _ hsize hgrid x y

theorem sourceHSCubeContextWithCode_length (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (bits : List Bool) :
    let a := List.replicate (sourceHSAnswerWidthProgram C scale u true (wirePairPrefix (wirePairPrefix bits))).length false
    let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ a
    (sourceHSCubeContextWithCode emit C scale u z floor c₀ c₁ ρ bits).length =
      2*qword.length+9*Nat.clog 2 (max 2 qword.length)+4 := by
  simp only [sourceHSCubeContextWithCode, frontierCubeContext_eq_program, frontierCubePacket,
    cubeDecisionContextProgram_length, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

/-- The context of the composed decision, computed from `wirePair source tape`: the field ruler `qword`,
the degree rulers `dword` and `Dword`, the in-plane coordinates and curve parameter of the decoded
sample, and the cube context (`sourceHSCubeContextProgram`) at the inner sampled point. -/
noncomputable def sourceComposedContextWithCube (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let config := sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source
  let qword := wirePairPrefix config
  let cap := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))
  let degrees := sourceComposedDegreeProgram C scale u z floor source
  let dword := wirePairPrefix (wirePairPrefix degrees)
  let Dword := wirePairSuffix (wirePairPrefix degrees)
  let sample := wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ bits)
  let outer := wirePairPrefix sample
  let inner := wirePairPrefix (wirePairSuffix sample)
  let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let param := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
  let innerPoint := primePointSamplerProgram t (wirePair qword (wirePair (wirePairSuffix degrees) (wirePair cap inner)))
  let cubeContext := cube (wirePair (wirePair source outer) innerPoint)
  wirePair (wirePair qword (wirePair dword Dword)) (wirePair (wirePair coords param) cubeContext)

attribute [local irreducible] sourceComposedConfigProgram sourceComposedDegreeProgram
  sourceComposedSamplerProgram primePointSamplerProgram

open UniqueGames.DKKMS in
theorem frontierComposedContextWithCube_eq_source (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (bits : List Bool) :
    frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ bits =
      sourceComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ bits := by
  simp only [frontierComposedContextWithCube, sourceComposedContextWithCube,
    frontierComposedConfig_eq_source, frontierComposedSampler_eq_program, sourceComposedSamplerProgram,
    frontierComposedDegreeProgram, sourceComposedDegreeProgram, frontierHSPaddedAnswerWidth_eq_source,
    compressionGeometryProgram_reflect, frontierPrimePointSampler_eq_program, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedContextWithCube_computableInPolyTime (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hcube : ComputableInPolyTime cube encBits encBits) :
    ComputableInPolyTime (sourceComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ)
      encBits encBits :=
  (frontierComposedContextWithCube_computableInPolyTime cube C scale u z floor c₀ c₁ t ρ hcube).of_enc_eq
    fun bits => congrArg encBits (frontierComposedContextWithCube_eq_source cube
      C scale u z floor c₀ c₁ t ρ bits).symm

attribute [local irreducible] composedContextDecisionProgram

theorem sourceComposedContextWithCube_length (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool)
    (hcube : ∀ outer point : List Bool,
      let a := List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false
      let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ a
      (cube (wirePair (wirePair source outer) point)).length =
        2*qword.length+9*Nat.clog 2 (max 2 qword.length)+4) :
    let qword := wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)
    let degrees := sourceComposedDegreeProgram C scale u z floor source
    let d := (wirePairPrefix (wirePairPrefix degrees)).length
    let D := (wirePairSuffix (wirePairPrefix degrees)).length
    (sourceComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ (wirePair source tape)).length =
      6*qword.length+4*d+2*D+19*Nat.clog 2 (max 2 qword.length)+20 := by
  simp only [sourceComposedContextWithCube, wirePairPrefix_wirePair, wirePair_length, hcube]
  simp only [sourceComposedSamplerProgram, frontierComposedConfig_eq_source,
    frontierComposedSampler, frontierComposedDecode,
    frontierPrimeEncodeValue_eq, wirePairPrefix_wirePair,wirePairSuffix_wirePair,frontierPrimeRankVectorBits_length,primeEncodeValue_length,Cslib.BitString.length_lowBits]
  simp only [sourceComposedConfigProgram, wirePairPrefix_wirePair]
  omega

/-- The context length is at most `K · A^(c₁+2)`, where `A` is the answer bit budget
`composedAnswerBitBudget` and `K` depends only on `c₀`, `c₁` and `ρ`. -/
theorem composedContextLength_le_answer
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source : List Bool) :
    let qword := wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)
    let degrees := sourceComposedDegreeProgram C scale u z floor source
    let d := (wirePairPrefix (wirePairPrefix degrees)).length
    let D := (wirePairSuffix (wirePairPrefix degrees)).length
    let A := composedAnswerBitBudget (Nat.clog 2 qword.length) d D
    6*qword.length+4*d+2*D+19*Nat.clog 2 (max 2 qword.length)+20 ≤
      (12*compressionFieldCoefficient c₁ ρ*(c₀+19)^(c₁+2)+45)*A^(c₁+2) := by
  let width := (sourceHSAnswerWidthProgram C scale u true source).length
  let M := max floor (Nat.clog 2 (width+2))
  let b := Nat.clog 2 M
  let mv := (z+6)*(M/b)+1
  let k := 2^(b+1)
  let m := 4*mv+4*mv+1
  let h := 4*mv*(k-1)
  let d := 6*h+1
  let D := 8*d
  let E := errorDegree h d k
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate width false)
  have hqword := compressionCubeFieldProgram_reflect 3 z floor c₀ c₁ ρ (List.replicate width false)
  simp only [List.length_replicate] at hqword
  change qword = compressionFieldProgram 3 5 c₀ c₁ ρ
    (wirePair (List.replicate m false) (wirePair (List.replicate d false) (List.replicate E false))) at hqword
  have hfield := compressionFieldProgram_prime_bounds 3 5 c₀ c₁ ρ
    (List.replicate m false) (List.replicate d false) (List.replicate E false)
  rw [← hqword] at hfield
  simp only [List.length_replicate] at hfield
  have hqprime := hfield.1
  let f := Nat.clog 2 qword.length
  let A := composedAnswerBitBudget f d D
  let count := composedAnswerCoeffCount d D
  have hf : 0 < f := Nat.clog_pos (by decide) (by have := hqprime.two_le; omega)
  have hcount : 1 ≤ count := le_max_left _ _
  have hdcount : (d+1)^2 ≤ count := (le_max_left _ _).trans (le_max_right _ _)
  have hDcount : D+1 ≤ count := (le_max_right _ _).trans (le_max_right _ _)
  have hcountA : count ≤ A := by
    exact (Nat.le_mul_of_pos_right _ hf).trans (by dsimp only [A,composedAnswerBitBudget,count]; omega)
  have hd2A : d^2 ≤ A := (Nat.pow_le_pow_left (Nat.le_succ d) 2).trans (hdcount.trans hcountA)
  have hdA : d ≤ A := (by nlinarith : d ≤ (d+1)^2).trans (hdcount.trans hcountA)
  have hDA : D ≤ A := (Nat.le_succ D).trans (hDcount.trans hcountA)
  have hfA : f ≤ A := by
    exact (Nat.le_mul_of_pos_left _ hcount).trans (by dsimp only [A,composedAnswerBitBudget,count]; omega)
  have hA : 1 ≤ A := hcount.trans hcountA
  have hmv : 1 ≤ mv := by dsimp only [mv]; omega
  have hk : 2 ≤ k := by
    dsimp only [k]
    exact Nat.le_pow (by omega)
  have hprod : mv ≤ mv*(k-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hm : m ≤ d := by dsimp only [m,d,h]; nlinarith
  have hkd : k ≤ d := by
    have hprod' : k-1 ≤ mv*(k-1) := Nat.le_mul_of_pos_left _ hmv
    have hkone : k-1+1=k := Nat.sub_add_cancel (by omega)
    dsimp only [d,h]
    nlinarith
  have hhd : h ≤ d := by dsimp only [d]; omega
  have hE : E ≤ 6*A := by
    dsimp only [E,errorDegree]
    rw [max_eq_right hhd]
    calc
      6*d*k ≤ 6*d^2 := by nlinarith [Nat.mul_le_mul_left d hkd]
      _ ≤ 6*A := Nat.mul_le_mul_left 6 hd2A
  have hbase : 3+5+m+d+c₀+E+3 ≤ (c₀+19)*A := by
    have hmA := hm.trans hdA
    nlinarith
  have hq : qword.length ≤ 2*compressionFieldCoefficient c₁ ρ*(c₀+19)^(c₁+2)*A^(c₁+2) := by
    calc
      qword.length ≤ 2*compressionFieldThreshold 3 5 m d c₀ c₁ E ρ := hfield.2.2
      _ ≤ 2*compressionFieldCoefficient c₁ ρ*((c₀+19)*A)^(c₁+2) := by
        dsimp only [compressionFieldThreshold]
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*compressionFieldCoefficient c₁ ρ)
          (Nat.pow_le_pow_left hbase (c₁+2))
      _ = _ := by rw [mul_pow]; ring
  rw [sourceComposedDegreeProgram_eq C scale u z floor source rfl]
  simp only [wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
  simp only [sourceComposedConfigProgram, wirePairPrefix_wirePair]
  change 6*qword.length+4*d+2*D+19*Nat.clog 2 (max 2 qword.length)+20 ≤
    (12*compressionFieldCoefficient c₁ ρ*(c₀+19)^(c₁+2)+45)*A^(c₁+2)
  rw [max_eq_right hqprime.two_le]
  have hAp : A ≤ A^(c₁+2) := Nat.le_pow (by omega)
  change 6*qword.length+4*d+2*D+19*f+20 ≤ _
  nlinarith

/-- The composed context decision implements the first compression for any well-formed emitter. -/
theorem sourceComposedContextWithCube_of_acceptTuple (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source tape : List Bool) {a : ℕ} [NeZero a]
    (ha : (sourceHSAnswerWidthProgram C scale u true source).length=a) :
    let M := max floor (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let d₀ := (z+6)*(M/b)
    let mv := d₀+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let D := 8*d
    let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
    let rr := (sourceHSOuterRandomRuler C scale u source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k≤qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 3<k)
        (haa : a≤k^d₀) (s : ComposedSample (ZMod qword.length) m rr r₂ 3 5),
        sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) =
          wirePair qword (primeComposedSampleBits s) →
        qword.length^N≤(sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length →
        ∀ (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv →
            Cube.Addr (primeCubeGrid qword.length k hcap) mv)
          (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length),
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let circuit := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
        (∀ (x : Fin N → ZMod qword.length) (y : Fin 5 → ZMod qword.length),
          primeCubeDecisionProgram (wirePair (cube (wirePair (wirePair source (List.ofFn s.outer))
            (primeVectorBits x))) (primeVectorBits y)) = [true] ↔ circuit.acceptTuple x y) →
        ∀ (Q : Type) (question : RandTape rr → Fin 3 → Q) (answers : List Bool),
          composedContextDecisionProgram (wirePair
            (sourceComposedContextWithCube
              cube
              C scale u z floor c₀ c₁ t ρ (wirePair source tape)) answers) = [true] ↔
            composedAccept V (cubeBlockProjection tag) question (fun _ : RandTape rr => circuit)
              (constComposedProvers (ZMod qword.length) d D (fun i : Fin 6 =>
                primeComposedAnswerDecode d D (primeAnswerAt qword.length d D answers i.val))) s := by
  dsimp only
  intro hq hcap hH hp haa s hsample hcover lit pol hcube
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let M := max floor (Nat.clog 2 (a+2))
  let b := Nat.clog 2 M
  let d₀ := (z+6)*(M/b)
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let d := 6*(N*(k-1))+1
  let D := 8*d
  let rr := (sourceHSOuterRandomRuler C scale u source).length
  let e := primeCubeGridEquiv qword.length k hcap
  let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
  let circuit := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
  change ∀ (Q : Type) (question : RandTape rr → Fin 3 → Q) (answers : List Bool),
    composedContextDecisionProgram (wirePair
            (sourceComposedContextWithCube
              cube
              C scale u z floor c₀ c₁ t ρ (wirePair source tape)) answers) = [true] ↔
      composedAccept V (cubeBlockProjection tag) question (fun _ : RandTape rr => circuit)
        (constComposedProvers (ZMod qword.length) d D (fun i : Fin 6 =>
          primeComposedAnswerDecode d D (primeAnswerAt qword.length d D answers i.val))) s
  intro Q question answers
  have hqconfig : wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)=qword := by
    simp only [sourceComposedConfigProgram, wirePairPrefix_wirePair,ha]
    rfl
  have hcapconfig : wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix
      (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)))) =
        sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source := by
    simp only [sourceComposedConfigProgram, wirePairSuffix_wirePair]
  let curve := primeAnswerAt qword.length d D answers 5
  let y : Fin 5 → ZMod qword.length := fun i => MvPolynomial.eval
    (fun _ : Fin 1 => ((i.val+1 : ℕ) : ZMod qword.length))
    (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := qword.length) d D curve))
  have hpoint := primePointSamplerProgram_zmod t qword (List.replicate N false)
    (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source) rfl
    (by simp only [List.length_replicate]; rfl) hcover s.inner
  have hforced := primeForcedCurveValuesProgram_eq 5 0 d D qword (List.replicate D false) rfl
    (by simp only [List.length_replicate]) curve
  simp only [Nat.zero_add] at hforced
  have hcubeAt := hcube (primePointSampler qword.length N t s.inner) y
  simp only [composedContextDecisionProgram, sourceComposedContextWithCube, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [sourceComposedDegreeProgram_eq C scale u z floor source ha,hqconfig,hcapconfig,hsample]
  simp only [primeComposedSampleBits_eq_wirePair, wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
  rw [hpoint,hforced]
  simp only [List.cons.injEq, and_true, decide_eq_true_eq]
  have hblock := primeBlockChecksProgram_eq 3 d D qword
    (List.replicate d false) (List.replicate D false)
    rfl (by simp only [List.length_replicate]) (by simp only [List.length_replicate])
  rw [hblock, hcubeAt]
  rw [primePointChecksProgram_zmod d D qword (List.replicate d false) (List.replicate D false)
      rfl (by simp only [List.length_replicate]) (by simp only [List.length_replicate])]
  simp only [List.cons.injEq,and_true,decide_eq_true_eq]
  simp only [composedAccept,constComposedProvers,curveValue,planeValue,blockIdx_val,pointIdx_val,
    planeIdx_val,curveIdx_val,curveCoord_castSucc,forcedCoord,Fin.val_natAdd,Fin.val_castAdd,
    V,tapeCircuitVerifier,decide_eq_true_eq]
  simp only [and_assoc]
  rfl

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeComposedContext_accepts
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (hfloor : 4 ≤ floor)
    (source tape : List Bool) [NeZero (frontierHSPaddedAnswerWidth C scale u source)] :
    let a := frontierHSPaddedAnswerWidth C scale u source
    let M := max floor (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let d₀ := (z+6)*(M/b)
    let mv := d₀+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let D := 8*d
    let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
    let rr := (sourceHSOuterRandomRuler C scale u source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k≤qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 3<k)
        (haa : a≤k^d₀) (s : ComposedSample (ZMod qword.length) m rr r₂ 3 5),
        sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) =
          wirePair qword (primeComposedSampleBits s) →
        qword.length^N≤(sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length →
        let c := frontierHSAnswerCircuit circuits C scale u source (List.ofFn s.outer)
        ∀ (hW : 3 * a + c.code.1.length ≤ k ^ d₀),
        let grid := primeCubeGrid qword.length k hcap
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let clause (addr : Cube.Addr grid mv) :=
          frontierCircuitCNFClauseAtRank c (cubeRankEquiv e mv addr).val
        let lit : Fin 3 → Cube.Addr grid mv → Cube.Addr grid mv :=
          fun j addr => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause addr))
        let pol : Fin 3 → Cube.Addr grid mv → ZMod qword.length :=
          fun j addr => polVal ((frontierCircuitThreeCNF c).pol j (clause addr))
        let circuit := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
        ∀ (Q : Type) (question : RandTape rr → Fin 3 → Q) (answers : List Bool),
          composedContextDecisionProgram (wirePair
            (sourceComposedContextWithCube
              (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
              C scale u z floor c₀ c₁ t ρ (wirePair source tape)) answers) = [true] ↔
            composedAccept V (cubeBlockProjection tag) question (fun _ : RandTape rr => circuit)
              (constComposedProvers (ZMod qword.length) d D (fun i : Fin 6 =>
                primeComposedAnswerDecode d D (primeAnswerAt qword.length d D answers i.val))) s := by
  dsimp only
  intro hq hcap hH hp haa s hsample hcover hW
  let a := frontierHSPaddedAnswerWidth C scale u source
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let c := frontierHSAnswerCircuit circuits C scale u source (List.ofFn s.outer)
  have ha : (sourceHSAnswerWidthProgram C scale u true source).length = a :=
    (frontierHSPaddedAnswerWidth_eq_source C scale u source).symm
  apply sourceComposedContextWithCube_of_acceptTuple
    (frontierHSAnswerCubeContext circuits C scale u z floor c₀ c₁ ρ)
    C scale u z floor c₀ c₁ t ρ source tape ha hq hcap hH hp haa s hsample hcover
  intro x y
  simp only [frontierHSAnswerCubeContext_packet]
  exact frontierNativeScheduledCube_acceptTuple z floor c₀ c₁ ρ hfloor rfl rfl rfl
    hcap hH hp haa c hW x y

end BinaryPolynomial
end PCP.HarshaSudan
