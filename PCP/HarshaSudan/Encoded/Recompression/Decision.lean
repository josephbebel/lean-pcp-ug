import PCP.HarshaSudan.Encoded.Recompression.Questions
import PCP.HarshaSudan.Encoded.Recompression.FrontierCube
import PCP.HarshaSudan.Encoded.Recompression.FrontierDecision

/-!
# The verdict of the second compression

`sourceRecompressedDecisionProgram` is the polynomial-time decision of the second compression on
the nine answers (six block answers, then the point, plane and curve answers): it runs the six
block checks, the point checks, and the cube-circuit check on the inner point and the five curve
values at the forced coordinates, decoding all answers with the canonical decoder at degrees `d`
and `D = 11 * d`. The native decision uses the Frontier cube circuit at the sampled outer tape.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSafra AroraSudan

open Cslib.Circuits.Boolean in
theorem frontierNativeRecompressedCube_acceptTuple (emit : List Bool → List Bool)
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ : ℕ) (ρ₂ : ℝ)
    (hfloor : 4 ≤ floor₂) (source tape : List Bool)
    {a q k d : ℕ} [Fact q.Prime] [NeZero (6 * a)]
    (ha : frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source = a)
    (hk : 2 ^ (Nat.clog 2 (max floor₂ (Nat.clog 2 (a + 2))) + 1) = k)
    (hd : (z₂ + 6) * (max floor₂ (Nat.clog 2 (a + 2)) /
      Nat.clog 2 (max floor₂ (Nat.clog 2 (a + 2)))) = d)
    (hq : (compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)).length = q)
    (hcap : k ≤ q) (hgrid : (primeCubeGrid q k hcap).Nonempty) (hp : 6 < k) (haa : a ≤ k ^ d)
    (c : Cslib.Circuits.Circuit signature (6 * a) 1) (hW : 6 * a + c.code.1.length ≤ k ^ d)
    (hcode : emit (wirePair source tape) = frontierCircuitBits (6 * a, c.code))
    (x : Fin (4 * (d + 1)) → ZMod q) (y : Fin 5 → ZMod q) :
    let grid := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let clause (addr : Cube.Addr grid (d + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (d + 1) addr).val
    let lit : Fin 3 → Cube.Addr grid (d + 1) → Cube.Addr grid (d + 1) :=
      fun j addr => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause addr))
    let pol : Fin 3 → Cube.Addr grid (d + 1) → ZMod q :=
      fun j addr => polVal ((frontierCircuitThreeCNF c).pol j (clause addr))
    frontierNativeRecompressedCube emit C scale u z floor c₀ c₁ ρ z₂ floor₂ c₂₀ c₂₁ ρ₂
      (wirePair (wirePair source tape) (wirePair (primeVectorBits x) (primeVectorBits y))) = [true] ↔
      (cubeCircuit grid hgrid (d + 1) lit pol).acceptTuple x y := by
  simp only [frontierNativeRecompressedCube, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    ha, hcode, List.cons.injEq, and_true]
  have h := frontierNativeScheduledCube_acceptTuple z₂ floor₂ c₂₀ c₂₁ ρ₂ hfloor
    hk hd hq hcap hgrid hp haa c hW x y
  simp only [← frontierPrimeCubeDecision_eq_program] at h
  rw [show ∀ b : Bool, ((if b then [true] else [false]) = [true]) ↔ b = true from
    fun b => by cases b <;> decide] at h
  exact h

/-- The degrees of the second compression, in unary: `wirePair (wirePair d (11 * d)) N`, where
`d = 6 * (N * (k - 1)) + 1`, `N = 4 * mv` is the inner point dimension and `k` the grid size. -/
noncomputable def sourceRecompressedDegreeProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ : ℕ) (source : List Bool) : List Bool :=
  frontierRecompressedDegreeProgram C scale u z floor c₀ c₁ ρ z₂ floor₂ source

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedDegreeValues_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ : ℕ) :
    ComputableInPolyTime (fun source =>
      let degrees := sourceRecompressedDegreeProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ source
      ((wirePairPrefix (wirePairPrefix degrees)).length,
        (wirePairSuffix (wirePairPrefix degrees)).length, (wirePairSuffix degrees).length))
      encBits (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) :=
  frontierRecompressedDegreeValues_computableInPolyTime C scale u z floor c₀ c₁ ρ z₂ floor₂

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedDegreeProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ : ℕ) :
    ComputableInPolyTime (sourceRecompressedDegreeProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂)
      encBits encBits :=
  frontierRecompressedDegreeProgram_computableInPolyTime C scale u z floor c₀ c₁ ρ z₂ floor₂


theorem sourceRecompressedDegreeProgram_eq (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ : ℕ) (source : List Bool) {a : ℕ}
    (ha : sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source=a) :
    let M := max floor₂ (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let mv := (z₂+6)*(M/b)+1
    let k := 2^(b+1)
    let d := 6*(4*mv*(k-1))+1
    sourceRecompressedDegreeProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ source=
      wirePair (wirePair (List.replicate d false) (List.replicate (11*d) false)) (List.replicate (4*mv) false) := by
  simp only [sourceRecompressedDegreeProgram, frontierRecompressedDegreeProgram,
    frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t, ha]

/-- The decision of the second compression on input `wirePair source (wirePair tape answers)`: the
conjunction of the six block checks, the point checks, and the cube-circuit check. -/
noncomputable def sourceRecompressedDecisionWithCube (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (bits : List Bool) : List Bool :=
  frontierRecompressedDecisionWithCube cube C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ bits

theorem sourceRecompressedDecisionWithCube_eq_program (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (bits : List Bool) :
    sourceRecompressedDecisionWithCube cube C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ bits =
  let source := wirePairPrefix bits
  let tape := wirePairPrefix (wirePairSuffix bits)
  let answers := wirePairSuffix (wirePairSuffix bits)
  let config := sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let qword := wirePairPrefix config
  let cap := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))
  let degrees := sourceRecompressedDegreeProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ source
  let dword := wirePairPrefix (wirePairPrefix degrees)
  let Dword := wirePairSuffix (wirePairPrefix degrees)
  let decisionConfig := wirePair qword (wirePair dword Dword)
  let sample := wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape))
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
  [blockCheck && (pointCheck && decide (cubeCheck = [true]))] := by
  simp only [sourceRecompressedDecisionWithCube, frontierRecompressedDecisionWithCube,
    frontierRecompressedConfig_eq_source, sourceRecompressedDegreeProgram, sourceRecompressedSamplerProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]

attribute [local irreducible] sourceRecompressedConfigProgram sourceRecompressedDegreeProgram
  sourceRecompressedSamplerProgram primePointSamplerProgram
  primePointChecksProgram primeBlockChecksProgram primeAnswerAt primeForcedCurveValuesProgram
  frontierPrimePointCheck frontierPrimeBlockCheck frontierPrimeForcedCurveValuesProgram

attribute [local irreducible] sourceRecompressedCapProgram

theorem sourceRecompressedDecisionWithCube_of_acceptTuple (cube : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source tape : List Bool) {a : ℕ} [NeZero a]
    (ha : sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source=a) :
    let M := max floor₂ (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let d₀ := (z₂+6)*(M/b)
    let mv := d₀+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let D := 11*d
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
    let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t₂
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k≤qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 6<k)
        (haa : a≤k^d₀) (s : ComposedSample (ZMod qword.length) m rr r₂ 6 5),
        sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)=
          wirePair qword (primeComposedSampleBits s) →
        qword.length^N≤(sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length →
        ∀ (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv →
            Cube.Addr (primeCubeGrid qword.length k hcap) mv)
          (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length),
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let circuit := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t₂)
        (∀ (x : Fin N → ZMod qword.length) (y : Fin 5 → ZMod qword.length),
          cube (wirePair (wirePair source (List.ofFn s.outer))
            (wirePair (primeVectorBits x) (primeVectorBits y))) = [true] ↔ circuit.acceptTuple x y) →
        ∀ (Q : Type) (question : RandTape rr → Fin 6 → Q) (answers : List Bool),
          sourceRecompressedDecisionWithCube
      cube
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
              (wirePair source (wirePair tape answers))=[true] ↔
            composedAccept V (cubeBlockProjection tag) question (fun _ : RandTape rr => circuit)
              (constComposedProvers (ZMod qword.length) d D (fun i : Fin 9 =>
                primeComposedAnswerDecode d D (primeAnswerAt qword.length d D answers i.val))) s := by
  dsimp only
  intro hq hcap hH hp haa s hsample hcover lit pol hcube
  let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let M := max floor₂ (Nat.clog 2 (a+2))
  let b := Nat.clog 2 M
  let d₀ := (z₂+6)*(M/b)
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let d := 6*(N*(k-1))+1
  let D := 11*d
  let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
  let e := primeCubeGridEquiv qword.length k hcap
  let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
  let circuit := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t₂)
  change ∀ (Q : Type) (question : RandTape rr → Fin 6 → Q) (answers : List Bool),
    sourceRecompressedDecisionWithCube
      cube
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
      (wirePair source (wirePair tape answers))=[true] ↔
      composedAccept V (cubeBlockProjection tag) question (fun _ : RandTape rr => circuit)
        (constComposedProvers (ZMod qword.length) d D (fun i : Fin 9 =>
          primeComposedAnswerDecode d D (primeAnswerAt qword.length d D answers i.val))) s
  intro Q question answers
  have hqconfig : wirePairPrefix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)=qword := by
    simp only [sourceRecompressedConfigProgram, wirePairPrefix_wirePair,ha]
    rfl
  have hcapconfig : wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix
      (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)))) =
        sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source := by
    simp only [sourceRecompressedConfigProgram, wirePairSuffix_wirePair]
  let curve := primeAnswerAt qword.length d D answers 8
  let y : Fin 5 → ZMod qword.length := fun i => MvPolynomial.eval
    (fun _ : Fin 1 => ((i.val+1 : ℕ) : ZMod qword.length))
    (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := qword.length) d D curve))
  have hpoint := primePointSamplerProgram_zmod t₂ qword (List.replicate N false)
    (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) rfl
    (by simp only [List.length_replicate]; rfl) hcover s.inner
  have hforced := primeForcedCurveValuesProgram_eq 5 0 d D qword (List.replicate D false) rfl
    (by simp only [List.length_replicate]) curve
  simp only [Nat.zero_add] at hforced
  have hcubeAt := hcube (primePointSampler qword.length N t₂ s.inner) y
  have flag (b : Bool) : b = decide ((if b then [true] else [false]) = [true]) := by
    cases b <;> rfl
  have hbcheck (v : List Bool) :
      frontierPrimeBlockCheck 6 v = decide (primeBlockChecksProgram 6 v = [true]) :=
    (flag _).trans (congrArg (fun w => decide (w = [true])) (frontierPrimeBlockCheck_eq_program 6 v))
  have hpcheck (v : List Bool) :
      frontierPrimePointCheck v = decide (primePointChecksProgram v = [true]) :=
    (flag _).trans (congrArg (fun w => decide (w = [true])) (frontierPrimePointCheck_eq_program v))
  simp only [sourceRecompressedDecisionWithCube_eq_program, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hbcheck, hpcheck,
    frontierPrimeForcedCurveValuesProgram_eq_program, frontierPrimePointSampler_eq_program]
  rw [sourceRecompressedDegreeProgram_eq C scale u z floor c₀ c₁ t ρ z₂ floor₂ source ha,hqconfig,hcapconfig,hsample]
  simp only [primeComposedSampleBits_eq_wirePair, wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
  rw [hpoint,hforced]
  simp only [List.cons.injEq, Bool.and_eq_true, and_true, decide_eq_true_eq]
  have hblock := primeBlockChecksProgram_eq 6 d D qword
    (List.replicate d false) (List.replicate D false)
    rfl (by simp only [List.length_replicate]) (by simp only [List.length_replicate])
  rw [hblock, hcubeAt]
  rw [primePointChecksProgram_zmod d D qword (List.replicate d false) (List.replicate D false)
      rfl (by simp only [List.length_replicate]) (by simp only [List.length_replicate])]
  simp only [List.cons.injEq, and_true, decide_eq_true_eq]
  simp only [composedAccept,constComposedProvers,curveValue,planeValue,blockIdx_val,pointIdx_val,
    planeIdx_val,curveIdx_val,curveCoord_castSucc,forcedCoord,Fin.val_natAdd,Fin.val_castAdd,
    V,tapeCircuitVerifier,decide_eq_true_eq]
  simp only [and_assoc]
  rfl

open Cslib.Circuits.Boolean in
theorem frontierNativeRecompressedDecision_accepts
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor : 4 ≤ floor₂)
    (source tape : List Bool) [NeZero (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)] :
    let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
    let M := max floor₂ (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let d₀ := (z₂+6)*(M/b)
    let mv := d₀+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let D := 11*d
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
    let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t₂
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k≤qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 6<k)
        (haa : a≤k^d₀) (s : ComposedSample (ZMod qword.length) m rr r₂ 6 5),
        sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)=
          wirePair qword (primeComposedSampleBits s) →
        qword.length^N≤(sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length →
        let c := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
          C scale u z floor c₀ c₁ t ρ source (List.ofFn s.outer)
        ∀ (hW : 6 * a + c.code.1.length ≤ k ^ d₀),
        let grid := primeCubeGrid qword.length k hcap
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let clause (addr : Cube.Addr grid mv) :=
          frontierCircuitCNFClauseAtRank c (cubeRankEquiv e mv addr).val
        let lit : Fin 3 → Cube.Addr grid mv → Cube.Addr grid mv :=
          fun j addr => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause addr))
        let pol : Fin 3 → Cube.Addr grid mv → ZMod qword.length :=
          fun j addr => polVal ((frontierCircuitThreeCNF c).pol j (clause addr))
        let circuit := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t₂)
        ∀ (Q : Type) (question : RandTape rr → Fin 6 → Q) (answers : List Bool),
          frontierNativeRecompressedDecision sourceCircuits decisionCircuits
            C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
            (wirePair source (wirePair tape answers))=[true] ↔
            composedAccept V (cubeBlockProjection tag) question (fun _ : RandTape rr => circuit)
              (constComposedProvers (ZMod qword.length) d D (fun i : Fin 9 =>
                primeComposedAnswerDecode d D (primeAnswerAt qword.length d D answers i.val))) s := by
  dsimp only
  intro hq hcap hH hp haa s hsample hcover hW
  let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
  let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let emit := frontierNativeComposedCircuitCode sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ
  let c := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ source (List.ofFn s.outer)
  have ha : sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source = a :=
    (frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t ρ source).symm
  simp only [frontierNativeRecompressedDecision, ← sourceRecompressedDecisionWithCube_eq_program]
  apply sourceRecompressedDecisionWithCube_of_acceptTuple
    (frontierNativeRecompressedCube emit C scale u z floor c₀ c₁ ρ z₂ floor₂ c₂₀ c₂₁ ρ₂)
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape ha
    hq hcap hH hp haa s hsample hcover
  intro x y
  exact frontierNativeRecompressedCube_acceptTuple emit C scale u z floor c₀ c₁ ρ z₂ floor₂ c₂₀ c₂₁ ρ₂
    hfloor source (List.ofFn s.outer) rfl rfl rfl rfl hcap hH hp haa c hW
    (frontierNativeComposedCircuitAtTape_bits sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ source (List.ofFn s.outer)) x y

end PCP.HarshaSudan.BinaryPolynomial
