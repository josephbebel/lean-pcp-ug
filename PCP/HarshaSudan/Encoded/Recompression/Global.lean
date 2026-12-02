import PCP.HarshaSudan.Encoded.Recompression.Decision
import PCP.HarshaSudan.Encoded.Composition.Profiles

/-!
# The source circuit family and the global provers of the second compression

`sourceRecompressedCircuit` is the cube circuit at each outer tape, read off from the
polynomial-time literal-routing program `sourceComposedCubeCoordinateProgram`; it equals the cube
circuit placed from the decoded source circuit (`sourceRecompressedCircuit_eq`).
`sourceRecompressedDecisionProgram_global` shows that the verdict on the answers of a bit-string
strategy, each prover answering its own encoded question, is `composedAccept` of Arora–Sudan §B.2
for this circuit family and the decoded provers `primeWordComposedProvers`.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

attribute [local irreducible] sourceRecompressedConfigProgram sourceRecompressedGeometryProgram
  sourceRecompressedCurveProgram sourceRecompressedQuestionProgram
  sourceComposedConfigProgram sourceComposedDegreeProgram compressionCubeFieldProgram
  sourceComposedQuestionProgram sourceComposedRandomnessProgram sourceRecompressedSamplerProgram
  sourceRecompressedCapProgram tapeCircuitVerifier cubeBlockProjection primeWordComposedProvers
  primeComposedAnswerDecode primeAnswerAt


open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeRecompressedDecision_global
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor₂ : 4 ≤ floor₂)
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
      ∀ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 6 < k),
        ∀ haa : a ≤ k^d₀, ∀ s : ComposedSample (ZMod qword.length) m rr r₂ 6 5,
        sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape) =
          wirePair qword (primeComposedSampleBits s) →
        qword.length^N ≤ (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length →
        let c (outer : RandTape rr) := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
          C scale u z floor c₀ c₁ t ρ source (List.ofFn outer)
        ∀ hW : ∀ outer, 6 * a + (c outer).code.1.length ≤ k ^ d₀,
        let e := primeCubeGridEquiv qword.length k hcap
        let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun j => e ⟨j.val,j.isLt.trans hp⟩
        let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
          (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t₂)
        let clause (addr : Cube.Addr (primeCubeGrid qword.length k hcap) mv) :=
          (cubeRankEquiv e mv addr).val
        let family (outer : RandTape rr) := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
          (fun j addr => cubeWireLocation e hp haa (hW outer) ((frontierCircuitThreeCNF (c outer)).lit j
            (frontierCircuitCNFClauseAtRank (c outer) (clause addr))))
          (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j
            (frontierCircuitCNFClauseAtRank (c outer) (clause addr))))
        ∀ answer : Fin 9 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
          let answers := (List.ofFn fun i : Fin 9 => List.ofFn (answer i
            (sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i
              (wirePair source tape)))).flatten
          frontierNativeRecompressedDecision sourceCircuits decisionCircuits
            C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
            (wirePair source (wirePair tape answers)) = [true] ↔
            composedAccept V (cubeBlockProjection tag)
              (fun R i => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R)))
              family
              (primeWordComposedProvers qword d D answer) s := by
  dsimp only
  let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
  have ha : sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source = a :=
    (frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t ρ source).symm
  intro hq hcap hH hp haa s hsample hcover hW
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
  let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun i => e ⟨i.val,i.isLt.trans hp⟩
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t₂)
  let c (outer : RandTape rr) := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ source (List.ofFn outer)
  let clause (outer : RandTape rr) (addr : Cube.Addr (primeCubeGrid qword.length k hcap) mv) :=
    frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e mv addr).val
  let lit := fun j addr => cubeWireLocation e hp haa (hW s.outer)
    ((frontierCircuitThreeCNF (c s.outer)).lit j (clause s.outer addr))
  let pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length :=
    fun j addr => polVal ((frontierCircuitThreeCNF (c s.outer)).pol j (clause s.outer addr))
  let circuit := fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
  let family (outer : RandTape rr) := cubeCircuit (primeCubeGrid qword.length k hcap) hH mv
    (fun j addr => cubeWireLocation e hp haa (hW outer)
      ((frontierCircuitThreeCNF (c outer)).lit j (clause outer addr)))
    (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j (clause outer addr)))
  let question := fun (R : RandTape rr) (i : Fin 6) => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i
    (wirePair source (List.ofFn R))
  have hgeometry' := sourceRecompressedGeometryProgram_correct C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
  dsimp only at hgeometry'
  rw [ha] at hgeometry'
  have hgeometry := hgeometry' hq hcap hH hp s hsample hcover lit pol
  have hqconfig : wirePairPrefix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) = qword := by
    simp only [sourceRecompressedConfigProgram, wirePairPrefix_wirePair,ha]
    rfl
  have hmword : (wirePairPrefix (wirePairSuffix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))).length = m := by
    simp only [sourceRecompressedConfigProgram, ha,compressionGeometryProgram_reflect,
      wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
    change 8*mv+1 = m
    dsimp only [m]
    omega
  have hcurve := sourceRecompressedCurveProgram_correct C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    source tape qword V (cubeBlockProjection tag) circuit s hqconfig hmword hsample hgeometry
  have hqueries := fun slot => sourceRecompressedQuestionProgram_correct C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape qword V (cubeBlockProjection tag) circuit s
    hqconfig hmword hsample hcurve slot
  intro answer
  have hn := frontierNativeRecompressedDecision_accepts sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ source tape
    hq hcap hH hp haa s hsample hcover (hW s.outer) (List Bool) question ((List.ofFn fun i : Fin 9 => List.ofFn (answer i
      (sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i
        (wirePair source tape)))).flatten)
  have hprofile := primeWordComposedProvers_accepts_flatten qword d D V (cubeBlockProjection tag)
    question circuit answer s
    (fun slot => sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot
      (wirePair source tape)) hqueries
  have hlast := composedAccept_circuit_congr V (cubeBlockProjection tag) question circuit family
    (primeWordComposedProvers qword d D answer) s rfl
  exact (hn.trans hprofile).trans hlast

end PCP.HarshaSudan.BinaryPolynomial
