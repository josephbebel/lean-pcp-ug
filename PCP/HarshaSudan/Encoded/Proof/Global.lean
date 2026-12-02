import PCP.HarshaSudan.Encoded.Proof.Source
import PCP.HarshaSudan.Encoded.Recompression.Global

/-!
# Proof strings as nine-prover strategies at the canonical answer width

When the field size `q` computed for the second compression is prime, the proof-cell width
`sourceRecompressedProofWidthValue` equals `composedAnswerBitBudget ⌈log₂ q⌉ d D`, the answer width
of the composed verifier of Lemma 5 (Arora–Sudan's composition, §B.2) at the degrees `d = 6·(4·m_v·(k-1))+1` and
`D = 11d` of the second compression (`sourceRecompressedProofWidthValue_canonical`). Transporting
along this equality:

* every proof string is read, on every random tape, as the answers of a nine-prover strategy
  whose answers have that width (`sourceRecompressedProofAnswers_canonical`);
* every such strategy is realised by a proof string of length `count · width`
  (`sourceRecompressedProofTable_canonical`).
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

attribute [local irreducible] sourceComposedAnswerWidthValue sourceRecompressedProofWidthValue
  sourceRecompressedConfigProgram sourceRecompressedDegreeProgram compressionCubeFieldProgram
  sourceRecompressedQuestionProgram

/-- If the field size `q` of the second compression is prime, the proof-cell width equals
`composedAnswerBitBudget ⌈log₂ q⌉ d D`, with `d = 6·(4·m_v·(k-1))+1` and `D = 11d` computed from
the composed answer width `a`. -/
theorem sourceRecompressedProofWidthValue_canonical (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    let a := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
    let M := max floor₂ (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let mv := (z₂+6)*(M/b)+1
    let k := 2^(b+1)
    let d := 6*(4*mv*(k-1))+1
    let D := 11*d
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
    qword.length.Prime →
      sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source =
        composedAnswerBitBudget (Nat.clog 2 qword.length) d D := by
  dsimp only
  intro hq
  simp only [sourceRecompressedProofWidthValue, frontierRecompressedConfig_eq_source,
    frontierRecompressedDegreeProgram, frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t]
  simp only [sourceRecompressedConfigProgram, wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
  simp only [primeAnswerWidthValue,max_eq_right hq.two_le]

/-- The Frontier proof reader induces a nine-prover strategy at the second compression's
canonical answer width. -/
theorem frontierRecompressedProofAnswers_canonical (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source proof : List Bool) :
    let a := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
    let M := max floor₂ (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let mv := (z₂+6)*(M/b)+1
    let k := 2^(b+1)
    let d := 6*(4*mv*(k-1))+1
    let D := 11*d
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
    qword.length.Prime →
      ∃ answer : Fin 9 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
        ∀ tape : List Bool,
          frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
            (source, tape, proof) =
          (List.ofFn fun slot : Fin 9 => List.ofFn (answer slot
            (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
              z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source tape))).flatten := by
  dsimp only
  intro hq
  have hw := sourceRecompressedProofWidthValue_canonical C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source hq
  obtain ⟨answer, hread⟩ := frontierRecompressedProofAnswers_oracle C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source proof
  refine ⟨fun slot question bit => answer slot question (Fin.cast hw.symm bit), fun tape => ?_⟩
  rw [hread tape]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext slot
  exact List.ofFn_congr hw _

/-- A strategy at the canonical answer width can be realized by a Frontier proof table. -/
theorem frontierRecompressedProofTable_canonical (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    let a := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
    let M := max floor₂ (Nat.clog 2 (a+2))
    let b := Nat.clog 2 M
    let mv := (z₂+6)*(M/b)+1
    let k := 2^(b+1)
    let d := 6*(4*mv*(k-1))+1
    let D := 11*d
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
    let r := (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
    let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
    qword.length.Prime →
      ∀ answer : Fin 9 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
        ∃ proof : List Bool,
          proof.length = frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source * w ∧
          ∀ R : RandTape r,
            frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ
              z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) =
            (List.ofFn fun slot : Fin 9 => List.ofFn (answer slot
              (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
                z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source (List.ofFn R)))).flatten := by
  dsimp only
  intro hq answer
  have hw := sourceRecompressedProofWidthValue_canonical C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source hq
  obtain ⟨proof, hlen, hread⟩ := frontierRecompressedProofTable_exists C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
    (fun slot question bit => answer slot question (Fin.cast hw bit))
  refine ⟨proof, hlen, fun R => ?_⟩
  rw [hread R]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext slot
  exact (List.ofFn_congr hw.symm _).symm

attribute [local irreducible] frontierNativeRecompressedDecision frontierNativeComposedCircuitAtTape
  frontierRecompressedProofAnswers in
open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeRecompressedProofDecision_global
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor₂ : 4 ≤ floor₂)
    (source proof : List Bool) [NeZero (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)]
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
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
      ∃ answer : Fin 9 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
      ∀ (tape : List Bool) (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 6 < k),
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
        frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
            C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
            (source, tape, proof) = [true] ↔
            composedAccept V (cubeBlockProjection tag)
              (fun R i => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R)))
              family
              (primeWordComposedProvers qword d D answer) s := by
  dsimp only
  intro hq
  have hcanonical := frontierRecompressedProofAnswers_canonical C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source proof
  dsimp only at hcanonical
  rw [← frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t] at hcanonical
  obtain ⟨answer, hread⟩ := hcanonical hq
  refine ⟨answer, ?_⟩
  intro tape hcap hH hp haa sample hsample hcover hW
  unfold frontierNativeRecompressedProofDecision
  rw [hread tape]
  simp only [frontierSourceRecompressedQuestion_eq_legacy C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ _ source tape he hu hc hgrid hn]
  exact frontierNativeRecompressedDecision_global sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ source tape
    hq hcap hH hp haa sample hsample hcover hW answer

attribute [local irreducible] primeComposedSampler sourceRecompressedSamplerProgram
  frontierNativeRecompressedProofDecision frontierNativeComposedCircuitAtTape in
open Cslib.Circuits.Boolean in
theorem frontierNativeRecompressedProofDecision_eventProb
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor₂ : 4 ≤ floor₂)
    (source proof : List Bool) [NeZero (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)]
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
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
      ∀ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty)
        (hp : 6 < k) (hnodes : 5+6 < qword.length),
        ∀ haa : a ≤ k^d₀,
        qword.length^N ≤ (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length →
        let rProof := Nat.clog 2 (primeComposedSampleCount qword.length m rr r₂ 6 5)+(t₂+1)
        let sample := primeComposedSampler qword.length m rr r₂ 6 5 (t₂+1) hnodes
        (∀ R : RandTape rProof,
          sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.ofFn R)) =
          wirePair qword (primeComposedSampleBits (sample R))) →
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
        ∃ answer : Fin 9 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D),
          Probability.eventProb (fun R : RandTape rProof =>
            frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
              C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) =
            [true]) ≤
          composedAcceptanceProb V (cubeBlockProjection tag)
            (fun R i => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R)))
            family
            (primeWordComposedProvers qword d D answer) + (1 : ℝ)/2^(t₂+1) := by
  dsimp only
  intro hq hcap hH hp hnodes haa hcover hsample hW
  letI := Fact.mk hq
  obtain ⟨answer, hglobal⟩ := frontierNativeRecompressedProofDecision_global sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ source proof
    he hu hc hgrid hn hq
  refine ⟨answer, ?_⟩
  unfold composedAcceptanceProb
  refine le_trans (le_of_eq (congrArg Probability.eventProb (funext fun R => ?_)))
    (primeComposedSampler_eventProb _ _ _ _ _ _ _ hnodes _)
  exact propext (hglobal (List.ofFn R) hcap hH hp haa _ (hsample R) hcover hW)

end PCP.HarshaSudan.BinaryPolynomial
