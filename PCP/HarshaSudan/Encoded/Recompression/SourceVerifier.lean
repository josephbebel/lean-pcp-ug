import PCP.HarshaSudan.Encoded.Proof.Verifier
import PCP.HarshaSudan.Encoded.Cube.Honest
import PCP.HarshaSudan.Encoded.Recompression.Global
import PCP.HarshaSudan.Encoded.Proof.Global
import PCP.HarshaSudan.Encoded.Proof.Honest
import PCP.HarshaSudan.Encoded.Recompression.Honest

/-!
# Completeness of the second compression

An accepting strategy for the six-prover verifier gives a proof string that the
recompressed Frontier verifier accepts on every tape.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

attribute [local irreducible] compressionCubeFieldProgram compressionFieldProgram
  compressionFieldThreshold compressionFieldCoefficient compressionGeometryProgram
  cubeCircuit
  sourceComposedConfigProgram sourceComposedDegreeProgram
  sourceRecompressedConfigProgram sourceRecompressedGeometryProgram sourceRecompressedCurveProgram
  sourceRecompressedQuestionProgram
  sourceRecompressedProofWidthValue


attribute [local irreducible] frontierNativeRecompressedDecision frontierNativeComposedCircuitAtTape
  frontierRecompressedProofAnswers in
open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeRecompressedProofDecision_complete
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (hf : ∀ w : List Bool, (decisionCircuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierComposedContextDecision w)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor₂ : 4 ≤ floor₂)
    (source : List Bool) [NeZero (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)]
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
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate a false)
    let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t₂
    ∀ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      ∀ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty)
        (hp : 6 < k) (hnodes : 5+6 < qword.length),
        a ≤ k^d₀ →
        qword.length^N ≤ (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length →
        let rProof := Nat.clog 2 (primeComposedSampleCount qword.length m rr r₂ 6 5)+(t₂+1)
        (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length = rProof →
        let sample := primeComposedSampler qword.length m rr r₂ 6 5 (t₂+1) hnodes
        (∀ R : RandTape rProof,
          sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.ofFn R)) =
          wirePair qword (primeComposedSampleBits (sample R))) →
        let c (R : RandTape rr) := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
          C scale u z floor c₀ c₁ t ρ source (List.ofFn R)
        (∀ R : RandTape rr, 6 * a + (c R).code.1.length ≤ k ^ d₀) →
        (mv*((primeCubeGrid qword.length k hcap).card-1) < Fintype.card (ZMod qword.length)) →
        Function.Injective (forcedCoord (ZMod qword.length) (5+6)) →
        ∀ strategy : Fin 6 → List Bool → Answer a,
          let question := fun (R : RandTape rr) i => sourceComposedQuestionProgram
            C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R))
          (∀ R : RandTape rr,
            frontierComposedContextDecision (wirePair (frontierComposedContextWithCube
              (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
              C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)))
              (List.ofFn (answerFlatten 6 a (fun i => strategy i (question R i))))) =
            true) →
          ∃ proof : List Bool,
            proof.length = (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ
              z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) *
              (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
                z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) ∧
            ∀ R : RandTape rProof,
              frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
              C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) =
              [true] := by
  dsimp only
  intro hq hcap hH hp hnodes haa hcover hlength hsample hW hfield hforced strategy haccept
  letI := Fact.mk hq
  obtain ⟨answer, hall⟩ := frontierNativeRecompressedCircuit_strategy
    sourceCircuits decisionCircuits hf
    C scale u z floor c₀ c₁ t ρ source _ t₂ hcap hH hp haa hfield hforced _ strategy hW haccept
  have htable := frontierRecompressedProofTable_canonical C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  dsimp only at htable
  rw [← frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t] at htable
  obtain ⟨proof, hlen, hread⟩ := htable hq answer
  refine ⟨proof, hlen, fun R => ?_⟩
  unfold frontierNativeRecompressedProofDecision
  let T := fun j => R (Fin.cast hlength j)
  have hbits : List.ofFn T = List.ofFn R := (List.ofFn_congr hlength.symm R).symm
  have hanswers := hread T
  rw [hbits] at hanswers
  rw [hanswers]
  simp only [frontierSourceRecompressedQuestion_eq_legacy C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ _ source (List.ofFn R) he hu hc hgrid hn]
  exact (frontierNativeRecompressedDecision_global sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂ source (List.ofFn R)
    hq hcap hH hp haa _ (hsample R) hcover hW answer).2 (hall _)

end PCP.HarshaSudan.BinaryPolynomial
