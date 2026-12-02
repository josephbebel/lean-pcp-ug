import PCP.HarshaSudan.Encoded.Composition.Context
import PCP.HarshaSudan.Encoded.Composition.Strategies
import PCP.HarshaSudan.Encoded.Composition.FrontierWidth
import PCP.HarshaSudan.Encoded.Composition.FrontierCubeContext
import PCP.HarshaSudan.Encoded.Composition.Global
import PCP.HarshaSudan.Encoded.Proof.Honest

/-!
# Answer width and cube literals for the second compression

The second answer compression applies Arora–Sudan's Lemma 31 again, now with the six provers of
the first compression as the outer verifier. This file supplies two ingredients:
`sourceComposedAnswerWidthValue`, the answer bit budget of the first composed verifier, and
`sourceComposedCubeCoordinateProgram`, which computes each literal of the cube arithmetization of
the six-answer decision circuit. Input wires keep the tag of the prover they belong to, and
auxiliary wires use one reserved tag. The module
`PCP.HarshaSudan.Encoded.Recompression.SourceVerifier` combines these with the field schedule,
sampler and arithmetization for `p = 6`.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The answer bit budget `composedAnswerBitBudget` of the first composed verifier, at the field
size and degrees computed from the source. -/
noncomputable def sourceComposedAnswerWidthValue
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source : List Bool) : ℕ :=
  let qword := wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)
  let degrees := sourceComposedDegreeProgram C scale u z floor source
  composedAnswerBitBudget (Nat.clog 2 qword.length)
    (wirePairPrefix (wirePairPrefix degrees)).length (wirePairSuffix (wirePairPrefix degrees)).length

attribute [local irreducible] sourceComposedConfigProgram sourceComposedDegreeProgram
theorem frontierComposedAnswerWidth_eq_source (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (source : List Bool) :
    frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source =
      sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source := by
  simp only [frontierComposedAnswerWidth, frontierHSPaddedAnswerWidth_eq_source,
    sourceComposedAnswerWidthValue, sourceComposedDegreeProgram, sourceComposedConfigProgram, compressionGeometryProgram_reflect, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedAnswerWidthValue_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ)
      encBits Turing.MultiTapeTM.encUnary :=
  (frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ).of_enc_eq fun s =>
    congrArg Turing.MultiTapeTM.encUnary
      (frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t ρ s).symm

open Cslib.Circuits.Boolean Turing.MultiTapeTM UniqueGames.DKKMS in
theorem frontierNativeComposedCircuit_size_bound
    (decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (c₀ c₁ : ℕ) (ρ : ℝ)
    (hd : ComputableInPolyTime (fun n => (decisionCircuits n).code) encUnary encCode) :
    ∃ exp : ℕ, ∀ (sourceCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
      (C scale u z floor t : ℕ) (source tape : List Bool),
      (frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
        C scale u z floor c₀ c₁ t ρ source tape).code.1.length ≤
        (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source + 2) ^ exp := by
  let K := 12 * compressionFieldCoefficient c₁ ρ * (c₀ + 19) ^ (c₁ + 2) + 45
  obtain ⟨exp, hbound⟩ := frontierCircuit_bound_after_binding decisionCircuits hd
    (2 * K + 9) (c₁ + 2)
  refine ⟨exp, ?_⟩
  intro sourceCircuits C scale u z floor t source tape
  let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
  let bits := wirePair source tape
  let cube := frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ
  let context := frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ bits
  let fixed := wirePair context []
  let n := fixed.length + 6 * a
  have hctx : context.length ≤ K * a ^ (c₁ + 2) := by
    change (frontierComposedContextWithCube cube C scale u z floor c₀ c₁ t ρ
      (wirePair source tape)).length ≤ _
    rw [frontierComposedContextWithCube_eq_source,
      sourceComposedContextWithCube_length cube C scale u z floor c₀ c₁ t ρ source tape]
    · rw [show a = sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
        from frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t ρ source]
      exact composedContextLength_le_answer C scale u z floor c₀ c₁ t ρ source
    · intro outer point
      simpa only [wirePairPrefix_wirePair, frontierHSPaddedAnswerWidth_eq_source]
        using frontierHSAnswerCubeContext_length sourceCircuits C scale u z floor c₀ c₁ ρ
          (wirePair (wirePair source outer) point)
  have hn : n + 1 ≤ (2 * K + 9) * (a + 1) ^ (c₁ + 2) := by
    have hp := Nat.pow_le_pow_left (Nat.le_succ a) (c₁ + 2)
    have ha : a + 1 ≤ (a + 1) ^ (c₁ + 2) := Nat.le_pow (by omega)
    simp only [n, fixed, wirePair_length, List.length_nil, Nat.add_zero]
    nlinarith only [hctx, ha, Nat.mul_le_mul_left K hp, Nat.zero_le a]
  change (prefixCircuit fixed (decisionCircuits n)).code.1.length ≤ (a + 2) ^ exp
  rw [Cslib.Circuits.Circuit.length_code_fst, size_prefixCircuit]
  have hpos : 1 ≤ n := by simp only [n, fixed, wirePair_length]; omega
  exact (by omega : 2 + (decisionCircuits n).size ≤ n + ((decisionCircuits n).size + 1)).trans
    (hbound a n hn)

theorem sourceComposedAnswerWidthValue_pos (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source : List Bool) :
    0<sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source := by
  dsimp only [sourceComposedAnswerWidthValue,composedAnswerBitBudget]
  omega

end PCP.HarshaSudan.BinaryPolynomial
