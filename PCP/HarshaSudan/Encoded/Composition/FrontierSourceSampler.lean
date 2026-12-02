import PCP.HarshaSudan.Encoded.Composition.FrontierSampler
import PCP.HarshaSudan.Encoded.Composition.FrontierWidth

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- A bound on the number of outer random tapes for the source verifier. -/
def frontierHSOuterTapeCap (C scale u : ℕ) (source : List Bool) : ℕ :=
  (C * frontierTotalSourceSize source + 2) ^ (2 * (u * (2 * scale + 28)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSOuterTapeCap_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (frontierHSOuterTapeCap C scale u) encBits encUnary :=
  (unary_pow _).comp (unary_add' (unary_mul' (const C) frontierTotalSourceSize_computableInPolyTime)
    (const 2))

/-- A bound on the number of joint samples in the first compression. -/
noncomputable def frontierComposedSampleCap (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : ℕ :=
  let a := List.replicate (frontierHSPaddedAnswerWidth C scale u source) false
  frontierHSOuterTapeCap C scale u source * 2 ^ (t + 1) *
    (compressionPointCapProgram 3 z floor c₀ c₁ ρ a).length ^ 10

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedSampleCap_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (frontierComposedSampleCap C scale u z floor c₀ c₁ t ρ)
      encBits encUnary := by
  have ha := frontierHSPaddedAnswerWidth_computableInPolyTime C scale u
  have hp := (compressionPointCapProgram_length_computableInPolyTime 3 z floor c₀ c₁ ρ).comp ha
  exact (unary_mul' (unary_mul' (frontierHSOuterTapeCap_computableInPolyTime C scale u)
    (const (2 ^ (t + 1)))) ((unary_pow 10).comp hp)).of_enc_eq fun _ => by
      simp only [frontierComposedSampleCap, Function.comp_def]

/-- The sampler configuration of the first compression on a source instance. -/
noncomputable def frontierComposedConfig (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : List Bool :=
  frontierSamplerConfig 3 z floor c₀ c₁ t ρ (frontierHSPaddedAnswerWidth C scale u source)
    (List.replicate (frontierHSOuterRandomWidth C scale u source) false)
    (List.replicate (frontierComposedSampleCap C scale u z floor c₀ c₁ t ρ source) false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedConfig_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (frontierComposedConfig C scale u z floor c₀ c₁ t ρ) encBits encBits :=
  (frontierSamplerConfig_computableInPolyTime 3 z floor c₀ c₁ t ρ
    (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u)
    ((bitsReplicate false).comp (frontierHSOuterRandomWidth_computableInPolyTime C scale u))
    ((bitsReplicate false).comp (frontierComposedSampleCap_computableInPolyTime C scale u z floor c₀ c₁ t ρ))).of_enc_eq
      fun _ => by simp only [frontierComposedConfig, Function.comp_def]

noncomputable def frontierComposedSourceRandomness (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : ℕ :=
  frontierComposedRandomnessWidth 3 5 (t + 1)
    (frontierComposedConfig C scale u z floor c₀ c₁ t ρ source)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedSourceRandomness_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (frontierComposedSourceRandomness C scale u z floor c₀ c₁ t ρ)
      encBits encUnary :=
  (frontierComposedRandomnessWidth_computableInPolyTime 3 5 (t + 1)).comp
    (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ)

end PCP.HarshaSudan.BinaryPolynomial
