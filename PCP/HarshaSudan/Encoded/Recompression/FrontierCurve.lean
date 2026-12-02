import PCP.HarshaSudan.Encoded.Recompression.FrontierSampler
import PCP.HarshaSudan.Encoded.Composition.FrontierCurve

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Encode the field, outer tape, and coefficients of the recompression curve. -/
noncomputable def frontierRecompressedCurve (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool) : List Bool :=
  let config := frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  frontierSampleCurve 6 z₂ floor₂ t₂ (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)
    config (frontierComposedSampler 6 5 (t₂ + 1) config tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedCurve_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierRecompressedCurve C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ x.1 x.2)
      (encPair encBits encBits) encBits := by
  have source := fst encBits encBits
  have tape := snd encBits encBits
  have config := (frontierRecompressedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp source
  have sample := (frontierComposedSampler_computableInPolyTime 6 5 (t₂ + 1)).comp (config.prod tape)
  have width := (frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ).comp source
  exact (frontierSampleCurve_computableInPolyTime 6 z₂ floor₂ t₂ width config sample).of_enc_eq fun _ => by
    simp only [frontierRecompressedCurve, Function.comp_def]

/-- Tag the encoded recompression curve as a prover question. -/
noncomputable def frontierRecompressedCurveQuestion (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool) : List Bool :=
  let curve := frontierRecompressedCurve C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
  frontierTagCurve curve

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedCurveQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierRecompressedCurveQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ x.1 x.2)
      (encPair encBits encBits) encBits := by
  have curve := frontierRecompressedCurve_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  exact frontierTagCurve_computableInPolyTime.comp curve

end PCP.HarshaSudan.BinaryPolynomial
