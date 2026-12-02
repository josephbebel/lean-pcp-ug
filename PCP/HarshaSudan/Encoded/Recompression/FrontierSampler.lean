import PCP.HarshaSudan.Encoded.Composition.FrontierSourceSampler
import PCP.HarshaSudan.Encoded.Composition.FrontierAnswerSlots

namespace PCP.HarshaSudan.BinaryPolynomial

noncomputable def frontierRecompressedSampleCap (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : ℕ :=
  let a := List.replicate (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source) false
  let outer := 2 ^ (t + 2) * max 1 (frontierComposedSampleCap C scale u z floor c₀ c₁ t ρ source)
  outer * 2 ^ (t₂ + 1) * (compressionPointCapProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a).length ^ 13

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedSampleCap_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (frontierRecompressedSampleCap C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encUnary := by
  have ha := frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ
  have hp := (compressionPointCapProgram_length_computableInPolyTime 6 z₂ floor₂ c₂₀ c₂₁ ρ₂).comp ha
  have ho := unary_mul' (const (2 ^ (t + 2))) (unary_max' (const 1)
    (frontierComposedSampleCap_computableInPolyTime C scale u z floor c₀ c₁ t ρ))
  exact (unary_mul' (unary_mul' ho (const (2 ^ (t₂ + 1))))
    ((unary_pow 13).comp hp)).of_enc_eq fun _ => by
      simp only [frontierRecompressedSampleCap, Function.comp_def]

noncomputable def frontierRecompressedConfig (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : List Bool :=
  frontierSamplerConfig 6 z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)
    (List.replicate (frontierComposedSourceRandomness C scale u z floor c₀ c₁ t ρ source) false)
    (List.replicate (frontierRecompressedSampleCap C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedConfig_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encBits :=
  (frontierSamplerConfig_computableInPolyTime 6 z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ)
    ((bitsReplicate false).comp (frontierComposedSourceRandomness_computableInPolyTime C scale u z floor c₀ c₁ t ρ))
    ((bitsReplicate false).comp (frontierRecompressedSampleCap_computableInPolyTime C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂))).of_enc_eq fun _ => by
        simp only [frontierRecompressedConfig, Function.comp_def]

noncomputable def frontierRecompressedRandomness (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : ℕ :=
  frontierComposedRandomnessWidth 6 5 (t₂ + 1)
    (frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedRandomness_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encUnary :=
  (frontierComposedRandomnessWidth_computableInPolyTime 6 5 (t₂ + 1)).comp
    (frontierRecompressedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)

open UniqueGames.DKKMS in
/-- The width of one proof cell: the answer width `primeAnswerWidthValue` at the field and the
degrees `d` and `D` of the second compression. -/
noncomputable def sourceRecompressedProofWidthValue (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : ℕ :=
  let config := frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let degrees := frontierRecompressedDegreeProgram C scale u z floor c₀ c₁ ρ z₂ floor₂ source
  primeAnswerWidthValue (wirePairPrefix config).length
    (wirePairPrefix (wirePairPrefix degrees)).length (wirePairSuffix (wirePairPrefix degrees)).length

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedProofWidthValue_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits Turing.MultiTapeTM.encUnary := by
  have hcfg := frontierRecompressedConfig_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hq := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hcfg)
  have hd := frontierRecompressedDegreeValues_computableInPolyTime C scale u z floor c₀ c₁ ρ z₂ floor₂
  change ComputableInPolyTime (fun source => sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) encBits Turing.MultiTapeTM.encUnary
  simpa only [sourceRecompressedProofWidthValue, Function.comp_def] using
    primeAnswerWidthValue_computableInPolyTime hq hd.fst' hd.snd'.fst'

theorem frontierRecompressedTapeCount_le (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    2 ^ frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤
      2 ^ (t₂ + 2) * max 1
        (frontierRecompressedSampleCap C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) := by
  have bound (q m r r₂ cap : ℕ) :
      2 ^ (Nat.clog 2 (primeComposedCountValue 6 5 q m r r₂ cap) + (t₂ + 1)) ≤
        2 ^ (t₂ + 2) * max 1 cap := by
    let n := primeComposedCountValue 6 5 q m r r₂ cap
    have hn : 1 ≤ n := le_max_left _ _
    have hc : n ≤ max 1 cap := max_le (le_max_left _ _) ((min_le_right _ _).trans (le_max_right _ _))
    have hp : 2 ^ Nat.clog 2 n ≤ 2 * n := by
      by_cases h : n = 1
      · simp [h]
      · have hl : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
        have hb : 2 ^ (Nat.clog 2 n - 1) < n := by
          simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (x := n) (by omega)
        rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ]
        omega
    change 2 ^ (Nat.clog 2 n + (t₂ + 1)) ≤ _
    rw [pow_add]
    calc
      _ ≤ (2 * max 1 cap) * 2 ^ (t₂ + 1) :=
        Nat.mul_le_mul_right _ (hp.trans (Nat.mul_le_mul_left 2 hc))
      _ = _ := by rw [show t₂ + 2 = (t₂ + 1) + 1 by omega, pow_succ]; ring
  simp only [frontierRecompressedRandomness, frontierComposedRandomnessWidth,
    frontierRecompressedConfig, frontierSamplerConfig, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate]
  exact bound _ _ _ _ _

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedTapeCount_computableInPolyTime (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun source => 2 ^ frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) encBits encUnary := by
  have hr := frontierRecompressedRandomness_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hc := frontierRecompressedSampleCap_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hcap := unary_mul' (const (2 ^ (t₂ + 2))) (unary_max' (const 1) hc)
  exact binary_to_unary_bounded (binary_pow' (const 2) hr) hcap
    (frontierRecompressedTapeCount_le C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)

end PCP.HarshaSudan.BinaryPolynomial
