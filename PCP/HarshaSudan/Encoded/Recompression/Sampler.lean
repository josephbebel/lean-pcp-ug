import PCP.HarshaSudan.Encoded.Composition.Recompression
import PCP.HarshaSudan.Encoded.Recompression.FrontierSampler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-!
# The sampler of the second compression

The second compression is the second application of the Arora–Sudan composition (§B.2, Lemma 5
of Harsha–Sudan), which turns the six-prover MIP of the first application into a nine-prover MIP.
`sourceRecompressedSamplerProgram` is the joint sampler of the second compression, as a
polynomial-time program of the source word and a random tape. Its outer coordinate is the random
tape of the first composed verifier. The size caps (`sourceRecompressedCapProgram`) bound the outer
tape space and the ambient field spaces on every input, while the modulus is the exact number of
joint samples. `sourceRecompressedSamplerProgram_resources` shows that the selected field is
prime, the side conditions of the composition hold, the sampler outputs the encoding of
`primeComposedSampler`, and its event probabilities exceed the uniform ones by at most
`1 / 2^(t₂+1)`.
-/

namespace PCP.HarshaSudan
open AroraSudan UniqueGames.DKKMS

/-- The randomness length of `primeComposedRandomnessProgram` satisfies
`2^r ≤ 2^(t+1) * max 1 cap`, where `cap` is the cap stored in the configuration. -/
theorem primeComposedRandomnessProgram_pow_le_cap (p a₂ t : ℕ) (config : List Bool) :
    2^(primeComposedRandomnessProgram p a₂ t config).length ≤
      2^(t+1)*max 1 (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))).length := by
  let cap := (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))).length
  let n := primeComposedCountValue p a₂ (wirePairPrefix config).length
    (wirePairPrefix (wirePairSuffix config)).length (wirePairPrefix (wirePairSuffix (wirePairSuffix config))).length
    (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))).length cap
  have hn : 1≤n := le_max_left _ _
  have hcap : n ≤ max 1 cap := max_le (le_max_left _ _)
    ((min_le_right _ _).trans (le_max_right _ _))
  simp only [primeComposedRandomnessProgram, frontierComposedRandomnessWidth,
    List.length_replicate]
  change 2^(Nat.clog 2 n+t)≤2^(t+1)*max 1 cap
  calc
    2^(Nat.clog 2 n+t)=2^(Nat.clog 2 n)*2^t := pow_add _ _ _
    _≤(2*n)*2^t := Nat.mul_le_mul_right _ (two_pow_clog_le n hn)
    _≤(2*max 1 cap)*2^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcap)
    _=2^(t+1)*max 1 cap := by rw [pow_succ]; ring

namespace BinaryPolynomial

attribute [local irreducible] sourceComposedCapProgram sourceComposedConfigProgram sourceComposedRandomnessProgram

/-- A unary cap `2^(t+2) * max 1 cap` on the number of random tapes of the first composed
verifier, where `cap` is `sourceComposedCapProgram`. -/
noncomputable def sourceComposedOuterTapeCapProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : List Bool :=
  List.replicate (2^(t+2)*max 1 (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedOuterTapeCapProgram_length_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hc : ComputableInPolyTime (fun source =>
      (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length)
      encBits Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun source =>
      (sourceComposedOuterTapeCapProgram C scale u z floor c₀ c₁ t ρ source).length)
      encBits Turing.MultiTapeTM.encUnary := by
  simpa only [sourceComposedOuterTapeCapProgram, List.length_replicate] using
    unary_mul' (const (2 ^ (t + 2))) (unary_max' (const 1) hc)

theorem sourceComposedOuterTapeCapProgram_covers (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) :
    2^(sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length ≤
      (sourceComposedOuterTapeCapProgram C scale u z floor c₀ c₁ t ρ source).length := by
  have h := primeComposedRandomnessProgram_pow_le_cap 3 5 (t+1)
    (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)
  simpa only [sourceComposedRandomnessProgram,sourceComposedOuterTapeCapProgram,
    sourceComposedConfigProgram,wirePairSuffix_wirePair,List.length_replicate,Nat.add_assoc] using h

/-- The unary cap of the second compression: the outer-tape cap times `2^(t₂+1)` times the
13th power of the point-space cap `compressionPointCapProgram`. -/
noncomputable def sourceRecompressedCapProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : List Bool :=
  let a := List.replicate (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source) false
  List.replicate ((sourceComposedOuterTapeCapProgram C scale u z floor c₀ c₁ t ρ source).length*
    2^(t₂+1)*(compressionPointCapProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a).length^13) false

attribute [local irreducible] sourceComposedAnswerWidthValue sourceComposedOuterTapeCapProgram
  compressionPointCapProgram compressionCubeFieldProgram compressionGeometryProgram

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedCapProgram_length_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hwidth : ComputableInPolyTime (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ)
      encBits Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime (fun source =>
      (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length)
      encBits Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun source =>
      (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length) encBits Turing.MultiTapeTM.encUnary := by
  have houter := sourceComposedOuterTapeCapProgram_length_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ hc
  have hpoint := compressionPointCapProgram_length_computableInPolyTime 6 z₂ floor₂ c₂₀ c₂₁ ρ₂
  simpa only [sourceRecompressedCapProgram, List.length_replicate, Function.comp_def] using
    unary_mul' (unary_mul' houter (const (2 ^ (t₂ + 1))))
      ((unary_pow 13).comp (hpoint.comp hwidth))

/-- The configuration of the second compression, `wirePair q (wirePair m (wirePair outer (wirePair inner cap)))`:
the field word, the ambient dimension `8 * mv + 1` in unary, the outer randomness (the first
composed verifier's tape length), the inner randomness of the point sampler, and the cap. -/
noncomputable def sourceRecompressedConfigProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : List Bool :=
  let a := List.replicate (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source) false
  let M := max floor₂ (Nat.clog 2 (a.length + 2))
  let mv := (z₂ + 6) * (M / Nat.clog 2 M) + 1
  let q := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a
  let Nword := List.replicate (4*mv) false
  let mword := List.replicate (8*mv+1) false
  let acap := compressionPointCapProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a
  let inner := primeSamplerRandomnessProgram t₂ (wirePair q (wirePair Nword acap))
  wirePair q (wirePair mword (wirePair (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source)
    (wirePair inner (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))))

theorem frontierRecompressedConfig_eq_source (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source =
      sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source := by
  simp only [frontierRecompressedConfig, sourceRecompressedConfigProgram, frontierSamplerConfig,
    frontierComposedSourceRandomness_eq_source, sourceComposedRandomnessProgram, primeComposedRandomnessProgram,
    frontierComposedAnswerWidth_eq_source C scale u z floor c₀ c₁ t, frontierRecompressedSampleCap,
    sourceRecompressedCapProgram, sourceComposedOuterTapeCapProgram, frontierComposedSampleCap,
    sourceComposedCapProgram, frontierHSOuterTapeCap, sourceOuterTapeCapProgram,
    frontierHSPaddedAnswerWidth_eq_source, sourceSizeRuler_length, frontierTotalSourceSize_eq_decode,
    primeSamplerRandomnessProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedConfigProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime
      (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
      encBits encBits :=
  (frontierRecompressedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).of_enc_eq fun source =>
      congrArg encBits (frontierRecompressedConfig_eq_source C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).symm

attribute [local irreducible] sourceRecompressedConfigProgram sourceRecompressedCapProgram
  primeComposedSamplerProgram primeComposedRandomnessProgram

/-- The joint sampler of the second compression on `wirePair source tape`: the field word paired with
the output of `frontierComposedSampler 6 5 (t₂+1)` on the configuration and the tape. -/
noncomputable def sourceRecompressedSamplerProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (bits : List Bool) : List Bool :=
  let config := frontierRecompressedConfig C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePairPrefix bits)
  wirePair (wirePairPrefix config) (frontierComposedSampler 6 5 (t₂+1) config (wirePairSuffix bits))

theorem sourceRecompressedSamplerProgram_outer_length
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source tape : List Bool) :
    (wirePairPrefix (wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)))).length =
      (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length := by
  simp only [sourceRecompressedSamplerProgram, frontierRecompressedConfig_eq_source,
    frontierComposedSampler_eq_program, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    primeComposedSamplerProgram_outer_length, sourceRecompressedConfigProgram]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedSamplerProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hc := (frontierRecompressedConfig_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp (fst encBits encBits)
  have hs := (frontierComposedSampler_computableInPolyTime 6 5 (t₂ + 1)).comp
    (hc.prod (snd encBits encBits))
  simpa only [sourceRecompressedSamplerProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def] using
    wirePair_computableInPolyTime.comp ((wirePairPrefix_computableInPolyTime.comp hc).prod hs)

/-- The randomness word of the second compression; its length `⌈log₂ count⌉ + t₂ + 1` is the
number of random bits (`sourceRecompressedSamplerProgram_resources`). -/
noncomputable def sourceRecompressedRandomnessProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : List Bool :=
  primeComposedRandomnessProgram 6 5 (t₂+1)
    (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)

theorem frontierRecompressedRandomness_eq_source (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) :
    frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source =
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length := by
  simp only [frontierRecompressedRandomness, sourceRecompressedRandomnessProgram,
    frontierRecompressedConfig_eq_source, primeComposedRandomnessProgram, List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedRandomnessProgram_length_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun source =>
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length) encBits Turing.MultiTapeTM.encUnary :=
  (frontierRecompressedRandomness_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).of_enc_eq fun source =>
      congrArg Turing.MultiTapeTM.encUnary (frontierRecompressedRandomness_eq_source C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).symm

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedRandomnessProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encBits := by
  apply ((bitsReplicate false).comp
    (sourceRecompressedRandomnessProgram_length_computableInPolyTime
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)).of_enc_eq
  intro source
  simp [sourceRecompressedRandomnessProgram, primeComposedRandomnessProgram]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRecompressedTapeCount_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun source => 2 ^
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length) encBits Turing.MultiTapeTM.encUnary := by
  have hr := sourceRecompressedRandomnessProgram_length_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hc := sourceRecompressedCapProgram_length_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (sourceComposedAnswerWidthValue_computableInPolyTime C scale u z floor c₀ c₁ t ρ)
    (sourceComposedCapProgram_length_computableInPolyTime C scale u z floor c₀ c₁ t ρ)
  have hcap := unary_mul' (const (2 ^ (t₂ + 2))) (unary_max' (const 1) hc)
  have h := binary_min_unary' hcap (binary_pow' (const 2) hr)
  have heq := funext fun source => min_eq_right (show 2 ^
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤ 2 ^ (t₂ + 2) *
        max 1 (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length from by
    have hb := primeComposedRandomnessProgram_pow_le_cap 6 5 (t₂ + 1)
      (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
    simpa only [sourceRecompressedRandomnessProgram, sourceRecompressedConfigProgram,
      wirePairSuffix_wirePair, Nat.add_assoc] using hb)
  rw [← heq]
  exact h

attribute [local irreducible] sourceRecompressedSamplerProgram sourceRecompressedRandomnessProgram
  compressionFieldCoefficient compressionFieldThreshold compressionFieldProgram

/-- Resources of the second compression's sampler: for `4 ≤ floor₂`, `0 < ρ₂ ≤ 1` and
`1/2^t₂ ≤ ρ₂^2/2`, the field size is prime, the side conditions hold, the cap covers the sample
count, the randomness length is `⌈log₂ count⌉ + t₂ + 1`, the sampler outputs the encoding of
`primeComposedSampler`, and every event has probability at most its uniform probability plus
`1 / 2^(t₂+1)`. -/
theorem sourceRecompressedSamplerProgram_resources (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor₂ : 4≤floor₂)
    (hρ₂ : 0<ρ₂) (hρ₂1 : ρ₂≤1) (ht₂ : (1 : ℝ)/2^t₂≤ρ₂^2/2) (source : List Bool) :
    let A := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
    let M := max floor₂ (Nat.clog 2 (A+2))
    let b := Nat.clog 2 M
    let mv := (z₂+6)*(M/b)+1
    let N := 4*mv
    let m := 4*mv+4*mv+1
    let k := 2^(b+1)
    let d := 6*(N*(k-1))+1
    let E := AroraSafra.errorDegree (N*(k-1)) d k
    let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ (List.replicate A false)
    let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
    let r₂ := Nat.clog 2 (qword.length^N)+t₂
    let count := primeComposedSampleCount qword.length m rr r₂ 6 5
    ∃ hq : qword.length.Prime,
      letI : Fact qword.length.Prime := ⟨hq⟩
      SideConditions (ZMod qword.length) 6 5 m d c₂₀ c₂₁ E t₂ ρ₂ ∧
      count≤(sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ∧
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length =
        Nat.clog 2 count+(t₂+1) ∧
      ∃ hnodes : 5+6<qword.length,
        (∀ R : RandTape (Nat.clog 2 count+(t₂+1)),
          sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
            (wirePair source (List.ofFn R)) =
              wirePair qword (primeComposedSampleBits (primeComposedSampler qword.length m rr r₂ 6 5 (t₂+1) hnodes R))) ∧
        ∀ event : List Bool → Prop,
          Probability.eventProb (fun R : RandTape (Nat.clog 2 count+(t₂+1)) => event
            (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
              (wirePair source (List.ofFn R)))) ≤
            Probability.eventProb (fun s : ComposedSample (ZMod qword.length) m rr r₂ 6 5 =>
              event (wirePair qword (primeComposedSampleBits s)))+(1 : ℝ)/2^(t₂+1) := by
  let A := sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source
  let a := List.replicate A false
  let M := max floor₂ (Nat.clog 2 (A+2))
  let b := Nat.clog 2 M
  let mv := (z₂+6)*(M/b)+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let d := 6*(N*(k-1))+1
  let E := AroraSafra.errorDegree (N*(k-1)) d k
  let qword := compressionCubeFieldProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a
  let acap := compressionPointCapProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a
  let cap := sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let rr := (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length
  let r₂ := Nat.clog 2 (qword.length^N)+t₂
  have hsc := compressionCubeFieldProgram_sideConditions 6 z₂ floor₂ c₂₀ c₂₁ t₂ hρ₂ hρ₂1 ht₂ a
  simp only [a,List.length_replicate] at hsc
  obtain ⟨hq,hsc⟩ := hsc
  let : Fact qword.length.Prime := ⟨hq⟩
  change SideConditions (ZMod qword.length) 6 5 m d c₂₀ c₂₁ E t₂ ρ₂ at hsc
  have hA : qword.length^m≤acap.length := by
    have h := compressionPointCapProgram_covers 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ hfloor₂ a
    simpa only [a,List.length_replicate] using h
  have hNm : N ≤ m := by dsimp only [N,m]; omega
  have hq1 : 1≤qword.length := hq.one_lt.le
  have hNc : qword.length^N≤acap.length := (Nat.pow_le_pow_right hq1 hNm).trans hA
  have hcap : primeComposedSampleCount qword.length m rr r₂ 6 5≤cap.length := by
    unfold cap sourceRecompressedCapProgram
    rw [List.length_replicate]
    exact primeComposedSampleCount_le_caps _ m N _ t₂ 6 5 _ _ (by dsimp only [m]; omega) hNm
      (sourceComposedOuterTapeCapProgram_covers C scale u z floor c₀ c₁ t ρ source) hA
  have hnodes : 5+6<qword.length := by simpa only [ZMod.card] using hsc.card_gt
  have hinner : primeSamplerRandomnessProgram t₂ (wirePair qword (wirePair (List.replicate N false) acap)) =
      List.replicate (Nat.clog 2 (qword.length^N)+t₂) false := by
    have h := primeSamplerRandomnessProgram_length t₂ qword (List.replicate N false) acap rfl
      (by simp only [List.length_replicate]) hNc
    simpa only [primeSamplerRandomnessProgram, List.length_replicate] using
      congrArg (fun n => List.replicate n false) h
  have hdim : m=8*mv+1 := by dsimp only [m]; omega
  have hconfig : sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source =
      wirePair qword (wirePair (List.replicate m false)
        (wirePair (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source)
          (wirePair (List.replicate r₂ false) cap))) := by
    simp only [sourceRecompressedConfigProgram, List.length_replicate]
    change wirePair qword (wirePair (List.replicate (8*mv+1) false)
      (wirePair (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source)
        (wirePair (primeSamplerRandomnessProgram t₂ (wirePair qword (wirePair (List.replicate N false) acap))) cap))) = _
    rw [← hdim,hinner]
  have hsampler (R : RandTape (Nat.clog 2 (primeComposedSampleCount qword.length m rr r₂ 6 5)+(t₂+1))) :
      sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
        (wirePair source (List.ofFn R)) =
          wirePair qword (primeComposedSampleBits (primeComposedSampler qword.length m rr r₂ 6 5 (t₂+1) hnodes R)) := by
    simp only [sourceRecompressedSamplerProgram, frontierRecompressedConfig_eq_source, frontierComposedSampler_eq_program,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, hconfig]
    congr 1
    exact primeComposedSamplerProgram_eq hnodes (t₂+1) _ _ _ _ _ rfl
      (by simp only [List.length_replicate]) rfl (by simp only [List.length_replicate]) hcap R
  refine ⟨hq,hsc,hcap,?_,hnodes,hsampler,?_⟩
  · simp only [sourceRecompressedRandomnessProgram,hconfig]
    exact primeComposedRandomnessProgram_length hnodes (t₂+1) _ _ _ _ _ rfl
      (by simp only [List.length_replicate]; rfl) rfl (by simp only [List.length_replicate]; rfl) hcap
  · intro event
    simp_rw [hsampler]
    exact primeComposedSampler_eventProb qword.length m rr r₂ 6 5 (t₂+1) hnodes
      (fun s => event (wirePair qword (primeComposedSampleBits s)))

end BinaryPolynomial
end PCP.HarshaSudan
