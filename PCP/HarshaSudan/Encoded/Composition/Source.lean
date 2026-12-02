import PCP.HarshaSudan.Encoded.Composition.Sampler
import PCP.HarshaSudan.Encoded.Composition.FrontierSourceSampler
import PCP.HarshaSudan.Encoded.Cube.Sampling
import PCP.HarshaSudan.Encoded.VerifierSource.PredicateRows

/-!
# The composed sampler computed from the source

`sourceComposedSamplerProgram` is the sampler of the first composed verifier (`p = 3` outer
provers, `a₂ = 5` cube queries) with all its parameters computed from the encoded source by
`sourceComposedConfigProgram`: the prime field, the dimension, the outer and inner random-string
lengths, and a cap on the number of samples. The cap `sourceComposedCapProgram` is a polynomial in
the source size that bounds the sample count, from the bound on the outer random string
(`sourceOuterTapeCapProgram_covers`) and the bound on the ambient space `𝔽^m`, so it never
truncates. `exists_sourceComposedSamplerProgram` chooses one `floor` for which, for every source,
the field and cube parameters satisfy the side conditions of the composition, the tape length is
`⌈log₂ N⌉ + t + 1` for the sample count `N`, and the sampler outputs the code of
`primeComposedSampler`.
-/

namespace PCP.HarshaSudan

open UniqueGames.DKKMS in
theorem primeComposedSamplerProgram_outer_length (p a₂ t : ℕ) (config tape : List Bool) :
    (wirePairPrefix (primeComposedSamplerProgram p a₂ t (wirePair config tape))).length =
      (wirePairPrefix (wirePairSuffix (wirePairSuffix config))).length := by
  simp only [primeComposedSamplerProgram, frontierComposedSampler, frontierComposedDecode,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, Cslib.BitString.length_lowBits]

end PCP.HarshaSudan

namespace PCP.HarshaSudan.BinaryPolynomial
open AroraSudan UniqueGames.DKKMS

theorem sourceOuterTape_logBound (C scale u : ℕ) (source : List Bool) :
    (sourceHSOuterRandomRuler C scale u source).length ≤
      u*(2*scale+28)*Nat.clog 2 (C*PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) := by
  let L := Nat.clog 2 (C*PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
  let mm := L/(scale*Nat.clog 2 L)
  let e := (L+(mm-1))/mm
  have hmm : mm ≤ L := Nat.div_le_self _ _
  have he : e ≤ 2*L := (Nat.div_le_self _ _).trans (by omega)
  have hem : e*mm ≤ 2*L := (Nat.div_mul_le_self _ _).trans (by omega)
  have hwide := Nat.mul_le_mul_right (11+scale) he
  have hbound : e*(3*(mm+3)+2+scale) ≤ (2*scale+28)*L := by
    nlinarith
  rw [sourceHSOuterRandomRuler_length, sourceOuterDegreeProgram_length,
    sourceEProgram_length, sourceMMProgram_length, sourceSizeRuler_length]
  change u*e*(3*(mm+3)+2+scale) ≤ u*(2*scale+28)*L
  calc
    u*e*(3*(mm+3)+2+scale) = u*(e*(3*(mm+3)+2+scale)) := by ring
    _ ≤ u*((2*scale+28)*L) := Nat.mul_le_mul_left _ hbound
    _ = u*(2*scale+28)*L := by ring

/-- A unary cap `(C·n + 2)^(2u(2·scale+28))`, where `n` is the size of the decoded 3SAT instance,
that bounds the number `2^r` of outer random strings (`sourceOuterTapeCapProgram_covers`). -/
def sourceOuterTapeCapProgram (C scale u : ℕ) (source : List Bool) : List Bool :=
  List.replicate ((C*(sourceSizeRuler source).length+2)^(2*(u*(2*scale+28)))) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceOuterTapeCapProgram_length_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun source => (sourceOuterTapeCapProgram C scale u source).length)
      encBits Turing.MultiTapeTM.encUnary := by
  have hbase := unary_add' (unary_mul' (const C) frontierTotalSourceSize_computableInPolyTime) (const 2)
  simpa only [sourceOuterTapeCapProgram, List.length_replicate, sourceSizeRuler_length,
    frontierTotalSourceSize_eq_decode, Function.comp_def] using
    (unary_pow (2 * (u * (2 * scale + 28)))).comp hbase


theorem sourceOuterTapeCapProgram_covers (C scale u : ℕ) (source : List Bool) :
    2^(sourceHSOuterRandomRuler C scale u source).length ≤
      (sourceOuterTapeCapProgram C scale u source).length := by
  rw [sourceOuterTapeCapProgram, List.length_replicate, sourceSizeRuler_length]
  have hb := (sourceOuterTape_logBound C scale u source).trans
    (Nat.mul_le_mul_left (u*(2*scale+28)) (Nat.clog_mono_right 2
      (Nat.le_add_right (C*PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) 2)))
  have hh := primePoint_card_le_polynomial 2
    (sourceHSOuterRandomRuler C scale u source).length (u*(2*scale+28)) 0
    (C*PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (by simpa only [show Nat.clog 2 2 = 1 from by decide, Nat.mul_one,
      max_eq_right (Nat.zero_le _)] using hb)
  simpa only [Nat.zero_add, Nat.mul_one] using hh

theorem primeComposedSampleCount_le_caps (q m N rr t p a₂ O A : ℕ) [Fact q.Prime]
    (hm : 0 < m) (hNm : N ≤ m) (hO : 2^rr ≤ O) (hA : q^m ≤ A) :
    primeComposedSampleCount q m rr (Nat.clog 2 (q^N)+t) p a₂ ≤
      O*2^(t+1)*A^(p+7) := by
  have hq : 1 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  have hqn : 1 ≤ q^N := by have := pow_pos (NeZero.pos q) N; omega
  have hinner : 2^(Nat.clog 2 (q^N)+t) ≤ 2^(t+1)*A := by
    calc
      2^(Nat.clog 2 (q^N)+t) = 2^(Nat.clog 2 (q^N))*2^t := pow_add _ _ _
      _ ≤ (2*q^N)*2^t := Nat.mul_le_mul_right _ (two_pow_clog_le _ hqn)
      _ ≤ (2*A)*2^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
        ((Nat.pow_le_pow_right hq hNm).trans hA))
      _ = 2^(t+1)*A := by rw [pow_succ]; ring
  have hfields : q^(m*(p+3)+2)*(q-(a₂+p)) ≤ A^(p+6) := by
    calc
      q^(m*(p+3)+2)*(q-(a₂+p)) ≤ q^(m*(p+3)+2)*q :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = q^(m*(p+3)+3) := (pow_succ q (m*(p+3)+2)).symm
      _ ≤ q^(m*(p+6)) := Nat.pow_le_pow_right hq (by nlinarith)
      _ = (q^m)^(p+6) := pow_mul _ _ _
      _ ≤ A^(p+6) := Nat.pow_le_pow_left hA _
  calc
    primeComposedSampleCount q m rr (Nat.clog 2 (q^N)+t) p a₂ =
        (2^rr*2^(Nat.clog 2 (q^N)+t))*(q^(m*(p+3)+2)*(q-(a₂+p))) := by
          unfold primeComposedSampleCount; ring
    _ ≤ (O*(2^(t+1)*A))*A^(p+6) :=
      Nat.mul_le_mul (Nat.mul_le_mul hO hinner) hfields
    _ = O*2^(t+1)*A^(p+7) := by rw [show p+7 = (p+6)+1 by omega,pow_succ]; ring

/-- The unary cap on the number of composed samples: the outer-tape cap times `2^(t+1)` times the
tenth power of the ambient-space cap `compressionPointCapProgram`. -/
noncomputable def sourceComposedCapProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : List Bool :=
  let a := List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false
  List.replicate ((sourceOuterTapeCapProgram C scale u source).length*2^(t+1)*
    (compressionPointCapProgram 3 z floor c₀ c₁ ρ a).length^10) false

attribute [local irreducible] sourceHSAnswerWidthProgram sourceOuterTapeCapProgram
  compressionPointCapProgram compressionGeometryProgram compressionCubeFieldProgram

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedCapProgram_length_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    :
    ComputableInPolyTime (fun source => (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length)
      encBits Turing.MultiTapeTM.encUnary := by
  have ha := sourceHSPaddedAnswerWidth_computableInPolyTime C scale u
  have hpoint := (compressionPointCapProgram_length_computableInPolyTime 3 z floor c₀ c₁ ρ).comp ha
  have houter := sourceOuterTapeCapProgram_length_computableInPolyTime C scale u
  simpa only [sourceComposedCapProgram, List.length_replicate,
    Function.comp_def] using
    unary_mul' (unary_mul' houter (const (2 ^ (t + 1)))) ((unary_pow 10).comp hpoint)


/-- The sampler configuration computed from the source:
`wirePair qword (wirePair mword (wirePair outerWidth (wirePair innerWidth cap)))`, with the prime field `qword`,
the dimension `m = 8·mv + 1`, the outer random-string length of the Harsha–Sudan verifier, the
inner (cube point sampler) randomness length and the sample cap, all in unary. -/
noncomputable def sourceComposedConfigProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : List Bool :=
  let a := List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false
  let M := max floor (Nat.clog 2 (a.length + 2))
  let mv := (z + 6) * (M / Nat.clog 2 M) + 1
  let q := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ a
  let Nword := List.replicate (4*mv) false
  let mword := List.replicate (8*mv+1) false
  let acap := compressionPointCapProgram 3 z floor c₀ c₁ ρ a
  let inner := primeSamplerRandomnessProgram t
    (UniqueGames.DKKMS.wirePair q (UniqueGames.DKKMS.wirePair Nword acap))
  UniqueGames.DKKMS.wirePair q (UniqueGames.DKKMS.wirePair mword
    (UniqueGames.DKKMS.wirePair (sourceHSOuterRandomRuler C scale u source)
      (UniqueGames.DKKMS.wirePair inner (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source))))

theorem frontierComposedConfig_eq_source (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (source : List Bool) :
    frontierComposedConfig C scale u z floor c₀ c₁ t ρ source =
      sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source := by
  have hr : sourceHSOuterRandomRuler C scale u source =
      List.replicate (frontierHSOuterRandomWidth C scale u source) false := by
    rw [frontierHSOuterRandomWidth_eq_legacy]
    simp [sourceHSOuterRandomRuler]
  simp only [frontierComposedConfig, sourceComposedConfigProgram, frontierSamplerConfig,
    primeSamplerRandomnessProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hr,
    frontierComposedSampleCap, sourceComposedCapProgram, frontierHSOuterTapeCap,
    sourceOuterTapeCapProgram, frontierHSPaddedAnswerWidth_eq_source, sourceSizeRuler_length,
    frontierTotalSourceSize_eq_decode]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedConfigProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ)
      encBits encBits :=
  (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ).of_enc_eq fun source =>
    congrArg encBits (frontierComposedConfig_eq_source C scale u z floor c₀ c₁ t ρ source).symm

attribute [local irreducible] sourceComposedConfigProgram sourceComposedCapProgram
  sourceHSOuterRandomRuler primeComposedSamplerProgram primeComposedRandomnessProgram

/-- The composed sampler on `wirePair source tape`: the field ruler paired with the code of the sample
decoded from `tape` by `frontierComposedSampler` at `p = 3`, `a₂ = 5` and slack `t + 1`. -/
noncomputable def sourceComposedSamplerProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (bits : List Bool) : List Bool :=
  let config := frontierComposedConfig C scale u z floor c₀ c₁ t ρ
    (UniqueGames.DKKMS.wirePairPrefix bits)
  UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePairPrefix config)
    (frontierComposedSampler 3 5 (t + 1) config (UniqueGames.DKKMS.wirePairSuffix bits))

theorem sourceComposedSamplerProgram_outer_length (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source tape : List Bool) :
    (wirePairPrefix (wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ
      (wirePair source tape)))).length = (sourceHSOuterRandomRuler C scale u source).length := by
  simp only [sourceComposedSamplerProgram, frontierComposedConfig_eq_source,
    frontierComposedSampler_eq_program,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    primeComposedSamplerProgram_outer_length, sourceComposedConfigProgram]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedSamplerProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hc := (frontierComposedConfig_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp
    (fst encBits encBits)
  have hs := (frontierComposedSampler_computableInPolyTime 3 5 (t + 1)).comp
    (hc.prod (snd encBits encBits))
  simpa only [sourceComposedSamplerProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, Function.comp_def] using
    wirePair_computableInPolyTime.comp ((wirePairPrefix_computableInPolyTime.comp hc).prod hs)

/-- The unary tape length read by `sourceComposedSamplerProgram` on the given source. -/
noncomputable def sourceComposedRandomnessProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source : List Bool) : List Bool :=
  primeComposedRandomnessProgram 3 5 (t+1)
    (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source)

theorem frontierComposedSourceRandomness_eq_source (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (source : List Bool) :
    frontierComposedSourceRandomness C scale u z floor c₀ c₁ t ρ source =
      (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length := by
  simp only [frontierComposedSourceRandomness, sourceComposedRandomnessProgram,
    frontierComposedConfig_eq_source, frontierComposedRandomnessWidth, primeComposedRandomnessProgram,
    List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedRandomnessProgram_length_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun source =>
      (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length)
      encBits Turing.MultiTapeTM.encUnary :=
  (frontierComposedSourceRandomness_computableInPolyTime C scale u z floor c₀ c₁ t ρ).of_enc_eq
    fun source => congrArg Turing.MultiTapeTM.encUnary
      (frontierComposedSourceRandomness_eq_source C scale u z floor c₀ c₁ t ρ source).symm

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceComposedRandomnessProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ)
      encBits encBits := by
  apply ((bitsReplicate false).comp
    (sourceComposedRandomnessProgram_length_computableInPolyTime C scale u z floor c₀ c₁ t ρ)).of_enc_eq
  intro source
  simp only [Function.comp_def, sourceComposedRandomnessProgram, primeComposedRandomnessProgram,
    List.length_replicate]


attribute [local irreducible] sourceComposedSamplerProgram sourceComposedRandomnessProgram

open Turing.MultiTapeTM in
/-- For fixed parameters with `0 < ρ ≤ 1` and `1/2^t ≤ ρ²/2` there is one `floor ≥ 4` such that,
for every source, the computed field is prime, the composition's side conditions and cube
capacities hold, the cap bounds the sample count, the tape length is `⌈log₂ N⌉ + t + 1`, and the
sampler outputs the code of `primeComposedSampler` on every tape. -/
theorem exists_sourceComposedSamplerProgram (C scale u z c₀ c₁ t : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : (1 : ℝ)/2^t ≤ ρ^2/2) :
    ∃ floor : ℕ, 4 ≤ floor ∧
      ComputableInPolyTime
        (fun x : List Bool × List Bool => sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ
          (wirePair x.1 x.2)) (Turing.MultiTapeTM.encPair encBits encBits) encBits ∧
      ComputableInPolyTime (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ) encBits encBits ∧
      ∀ source : List Bool,
        let width := (sourceHSAnswerWidthProgram C scale u true source).length
        let M := max floor (Nat.clog 2 (width+2))
        let b := Nat.clog 2 M
        let mv := (z+6)*(M/b)+1
        let N := 4*mv
        let m := 4*mv+4*mv+1
        let k := 2^(b+1)
        let h := 4*mv*(k-1)
        let d := 6*h+1
        let E := AroraSafra.errorDegree h d k
        let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate width false)
        let rr := (sourceHSOuterRandomRuler C scale u source).length
        let r₂ := Nat.clog 2 (qword.length^N)+t
        let count := primeComposedSampleCount qword.length m rr r₂ 3 5
        ∃ hq : qword.length.Prime,
          letI : Fact qword.length.Prime := ⟨hq⟩
          SideConditions (ZMod qword.length) 3 5 m d c₀ c₁ E t ρ ∧
          4 ≤ k ∧ width ≤ k^(mv-1) ∧ AroraSafra.tseitinBound (3*width) ((width+2)^z) ≤ k^(mv-1) ∧
          k ≤ qword.length ∧ mv*(k-1) < qword.length ∧
          count ≤ (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length ∧
          (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length =
            Nat.clog 2 count+(t+1) ∧
          ∃ hnodes : 5+3 < qword.length,
            ∀ R : RandTape (Nat.clog 2 count+(t+1)),
              sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
                wirePair qword (primeComposedSampleBits
                  (primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R)) := by
  obtain ⟨floor,hfloor,_,_,hresources⟩ := exists_compressionCubeFieldProgram_resources
    3 z c₀ c₁ t hρ hρ1 ht
  refine ⟨floor, hfloor, sourceComposedSamplerProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ,
    sourceComposedRandomnessProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ, fun source => ?_⟩
  let width := (sourceHSAnswerWidthProgram C scale u true source).length
  let a := List.replicate width false
  have ha : a.length = width := by simp [a]
  have hs := hresources a
  rw [ha] at hs
  obtain ⟨hq,hsc,htags,haa,hgrid,hfield,hseed,_,_,hbudget,_⟩ := hs
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ a
  let : Fact qword.length.Prime := ⟨hq⟩
  let M := max floor (Nat.clog 2 (width+2))
  let b := Nat.clog 2 M
  let mv := (z+6)*(M/b)+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  have hdim : m = 8*mv+1 := by dsimp only [m]; omega
  let acap := compressionPointCapProgram 3 z floor c₀ c₁ ρ a
  let cap := sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source
  have hA : qword.length^m ≤ acap.length := by
    unfold acap compressionPointCapProgram
    rw [List.length_replicate, ha]
    rw [hdim]
    exact primePoint_card_le_polynomial _ (8*mv+1) _ floor width hbudget
  have hN : N ≤ m := by dsimp only [N,m]; omega
  have hNc : qword.length^N ≤ acap.length :=
    (Nat.pow_le_pow_right (by have := (Fact.out : qword.length.Prime).two_le; omega) hN).trans hA
  have hcap : primeComposedSampleCount qword.length m
      (sourceHSOuterRandomRuler C scale u source).length (Nat.clog 2 (qword.length^N)+t) 3 5 ≤ cap.length := by
    unfold cap sourceComposedCapProgram
    rw [List.length_replicate]
    exact primeComposedSampleCount_le_caps _ m N _ t 3 5 _ _
      (by dsimp only [m]; omega) hN (sourceOuterTapeCapProgram_covers C scale u source) hA
  have hnodes : 5+3 < qword.length := by simpa only [ZMod.card] using hsc.card_gt
  have hinner : primeSamplerRandomnessProgram t
      (wirePair qword (wirePair (List.replicate N false) acap)) =
        List.replicate (Nat.clog 2 (qword.length^N)+t) false := by
    have hlen := primeSamplerRandomnessProgram_length t qword (List.replicate N false) acap
      rfl (by simp) hNc
    simpa only [primeSamplerRandomnessProgram, List.length_replicate] using
      congrArg (fun n => List.replicate n false) hlen
  have hconfig : sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source =
      wirePair qword (wirePair (List.replicate m false)
        (wirePair (sourceHSOuterRandomRuler C scale u source)
          (wirePair (List.replicate (Nat.clog 2 (qword.length^N)+t) false) cap))) := by
    simp only [sourceComposedConfigProgram, List.length_replicate]
    change wirePair qword (wirePair (List.replicate (8*mv+1) false)
      (wirePair (sourceHSOuterRandomRuler C scale u source)
        (wirePair (primeSamplerRandomnessProgram t (wirePair qword (wirePair (List.replicate N false) acap))) cap))) = _
    rw [← hdim, hinner]
  refine ⟨hq,?_,htags,?_,?_,hfield,hseed,hcap,?_,hnodes,fun R => ?_⟩
  · exact hsc
  · simpa only [Nat.add_sub_cancel] using haa
  · simpa only [Nat.add_sub_cancel] using hgrid
  · simp only [sourceComposedRandomnessProgram, hconfig]
    exact primeComposedRandomnessProgram_length hnodes (t+1) _ _ _ _ _ rfl
      (by simp only [List.length_replicate]; rfl) rfl
      (by simp only [List.length_replicate]; rfl) hcap
  · simp only [sourceComposedSamplerProgram, frontierComposedConfig_eq_source, frontierComposedSampler_eq_program,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, hconfig]
    congr 1
    exact primeComposedSamplerProgram_eq hnodes (t+1) _ _ _ _ _ rfl
      (by simp only [List.length_replicate]) rfl
      (by simp only [List.length_replicate]) hcap R

end PCP.HarshaSudan.BinaryPolynomial
