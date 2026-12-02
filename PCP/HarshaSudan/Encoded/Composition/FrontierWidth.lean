import PCP.HarshaSudan.Encoded.Cube.FrontierSchedule
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactContext
import PCP.HarshaSudan.VerifierSizes

namespace PCP.HarshaSudan.BinaryPolynomial

open AroraSudan

/-- The outer tape has one field word per sampled coordinate. -/
def frontierHSOuterRandomWidth (C scale u : ℕ) (source : List Bool) : ℕ :=
  let n := frontierTotalSourceSize source
  (u * frontierSourceE C scale n) * (3 * (frontierSourceMM C scale n + 3) + 2 + scale)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSOuterRandomWidth_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (frontierHSOuterRandomWidth C scale u) encBits encUnary := by
  have hn := frontierTotalSourceSize_computableInPolyTime
  have he := (frontierSourceE_computableInPolyTime C scale).comp hn
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp hn
  have hslots := unary_add' (unary_add' (unary_mul' (const 3) (unary_add' hm (const 3)))
    (const 2)) (const scale)
  exact unary_mul' (unary_mul' (const u) he) hslots

/-- The bit width of an answer in the first compression. -/
noncomputable def frontierComposedAnswerWidth
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (source : List Bool) : ℕ :=
  let a := frontierHSPaddedAnswerWidth C scale u source
  let q := (compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate a false)).length
  let M := max floor (Nat.clog 2 (a + 2))
  let c := Nat.clog 2 M
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  composedAnswerBitBudget (Nat.clog 2 q) d (8 * d)


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedAnswerWidth_computableInPolyTime
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ)
      encBits Turing.MultiTapeTM.encUnary := by
  have ha := frontierHSPaddedAnswerWidth_computableInPolyTime C scale u
  have hfield := (compressionCubeFieldProgram_computableInPolyTime 3 z floor c₀ c₁ ρ).comp ha
  have hf := binary_clog_two.comp (unary_to_binary.comp (length_bits.comp hfield))
  have hmv := unary_add' ((compressionAddressDimension_computableInPolyTime floor z).comp ha)
    (const 1)
  have hk := (compressionCubeGridWidth_computableInPolyTime floor).comp ha
  have hd := unary_add' (unary_mul' (const 6)
    (unary_mul' (unary_mul' (const 4) hmv) (unary_sub' hk (const 1)))) (const 1)
  have hD := unary_mul' (const 8) hd
  have hcoeff := unary_max' (const 1)
    (unary_max' ((unary_pow 2).comp (unary_add' hd (const 1))) (unary_add' hD (const 1)))
  have h := unary_add' (const 2) (unary_mul' hcoeff hf)
  exact h.of_enc_eq fun _ => by
    simp only [frontierComposedAnswerWidth, composedAnswerBitBudget, composedAnswerCoeffCount,
      Function.comp_def]

open UniqueGames.DKKMS

/-- The degrees of the second compression, in unary: `pair (pair d (11 * d)) N`, where
`d = 6 * (N * (k - 1)) + 1`, `N = 4 * mv` is the inner point dimension and `k` the grid size. -/
noncomputable def frontierRecompressedDegreeProgram (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (z₂ floor₂ : ℕ) (source : List Bool) : List Bool :=
  let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
  let M := max floor₂ (Nat.clog 2 (a + 2))
  let c := Nat.clog 2 M
  let mv := (z₂ + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6*(4*mv*(k-1))+1
  wirePair (wirePair (List.replicate d false) (List.replicate (11*d) false))
    (List.replicate (4*mv) false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedDegreeValues_computableInPolyTime
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ : ℕ) :
    ComputableInPolyTime (fun source =>
      let degrees := frontierRecompressedDegreeProgram C scale u z floor c₀ c₁ ρ z₂ floor₂ source
      ((wirePairPrefix (wirePairPrefix degrees)).length,
        (wirePairSuffix (wirePairPrefix degrees)).length, (wirePairSuffix degrees).length))
      encBits (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) := by
  have ha := frontierComposedAnswerWidth_computableInPolyTime C scale u z floor c₀ c₁ ρ
  have hmv := unary_add' ((compressionAddressDimension_computableInPolyTime floor₂ z₂).comp ha) (const 1)
  have hn := unary_mul' (const 4) hmv
  have hk := (compressionCubeGridWidth_computableInPolyTime floor₂).comp ha
  have hd := unary_add' (unary_mul' (const 6) (unary_mul' hn (unary_sub' hk (const 1)))) (const 1)
  apply (hd.prod ((unary_mul' (const 11) hd).prod hn)).of_enc_eq
  intro source
  simp only [frontierRecompressedDegreeProgram, List.length_replicate,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierRecompressedDegreeProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ : ℕ) (ρ : ℝ) (z₂ floor₂ : ℕ) :
    ComputableInPolyTime (frontierRecompressedDegreeProgram C scale u z floor c₀ c₁ ρ z₂ floor₂)
      encBits encBits := by
  let unary := Turing.MultiTapeTM.encUnary
  let tail := Turing.MultiTapeTM.encPair unary unary
  have hv := frontierRecompressedDegreeValues_computableInPolyTime C scale u z floor c₀ c₁ ρ z₂ floor₂
  have hd := (bitsReplicate false).comp (fst unary tail)
  have hD := (bitsReplicate false).comp ((snd unary tail).fst')
  have hN := (bitsReplicate false).comp ((snd unary tail).snd')
  have h := (wirePair_computableInPolyTime.comp
    ((wirePair_computableInPolyTime.comp (hd.prod hD)).prod hN)).comp hv
  apply h.of_enc_eq
  intro a
  simp only [Function.comp_def, frontierRecompressedDegreeProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

noncomputable def frontierComposedDegreeProgram (C scale u z floor : ℕ) (source : List Bool) : List Bool :=
  let a := frontierHSPaddedAnswerWidth C scale u source
  let M := max floor (Nat.clog 2 (a + 2))
  let c := Nat.clog 2 M
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6*(4*mv*(k-1))+1
  wirePair (wirePair (List.replicate d false) (List.replicate (8*d) false))
    (List.replicate (4*mv) false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedDegreeValues_computableInPolyTime
    (C scale u z floor : ℕ) :
    ComputableInPolyTime (fun source =>
      let degrees := frontierComposedDegreeProgram C scale u z floor source
      ((wirePairPrefix (wirePairPrefix degrees)).length,
        (wirePairSuffix (wirePairPrefix degrees)).length, (wirePairSuffix degrees).length))
      encBits (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) := by
  have ha := frontierHSPaddedAnswerWidth_computableInPolyTime C scale u
  have hmv := unary_add' ((compressionAddressDimension_computableInPolyTime floor z).comp ha) (const 1)
  have hn := unary_mul' (const 4) hmv
  have hk := (compressionCubeGridWidth_computableInPolyTime floor).comp ha
  have hd := unary_add' (unary_mul' (const 6) (unary_mul' hn (unary_sub' hk (const 1)))) (const 1)
  apply (hd.prod ((unary_mul' (const 8) hd).prod hn)).of_enc_eq
  intro source
  simp only [frontierComposedDegreeProgram, List.length_replicate,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierComposedDegreeProgram_computableInPolyTime
    (C scale u z floor : ℕ) :
    ComputableInPolyTime (frontierComposedDegreeProgram C scale u z floor)
      encBits encBits := by
  let unary := Turing.MultiTapeTM.encUnary
  let tail := Turing.MultiTapeTM.encPair unary unary
  have hv := frontierComposedDegreeValues_computableInPolyTime C scale u z floor
  have hd := (bitsReplicate false).comp (fst unary tail)
  have hD := (bitsReplicate false).comp ((snd unary tail).fst')
  have hN := (bitsReplicate false).comp ((snd unary tail).snd')
  have h := (wirePair_computableInPolyTime.comp
    ((wirePair_computableInPolyTime.comp (hd.prod hD)).prod hN)).comp hv
  apply h.of_enc_eq
  intro a
  simp only [Function.comp_def, frontierComposedDegreeProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

end PCP.HarshaSudan.BinaryPolynomial
