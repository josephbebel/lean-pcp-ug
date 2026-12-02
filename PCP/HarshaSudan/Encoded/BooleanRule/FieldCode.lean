import PCP.HarshaSudan.Encoded.BooleanRule.ColorCode
import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.BinaryField.FrontierCounter
import UniqueGames.DKKMS.WirePairReader

/-! # Field words for the Boolean rule color codes

The color embeddings of Proposition 23 of Harsha–Sudan, *Small PCPs with low query complexity*
(`booleanRuleTheoremFieldCode`, `booleanRuleProofFieldCode`), send a color with numeric code `c`
to the element of `𝔽₂[X]/(modulus lower)` with coefficient word `(boolFunIndex E).symm c`, where
`E = lower.length`; the rank of a word under `boolFunIndex` is the little-endian value of the
reversed word. This file defines the polynomial-time program `encodedColorFieldWord`, which pads a
12-bit code word with zeros to length `E` and reverses it, and proves that it emits these
coefficient words (`encodedTheoremFieldWord`, `encodedProofFieldWord`). -/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- The coefficient word of a color code. On input `pair lower code`, with `code` a 12-bit word, it
pads `code` with `lower.length - 12` zeros and reverses the result. -/
def encodedColorFieldWord (z : List Bool) : List Bool :=
  let lower := UniqueGames.DKKMS.wirePairPrefix z
  let code := UniqueGames.DKKMS.wirePairSuffix z
  (code ++ List.replicate (lower.length - 12) false).reverse

theorem encodedColorFieldWord_pair (lower code : List Bool) :
    encodedColorFieldWord (wirePair lower code) =
      (code ++ List.replicate (lower.length - 12) false).reverse := by
  simp only [encodedColorFieldWord, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem encodedColorFieldWord_computableInPolyTime :
    ComputableInPolyTime encodedColorFieldWord encBits encBits := by
  have width := length_bits.comp wirePairPrefix_computableInPolyTime
  have padding := (bitsReplicate false).comp (unary_sub' width (const 12))
  exact bitsReverse.comp (bitsAppend wirePairSuffix_computableInPolyTime padding)

open Cslib.BitString in
theorem frontierColorWord_index (E : ℕ) (code : List Bool) (hc : code.length ≤ E)
    (hv : lsbValue code < 2 ^ E) :
    (code ++ List.replicate (E - code.length) false).reverse =
      List.ofFn ((boolFunIndex E).symm ⟨lsbValue code, hv⟩) := by
  rw [← primitiveModulusCandidate_lowBits]
  apply congrArg List.reverse
  have h := lowBits_lsbValue (code ++ List.replicate (E - code.length) false)
  simpa only [List.length_append, List.length_replicate, Nat.add_sub_of_le hc,
    lsbValue_append, lsbValue_replicate_false, mul_zero, add_zero] using h.symm

theorem encodedColorFieldWord_index (lower code : List Bool)
    (hc : code.length = 12) (he : 12 ≤ lower.length)
    (hv : Cslib.BitString.lsbValue code < 2 ^ lower.length) :
    encodedColorFieldWord (wirePair lower code) =
      List.ofFn ((boolFunIndex lower.length).symm ⟨Cslib.BitString.lsbValue code, hv⟩) := by
  have h := frontierColorWord_index lower.length code (by omega) hv
  rw [encodedColorFieldWord_pair]
  rw [hc] at h
  exact h

/-- On the 12-bit word of a theorem color's code, `encodedColorFieldWord` emits the coefficient word
`booleanRuleTheoremWord` of that color. -/
theorem encodedTheoremFieldWord (lower : List Bool) (he : 12 ≤ lower.length)
    (hcap : 2049 ≤ 2 ^ lower.length) (t : BooleanRuleTheoremColor) :
    encodedColorFieldWord
      (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode t))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap t) := by
  have hlt12 : booleanRuleTheoremCode t < 2 ^ 12 := by
    have h := booleanRuleTheoremCode_lt t
    have hp : 2 ^ 12 = 4096 := by decide
    omega
  have hcode : Cslib.BitString.lsbValue (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode t)) =
      booleanRuleTheoremCode t :=
    Cslib.BitString.lsbValue_lowBits hlt12
  have hv : Cslib.BitString.lsbValue (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode t)) <
      2 ^ lower.length := by
    rw [hcode]
    exact (booleanRuleTheoremCode_lt t).trans_le hcap
  have h := encodedColorFieldWord_index lower
    (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode t))
    (Cslib.BitString.length_lowBits 12 _) he hv
  simpa only [hcode, booleanRuleTheoremWord] using h

/-- On the 12-bit word of a proof color's code, `encodedColorFieldWord` emits the coefficient word
`booleanRuleProofWord` of that color. -/
theorem encodedProofFieldWord (lower : List Bool) (he : 12 ≤ lower.length)
    (hcap : 2049 ≤ 2 ^ lower.length) (a : BooleanRuleProofColor) :
    encodedColorFieldWord
      (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode a))) =
      List.ofFn (booleanRuleProofWord lower.length hcap a) := by
  have hlt12 : booleanRuleProofCode a < 2 ^ 12 := by
    have h := booleanRuleProofCode_lt a
    have hp : 2 ^ 12 = 4096 := by decide
    omega
  have hcode : Cslib.BitString.lsbValue (Cslib.BitString.lowBits 12 (booleanRuleProofCode a)) =
      booleanRuleProofCode a :=
    Cslib.BitString.lsbValue_lowBits hlt12
  have hv : Cslib.BitString.lsbValue (Cslib.BitString.lowBits 12 (booleanRuleProofCode a)) <
      2 ^ lower.length := by
    rw [hcode]
    exact (booleanRuleProofCode_lt a).trans (by omega)
  have h := encodedColorFieldWord_index lower
    (Cslib.BitString.lowBits 12 (booleanRuleProofCode a))
    (Cslib.BitString.length_lowBits 12 _) he hv
  simpa only [hcode, booleanRuleProofWord] using h

end
open BinaryPolynomial in
/-- The color arithmetization of `booleanRuleColorProblem` over `GF(2)[X]/(lower)` given by the
injective field codes `booleanRuleTheoremFieldCode` and `booleanRuleProofFieldCode`. -/
noncomputable def colorPsiCanonicalCA (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length) :
    ColorArithmetization booleanRuleColorProblem (AdjoinRoot (modulus lower)) :=
  colorArithmetizationOfEmbeddings booleanRuleColorProblem
    (AdjoinRoot (modulus lower))
    (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
    (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
    (booleanRuleTheoremFieldCode_injective (modulus lower) lower.length
      hmonic hdegree hcap)
    (booleanRuleProofFieldCode_injective (modulus lower) lower.length
      hmonic hdegree hcap)

end PCP.HarshaSudan
