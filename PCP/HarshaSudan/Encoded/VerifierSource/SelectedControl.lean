import PCP.HarshaSudan.Encoded.Psi.Circuit
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierControls
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierThirdCheck
import PCP.HarshaSudan.Encoded.BinaryField.ModulusSource
import PCP.HarshaSudan.Encoded.BinaryField.PrimitiveOrder
import PCP.DHK.FrontierThreeSAT
import PCP.HarshaSudan.GapPCS.Circuit
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit

/-!
# The selected control word

`sourceHSControlProgram` computes from the encoded source the control word of the Harsha–Sudan
verifier: unary rulers for the degree bound, the grid size and the query count, all computed
from `L = ⌈log₂ (C * |source|)⌉`, the block count `mm` and the inner field size `2 ^ e`. It is in
`FP`, and `sourceHSControlProgram_reflect` identifies the three lengths. The file also records the
exact degrees of the color `ψ` circuit and of the bundled `AP′` polynomial, which the degree ruler
matches.
-/

namespace PCP.HarshaSudan
section

open Polynomial BinaryPolynomial UniqueGames.DKKMS

/-- The size of the inner field as a unary word: `2 ^ e`, where `e` is the length of
`sourceEProgram`, when this is within the cap (`sourceHSInnerCardRuler_replicate`). -/
def sourceHSInnerCardRuler (C scale : ℕ) (source : List Bool) : List Bool :=
  BinaryPolynomial.orderRulerProgram
    (UniqueGames.DKKMS.wirePair (sourceEProgram C scale (sourceSizeRuler source))
      (sourceCapProgram C scale source))

/-- The grid size `L ^ 3` as a unary word, where `L = ⌈log₂ (C * |source|)⌉`. -/
def sourceHSGridRuler (C : ℕ) (source : List Bool) : List Bool :=
  List.replicate
    ((sourceClogRuler C (sourceSizeRuler source)).length ^ 3) false

/-- The degree bound `2067 * (mm + 2) * h + (mm + 3)` as a unary word, where `h` is the inner
field size; over a field with `h` elements this is the degree of the bundled `AP′` polynomial
(`colorAPPrimeBundle_degree_exact`). -/
def sourceHSDegreeRuler (C scale : ℕ) (source : List Bool) : List Bool :=
  let mm := sourceMMProgram C scale (sourceSizeRuler source)
  let h := sourceHSInnerCardRuler C scale source
  List.replicate (2067 * (mm.length + 2) * h.length + (mm.length + 3)) false

/-- The query count `gapPCSQueryCount (mm + 2) h` as a unary word, where `h` is the inner field
size. -/
def sourceHSQueryRuler (C scale : ℕ) (source : List Bool) : List Bool :=
  let mm := sourceMMProgram C scale (sourceSizeRuler source)
  let h := sourceHSInnerCardRuler C scale source
  List.replicate (gapPCSQueryCount (mm.length + 2) h.length) false

/-- The control word `wirePair degree (wirePair grid queries)` of the Harsha–Sudan verifier. -/
def sourceHSControlProgram (C scale : ℕ) (source : List Bool) : List Bool :=
  wirePair (sourceHSDegreeRuler C scale source)
    (wirePair (sourceHSGridRuler C source) (sourceHSQueryRuler C scale source))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceHSInnerCardRuler_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (sourceHSInnerCardRuler C scale) encBits encBits := by
  have he := (frontierSourceE_computableInPolyTime C scale).comp
    frontierTotalSourceSize_computableInPolyTime
  have hc := sourceCapProgram_length_computableInPolyTime C scale
  have h := orderRulerProgram_computableInPolyTime ((bitsReplicate true).comp he)
    ((bitsReplicate false).comp hc)
  apply h.of_enc_eq
  intro a
  have heq : List.replicate (frontierSourceE C scale (frontierTotalSourceSize a)) true =
      sourceEProgram C scale (sourceSizeRuler a) := by
    simp only [sourceEProgram, frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceSizeRuler_length]
  simp only [sourceHSInnerCardRuler, Function.comp_def, heq, orderRulerProgram_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  simp only [List.length_replicate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceHSGridRuler_computableInPolyTime (C : ℕ) :
    ComputableInPolyTime (sourceHSGridRuler C) encBits encBits := by
  have hlog := binary_clog_two.comp (unary_to_binary.comp
    (unary_mul' (const C) frontierTotalSourceSize_computableInPolyTime))
  have h := (bitsReplicate false).comp ((unary_pow 3).comp hlog)
  apply h.of_enc_eq
  intro a
  simp only [sourceHSGridRuler, Function.comp_def, length_sourceClogRuler,
    sourceSizeRuler_length, frontierTotalSourceSize_eq_decode]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceHSControlProgram_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (sourceHSControlProgram C scale) encBits encBits := by
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  have hh := length_bits.comp (sourceHSInnerCardRuler_computableInPolyTime C scale)
  have hd := unary_add' (unary_mul' (const 2067) (unary_mul' (unary_add' hm (const 2)) hh))
    (unary_add' hm (const 3))
  have hm₂ := unary_add' hm (const 2)
  have hq := unary_add' (unary_add' (unary_add' (unary_add' hm₂ (const 2)) (const 6))
    (unary_mul' hm₂ hh)) (const 1)
  have ruler := bitsReplicate false
  have pack := wirePair_computableInPolyTime
  have h := pack.comp ((ruler.comp hd).prod
    (pack.comp ((sourceHSGridRuler_computableInPolyTime C).prod (ruler.comp hq))))
  apply h.of_enc_eq
  intro a
  simp only [sourceHSControlProgram, sourceHSDegreeRuler, sourceHSQueryRuler,
    Function.comp_def, frontierSourceMM, frontierTotalSourceSize_eq_decode,
    sourceMMProgram_length, sourceSizeRuler_length, gapPCSQueryCount, Nat.mul_assoc]

theorem frontierHSGridSize_eq_length (C : ℕ) (source : List Bool) :
    frontierHSGridSize C source = (sourceHSGridRuler C source).length := by
  simp [frontierHSGridSize, sourceHSGridRuler, length_sourceClogRuler, frontierTotalSourceSize_eq_decode]

theorem frontierHSControlPacket_eq_source (C scale : ℕ) (source : List Bool) :
    frontierHSControlPacket C scale source = sourceHSControlProgram C scale source := by
  have he : (sourceEProgram C scale (sourceSizeRuler source)).length =
      frontierSourceE C scale (frontierTotalSourceSize source) := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length]
  have hh : (sourceHSInnerCardRuler C scale source).length =
      frontierHSInnerOrder C scale source := by
    simp only [sourceHSInnerCardRuler, orderRulerProgram_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    simp only [List.length_replicate, List.isEmpty_iff_length_eq_zero, he, frontierHSInnerOrder,
      min_comm]
  simp only [frontierHSControlPacket, frontierHSExactDegree, frontierHSGridSize,
    sourceHSControlProgram, sourceHSGridRuler,
    sourceHSDegreeRuler, sourceHSQueryRuler, hh, frontierSourceMM, frontierTotalSourceSize_eq_decode,
    sourceMMProgram_length, length_sourceClogRuler, sourceSizeRuler_length]

theorem sourceHSInnerCardRuler_replicate (C scale : ℕ) (source : List Bool)
    (hroute : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    sourceHSInnerCardRuler C scale source =
      List.replicate
        (2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length) false := by
  exact BinaryPolynomial.orderRulerProgram_replicate _ _
    (sourceCapProgram_covers C scale _ source hroute)

/-- The lengths of the three components of the control word: the degree
`2067 * (mm + 2) * 2 ^ e + (mm + 3)`, the grid size `L ^ 3` and the query count
`gapPCSQueryCount (mm + 2) (2 ^ e)`, when `2 ^ e` is within the cap. -/
theorem sourceHSControlProgram_reflect (C scale : ℕ) (source : List Bool)
    (hroute : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
    let mm := Nat.clog 2 (C * n) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * n)))
    let e := (Nat.clog 2 (C * n) + (mm - 1)) / mm
    (wirePairPrefix (sourceHSControlProgram C scale source)).length =
        2067 * (mm + 2) * 2 ^ e + (mm + 3) ∧
      (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
        (Nat.clog 2 (C * n)) ^ 3 ∧
      (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
        gapPCSQueryCount (mm + 2) (2 ^ e) := by
  dsimp only
  have hmm := sourceMMProgram_length C scale (sourceSizeRuler source)
  have he := sourceEProgram_length C scale (sourceSizeRuler source)
  have hh := sourceHSInnerCardRuler_replicate C scale source hroute
  simp only [sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    sourceHSDegreeRuler, sourceHSGridRuler, sourceHSQueryRuler,
    List.length_replicate, hh, hmm, he,
    length_sourceClogRuler, sourceSizeRuler_length]
  simp

theorem frontierHSControl_eq_legacy (C scale : ℕ) (source : List Bool)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierHSControl C scale source =
      ((wirePairPrefix (sourceHSControlProgram C scale source)).length,
        (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length,
        (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length) := by
  have he : frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length]
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  dsimp only [frontierHSControl]
  rw [he, hm, min_eq_right hc]
  simp only [sourceHSControlProgram,
    sourceHSDegreeRuler, sourceHSGridRuler, sourceHSQueryRuler,
    sourceHSInnerCardRuler, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    orderRulerProgram_replicate _ _ hc, length_sourceClogRuler,
    sourceSizeRuler_length, frontierTotalSourceSize_eq_decode]

/-- The canonical color arithmetization `ψ` has degree `2062`. -/
theorem colorPsiCanonicalCA_degree_exact (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length) :
    (colorPsiCanonicalCA lower hcap hmonic hdegree).deg = 2062 := by
  have h1 : Fintype.card booleanRuleColorProblem.C₁ = 2049 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card BooleanRuleTheoremColor = 2049
    rw [Nat.card_eq_fintype_card]
    exact booleanRuleTheoremColor_card
  have h2 : Fintype.card booleanRuleColorProblem.C₂ = 4 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card BooleanRuleProofColor = 4
    rw [Nat.card_eq_fintype_card]
    exact booleanRuleProofColor_card
  simp only [colorPsiCanonicalCA, colorArithmetizationOfEmbeddings]
  rw [h1, h2]

/-- The bundled `AP′` polynomial of the color instance has degree
`2067 * (mm + 2) * |𝔽| + (mm + 3)`. -/
theorem colorAPPrimeBundle_degree_exact {mm : ℕ} (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    (TH : (Fin (mm + 1) → AdjoinRoot (modulus lower)) →
      AdjoinRoot (modulus lower))
    (tag : Fin 4 → AdjoinRoot (modulus lower))
    (α : AdjoinRoot (modulus lower)) (L : ℕ) :
    apPrimeBundleDegree
      (colorAPPrimeInstance TH tag
        (colorPsiCanonicalCA lower hcap hmonic hdegree) α L) =
      2067 * (mm + 2) * Fintype.card (AdjoinRoot (modulus lower)) +
        (mm + 3) := by
  simp only [apPrimeBundleDegree, colorAPPrimeInstance]
  rw [colorPsiCanonicalCA_degree_exact]

end
end PCP.HarshaSudan
