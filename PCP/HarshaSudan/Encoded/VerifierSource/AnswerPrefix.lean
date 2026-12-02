import PCP.HarshaSudan.Encoded.Verifier.AnswerPrefix
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierAnswerPrefix
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.Graph.SourceSearch
import PCP.HarshaSudan.Encoded.APPrime.Amplification

/-!
# The answer prefix at the selected field

The Harsha–Sudan answers are written on tapes of a padded width, computed from the degree bound
`L ^ (scale + 3)`; the verifier reads only a prefix of each, of the width computed from the
source's degree bound. `sourceHSAnswerWidthProgram` computes both widths at the quotient field
selected from the source, and `sourceHSAnswerPrefixProgram` reads each of the three answers up to
the smaller one. Both are in `FP`, with correctness lemma `sourceHSAnswerPrefixProgram_reflect`.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS BinaryPolynomial Polynomial

/-- On input `wirePair lower (wirePair D N)`, the all-`false` word of length
`hsAnswerBitBudget lower.length r D.length N.length`. -/
def hsAnswerWidthProgram (r : ℕ) (z : List Bool) : List Bool :=
  List.replicate (hsAnswerBitBudget (wirePairPrefix z).length r
    (wirePairPrefix (wirePairSuffix z)).length (wirePairSuffix (wirePairSuffix z)).length) false

/-- The answer width at the quotient field selected from the source, as an all-`false` word: with
the source's degree bound when `padded = false`, and with the padded degree `L ^ (scale + 3)` when
`padded = true`. -/
noncomputable def sourceHSAnswerWidthProgram (C scale u : ℕ) (padded : Bool)
    (source : List Bool) : List Bool :=
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
  let L := sourceClogRuler C (sourceSizeRuler source)
  let d := if padded then List.replicate (L.length ^ (scale + 3)) false
    else sourceHSDegreeRuler C scale source
  hsAnswerWidthProgram scale (wirePair outer (wirePair d (sourceHSGridRuler C source)))

attribute [local irreducible] graphSourceSearchInput hsAnswerWidthProgram

/-- On input `wirePair source answers`, the prefixes of the three padded answers in `answers` of the
unpadded width `sourceHSAnswerWidthProgram C scale u false source`. -/
noncomputable def sourceHSAnswerPrefixProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  hsAnswerPrefixProgram
    (wirePair (sourceHSAnswerWidthProgram C scale u false source)
      (wirePair (sourceHSAnswerWidthProgram C scale u true source) (wirePairSuffix z)))

/-- The unpadded answer width is at most the padded one, under the size bounds on `L`. -/
theorem sourceHSAnswerWidthProgram_le (C scale u : ℕ) (source : List Bool)
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmm : (sourceMMProgram C scale (sourceSizeRuler source)).length ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hinner : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    (sourceHSAnswerWidthProgram C scale u false source).length ≤
      (sourceHSAnswerWidthProgram C scale u true source).length := by
  let L := Nat.clog 2
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
  have hcard := sourceHSInnerCardRuler_replicate C scale source hinner
  have hd : (sourceHSDegreeRuler C scale source).length ≤ L ^ (scale + 3) := by
    simp only [sourceHSDegreeRuler, hcard, List.length_replicate]
    exact routeBundleDegree_le_budget L scale 2066 2066
      (sourceMMProgram C scale (sourceSizeRuler source)).length
      (2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length)
      hlarge (by omega) hmm hinner
  simp only [sourceHSAnswerWidthProgram, Bool.false_eq_true, reduceIte,
    hsAnswerWidthProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    length_sourceClogRuler, sourceSizeRuler_length, hsAnswerBitBudget,
    hsAnswerCoeffCount]
  gcongr

/-- Correctness of `sourceHSAnswerPrefixProgram`: it outputs the concatenation of the
`answerPrefix`es of the three answers. -/
theorem sourceHSAnswerPrefixProgram_reflect (C scale u : ℕ) (source : List Bool)
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmm : (sourceMMProgram C scale (sourceSizeRuler source)).length ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hinner : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (answers : Fin 3 → Answer
      (sourceHSAnswerWidthProgram C scale u true source).length) :
    sourceHSAnswerPrefixProgram C scale u
      (wirePair source (List.ofFn (fun i : Fin 3 => List.ofFn (answers i))).flatten) =
      (List.ofFn (fun i : Fin 3 => List.ofFn
        (answerPrefix (sourceHSAnswerWidthProgram_le C scale u source
          hlarge hmm hinner) (answers i)))).flatten := by
  have h := hsAnswerPrefixProgram_reflect
    (sourceHSAnswerWidthProgram_le C scale u source hlarge hmm hinner) answers
  have he : List.replicate
      (sourceHSAnswerWidthProgram C scale u false source).length false =
      sourceHSAnswerWidthProgram C scale u false source := by
    simp [sourceHSAnswerWidthProgram, hsAnswerWidthProgram]
  have hp : List.replicate
      (sourceHSAnswerWidthProgram C scale u true source).length false =
      sourceHSAnswerWidthProgram C scale u true source := by
    simp [sourceHSAnswerWidthProgram, hsAnswerWidthProgram]
  rw [he, hp] at h
  simp only [sourceHSAnswerPrefixProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact h

set_option maxHeartbeats 800000

/-- At the quotient field selected from the source, the unpadded answer width is
`hsAnswerBitBudget` at dimension `scale`, degree `2067 * (mm + 2) * 2 ^ e + (mm + 3)` and grid size
`L ^ 3`, where `L = ⌈log₂ (C * |source|)⌉` and `mm`, `e` are the block parameters computed from
`L`. -/
theorem sourceHSAnswerWidthProgram_selected
    (C scale u mm e : ℕ) (source : List Bool)
    (outer : Fin (e * u) → Bool)
    (hgraph : wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))) = List.ofFn outer)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    (sourceHSAnswerWidthProgram C scale u false source).length =
      hsAnswerBitBudget (List.ofFn outer).length scale
        (2067 * (mm + 2) * 2 ^ e + (mm + 3))
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3) := by
  let controls := sourceHSControlProgram C scale source
  have hrouteCtrl : 2 ^
      (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale := by
    rw [sourceEProgram_length, sourceSizeRuler_length]
    rw [← hmm, ← he]
    exact hroute
  have hcontrol := sourceHSControlProgram_reflect C scale source hrouteCtrl
  have hd : (sourceHSDegreeRuler C scale source).length =
      2067 * (mm + 2) * 2 ^ e + (mm + 3) := by
    simpa only [sourceHSControlProgram, wirePairPrefix_wirePair, ← hmm, ← he]
      using hcontrol.1
  have hN : (sourceHSGridRuler C source).length =
      Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3 := by
    simpa only [sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      using hcontrol.2.1
  simp only [sourceHSAnswerWidthProgram, Bool.false_eq_true, ite_false,
    hsAnswerWidthProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    hgraph, hd, hN]


end
end PCP.HarshaSudan

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

theorem frontierHSAnswerPrefix_eq_legacy (C scale u : ℕ) (source answers : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierHSAnswerPrefix C scale u source answers =
      sourceHSAnswerPrefixProgram C scale u (wirePair source answers) := by
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hs := frontierHSControl_eq_legacy C scale source hc
  simp only [frontierHSAnswerPrefix, frontierAnswerPrefixes, sourceHSAnswerPrefixProgram, hsAnswerPrefixProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, sourceHSAnswerWidthProgram, hsAnswerWidthProgram,
    Bool.false_eq_true, ↓reduceIte, graphSourceSearchInput_eq_pair, hf, hs, sourceHSControlProgram, sourceHSGridRuler, length_sourceClogRuler, sourceSizeRuler_length,
    frontierTotalSourceSize_eq_decode, BinaryPolynomial.frontierFieldSlot,
    List.length_replicate, Nat.mul_comm]

end PCP.HarshaSudan
