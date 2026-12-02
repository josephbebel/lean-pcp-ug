import PCP.HarshaSudan.Encoded.VerifierSource.CompactDecision

/-!
# The decision context is linear in the answer width

`sourceHSContextProgram_length_le_answer` bounds the length of the verifier's decision context
(`sourceHSContextProgram`) by `(2 · scale + 120) · (a + 1)`, where `a` is the padded answer width.
This is the size bound needed to apply the answer-size reduction of Arora–Sudan's Lemma 5
(`lemma5_cs`) to the three-prover verifier.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

attribute [local irreducible] graphSourceSearchInput sourceHSContextProgram
  sourceGapPCSContextProgram sourceHSAnswerWidthProgram sourceHSControlProgram
  sourceHSDegreeRuler sourceHSGridRuler sourceHSQueryRuler sourceHSInnerCardRuler
  rootSearchProgram sourceOuterCapProgram orderRulerProgram

/-- Under the numerical side conditions of the parameter schedule on `mm`, `e` and
`L = ⌈log₂ (C·n)⌉` (`n` the 3SAT size of the source), the decision context of `wirePair source tape` has
length at most `(2 · scale + 120) · (a + 1)`, where `a` is the padded answer width, for every tape
word. -/
theorem hsContexts_length_le_answer
    (C scale u : ℕ) (source tape : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hscale : 1 ≤ scale) :
    (sourceHSContextProgram C scale u (wirePair source tape)).length ≤
      (2 * scale + 120) *
        ((sourceHSAnswerWidthProgram C scale u true source).length + 1) ∧
    (frontierHSContext C scale u source tape).length ≤
      (2 * scale + 120) *
        ((sourceHSAnswerWidthProgram C scale u true source).length + 1) := by
  let L := Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
  let f := e * u
  let h := 2 ^ e
  let d := 2067 * (mm + 2) * h + (mm + 3)
  let a := (sourceHSAnswerWidthProgram C scale u true source).length
  let A := hsAnswerBitBudget f scale d (L ^ 3)
  have hfpos : 0 < f := Nat.mul_pos hepos hupos
  have he_le : e ≤ f := Nat.le_mul_of_pos_right e hupos
  have hhpos : 0 < h := Nat.two_pow_pos e
  have hmmP : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length, ← hmm]
  have heP : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    simpa only [encodedPrimitiveModulusSourceInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] using
      (encodedPrimitiveModulusSourceInput_degree C scale source mm e hmm he)
  have hmmL : (sourceMMProgram C scale (sourceSizeRuler source)).length ≤ L := by
    rw [hmmP, hmm]
    exact Nat.div_le_self _ _
  have hrouteP : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) * L ^ scale := by simpa only [heP] using hroute
  have hcard := sourceHSInnerCardRuler_replicate C scale source hrouteP
  have hd : (sourceHSDegreeRuler C scale source).length = d := by
    simp only [sourceHSDegreeRuler, hmmP, hcard, List.length_replicate, heP]
    rfl
  have hN : (sourceHSGridRuler C source).length = L ^ 3 := by
    simp only [sourceHSGridRuler, List.length_replicate,
      length_sourceClogRuler, sourceSizeRuler_length]
    rfl
  have hq : (sourceHSQueryRuler C scale source).length ≤ d + 8 := by
    simp only [sourceHSQueryRuler, hmmP, hcard, List.length_replicate, heP,
      gapPCSQueryCount]
    dsimp only [d, h]
    nlinarith only [Nat.zero_le ((mm + 2) * 2 ^ e)]
  have hdpos : 0 < d := by dsimp only [d]; omega
  have hmmD : mm + 2 ≤ d + 1 := by dsimp only [d]; omega
  have hhD : h ≤ d := by
    have ht : h ≤ (mm + 2) * h := Nat.le_mul_of_pos_left h (by omega)
    dsimp only [d]
    nlinarith only [ht]
  obtain ⟨inner, outer, hirr, horr, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e hmm he
      hepos hupos hroute hQ hpad
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  have hcap : 2 ^ f ≤ (sourceOuterCapProgram C scale u source).length := by
    simpa only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair] using
      (encodedOuterPrimitiveModulusInput_covers C scale u e source hroute)
  have hcapI : 2 ^ e ≤ (sourceOuterCapProgram C scale u source).length :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he_le).trans hcap
  have hqi : orderRulerProgram
      (UniqueGames.DKKMS.wirePair innerW (sourceOuterCapProgram C scale u source)) =
      List.replicate h false := by
    simpa only [innerW, List.length_ofFn, h] using
      (orderRulerProgram_replicate innerW (sourceOuterCapProgram C scale u source)
        (by simpa only [innerW, List.length_ofFn] using hcapI))
  have hbeta : beta.length = f := by
    dsimp only [beta]
    have hroot := frontierRootSearch_eq_legacy outerW innerW
      (sourceOuterCapProgram C scale u source)
    rw [← hroot, frontierRootSearch_length]
    exact List.length_ofFn
  have hexact : (sourceHSAnswerWidthProgram C scale u false source).length = A := by
    simp only [sourceHSAnswerWidthProgram, Bool.false_eq_true, reduceIte,
      hsAnswerWidthProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
      hgraph, hd, hN, List.length_ofFn]
    rfl
  have hAa : A ≤ a := by
    rw [← hexact]
    exact sourceHSAnswerWidthProgram_le C scale u source hlarge hmmL hrouteP
  have hlinear : (d + 1) * f ≤ A := by
    have hsquare : d + 1 ≤ (d + 1) ^ 2 := by nlinarith only [Nat.zero_le d]
    have hcount : d + 1 ≤ hsAnswerCoeffCount scale d (L ^ 3) :=
      hsquare.trans (hsPlaneCoeffCount_le scale d (L ^ 3))
    have ht := Nat.mul_le_mul_right f hcount
    dsimp only [A, hsAnswerBitBudget]
    omega
  have hfA : f ≤ A :=
    (Nat.le_mul_of_pos_left f (by omega : 0 < d + 1)).trans hlinear
  have hdA : d ≤ A := by
    have ht : d ≤ (d + 1) * f :=
      (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hfpos)
    exact ht.trans hlinear
  have hNA : L ^ 3 ≤ A :=
    gridScale_le_hsAnswerBitBudget (L ^ 3) f scale d (L ^ 3)
      le_rfl hfpos hscale hdpos
  have hfa : f ≤ a := hfA.trans hAa
  have hda : d ≤ a := hdA.trans hAa
  have hNa : L ^ 3 ≤ a := hNA.trans hAa
  have hmf : (mm + 2) * f ≤ a :=
    (Nat.mul_le_mul_right f hmmD).trans (hlinear.trans hAa)
  have hcontrols : (sourceHSControlProgram C scale source).length ≤ 5 * a + 12 := by
    simp only [sourceHSControlProgram, wirePair_length, hd, hN]
    omega
  let rank := sourceMIPTailRankProgram C scale u (wirePair source tape)
  have hgap := sourceGapPCSContextProgram_length_le C scale u source rank
  dsimp only at hgap
  rw [hgraph] at hgap
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_ofFn, List.length_replicate] at hgap
  change (sourceGapPCSContextProgram C scale u (wirePair source rank)).length ≤
    4 * f + 8 * e + 4 * beta.length + 2 * mm +
      2 * (orderRulerProgram (wirePair innerW (sourceOuterCapProgram C scale u source))).length +
      2 * ((mm + 2) * f) + f + 20 at hgap
  rw [hqi, List.length_replicate, hbeta] at hgap
  have hgapBound : (sourceGapPCSContextProgram C scale u (wirePair source rank)).length ≤
      23 * a + 20 := by
    nlinarith only [hgap, hfa, he_le, hda, hhD, hmf, hmmD, hdpos]
  have hctx := sourceHSContextProgram_length_le C scale u source tape
  dsimp only at hctx
  rw [hgraph] at hctx
  simp only [wirePairPrefix_wirePair, List.length_ofFn] at hctx
  rw [hexact] at hctx
  change (sourceHSContextProgram C scale u (wirePair source tape)).length ≤
    4 * f + 2 * (sourceHSControlProgram C scale source).length + 4 * A +
      2 * a + 2 * ((scale + 4) * f) +
      (sourceGapPCSContextProgram C scale u (wirePair source rank)).length + 22 at hctx
  have hsample : (scale + 4) * f ≤ (scale + 4) * a :=
    Nat.mul_le_mul_left _ hfa
  have hctxBound : (sourceHSContextProgram C scale u (wirePair source tape)).length ≤
      (2 * scale + 51) * a + 66 := by
    nlinarith only [hctx, hfa, hcontrols, hAa, hsample, hgapBound]
  constructor
  · change (sourceHSContextProgram C scale u (wirePair source tape)).length ≤
      (2 * scale + 120) * (a + 1)
    nlinarith only [hctxBound, Nat.zero_le scale, Nat.zero_le a]
  · have hc := sourceCapProgram_covers C scale e source hroute
    have hfields := frontierSourceGraphGeometry_eq_legacy C scale u source []
      (heP.symm ▸ hepos) hupos (heP.symm ▸ hc)
    rw [hgraph] at hfields
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hfields
    have hmmF : frontierSourceMM C scale (frontierTotalSourceSize source) = mm := by
      simpa only [frontierSourceMM, frontierTotalSourceSize_eq_decode] using hmm.symm
    let rankF := frontierSourceMIPTailRank C scale u source tape
    have hgapF := frontierSourceGapPCSContext_length_le C scale u source rankF
    dsimp only at hgapF
    rw [hfields, hmmF] at hgapF
    simp only [List.length_ofFn] at hgapF
    have hne : innerW.isEmpty = false := by
      simp [innerW, Nat.ne_of_gt hepos]
    rw [hne, hbeta] at hgapF
    simp only [Bool.false_eq_true, ite_false, min_eq_right hcapI] at hgapF
    change (frontierSourceGapPCSContext C scale u source rankF).length ≤
      4 * f + 4 * e + 2 * f + 2 * mm + 2 * h + 2 * ((mm + 2) * f) + f + 16 at hgapF
    have hgapFBound : (frontierSourceGapPCSContext C scale u source rankF).length ≤
        23 * a + 20 := by
      nlinarith only [hgapF, hfa, he_le, hda, hhD, hmf, hmmD, hdpos]
    have hctxF := frontierHSContext_length_le C scale u source tape
    dsimp only at hctxF
    rw [hfields, hexact, frontierHSPaddedAnswerWidth_eq_source] at hctxF
    simp only [List.length_ofFn] at hctxF
    change (frontierHSContext C scale u source tape).length ≤
      4 * f + 2 * (sourceHSControlProgram C scale source).length + 4 * A +
        2 * a + 2 * ((scale + 4) * f) +
        (frontierSourceGapPCSContext C scale u source rankF).length + 22 at hctxF
    change (frontierHSContext C scale u source tape).length ≤
      (2 * scale + 120) * (a + 1)
    nlinarith only [hctxF, hfa, hcontrols, hAa, hsample, hgapFBound,
      Nat.zero_le scale, Nat.zero_le a]

theorem sourceHSContextProgram_length_le_answer
    (C scale u : ℕ) (source tape : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hscale : 1 ≤ scale) :
    (sourceHSContextProgram C scale u (wirePair source tape)).length ≤
      (2 * scale + 120) * ((sourceHSAnswerWidthProgram C scale u true source).length + 1) :=
  (hsContexts_length_le_answer C scale u source tape mm e hmm he hepos hupos hroute hQ
    hpad hlarge hscale).1

theorem frontierHSContext_length_le_answer
    (C scale u : ℕ) (source tape : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hscale : 1 ≤ scale) :
    (frontierHSContext C scale u source tape).length ≤
      (2 * scale + 120) * ((sourceHSAnswerWidthProgram C scale u true source).length + 1) :=
  (hsContexts_length_le_answer C scale u source tape mm e hmm he hepos hupos hroute hQ
    hpad hlarge hscale).2

end BinaryPolynomial
end
end PCP.HarshaSudan
