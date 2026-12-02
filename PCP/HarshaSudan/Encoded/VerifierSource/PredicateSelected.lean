import PCP.HarshaSudan.Encoded.VerifierSource.Folding
import PCP.HarshaSudan.Encoded.VerifierSource.BKey
import PCP.HarshaSudan.Encoded.VerifierSource.VerifierSelected

/-!
# The predicate row and the B queries in terms of the verifier

`sourceHSBKeyProgram_selected_semantic`: under the numerical side conditions of the parameter
schedule, the predicate row computed from a random tape is the acceptance table of the outer
three-prover verifier over all triples of padded answers, and for each of the seven B queries the
computed folding bit and key are the folding bit `canonFlip` and the extended canonical query
`extendQuery accept (canonQuery …)` of the composed verifier (Harsha–Sudan, §4).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial
open scoped Classical

attribute [local irreducible] sourceHSFullAcceptProgram sourceHSPredicateRowProgram
  hsFullAccepts hsProversOfAnswers fullMIPCoeffTapeEquiv
  wirePair composedBCanonicalRow composedBRowProgram composedFirstSatBit
  canonQuery extendQuery bQueries toInnerRand innerTapeEquiv
  sourceHSAnswerWidthProgram

/-- Under the numerical side conditions of the parameter schedule, there are inner and outer
irreducible moduli, the graph-search output and the root `beta` such that for every random tape
`R`: `sourceHSPredicateRowProgram` lists the outer verifier's acceptance `accept` on all triples of
padded answers in `Encodable` order, and for each `k < 7` the B folding bit is
`canonFlip` of the `k`-th B query and the B key pairs the outer tape with the row of
`extendQuery accept (canonQuery …)` for that query. -/
theorem sourceHSBKeyProgram_selected_semantic
    (C scale c₁ u L : ℕ) (source : List Bool) (mm e : ℕ)
    [NeZero mm]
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
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e)
    (hscale : 2 ≤ scale)
    (hL : 2 ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmmLe : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e)
    (houterTarget : scale + 9 + c₁ ≤ scale * u)
    (heUpper : e ≤ scale * Nat.clog 2 (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (hgraph : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW (wirePair beta
          (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source)),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : NeZero (mm * e) :=
        ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
      letI : Fintype (AdjoinRoot (modulus innerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let innerCA := colorPsiCanonicalCA innerW
        (by simpa [innerW] using hcolor)
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
      let phi : PCP.SizedThreeSAT n :=
        ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
      let T := frontierThreeSATColorTable phi (mm * e) hcapacity
      let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
        (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
      let tag : Fin 4 → AdjoinRoot (modulus innerW) :=
        fun i => (AdjoinRoot.root (modulus innerW)) ^ (i.val + 1)
      let I := colorAPPrimeInstance TH tag innerCA
        (AdjoinRoot.root (modulus innerW)) L
      let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
        (modulus_monic outerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
      let gridSize := Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3
      let d := 2067 * (mm + 2) * 2 ^ e + (mm + 3)
      let E := canonicalGridTupleEmbedding outerBits
        (by
          have hc := selectedHSGridCapacity
            (Nat.clog 2 (C * PCP.threeSATSize
              (PCP.DHK.EncodedThreeSAT.decode source)))
            scale c₁ e u hL hscale heScale houterTarget
          simpa [outerW] using hc.le)
        (by
          have hc : (gridOf iota).card = 2 ^ e := by
            rw [card_gridOf]
            rw [← Fintype.card_congr
              (quotientCoeffEquiv (modulus innerW) innerW.length
                (modulus_monic innerW)
                (Polynomial.natDegree_eq_of_degree_eq_some
                  (modulus_degree innerW)))]
            simp [innerW]
          rw [hc]
          exact selectedHSQueryCapacity
            (Nat.clog 2 (C * PCP.threeSATSize
              (PCP.DHK.EncodedThreeSAT.decode source)))
            scale 2066 mm e hL hscale hlarge hmmLe hroute)
      let a := (sourceHSAnswerWidthProgram C scale u true source).length
      ∀ R : RandTape (((e * u) * (3 * (mm + 3) + 2 + scale)) + (PCP.HarshaSudan.innerBits 3 a)),
        let accept := fun paddedAnswers : Fin 3 → Answer a =>
          let hwidth := sourceHSAnswerWidthProgram_le C scale u source
            hlarge (by
              rw [sourceMMProgram_length, sourceSizeRuler_length]
              rw [← hmm]
              exact hmmLe) (by
              rw [sourceEProgram_length, sourceSizeRuler_length]
              rw [← hmm, ← he]
              exact hroute)
          let hExact := sourceHSAnswerWidthProgram_selected C scale u mm e source outer
            (by
              simp only [hgraph, wirePairPrefix_wirePair]
              rfl) hmm he hroute
          let answers : Fin 3 → Answer (hsAnswerBitBudget outerW.length scale d gridSize) :=
            fun i => Eq.mp (congrArg Answer hExact)
              (answerPrefix hwidth (paddedAnswers i))
          let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
            (mm + 3) scale (modulus_monic outerW)
            (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
            (fun i => ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale)) (PCP.HarshaSudan.innerBits 3 a) R).1) ⟨i.val, by simpa [outerW] using i.isLt⟩)
          let S := canonicalGrid outerBits
            (by
              have hc := selectedHSGridCapacity
                (Nat.clog 2 (C * PCP.threeSATSize
                  (PCP.DHK.EncodedThreeSAT.decode source)))
                scale c₁ e u hL hscale heScale houterTarget
              simpa [outerW] using hc.le)
          let innerBits := quotientCoeffEquiv (modulus innerW) innerW.length
            (modulus_monic innerW)
            (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
          let pointIndex := selectedPointEquiv outerBits
            (by rw [← Fintype.card_congr outerBits]; simp)
          let enum := canonicalPrimeGridEnum iota innerW.length innerBits
            (by rw [← Fintype.card_congr innerBits]; simp)
          let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
            fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
          let J := colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum
          let jSel := UniformConstraintSelector.dropHead
            (AdjoinRoot (modulus outerW)) (mm + 2) (tailEquiv := pointIndex)
          let hScard : S.card = gridSize := by
            dsimp only [S]
            exact canonicalGrid_card outerBits _
          let answersS : Fin 3 → Answer
              (hsAnswerBitBudget outerW.length scale d S.card) :=
            fun i => Eq.mp (congrArg
              (fun N => Answer (hsAnswerBitBudget outerW.length scale d N))
                hScard.symm) (answers i)
          decide (hsFullAccepts J S E jSel
                (hsProversOfAnswers outerBits S d
                  (hsAnswerBitBudget outerW.length scale d S.card)
                  (le_refl _) answersS) omega)
        (∀ k : Fin 7,
          (let key := frontierHSBKey C scale u k source (List.ofFn R)
           UniqueGames.DKKMS.wirePair key.1 key.2) = sourceHSBKeyProgram C scale u k (UniqueGames.DKKMS.wirePair source (List.ofFn R)) ∧
          [frontierHSBFoldBit C scale u k source (List.ofFn R)] =
            sourceHSBFoldBitProgram C scale u k (UniqueGames.DKKMS.wirePair source (List.ofFn R))) ∧
        (sourceHSPredicateRowProgram C scale u (wirePair source (List.ofFn R)) =
          (Encodable.sortedUniv (Fin 3 → Answer a)).map accept ∧
        ∀ k : Fin 7,
          sourceHSBFoldBitProgram C scale u k (wirePair source (List.ofFn R)) =
            [canonFlip (bQueries accept (toInnerRand accept
              (innerTapeEquiv 3 a
                ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
                  (PCP.HarshaSudan.innerBits 3 a) R).2))) k)] ∧
          sourceHSBKeyProgram C scale u k (wirePair source (List.ofFn R)) =
            wirePair (List.ofFn ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
              (PCP.HarshaSudan.innerBits 3 a) R).1))
              ((Encodable.sortedUniv (Fin 3 → Answer a)).map
                (extendQuery accept (canonQuery (bQueries accept
                  (toInnerRand accept (innerTapeEquiv 3 a
                    ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
                      (PCP.HarshaSudan.innerBits 3 a) R).2))) k))))) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hsem⟩ :=
    sourceHSFullAcceptProgram_selected_semantic C scale c₁ u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hsem ⊢
  intro R
  have houter := encodedOuterPrimitiveModulusInput_degree C scale u source mm e hmm he
  simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] at houter
  have hinner : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length, ← hmm]
  have hr : (sourceHSOuterRandomRuler C scale u source).length =
      (e * u) * (3 * (mm + 3) + 2 + scale) := by
    rw [sourceHSOuterRandomRuler_length, houter, hinner]
  have heSrc : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  have hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length := by
    rw [heSrc]
    exact sourceCapProgram_covers C scale e source hroute
  have hnative := frontierHSPredicateRow_reflect C scale u source (heSrc.symm ▸ hepos) hupos hc
  dsimp only at hnative
  rw [hr] at hnative
  have hrow := sourceHSPredicateRowProgram_reflect C scale u source
  dsimp only at hrow
  rw [hr] at hrow
  have hrowEq : frontierHSPredicateRow C scale u source (List.ofFn R) =
      sourceHSPredicateRowProgram C scale u (wirePair source (List.ofFn R)) := by
    rw [hnative R]
    rw [hrow R]
    apply List.map_congr_left
    intro paddedAnswers _
    have hh := hsem true ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
      (PCP.HarshaSudan.innerBits 3 (sourceHSAnswerWidthProgram C scale u true source).length) R).1)
      paddedAnswers
    simp only [Bool.cond_true, List.cons.injEq, and_true] at hh
    have hl := hsem false ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
      (PCP.HarshaSudan.innerBits 3 (sourceHSAnswerWidthProgram C scale u true source).length) R).1)
      paddedAnswers
    simp only [Bool.cond_false] at hl
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hh.trans hl.symm
  refine ⟨fun k => frontierHSBQuery_eq_wire_of_row C scale u k source (List.ofFn R)
    (heSrc.symm ▸ hepos) hupos hc
    hrowEq, ?_⟩
  constructor
  · rw [← hrowEq, hnative R]
    apply List.map_congr_left
    intro paddedAnswers _
    have hh := hsem true ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
      (PCP.HarshaSudan.innerBits 3 (sourceHSAnswerWidthProgram C scale u true source).length) R).1)
      paddedAnswers
    simp only [Bool.cond_true, List.cons.injEq, and_true] at hh
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hh
  · intro k
    have hflags := fun x => Bool.decide_congr (hsem false
      ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
        (PCP.HarshaSudan.innerBits 3 (sourceHSAnswerWidthProgram C scale u true source).length) R).1) x)
    simp only [Bool.cond_false] at hflags
    have hfold := sourceHSBFoldBitProgram_eq_legacy C scale u k
    have hcontrols := sourceHSBRowProgram_controls C scale u source (List.ofFn R) k
    constructor
    · rw [hfold]
      rw [hcontrols, hr]
      rw [hrow R]
      simp_rw [hflags]
      convert composedBRowProgram_canonFlip (by decide) _ R k using 1
      simp
    · rw [sourceHSBKeyProgram_eq_legacy]
      simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, hfold]
      rw [hcontrols, hr]
      rw [hrow R]
      simp_rw [hflags]
      have htape : (List.ofFn R).take ((e * u) * (3 * (mm + 3) + 2 + scale)) =
          List.ofFn ((splitTape ((e * u) * (3 * (mm + 3) + 2 + scale))
            (PCP.HarshaSudan.innerBits 3
              (sourceHSAnswerWidthProgram C scale u true source).length) R).1) := by
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          simp only [List.getElem_take, List.getElem_ofFn]
          rfl
      rw [htape]
      apply congrArg (UniqueGames.DKKMS.wirePair _)
      convert composedBCanonicalRow_extendQuery (by decide) _ R k using 1
      simp

end BinaryPolynomial
end
end PCP.HarshaSudan
