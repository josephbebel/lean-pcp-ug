import PCP.HarshaSudan.Encoded.VerifierSource.PredicateSelected
import PCP.HarshaSudan.Encoded.VerifierSource.VarietyKeySemantic
import PCP.HarshaSudan.Encoded.VerifierSource.AQuery

/-!
# The ten query keys in terms of the composed verifier

For a fixed encoded 3SAT input satisfying the numerical side conditions of the parameter schedule,
the inner and outer binary fields and the root `beta` are read off the output of
`graphSourceSearchInput`. `sourceHSQueryProgram_selected_common` shows that one such choice serves
both the outer question keys (two keys are equal exactly when the questions `hsFullQuestions` are)
and the predicate row and B queries (`sourceHSBKeyProgram_selected_semantic`).

`sourceHSQueryProgram_selected_semantic` then forms the three-prover verifier `V` with questions
`hsFullQuestions` and acceptance `hsFullAccepts` on the padded answers, over the bounded
field-valued question alphabet of the paper. For every random tape, each of the ten query slots of
`sourceHSQueryProgram` has the folding bit `queryFlip V () R slot`, and two query keys are equal
exactly when the corresponding `queryIndex` values are.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan Polynomial UniqueGames.DKKMS
open scoped Classical

attribute [local irreducible] sourceHSFullAcceptProgram sourceHSPredicateRowProgram
  hsFullAccepts hsProversOfAnswers fullMIPCoeffTapeEquiv
  UniqueGames.DKKMS.wirePair composedBCanonicalRow composedBRowProgram composedFirstSatBit
  canonQuery extendQuery bQueries toInnerRand innerTapeEquiv
  sourceHSAnswerWidthProgram hsFullQuestions
/-- Under the numerical side conditions of the parameter schedule, one choice of inner and outer
irreducible moduli, graph-search output and root `beta` satisfies both: the outer question keys of
provers `i`, `j` on tapes `R`, `T` are equal if and only if the questions `hsFullQuestions` are; and
the predicate row, B folding bits and B keys are as in `sourceHSBKeyProgram_selected_semantic`. -/
theorem sourceHSQueryProgram_selected_common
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
      (∀ (R T : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)))
          (i j : Fin 3),
        let omegaR := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
          (fun t => R ⟨t.val, by simpa [outerW] using t.isLt⟩)
        let omegaT := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
          (fun t => T ⟨t.val, by simpa [outerW] using t.isLt⟩)
        sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R)) =
          sourceHSQuestionKeyProgram C scale u j (wirePair source (List.ofFn T)) ↔
          (hsFullQuestions J S E jSel omegaR) i =
            (hsFullQuestions J S E jSel omegaT) j) ∧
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
        (∀ slot : Fin 3 ⊕ Fin 7,
          (frontierHSQuery C scale u slot source (List.ofFn R)).2 =
            (UniqueGames.DKKMS.wirePairSuffix (sourceHSQueryProgram C scale u slot
              (UniqueGames.DKKMS.wirePair source (List.ofFn R)))).headD false) ∧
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
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hB⟩ :=
    sourceHSBKeyProgram_selected_semantic C scale c₁ u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  obtain ⟨inner', outer', hirr', horr', hgraph', hroot', hQtail⟩ :=
    sourceHSVarietyKeyProgram_selected C scale c₁ u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  have hpacked := hgraph.symm.trans hgraph'
  have ho := congrArg (fun w => wirePairPrefix (wirePairPrefix (wirePairPrefix w))) hpacked
  simp only [wirePairPrefix_wirePair] at ho
  have hi := congrArg (fun w =>
    wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix w))))) hpacked
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hi
  have hout : outer = outer' := List.ofFn_inj.mp ho
  have hin : inner = inner' := List.ofFn_inj.mp hi
  subst outer'
  subst inner'
  have hN : (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3 := by
    simp only [sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      sourceHSGridRuler, List.length_replicate, length_sourceClogRuler,
      sourceSizeRuler_length]
  have hdec : Classical.decEq (AdjoinRoot (modulus (List.ofFn outer))) =
      AdjoinRoot.instDecidableEq (modulus (List.ofFn outer)) := Subsingleton.elim _ _
  have hdecInner : Classical.decEq (AdjoinRoot (modulus (List.ofFn inner))) =
      AdjoinRoot.instDecidableEq (modulus (List.ofFn inner)) := Subsingleton.elim _ _
  dsimp only at hQtail
  rw [hdec, hdecInner, hN] at hQtail
  obtain ⟨hinnerCard, houterCard, hcap, hk, _, _, hquestion⟩ := hQtail
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hB hquestion ⊢
  constructor
  · exact hquestion
  · have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
      rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
    have hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
        (sourceCapProgram C scale source).length := by
      rw [hd]
      exact sourceCapProgram_covers C scale e source hroute
    intro R
    exact ⟨fun slot => frontierHSQuery_flip_eq_wire C scale u slot source (List.ofFn R)
      (hd.symm ▸ hepos) hupos hc (fun k => ((hB R).1 k).2), (hB R).2⟩

/-- Under the numerical side conditions of the parameter schedule, there are inner and outer
irreducible moduli, graph-search output and root `beta` such that, for the three-prover verifier
`V` they determine and every random tape `R`, each of the ten query slots of `sourceHSQueryProgram`
has folding bit `queryFlip V () R slot`, and for every tape `T` and slots `slot`, `slot'` the keys
are equal if and only if `queryIndex V () R slot = queryIndex V () T slot'`. -/
theorem sourceHSQueryProgram_selected_semantic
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
        (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (hgraph : graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source []) =
        UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair outerW (UniqueGames.DKKMS.wirePair beta
          (UniqueGames.DKKMS.wirePair innerW (List.replicate mm false))))
          (UniqueGames.DKKMS.wirePair [] (List.replicate (5 * (mm * e)) false)))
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
      let a := (sourceHSAnswerWidthProgram C scale u true source).length
      let decodeTape := fun R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)) =>
        fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
          (fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩)
      let accept := fun (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)))
          (paddedAnswers : Fin 3 → Answer a) =>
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
              simp only [hgraph, UniqueGames.DKKMS.wirePairPrefix_wirePair]
              rfl) hmm he hroute
          let answers : Fin 3 → Answer (hsAnswerBitBudget outerW.length scale d gridSize) :=
            fun i => Eq.mp (congrArg Answer hExact)
              (answerPrefix hwidth (paddedAnswers i))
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
                  (le_refl _) answersS) (decodeTape R))
      letI : Fintype (HSBoundedQuestion (AdjoinRoot (modulus outerW))
        (mm + 3) scale S.card) := Fintype.ofFinite _
      let V : MIPVerifier 3 Unit
          (HSBoundedQuestion (AdjoinRoot (modulus outerW)) (mm + 3) scale S.card)
          ((e * u) * (3 * (mm + 3) + 2 + scale)) a :=
        { query := fun _ R => hsFullQuestions J S E jSel (decodeTape R)
          accept := fun _ R => accept R }
      ∀ R : RandTape (((e * u) * (3 * (mm + 3) + 2 + scale)) +
          PCP.HarshaSudan.innerBits 3 a),
        (∀ slot : Fin 3 ⊕ Fin 7,
          (frontierHSQuery C scale u slot source (List.ofFn R)).2 = queryFlip V () R slot) ∧
        (∀ slot : Fin 3 ⊕ Fin 7,
          wirePairSuffix (sourceHSQueryProgram C scale u slot (wirePair source (List.ofFn R))) =
            [queryFlip V () R slot]) ∧
        ∀ (T : RandTape (((e * u) * (3 * (mm + 3) + 2 + scale)) +
            PCP.HarshaSudan.innerBits 3 a)) (slot slot' : Fin 3 ⊕ Fin 7),
          wirePairPrefix (sourceHSQueryProgram C scale u slot (wirePair source (List.ofFn R))) =
            wirePairPrefix (sourceHSQueryProgram C scale u slot' (wirePair source (List.ofFn T))) ↔
            queryIndex V () R slot = queryIndex V () T slot' := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hQsem, hB⟩ :=
    sourceHSQueryProgram_selected_common C scale c₁ u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  have : Fact (Irreducible (modulus (List.ofFn inner))) := ⟨hirr⟩
  have : Fact (Irreducible (modulus (List.ofFn outer))) := ⟨horr⟩
  have : NeZero (mm * e) :=
    ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  let : Fintype (AdjoinRoot (modulus (List.ofFn inner))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn inner)).ne_zero).basis
  let : Fintype (AdjoinRoot (modulus (List.ofFn outer))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).basis
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  intro iota innerCA n phi sourceT TH tag I outerBits gridSize d E
    S innerBits pointIndex enum fs J jSel a decodeTape accept V
  let : Fintype (HSBoundedQuestion (AdjoinRoot (modulus (List.ofFn outer)))
    (mm + 3) scale S.card) := Fintype.ofFinite _
  dsimp only at hQsem hB
  change ∀ (R T : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale))) (i j : Fin 3),
    sourceHSQuestionKeyProgram C scale u i (UniqueGames.DKKMS.wirePair source (List.ofFn R)) =
      sourceHSQuestionKeyProgram C scale u j (UniqueGames.DKKMS.wirePair source (List.ofFn T)) ↔
      V.query () R i = V.query () T j at hQsem
  have hnative := fun R => (hB R).1
  have hB := fun R => (hB R).2
  change ∀ R : RandTape (((e * u) * (3 * (mm + 3) + 2 + scale)) +
      PCP.HarshaSudan.innerBits 3 a),
    sourceHSPredicateRowProgram C scale u (wirePair source (List.ofFn R)) =
      (Encodable.sortedUniv (Fin 3 → Answer a)).map
        (outerCircuit V () (outerRand R)) ∧
    ∀ k : Fin 7,
      sourceHSBFoldBitProgram C scale u k (wirePair source (List.ofFn R)) =
        [queryFlip V () R (.inr k)] ∧
      sourceHSBKeyProgram C scale u k (wirePair source (List.ofFn R)) =
        wirePair (List.ofFn (outerRand R))
          ((Encodable.sortedUniv (Fin 3 → Answer a)).map
            (extendQuery (outerCircuit V () (outerRand R))
              (canonQuery (bQueries _ (innerRandOf V () R) k)))) at hB
  have houter := encodedOuterPrimitiveModulusInput_degree C scale u source mm e hmm he
  simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] at houter
  have hmmSrc : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length, ← hmm]
  have hr : (sourceHSOuterRandomRuler C scale u source).length =
      (e * u) * (3 * (mm + 3) + 2 + scale) := by
    rw [sourceHSOuterRandomRuler_length, houter, hmmSrc]
  have hA := sourceHSAQueryProgram_key_eq_iff C scale u source
  have hAr := sourceHSAQueryProgram_reflect C scale u source
  dsimp only at hA hAr
  rw [hr] at hA hAr
  have htag (t x y : List Bool) : wirePair t x = wirePair t y ↔ x = y := by
    constructor
    · intro h
      simpa only [wirePairSuffix_wirePair] using congrArg wirePairSuffix h
    · exact congrArg (wirePair t)
  intro R
  suffices hpacket :
      (∀ slot : Fin 3 ⊕ Fin 7,
        wirePairSuffix (sourceHSQueryProgram C scale u slot (wirePair source (List.ofFn R))) =
          [queryFlip V () R slot]) ∧ _ by
    refine ⟨?_, hpacket⟩
    intro slot
    rw [hnative R slot, hpacket.1 slot, List.headD_cons]
  constructor
  · intro slot
    cases slot with
    | inl i =>
      simp only [sourceHSQueryProgram, wirePairSuffix_wirePair]
      rw [hAr R i, wirePairSuffix_wirePair]
      simp only [queryFlip, Sum.elim_inl, innerRandOf, toInnerRand]
      rfl
    | inr k =>
      simp only [sourceHSQueryProgram, wirePairSuffix_wirePair]
      exact ((hB R).2 k).1
  · intro T slot slot'
    cases slot with
    | inl i =>
      cases slot' with
      | inl j =>
        simp only [sourceHSQueryProgram, wirePairPrefix_wirePair]
        rw [htag, hA R T i j]
        simp only [queryIndex, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq]
        rw [hQsem]
        simp only [outerRand, innerRandOf, toInnerRand]
        rfl
      | inr k =>
        simp only [queryIndex, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, iff_false]
        exact sourceHSQueryProgram_A_B_key_ne C scale u _ _ i k
    | inr k =>
      cases slot' with
      | inl i =>
        simp only [queryIndex, Sum.elim_inl, Sum.elim_inr, Sum.inr_ne_inl, iff_false]
        exact (sourceHSQueryProgram_A_B_key_ne C scale u _ _ i k).symm
      | inr l =>
        simp only [sourceHSQueryProgram, wirePairPrefix_wirePair]
        rw [htag, ((hB R).2 k).2, ((hB T).2 l).2]
        rw [composedBKey_table_eq_iff]
        simp only [queryIndex, Sum.elim_inr, Sum.inr.injEq]

end BinaryPolynomial
end
end PCP.HarshaSudan
