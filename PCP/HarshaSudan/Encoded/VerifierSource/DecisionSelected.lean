import PCP.HarshaSudan.Encoded.VerifierSource.QuerySelected
import PCP.HarshaSudan.Encoded.VerifierSource.Decision

/-!
# The local decision program agrees with the composed verifier

`sourceHSDecisionProgram_selected_semantic`: under the numerical side conditions of the parameter
schedule, with the fields, root, queries and padded answers chosen as in
`sourceHSQueryProgram_selected_semantic`, the folding bits computed by `sourceHSQueryProgram` are
those of the composed verifier `composedVerifier V`, two query keys coincide exactly when the
verifier's query indices coincide, and `sourceHSDecisionProgram` accepts the ten one-bit answers
exactly when `composedVerifier V` accepts them.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan Polynomial UniqueGames.DKKMS
open scoped Classical

attribute [local irreducible] sourceHSQueryProgram sourceHSCorrectionRowProgram
  EncodedInnerDecision.program hsFullQuestions hsFullAccepts hsProversOfAnswers
  fullMIPCoeffTapeEquiv wirePair sourceHSAnswerWidthProgram
/-- Under the numerical side conditions of the parameter schedule, there are inner and outer
irreducible moduli, the graph-search output and the root `beta` such that, for the three-prover
verifier `V` they determine and every random tape `R`: the folding bit of each of the ten query
slots is `queryFlip V () R slot`; two query keys (on tapes `R`, `T`) are equal if and only if the
corresponding `queryIndex` values are; and `sourceHSDecisionProgram` accepts ten one-bit answers if
and only if `(composedVerifier V).acceptLocal () R` holds for them. -/
theorem sourceHSDecisionProgram_selected_semantic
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
              simp only [hgraph, wirePairPrefix_wirePair]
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
          wirePairSuffix (sourceHSQueryProgram C scale u slot (wirePair source (List.ofFn R))) =
            [queryFlip V () R slot]) ∧
        (∀ (T : RandTape (((e * u) * (3 * (mm + 3) + 2 + scale)) +
            PCP.HarshaSudan.innerBits 3 a)) (slot slot' : Fin 3 ⊕ Fin 7),
          wirePairPrefix (sourceHSQueryProgram C scale u slot (wirePair source (List.ofFn R))) =
            wirePairPrefix (sourceHSQueryProgram C scale u slot' (wirePair source (List.ofFn T))) ↔
            queryIndex V () R slot = queryIndex V () T slot') ∧
        ∀ answers : Fin 10 → Fin (2 ^ 1),
          (frontierHSDecision C scale u source (List.ofFn R)
            (List.ofFn (fun j : Fin 10 => finTwoEquiv (answers j))) = true ↔
              (composedVerifier V).acceptLocal () R answers) ∧
          (sourceHSDecisionProgram C scale u (wirePair
            (wirePair source (List.ofFn R))
            (List.ofFn (fun j : Fin 10 => finTwoEquiv (answers j)))) = [true] ↔
              (composedVerifier V).acceptLocal () R answers) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hdata⟩ :=
    sourceHSQueryProgram_selected_semantic C scale c₁ u L source mm e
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
  dsimp only at hdata
  intro R
  obtain ⟨hfrontier, hflip, hkeys⟩ := hdata R
  refine ⟨hflip, hkeys, ?_⟩
  intro answers
  constructor
  · rw [frontierHSDecision_reflect]
    have hread (j : Fin 10) :
        (List.ofFn (fun i : Fin 10 => finTwoEquiv (answers i))).getD j.val false =
          finTwoEquiv (answers j) := by
      rw [List.getD_eq_getElem _ _ (by simpa using j.isLt), List.getElem_ofFn]
    simp only [hfrontier, hread]
    rfl
  have hflags :
      sourceHSCorrectionRowProgram C scale u (wirePair source (List.ofFn R)) =
        List.ofFn (fun j : Fin 10 => queryFlip V () R (finSumFinEquiv.symm j)) := by
    rw [sourceHSCorrectionRowProgram_reflect]
    apply congrArg List.ofFn
    funext j
    rw [hflip (finSumFinEquiv.symm j)]
    rfl
  simp only [sourceHSDecisionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hflags]
  exact EncodedInnerDecision.program_composedVerifier_iff V () R answers

end BinaryPolynomial
end
end PCP.HarshaSudan
