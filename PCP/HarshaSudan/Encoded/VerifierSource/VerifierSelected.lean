import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.Encoded.VerifierSource.FullSelected

/-!
# The source acceptance program agrees with the Harsha–Sudan verifier

This file proves `sourceHSFullAcceptProgram_selected_semantic`: for a 3SAT instance given as a
source word and parameters in the stated ranges, there are irreducible moduli (inner and outer
binary fields) such that, on every random tape and every triple of padded answers, the
Boolean acceptance program `sourceHSFullAcceptProgram` outputs `[true]` exactly when the
verifier `hsFullAccepts` of Harsha–Sudan's Lemma 4 (*Small PCPs with low query complexity*,
ECCC TR00-061) accepts, against the provers decoded from those answers. It restates
`sourceHSFullAcceptProgram_selected_reflect`, which compares with the raw decoded answers, in
terms of `hsProversOfAnswers`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- On the fields selected from the source, the acceptance program `sourceHSFullAcceptProgram`
accepts a random tape `R` and padded answers exactly when `hsFullAccepts` accepts at the tape
`omega` decoded from `R`, for the gap-PCS instance `J` built from the 3SAT instance and the
provers `hsProversOfAnswers` read off the answer prefixes. The statement is existential in the
inner and outer moduli (with their irreducibility, the shape of the graph-search input and the
root `beta` of the inner modulus in the outer field). -/
theorem sourceHSFullAcceptProgram_selected_semantic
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
      ∀ (frontierThird : Bool) (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale))),
        ∀ paddedAnswers : Fin 3 → Answer
          (sourceHSAnswerWidthProgram C scale u true source).length,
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
            (fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩)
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
          (let packed := (List.ofFn (fun i : Fin 3 => List.ofFn (paddedAnswers i))).flatten
           bif frontierThird then [frontierHSFullAccept C scale u source (List.ofFn R) packed]
           else sourceHSFullAcceptProgram C scale u (wirePair source (wirePair (List.ofFn R) packed))) =
                [true] ↔
              hsFullAccepts J S E jSel
                (hsProversOfAnswers outerBits S d
                  (hsAnswerBitBudget outerW.length scale d S.card)
                  (le_refl _) answersS) omega := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hfull⟩ :=
    sourceHSFullAcceptProgram_selected_reflect C scale c₁ u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hfull ⊢
  intro frontierThird R paddedAnswers
  have hn := hfull frontierThird R paddedAnswers
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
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
  letI : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  let innerCA := colorPsiCanonicalCA innerW
    (by simpa [innerW] using hcolor) (modulus_monic innerW)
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
  let innerBits := quotientCoeffEquiv (modulus innerW) innerW.length
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  have houterCard : Fintype.card (AdjoinRoot (modulus outerW)) =
      2 ^ outerW.length := by
    rw [← Fintype.card_congr outerBits]
    simp
  have hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) =
      2 ^ innerW.length := by
    rw [← Fintype.card_congr innerBits]
    simp
  let pointIndex :
      (Fin (mm + 2) → AdjoinRoot (modulus outerW)) ≃
        Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)) :=
    selectedPointEquiv outerBits houterCard
  let enum := canonicalPrimeGridEnum iota innerW.length innerBits hinnerCard
  let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
    fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
  let S := canonicalGrid outerBits (by
    have hc := selectedHSGridCapacity
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source)))
      scale c₁ e u hL hscale heScale houterTarget
    simpa [outerW] using hc.le)
  let gridSize := Nat.clog 2
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3
  have hScard : S.card = gridSize := canonicalGrid_card outerBits _
  let d := 2067 * (mm + 2) * 2 ^ e + (mm + 3)
  have hgrid : (gridOf iota).card = 2 ^ e := by
    rw [card_gridOf]
    rw [← Fintype.card_congr innerBits]
    simp [innerW]
  let E : Fin (gapPCSQueryCount (mm + 2) (gridOf iota).card) ↪
      (Fin scale → S) := canonicalGridTupleEmbedding outerBits
    (by
      have hc := selectedHSGridCapacity
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source)))
        scale c₁ e u hL hscale heScale houterTarget
      simpa [outerW] using hc.le)
    (by
      rw [hgrid]
      exact selectedHSQueryCapacity
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source)))
        scale 2066 mm e hL hscale hlarge hmmLe hroute)
  have he12 : 12 ≤ innerW.length := by
    simpa [innerW] using selectedFirstRow_e12 e hcolor
  have htag : Function.Injective tag := by
    exact selectedFirstRow_tag_injective innerW
      (by simpa [innerW] using selectedFirstRow_e6 e hcolor)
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
      simp only [hgraph, wirePairPrefix_wirePair]) hmm he hroute
  let answers : Fin 3 → Answer (hsAnswerBitBudget outerW.length scale d gridSize) :=
    fun i => Eq.mp (congrArg Answer hExact)
      (answerPrefix hwidth (paddedAnswers i))
  let answersS : Fin 3 → Answer (hsAnswerBitBudget outerW.length scale d S.card) :=
    fun i => Eq.mp (congrArg
      (fun N => Answer (hsAnswerBitBudget outerW.length scale d N))
        hScard.symm) (answers i)
  let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
    fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
  let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
    (mm + 3) scale (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
  have hsem := selectedSourceHSFullSemantic innerW outerW beta he12
    (by simpa [innerW] using hcolor) (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    htag hroot TH (AdjoinRoot.root (modulus innerW)) L fs
    pointIndex enum S E outerBits answersS omega
  have hcast (α : Type) (F : ∀ N : ℕ,
      Answer (hsAnswerBitBudget outerW.length scale d N) → α)
      {N : ℕ} (h : S.card = N)
      (a : Answer (hsAnswerBitBudget outerW.length scale d N)) :
      F S.card (Eq.mp (congrArg
        (fun x => Answer (hsAnswerBitBudget outerW.length scale d x)) h.symm) a) =
      F N a := by
    cases h
    rfl
  have hpoint (i : Fin 3) :
      decodeHSPointValueRaw (AdjoinRoot (modulus outerW)) outerBits
        scale d S.card (answersS i) =
      decodeHSPointValueRaw (AdjoinRoot (modulus outerW)) outerBits
        scale d gridSize (answers i) := by
    exact hcast _ (fun N => decodeHSPointValueRaw
      (AdjoinRoot (modulus outerW)) outerBits scale d N) hScard (answers i)
  have hplane (i : Fin 3) :
      decodeHSPlanePolynomialRaw (AdjoinRoot (modulus outerW)) outerBits
        scale d S.card (answersS i) =
      decodeHSPlanePolynomialRaw (AdjoinRoot (modulus outerW)) outerBits
        scale d gridSize (answers i) := by
    exact hcast _ (fun N => decodeHSPlanePolynomialRaw
      (AdjoinRoot (modulus outerW)) outerBits scale d N) hScard (answers i)
  have hvariety (i : Fin 3) :
      decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus outerW)) outerBits
        scale d S.card (answersS i) =
      decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus outerW)) outerBits
        scale d gridSize (answers i) := by
    exact hcast _ (fun N => decodeHSVarietyPolynomialRaw
      (AdjoinRoot (modulus outerW)) outerBits scale d N) hScard (answers i)
  rw [hpoint 0, hplane 1, hvariety 2] at hsem
  exact hn.trans hsem.symm

end BinaryPolynomial
end
end PCP.HarshaSudan
