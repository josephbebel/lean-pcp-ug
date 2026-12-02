import PCP.HarshaSudan.Encoded.VerifierSource.ThirdCheck
import PCP.HarshaSudan.Encoded.APPrimeSource.Context
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedCapacity
import PCP.HarshaSudan.Encoded.Verifier.RawNodeVector

/-!
# Step (c) of the verifier in terms of the decoded answer

`sourceHSThirdCheckProgram_selected_reflect`: under the numerical side conditions of the parameter
schedule, with the inner and outer fields and the root `beta` read off the output of
`graphSourceSearchInput`, the step (c) program `sourceHSThirdCheckProgram` accepts a point rank and
three raw answers exactly when the `AP'` constraint `APPrimeConstraintHolds` holds at the point `x`
with that rank for the values of the decoded third answer at the canonical nodes.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

attribute [local irreducible] sourceHSThirdCheckProgram
  sourceGapPCSConstraintProgram graphSourceSearchInput
  hsRawVarietyNodeBatchProgram sourceHSControlProgram

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- Under the numerical side conditions of the parameter schedule, there are inner and outer
irreducible moduli, the graph-search output and the root `beta` such that, for every point rank
and three raw answers, `sourceHSThirdCheckProgram` accepts if and only if
`APPrimeConstraintHolds` holds at the point `x` with that rank for the values `w` of the decoded
third answer at the canonical nodes. -/
theorem sourceHSThirdCheckProgram_selected_reflect
    (C scale cpsi c₁ u L : ℕ) (source : List Bool) (mm e : ℕ)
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
    (hlarge : max 12 (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmmLe : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e)
    (houterTarget : scale + 9 + c₁ ≤ scale * u) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (_ : graphSourceSearchInput C scale u (wirePair source []) =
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
            scale cpsi mm e hL hscale hlarge hmmLe hroute)
      ∀ (frontier : Bool) (pointRank : Fin ((2 ^ (e * u)) ^ (mm + 2))),
        ∀ rawAnswers : Fin 3 → Answer (hsAnswerBitBudget outerW.length scale d gridSize),
          let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
            (coefficientPointEquiv outerBits).symm
              (Fin.cast (by simp [outerW]) pointRank)
          let w : QueryIdx (mm + 2) (gridOf iota).card → AdjoinRoot (modulus outerW) :=
            fun a => MvPolynomial.eval (node E
              (queryIdxEquiv (mm + 2) (gridOf iota).card a))
              (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus outerW))
                outerBits scale d gridSize (rawAnswers 2))
          (let tape := (List.ofFn (fun i : Fin 3 => List.ofFn (rawAnswers i))).flatten
           bif frontier then [frontierHSThirdCheck C scale u source pointRank.val tape]
           else sourceHSThirdCheckProgram C scale u
             (wirePair source (wirePair (List.replicate pointRank.val true) tape))) =
                [true] ↔ APPrimeConstraintHolds (mm + 2) (gridOf iota).card
                  (apPrimeThat iota I) (apPrimePsiHat iota I)
                  (apPrimeRhoLastHat iota I) x w := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hselected⟩ :=
    sourceGapPCSConstraintProgram_selected_reflect C scale u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hselected ⊢
  intro frontier pointRank rawAnswers
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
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
  let controls := sourceHSControlProgram C scale source
  let gridSize := Nat.clog 2
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3
  let d := 2067 * (mm + 2) * 2 ^ e + (mm + 3)
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW)
      (decode (rootSearchProgram (wirePair (wirePair outerW innerW)
        (sourceOuterCapProgram C scale u source))))) hroot).toRingHom
  let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
  have hrouteCtrl : 2 ^
      (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale := by
    rw [sourceEProgram_length, sourceSizeRuler_length]
    rw [← hmm, ← he]
    exact hroute
  have hcontrol := sourceHSControlProgram_reflect C scale source hrouteCtrl
  have hd : (wirePairPrefix controls).length = d := by
    simpa only [controls, d, ← hmm, ← he] using hcontrol.1
  have hN : (wirePairPrefix (wirePairSuffix controls)).length = gridSize := by
    simpa only [controls, gridSize] using hcontrol.2.1
  have hcard : (gridOf iota).card = 2 ^ e := by
    rw [card_gridOf]
    rw [← Fintype.card_congr
      (quotientCoeffEquiv (modulus innerW) innerW.length
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))]
    simp [innerW]
  have hq : (wirePairSuffix (wirePairSuffix controls)).length = k := by
    dsimp only [k]
    rw [hcard]
    simpa only [controls, ← hmm, ← he] using hcontrol.2.2
  have houterGraph : wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))) = outerW := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair]
    rfl
  have hwidth : ∀ i : Fin 3,
      (List.ofFn (rawAnswers i)).length =
        (List.replicate
          (hsAnswerBitBudget
            (wirePairPrefix (wirePairPrefix (wirePairPrefix
              (graphSourceSearchInput C scale u (wirePair source []))))).length
            scale (wirePairPrefix controls).length
            (wirePairPrefix (wirePairSuffix controls)).length) false).length := by
    intro i
    simp only [List.length_ofFn, List.length_replicate,
      houterGraph, hd, hN, outerW, d, gridSize]
  have hpacked := sourceHSThirdCheckProgram_packed C scale u source
    (List.replicate pointRank.val true)
    (fun i : Fin 3 => List.ofFn (rawAnswers i))
  specialize hpacked (by
    intro i
    simpa only [controls, List.length_replicate] using hwidth i)
  rw [houterGraph, hd, hN, hq] at hpacked
  have hN0 : 0 < gridSize := by
    dsimp only [gridSize]
    positivity
  have hcap : gridSize ≤ 2 ^ outerW.length := by
    dsimp only [gridSize, outerW]
    rw [List.length_ofFn]
    exact (selectedHSGridCapacity
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source)))
      scale c₁ e u hL hscale heScale houterTarget).le
  have hk : k ≤ gridSize ^ scale := by
    dsimp only [k, gridSize]
    rw [hcard]
    exact selectedHSQueryCapacity
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source)))
      scale cpsi mm e hL hscale hlarge hmmLe hroute
  let D := List.replicate (scale * gridSize * d) false
  let N := List.replicate gridSize true
  let q := List.replicate k true
  let batch := hsRawVarietyNodeBatchProgram scale
    (wirePair outerW (wirePair D (wirePair N (wirePair q (List.ofFn (rawAnswers 2))))))
  let tape : RandTape (outerW.length * k) := fun i => batch.getD i.val false
  have hbatchLen : batch.length = outerW.length * k := by
    dsimp only [batch]
    have hlength := hsRawVarietyNodeBatchProgram_length scale outerW D N q
      (List.ofFn (rawAnswers 2))
    rw [hlength]
    simp only [q, List.length_replicate]
    exact Nat.mul_comm _ _
  have htape : List.ofFn tape = batch := by
    apply List.ext_getElem
    · simp [hbatchLen]
    · intro i hi hi'
      simp [tape, List.getD, hi']
  have hselectedTape := hselected frontier pointRank tape
  let raw := (List.ofFn (fun i : Fin 3 => List.ofFn (rawAnswers i))).flatten
  have hcheck :
      (bif frontier then [frontierHSThirdCheck C scale u source pointRank.val raw]
        else sourceHSThirdCheckProgram C scale u
          (wirePair source (wirePair (List.replicate pointRank.val true) raw))) =
      (bif frontier then [frontierSourceGapPCSConstraint C scale u source pointRank.val batch]
        else sourceGapPCSConstraintProgram C scale u
          (wirePair source (wirePair (List.replicate pointRank.val true) batch))) := by
    cases frontier
    · simpa only [Bool.cond_false, List.length_replicate, raw, batch, D, N, q] using hpacked
    · have hdegree : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
        rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
      have hc := sourceCapProgram_covers C scale e source hroute
      have hc' : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
          (sourceCapProgram C scale source).length := hdegree.symm ▸ hc
      have hcontrols := frontierHSControl_eq_legacy C scale source hc'
      have hg : (frontierHSControl C scale source).2.1 = gridSize := by
        rw [hcontrols]
        exact hN
      have hf := frontierSourceModuli_eq_legacy C scale u source (hdegree.symm ▸ hepos) hupos hc'
      have hout : (frontierSourceModuli C scale u source).1 = outerW := by
        simp only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at houterGraph
        exact (congrArg Prod.fst hf).trans houterGraph
      have hfront := frontierHSThirdCheck_eq_batch C scale u source raw pointRank.val
        (hdegree.symm ▸ hepos) hupos hc'
        (by rw [hg]; exact hN0) (by rw [hg, hout]; exact hcap)
      dsimp only at hfront
      rw [houterGraph, hd, hN, hq] at hfront
      let budget := List.replicate (hsAnswerBitBudget outerW.length scale d gridSize) false
      let words := List.ofFn (fun i : Fin 3 => List.ofFn (rawAnswers i))
      have hwidth' : ∀ w ∈ words, w.length = budget.length := by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        simpa only [budget, houterGraph, hd, hN] using hwidth i
      have hblock : frontierFieldSlot budget.length raw 2 = List.ofFn (rawAnswers 2) := by
        have h := take_drop_flatten_of_length budget.length words hwidth' 2 (by simp [words])
        have htwo (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := Fin.ext rfl
        simpa only [frontierFieldSlot, Nat.mul_comm budget.length 2, words, raw,
          List.getElem_ofFn, htwo] using h
      rw [hblock] at hfront
      exact congrArg (fun b => [b]) hfront
  change ((bif frontier then [frontierHSThirdCheck C scale u source pointRank.val raw]
      else sourceHSThirdCheckProgram C scale u
        (wirePair source (wirePair (List.replicate pointRank.val true) raw))) = [true] ↔ _)
  rw [hcheck]
  rw [← htape]
  have hrow := hsRawVarietyNodeVector_reflect outerW scale d gridSize
    (N := gridSize) (k := k) (rawAnswers 2) hN0 hcap hk
  rw [hselectedTape]
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  let E := canonicalGridTupleEmbedding outerBits hcap hk
  have hword (a : QueryIdx (mm + 2) (gridOf iota).card) :
      AdjoinRoot.mk (modulus outerW)
        (decode (List.ofFn (mipTapeSlots outerW.length k tape
          (queryIdxEquiv (mm + 2) (gridOf iota).card a)))) =
      MvPolynomial.eval (node E
        (queryIdxEquiv (mm + 2) (gridOf iota).card a))
        (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus outerW))
          outerBits scale d gridSize (rawAnswers 2)) := by
    exact hrow (queryIdxEquiv (mm + 2) (gridOf iota).card a)
  have hw := funext hword
  erw [hw]

theorem frontierHSThirdCheck_eq_legacy (C scale u L : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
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
    (pointRank : Fin ((2 ^ (e * u)) ^ (mm + 2))) (answers : List Bool)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    (hgrid : (frontierHSControl C scale source).2.1 ≤
      2 ^ (frontierSourceModuli C scale u source).1.length) :
    [frontierHSThirdCheck C scale u source pointRank.val answers] =
      sourceHSThirdCheckProgram C scale u
        (wirePair source (wirePair (List.replicate pointRank.val true) answers)) := by
  have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  have hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length := by
    rw [hd]
    exact sourceCapProgram_covers C scale e source hroute
  have hep : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length := hd.symm ▸ hepos
  have hbatch := frontierHSThirdCheck_eq_batch C scale u source answers pointRank.val hep hupos hc hn hgrid
  rw [hbatch]
  let ctrl := sourceHSControlProgram C scale source
  let d := (wirePairPrefix ctrl).length
  let N := (wirePairPrefix (wirePairSuffix ctrl)).length
  let q := (wirePairSuffix (wirePairSuffix ctrl)).length
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source []))))
  let budget := List.replicate (hsAnswerBitBudget outer.length scale d N) false
  let batch := hsRawVarietyNodeBatchProgram scale (wirePair outer
    (wirePair (List.replicate (scale * N * d) false)
      (wirePair (List.replicate N true)
        (wirePair (List.replicate q true) (frontierFieldSlot budget.length answers 2)))))
  have hctrl := frontierHSControl_eq_legacy C scale source hc
  have hf := frontierSourceModuli_eq_legacy C scale u source hep hupos hc
  have houter : outer.length = e * u := by
    have hE : frontierSourceE C scale (frontierTotalSourceSize source) = e := by
      simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, hmm, he]
    have hw : (frontierSourceModuli C scale u source).1.length = e * u := by
      simp only [frontierSourceModuli, frontierPrimitiveModulusSearch_length, hE, Nat.mul_comm]
    rw [← hw]
    simp only [outer, hf, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair]
  have hq : q = gapPCSQueryCount (mm + 2) (2 ^ e) := by
    have hE : frontierSourceE C scale (frontierTotalSourceSize source) = e := by
      simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, hmm, he]
    change (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length = _
    rw [← show (frontierHSControl C scale source).2.2 =
      (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length from congrArg (fun p => p.2.2) hctrl]
    rw [frontierTotalSourceSize_eq_decode] at hE
    simp [frontierHSControl, hE, frontierSourceMM, frontierTotalSourceSize_eq_decode, ← hmm,
      min_eq_right (sourceCapProgram_covers C scale e source hroute)]
  have hlen : batch.length = (e * u) * gapPCSQueryCount (mm + 2) (2 ^ e) := by
    dsimp only [batch]
    have hlength (lower D N q raw : List Bool) :=
      hsRawVarietyNodeBatchProgram_length scale lower D N q raw
    rw [hlength, List.length_replicate, houter, hq, Nat.mul_comm]
  have hfirst := frontierSourceFirstEvolution_eq_legacy C scale u L source mm e
    hmm he hepos hupos hroute hQ hpad hcapacity hcolor pointRank batch hlen
  have h := frontierSourceGapPCSConstraint_eq_legacy_of_first C scale u source batch
    pointRank.val hep hupos hc hfirst
  simpa only [batch, budget, outer, d, N, q, ctrl, sourceHSThirdCheckProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate] using h

theorem frontierHSThirdCheck_eq_compact (C scale u L : ℕ)
    (source answers : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) (rank : Fin ((2 ^ (e * u)) ^ (mm + 2)))
    (hn : 0 < (frontierHSControl C scale source).2.1)
    (hgrid : (frontierHSControl C scale source).2.1 ≤
      2 ^ (frontierSourceModuli C scale u source).1.length) :
    let ctrl := frontierHSControl C scale source
    let outer := (frontierSourceModuli C scale u source).1
    let batch := frontierHSRawVarietyNodeBatch scale outer
      (frontierFieldSlot (hsAnswerBitBudget outer.length scale ctrl.1 ctrl.2.1) answers 2)
      (scale * ctrl.2.1 * ctrl.1) ctrl.2.1 ctrl.2.2
    frontierHSThirdCheck C scale u source rank.val answers =
      frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank.val) batch := by
  have hE : frontierSourceE C scale (frontierTotalSourceSize source) = e := by
    simp only [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, ← hmm, ← he]
  exact frontierHSThirdCheck_eq_compact_of_schedule C scale u source rank.val answers
    (hE ▸ hepos) (hE ▸ sourceCapProgram_covers C scale e source hroute)

end BinaryPolynomial
end
end PCP.HarshaSudan
