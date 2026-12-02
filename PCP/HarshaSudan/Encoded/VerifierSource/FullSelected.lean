import PCP.HarshaSudan.Encoded.VerifierSource.FullAccept
import PCP.HarshaSudan.Encoded.VerifierSource.ThirdSelected

/-!
# The verdict program in terms of the decoded answers

`sourceHSFullAcceptProgram_selected_reflect`: under the numerical side conditions of the parameter
schedule, with the inner and outer fields and the root chosen as in
`sourceHSThirdCheckProgram_selected_reflect`, the verdict program `sourceHSFullAcceptProgram`
accepts a random tape and three padded answers exactly when either some variety coordinate of the
tape lies on the grid, or the point answer agrees with the plane answer and with the variety answer
at the sampled points and the `AP'` constraint `APPrimeConstraintHolds` holds at the nodes.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

attribute [local irreducible] graphSourceSearchInput sourceHSFullAcceptProgram
  sourceHSAnswerPrefixProgram sourceHSThirdCheckProgram

theorem hsSourceTailSlot_lt (mm scale : ℕ) (i : Fin (mm + 2)) :
    mm + 4 + i.val < 3 * (mm + 3) + 2 + scale := by
  omega

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- Under the numerical side conditions of the parameter schedule, there are inner and outer
irreducible moduli, the graph-search output and the root `beta` such that for every random tape
`R` and three padded answers: `sourceHSFullAcceptProgram` accepts if and only if the decoded tape
point `omega` is not off the grid, or the decoded point value equals the plane answer at
`omega.1.2` and the variety answer at `omega.2`, and `APPrimeConstraintHolds` holds for the
variety answer's values `w` at the canonical nodes. -/
theorem sourceHSFullAcceptProgram_selected_reflect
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
          let point := decodeHSPointValueRaw (AdjoinRoot (modulus outerW))
            outerBits scale d gridSize
            (answers 0)
          let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
            fun i => omega.1.1.2.1 i.succ
          let w : QueryIdx (mm + 2) (gridOf iota).card → AdjoinRoot (modulus outerW) :=
            fun a => MvPolynomial.eval
              (node E (queryIdxEquiv (mm + 2) (gridOf iota).card a))
              (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus outerW))
                outerBits scale d gridSize
                (answers 2))
          (let packed := (List.ofFn (fun i : Fin 3 => List.ofFn (paddedAnswers i))).flatten
           bif frontierThird then [frontierHSFullAccept C scale u source (List.ofFn R) packed]
           else sourceHSFullAcceptProgram C scale u (wirePair source (wirePair (List.ofFn R) packed))) =
                [true] ↔
              ¬ omega.OffGrid S ∨
                (point = MvPolynomial.eval omega.1.2
                  (decodeHSPlanePolynomialRaw (AdjoinRoot (modulus outerW))
                    outerBits scale d gridSize
                    (answers 1)) ∧
                 point = MvPolynomial.eval omega.2
                  (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus outerW))
                    outerBits scale d gridSize
                    (answers 2)) ∧
                 APPrimeConstraintHolds (mm + 2) (gridOf iota).card
                   (apPrimeThat iota I) (apPrimePsiHat iota I)
                   (apPrimeRhoLastHat iota I) x w) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hthird⟩ :=
    sourceHSThirdCheckProgram_selected_reflect C scale 2066 c₁ u L
      source mm e hmm he hepos hupos hroute hQ hpad hcapacity hcolor
      hscale hL hlarge hmmLe heScale houterTarget
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hthird ⊢
  intro frontierThird R paddedAnswers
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
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  let gridSize := Nat.clog 2
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3
  let d := 2067 * (mm + 2) * 2 ^ e + (mm + 3)
  have houterGraph : wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))) = outerW := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair]
    rfl
  have hmmSrc : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length]
    exact hmm.symm
  have hrouteCtrl : 2 ^
      (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale := by
    rw [sourceEProgram_length, sourceSizeRuler_length]
    rw [← hmm, ← he]
    exact hroute
  have hExact := sourceHSAnswerWidthProgram_selected C scale u mm e
    source outer houterGraph hmm he hroute
  let hwidth := sourceHSAnswerWidthProgram_le C scale u source
    hlarge (by simpa only [hmmSrc] using hmmLe) hrouteCtrl
  let answers : Fin 3 → Answer
      (hsAnswerBitBudget outerW.length scale d gridSize) :=
    fun i => Eq.mp (congrArg Answer hExact)
      (answerPrefix hwidth (paddedAnswers i))
  have hanswerWords (i : Fin 3) : List.ofFn (answers i) =
      List.ofFn (answerPrefix hwidth (paddedAnswers i)) := by
    dsimp only [answers]
    have hcast (a b : ℕ) (h : a = b) (v : Answer a) :
        List.ofFn (Eq.mp (congrArg Answer h) v) = List.ofFn v := by
      cases h
      rfl
    exact hcast _ _ hExact _
  have hanswerFlat :
      (List.ofFn fun i : Fin 3 => List.ofFn (answers i)).flatten =
      (List.ofFn fun i : Fin 3 => List.ofFn
        (answerPrefix hwidth (paddedAnswers i))).flatten := by
    simp only [hanswerWords]
  have hprefix := sourceHSAnswerPrefixProgram_reflect C scale u source
    hlarge (by simpa only [hmmSrc] using hmmLe) hrouteCtrl paddedAnswers
  rw [← hanswerFlat] at hprefix
  have hcontrol := sourceHSControlProgram_reflect C scale source hrouteCtrl
  have hd : (wirePairPrefix (sourceHSControlProgram C scale source)).length = d := by
    simpa only [d, ← hmm, ← he] using hcontrol.1
  have hN :
      (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
        gridSize := by
    simpa only [gridSize] using hcontrol.2.1
  have hDword : wirePairPrefix (sourceHSControlProgram C scale source) =
      List.replicate d false := by
    have hrep : wirePairPrefix (sourceHSControlProgram C scale source) =
        List.replicate
          (wirePairPrefix (sourceHSControlProgram C scale source)).length false := by
      simp [sourceHSControlProgram, sourceHSDegreeRuler]
    rw [hrep, hd]
  have hNword : wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source)) =
      List.replicate gridSize false := by
    have hrep : wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source)) =
        List.replicate
          (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length false := by
      simp [sourceHSControlProgram, sourceHSGridRuler]
    rw [hrep, hN]
  let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
    fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
  have hRt : List.ofFn Rt = List.ofFn R := by
    simp only [Rt, outerW, List.length_ofFn]
    rfl
  have hfirst := hsTapeConsistencyProgram_reflect
    scale (mm + 3) d gridSize outerW Rt answers
  dsimp only at hfirst
  have heSrc : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length]
    rw [← hmm, ← he]
  have hcard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u) := by
    rw [← Fintype.card_congr outerBits]
    simp [outerW]
  have hlen : outerW.length = e * u := by simp only [outerW, List.length_ofFn]
  let fieldBits : (Fin (e * u) → Bool) ≃ AdjoinRoot (modulus outerW) :=
    Eq.mp (congrArg
      (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) hlen) outerBits
  have hrank := sourceMIPTailRankProgram_reflect C scale u mm e source
    hscale (by omega) hmmSrc heSrc hmmLe hpad heUpper R fieldBits hcard
  have hstrict : gridSize < 2 ^ outerW.length := by
    have hc := selectedHSGridCapacity
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source)))
      scale c₁ e u hL hscale heScale houterTarget
    simpa only [gridSize, outerW, List.length_ofFn] using hc
  have hOff := offGridProgram_reflect outerW (mm + 3) scale
    gridSize Rt outerBits hstrict.le hstrict
  let y : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
    fun i => fieldBits (mipTapeSlots (e * u)
      (3 * (mm + 3) + 2 + scale) R ⟨mm + 4 + i.val, by omega⟩)
  let j := selectedPointEquiv fieldBits hcard y
  have hy : (coefficientPointEquiv outerBits).symm
      (Fin.cast (by simp only [hcard, hlen]) j) = y := by
    have point_cast {a b m : ℕ}
        (h : a = b)
        (bits : (Fin a → Bool) ≃ AdjoinRoot (modulus outerW))
        (hc : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ b)
        (v : Fin m → AdjoinRoot (modulus outerW)) :
        (coefficientPointEquiv bits).symm
          (Fin.cast (by simpa [h] using congrArg (· ^ m) hc)
            ((selectedPointEquiv
              (Eq.mp (congrArg
                (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) h) bits)
              hc) v)) = v := by
      cases h
      simp [selectedPointEquiv]
    exact point_cast (m := mm + 2) hlen outerBits hcard y
  have slot_cast {a b k : ℕ} (h : a = b)
      (bits : (Fin a → Bool) ≃ AdjoinRoot (modulus outerW))
      (tape : RandTape (b * k)) (s : Fin k) :
      (Eq.mp (congrArg
        (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) h) bits)
        (mipTapeSlots b k tape s) =
      bits (mipTapeSlots a k
        (fun i => tape ⟨i.val, by simpa [h] using i.isLt⟩) s) := by
    cases h
    rfl
  have hslot (i : Fin (mm + 2)) :
      let s : Fin (3 * (mm + 3) + 2 + scale) :=
        ⟨mm + 4 + i.val, hsSourceTailSlot_lt mm scale i⟩
      fieldBits (mipTapeSlots (e * u) _ R s) =
        outerBits (mipTapeSlots outerW.length _ Rt s) := by
    dsimp only
    exact slot_cast hlen outerBits R
      ⟨mm + 4 + i.val, hsSourceTailSlot_lt mm scale i⟩
  have hyTape : y =
      (fun i : Fin (mm + 2) =>
        (fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
          Rt).1.1.2.1 i.succ) := by
    funext i
    have hb := fullMIPCoordinateEquiv_bTail
      (AdjoinRoot (modulus outerW)) outerW.length mm scale outerBits Rt i
    change y i =
      (fullMIPCoordinateEquiv (AdjoinRoot (modulus outerW))
        (mm + 3) scale
        ((Equiv.arrowCongr (Equiv.refl
          (Fin (3 * (mm + 3) + 2 + scale))) outerBits)
          (mipTapeSlots outerW.length
            (3 * (mm + 3) + 2 + scale) Rt))).1.1.2.1 i.succ
    exact (hslot i).trans hb.symm
  let jr : Fin ((2 ^ (e * u)) ^ (mm + 2)) :=
    Fin.cast (by simp only [hcard]) j
  have hthirdR := hthird frontierThird jr answers
  simp only [jr, Fin.val_cast, Fin.cast_cast] at hthirdR
  rw [hy, hyTape] at hthirdR
  have hNsrc : sourceHSGridRuler C source =
      List.replicate gridSize false := by
    simpa only [sourceHSControlProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      using hNword
  rw [hRt] at hOff hfirst
  have hoffNative := frontierOffGrid_eq_legacy outerW (List.ofFn R) (mm + 3) gridSize scale hstrict
    (by simp only [List.length_ofFn, hlen]; rw [Nat.mul_comm])
  have hoffDispatch (useFrontier : Bool) :
      (bif useFrontier then [frontierOffGrid outerW.length (mm + 3) gridSize scale (List.ofFn R)]
        else offGridProgram (wirePair (wirePair outerW (wirePair (List.replicate (mm + 3) false)
          (wirePair (List.replicate gridSize false) (List.ofFn R)))) (List.replicate scale false))) =
      offGridProgram (wirePair (wirePair outerW (wirePair (List.replicate (mm + 3) false)
        (wirePair (List.replicate gridSize false) (List.ofFn R)))) (List.replicate scale false)) := by
    cases useFrontier
    · rfl
    · exact hoffNative
  have hprefixNative := frontierHSAnswerPrefix_eq_legacy C scale u source
    (List.ofFn (fun i : Fin 3 => List.ofFn (paddedAnswers i))).flatten (heSrc.symm ▸ hepos) hupos
    (sourceCapProgram_covers C scale _ source hrouteCtrl)
  have hconsNative := frontierSourceHSConsistency_eq_legacy C scale u source (List.ofFn R)
    (List.ofFn (fun i : Fin 3 => List.ofFn (answers i))).flatten (heSrc.symm ▸ hepos) hupos
    (sourceCapProgram_covers C scale _ source hrouteCtrl)
  let packed := (List.ofFn (fun i : Fin 3 => List.ofFn (paddedAnswers i))).flatten
  have hdispatch :
      (bif frontierThird then [frontierHSFullAccept C scale u source (List.ofFn R) packed]
        else sourceHSFullAcceptProgram C scale u (wirePair source (wirePair (List.ofFn R) packed))) =
      sourceHSFullAcceptProgram C scale u (wirePair source (wirePair (List.ofFn R) packed))
        frontierThird := by
    cases frontierThird
    · rfl
    · exact frontierHSFullAccept_eq_frontier_dispatch C scale u source (List.ofFn R) packed
        (heSrc.symm ▸ hepos) hupos (sourceCapProgram_covers C scale _ source hrouteCtrl)
  simp only [packed] at hdispatch
  simp only [hdispatch]
  simp only [sourceHSFullAcceptProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    houterGraph, hmmSrc, hNsrc, hprefixNative, hprefix, hconsNative,
    frontierSourceMIPTailRank_eq_program, Bool.cond_self,
    hrank, List.length_replicate]
  rw [hoffDispatch]
  simp only [sourceHSConsistencyProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    houterGraph, hmmSrc, hDword, hNword]
  let off := offGridProgram
    (wirePair (wirePair outerW (wirePair (List.replicate (mm + 3) false)
      (wirePair (List.replicate gridSize false) (List.ofFn R))))
      (List.replicate scale false))
  let first := hsTapeConsistencyProgram scale
    (wirePair outerW (wirePair (List.replicate (mm + 3) false)
      (wirePair (List.replicate d false)
        (wirePair (List.replicate gridSize false)
          (wirePair (List.ofFn R)
            (List.ofFn fun i : Fin 3 => List.ofFn (answers i)).flatten)))))
  let thirdTape := (List.ofFn fun i : Fin 3 => List.ofFn (answers i)).flatten
  let third := bif frontierThird then [frontierHSThirdCheck C scale u source j.val thirdTape]
    else sourceHSThirdCheckProgram C scale u (wirePair source (wirePair (List.replicate j.val true) thirdTape))
  have hoffFlag : off = [true] ∨ off = [false] := by
    dsimp only [off]
    erw [offGridProgram_eq]
    exact offGridFoldFlags_flag _ _
  have hfirstFlag : first = [true] ∨ first = [false] := by
    unfold first hsTapeConsistencyProgram
    exact hsConsistencyProgram_flag _ _
  have hthirdFlag : third = [true] ∨ third = [false] := by
    unfold third
    cases frontierThird
    · simp only [Bool.cond_false, sourceHSThirdCheckProgram, sourceGapPCSConstraintProgram]
      have hflag (b : Bool) : [b] = [true] ∨ [b] = [false] := by cases b <;> simp
      exact hflag _
    · simp only [Bool.cond_true]
      cases frontierHSThirdCheck C scale u source j.val thirdTape <;> simp
  have hjoin :
      joinSourceHSChecks off first third = [true] ↔
        off = [false] ∨ (first = [true] ∧ third = [true]) := by
    rcases hoffFlag with ho | ho
    · rw [ho]
      rcases hfirstFlag with ha | ha <;>
        rcases hthirdFlag with hb | hb <;>
        simp [joinSourceHSChecks, ha, hb]
    · rw [ho]
      simp [joinSourceHSChecks]
  have hoffFalse : off = [false] ↔ ¬ off = [true] := by
    rcases hoffFlag with ho | ho <;> simp [ho]
  rw [hoffFalse] at hjoin
  rw [hOff, hfirst, hthirdR] at hjoin
  have homega :
      (fullMIPCoordinateEquiv (AdjoinRoot (modulus outerW))
        (mm + 3) scale
        (fun q => outerBits
          (mipTapeSlots outerW.length (3 * (mm + 3) + 2 + scale) Rt q))) =
        fullMIPCoeffTapeEquiv (modulus outerW) outerW.length (mm + 3)
          scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt := by
    rfl
  rw [homega] at hjoin
  dsimp only [off, first, third, thirdTape] at hjoin
  simpa only [j, y, outerW, outerBits, gridSize, d, answers, Rt, and_assoc] using! hjoin

/-- The Frontier and original decisions have the same selected-verifier acceptance event. -/
theorem frontierHSFullAccept_selected_iff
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
    ∀ (R : RandTape ((e*u)*(3*(mm+3)+2+scale)))
      (answers : Fin 3 → Answer (sourceHSAnswerWidthProgram C scale u true source).length),
      let packed := List.ofFn (answerFlatten 3 _ answers)
      frontierHSFullAccept C scale u source (List.ofFn R) packed = true ↔
        sourceHSFullAcceptProgram C scale u (wirePair source (wirePair (List.ofFn R) packed)) = [true] := by
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hreflect⟩ :=
    sourceHSFullAcceptProgram_selected_reflect C scale c₁ u L source mm e hmm he
      hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge hmmLe heScale houterTarget heUpper
  intro R answers
  have hpack : (List.ofFn fun i => List.ofFn (answers i)).flatten =
      List.ofFn (answerFlatten 3 _ answers) := by
    simpa only [Equiv.symm_apply_apply] using answerFlatten_ofFn 3 _
      (answerFlatten 3 _ answers)
  have htrue := hreflect true R answers
  have hfalse := hreflect false R answers
  dsimp only at htrue hfalse
  have h := htrue.trans hfalse.symm
  simpa only [Bool.cond_true, Bool.cond_false, List.cons.injEq, and_true, hpack] using h

end BinaryPolynomial
end
end PCP.HarshaSudan
