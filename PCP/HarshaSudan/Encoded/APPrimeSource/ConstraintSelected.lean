import PCP.HarshaSudan.Encoded.APPrimeSource.AcceptanceSelected
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.MIP.TapeSlot

/-!
# The `GapPCS` constraint check at source-selected fields

`sourceGapPCSConstraintProgram_selected_reflect`: for an encoded source, point rank and answer
tape, the constraint check `sourceGapPCSConstraintProgram` accepts exactly when
`APPrimeConstraintHolds` holds on the quotient fields selected by the source, at the selected
point, for the answers indexed by query (the constraint `C_x` of Lemma 29, built from the rules of
Lemma 26).

The proof treats the three checks in turn: the first rule (via
`sourceFirstEvolutionProgram_selected_reflect`), the amplification residuals of positive index
(via `amplificationCheckProgram_reflect`), and the terminal node equation (via
`queryTerminalProgram_reflect`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial
attribute [local irreducible] selectedPointVectorProgram
/-- Let `tape` be the flat word of the point of rank `j` in `𝔽^n`, read as a tape.  Then
`List.ofFn tape` is that word, and the `i`-th field slot of `tape` decodes to coordinate `i` of
`(coefficientPointEquiv bits).symm j`. -/
theorem selectedPointTape (lower q : List Bool)
    [Fintype (AdjoinRoot (modulus lower))]
    (hq : q.length = 2 ^ lower.length) (n : Nat)
    (j : Fin ((2 ^ lower.length) ^ n)) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let word := selectedPointVectorProgram
      (wirePair (wirePair lower (wirePair q (List.replicate j.val true))) (List.replicate n false))
    let tape : RandTape (lower.length * n) := fun i => word.getD i.val false
    List.ofFn tape = word ∧
      ∀ i : Fin n, AdjoinRoot.mk (modulus lower)
        (decode (List.ofFn (mipTapeSlots lower.length n tape i))) =
          (coefficientPointEquiv bits).symm j i := by
  classical
  let bits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  let word := selectedPointVectorProgram
    (wirePair (wirePair lower (wirePair q (List.replicate j.val true))) (List.replicate n false))
  let tape : RandTape (lower.length * n) := fun i => word.getD i.val false
  have hlen : word.length = lower.length * n := by
    erw [selectedPointVectorProgram_length_wire]
    exact Nat.mul_comm _ _
  have hrepr : List.ofFn tape = word := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [tape, List.getD, hi']
  refine ⟨hrepr, ?_⟩
  intro i
  have hcard : Fintype.card (AdjoinRoot (modulus lower)) = 2 ^ lower.length := by
    rw [← Fintype.card_congr bits]
    simp
  let jr : Fin (Fintype.card (AdjoinRoot (modulus lower)) ^ n) :=
    Fin.cast (by rw [hcard]) j
  have hslot := tapeFieldSlotProgram_reflect_wire tape i
  rw [hrepr] at hslot
  simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair,
    List.length_replicate] at hslot
  rw [Nat.mul_comm i.val lower.length] at hslot
  change frontierFieldSlot lower.length word i.val = _ at hslot
  have hblock := selectedPointVectorProgram_reflect_wire bits hcard lower q rfl hq jr i
  simp only [jr, Fin.val_cast] at hblock
  rw [← hslot]
  erw [hblock]
  change bits (bits.symm ((selectedPointEquiv bits hcard).symm jr i)) = _
  rw [Equiv.apply_symm_apply]
  have hp : (selectedPointEquiv bits hcard).symm jr =
      (coefficientPointEquiv bits).symm j := by
    simp [selectedPointEquiv, jr]
  rw [hp]
end BinaryPolynomial
end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial
attribute [local irreducible] sourceFirstEvolutionProgram
  sourceGapPCSConstraintProgram apPrimeWeightedScanProgram graphSourceSearchInput
set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- Under the block schedule there are irreducible moduli and a root `beta`, as selected by
`graphSourceSearchInput`, such that for every point rank and answer tape,
`sourceGapPCSConstraintProgram` accepts iff `APPrimeConstraintHolds` holds at the point `x` of
that rank for the decoded answers `w`. -/
theorem sourceGapPCSConstraintProgram_selected_reflect (C scale u L : ℕ)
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
    (hcolor : 2049 ≤ 2 ^ e) :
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
      ∀ (frontier : Bool) (pointRank : Fin ((2 ^ (e * u)) ^ (mm + 2))),
        ∀ answers : RandTape
          (outerW.length * gapPCSQueryCount (mm + 2) (gridOf iota).card),
          let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
            (coefficientPointEquiv outerBits).symm
              (Fin.cast (by simp [outerW]) pointRank)
          let w : QueryIdx (mm + 2) (gridOf iota).card → AdjoinRoot (modulus outerW) :=
            fun a => AdjoinRoot.mk (modulus outerW)
              (decode (List.ofFn (mipTapeSlots outerW.length
                (gapPCSQueryCount (mm + 2) (gridOf iota).card) answers
                (queryIdxEquiv (mm + 2) (gridOf iota).card a))))
          (bif frontier then [frontierSourceGapPCSConstraint C scale u source pointRank.val (List.ofFn answers)]
            else sourceGapPCSConstraintProgram C scale u
              (wirePair source (wirePair (List.replicate pointRank.val true) (List.ofFn answers)))) =
              [true] ↔ APPrimeConstraintHolds (mm + 2) (gridOf iota).card
                (apPrimeThat iota I) (apPrimePsiHat iota I)
                (apPrimeRhoLastHat iota I) x w := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hfirst⟩ :=
    sourceFirstEvolutionProgram_selected_reflect C scale u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hfirst ⊢
  intro frontier pointRank answers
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
  let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
    (coefficientPointEquiv outerBits).symm (Fin.cast (by simp [outerW]) pointRank)
  let w : QueryIdx (mm + 2) (gridOf iota).card → AdjoinRoot (modulus outerW) :=
    fun a => AdjoinRoot.mk (modulus outerW)
      (decode (List.ofFn (mipTapeSlots outerW.length
        (gapPCSQueryCount (mm + 2) (gridOf iota).card) answers
        (queryIdxEquiv (mm + 2) (gridOf iota).card a))))
  let qOuter := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))
  have houterCap : 2 ^ outerW.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    have hc := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
    simpa only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      outerW, List.length_ofFn] using hc
  have hqOuter : qOuter.length = 2 ^ outerW.length := by
    change (orderRulerProgram (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))).length = _
    rw [orderRulerProgram_replicate outerW _ houterCap]
    simp
  have hpoint := selectedPointTape outerW qOuter hqOuter (mm + 2)
    (Fin.cast (by simp [outerW]) pointRank)
  dsimp only at hpoint
  have houterGraph : wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))) = outerW := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair]
    rfl
  have hinnerGraph : wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))))) = innerW := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rfl
  have hmmGraph : wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))))) =
      List.replicate mm false := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  have hconj := sourceGapPCSConstraintProgram_eq_true_iff C scale u
    (wirePair source (wirePair (List.replicate pointRank.val true) (List.ofFn answers)))
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hconj
  rw [houterGraph, hinnerGraph, hmmGraph, hdim] at hconj
  have hqInnerCap : 2 ^ innerW.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    have hexp : e ≤ e * u := by
      simpa using Nat.mul_le_mul_left e hupos
    have hpower : 2 ^ innerW.length ≤ 2 ^ outerW.length := by
      simpa [innerW, outerW] using
        Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hexp
    exact hpower.trans houterCap
  have hqInner : orderRulerProgram
      (UniqueGames.DKKMS.wirePair innerW (sourceOuterCapProgram C scale u source)) =
      List.replicate (gridOf iota).card false := by
    rw [orderRulerProgram_replicate innerW _ hqInnerCap]
    have hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) =
        2 ^ innerW.length := by
      rw [← Fintype.card_congr
        (quotientCoeffEquiv (modulus innerW) innerW.length
          (modulus_monic innerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))]
      simp
    rw [card_gridOf, hinnerCard]
  erw [hqInner] at hconj
  let pointWord := selectedPointVectorProgram
    (wirePair (wirePair outerW
      (wirePair qOuter (List.replicate pointRank.val true)))
      (List.replicate (mm + 2) false))
  let pointTape : RandTape (outerW.length * (mm + 2)) :=
    fun i => pointWord.getD i.val false
  have hpointWord : List.ofFn pointTape = pointWord := hpoint.1
  have hpointCoords : ∀ i : Fin (mm + 2),
      AdjoinRoot.mk (modulus outerW)
        (decode (List.ofFn (mipTapeSlots outerW.length (mm + 2) pointTape i))) =
      x i := hpoint.2
  have hfirstFlag (z : List Bool) :
      (sourceFirstEvolutionProgram C scale u z).headD false = true ↔
        sourceFirstEvolutionProgram C scale u z = [true] := by
    have hflag : sourceFirstEvolutionProgram C scale u z = [true] ∨
        sourceFirstEvolutionProgram C scale u z = [false] := by
      simp only [sourceFirstEvolutionProgram, colorPsiResidualProgram,
        zeroProgram_eq]
      cases isZero _ <;> simp
    rcases hflag with h | h <;> simp [h]
  have hterminalFlag (z : List Bool) :
      (queryTerminalProgram z).headD false = true ↔
        queryTerminalProgram z = [true] := by
    have hflag : queryTerminalProgram z = [true] ∨
        queryTerminalProgram z = [false] := by
      simp only [queryTerminalProgram, List.cons.injEq, and_true]
      exact (by decide : ∀ b : Bool, b = true ∨ b = false) _
    rcases hflag with h | h <;> simp [h]
  have hamplifiedFlag (control : List Bool) (n : ℕ) :
      (amplificationCheckProgram
        (UniqueGames.DKKMS.wirePair control (List.replicate n false))).headD false = true ↔
          amplificationCheckProgram
            (UniqueGames.DKKMS.wirePair control (List.replicate n false)) = [true] := by
    have hflag : amplificationCheckProgram
        (UniqueGames.DKKMS.wirePair control (List.replicate n false)) = [true] ∨
        amplificationCheckProgram
          (UniqueGames.DKKMS.wirePair control (List.replicate n false)) = [false] := by
      rw [amplificationCheckProgram_eq]
      exact amplificationCheckPrefix_flag control n
    rcases hflag with h | h <;> rw [h] <;> decide
  rw [hfirstFlag, hamplifiedFlag, hterminalFlag] at hconj
  let z := wirePair source (wirePair (List.replicate pointRank.val true) (List.ofFn answers))
  let first := bif frontier then [frontierSourceFirstEvolution C scale u source pointRank.val
    (List.ofFn answers)] else sourceFirstEvolutionProgram C scale u z
  have hfull :
      (bif frontier then [frontierSourceGapPCSConstraint C scale u source pointRank.val (List.ofFn answers)]
        else sourceGapPCSConstraintProgram C scale u z) = [true] ↔
      first = [true] ∧
        amplificationCheckProgram (UniqueGames.DKKMS.wirePair
          (wirePair (wirePair outerW (wirePair (List.replicate (mm + 2) false)
            (List.replicate (gridOf iota).card false))) (wirePair pointWord (List.ofFn answers)))
          (List.replicate (mm + 2) false)) = [true] ∧
        queryTerminalProgram (UniqueGames.DKKMS.wirePair outerW
          (UniqueGames.DKKMS.wirePair (List.replicate (mm + 2) false) (List.ofFn answers))) =
          [true] := by
    cases frontier
    · exact hconj
    · have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
        rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
      have hc := sourceCapProgram_covers C scale e source hroute
      have haf := frontierSourceAmplification_eq_legacy C scale u source (List.ofFn answers)
        pointRank.val (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
      dsimp only at haf
      rw [houterGraph, hinnerGraph, hmmGraph, hdim, hqInner] at haf
      have hf := frontierSourceModuli_eq_legacy C scale u source (hd.symm ▸ hepos)
        hupos (hd.symm ▸ hc)
      simp only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at houterGraph hinnerGraph
      have hout : (frontierSourceModuli C scale u source).1 = outerW :=
        (congrArg Prod.fst hf).trans houterGraph
      have hm : frontierSourceMM C scale (frontierTotalSourceSize source) = mm := by
        simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, hmm]
      have hterminal := (frontierTerminalCheck_reflect outerW (mm + 2) (gridOf iota).card answers).trans
        (queryTerminalProgram_reflect outerW (mm + 2) (gridOf iota).card answers).symm
      have hAmp := congrArg (fun w : List Bool => w = [true]) haf
      simp only [List.cons.injEq, and_true] at hAmp
      simp only [Bool.cond_true, List.cons.injEq, and_true, first, frontierSourceGapPCSConstraint,
        Bool.and_eq_true, and_assoc]
      rw [hAmp, hout, hm, hterminal]
  rw [hfull]
  have he12 : 12 ≤ innerW.length := by
    simp only [innerW, List.length_ofFn]
    exact selectedFirstRow_e12 e hcolor
  have htag : Function.Injective
      (fun i : Fin 4 => (AdjoinRoot.root (modulus innerW)) ^ (i.val + 1)) :=
    selectedFirstRow_tag_injective innerW (by
      simp only [innerW, List.length_ofFn]
      exact selectedFirstRow_e6 e hcolor)
  have hpoly := colorPsiOuterWordCircuit_poly innerW outerW beta he12
    (by simpa [innerW] using hcolor) (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    htag hroot
  let psiCircuit :=
    (colorPsiOuterWordCircuit innerW outerW beta).toField outerW
  have hpsi : ∀ v, psiCircuit.eval v =
      MvPolynomial.eval v (apPrimePsiHat iota I) := by
    intro v
    rw [← PCP.BGHSV05.AlgCircuit.eval_poly, hpoly]
    rfl
  have hamp := amplificationCheckProgram_reflect outerW
    (mm + 2) (gridOf iota).card pointTape answers
    (apPrimeThat iota I) (apPrimeRhoLastHat iota I) psiCircuit
  rw [hpointWord] at hamp
  have hanswer : (fun i : Fin (gapPCSQueryCount (mm + 2) (gridOf iota).card) =>
      AdjoinRoot.mk (modulus outerW)
        (decode (List.ofFn (mipTapeSlots outerW.length
          (gapPCSQueryCount (mm + 2) (gridOf iota).card) answers i)))) =
      (fun i => w ((queryIdxEquiv (mm + 2) (gridOf iota).card).symm i)) := by
    funext i
    simp only [w, Equiv.apply_symm_apply]
  have hpointFun := funext hpointCoords
  rw [hpointFun, hanswer] at hamp
  have hterminal := queryTerminalProgram_reflect outerW (mm + 2)
    (gridOf iota).card answers
  have hnode :
      tapeFieldSlotProgram (wirePair (List.replicate outerW.length false)
        (wirePair [false] (List.ofFn answers))) =
      List.ofFn (mipTapeSlots outerW.length
        (gapPCSQueryCount (mm + 2) (gridOf iota).card) answers
        (queryIdxEquiv (mm + 2) (gridOf iota).card
          (Sum.inl (Fin.succ (0 : Fin (mm + 3)))))) := by
    have ht := tapeFieldSlotProgram_reflect_wire answers
      (queryIdxEquiv (mm + 2) (gridOf iota).card
        (Sum.inl (Fin.succ (0 : Fin (mm + 3)))))
    simp only [queryIdxEquiv_node, Fin.val_succ, Fin.val_zero, zero_add,
      List.replicate_one] at ht
    exact ht
  have hmatrix (j : Fin 5) :
      tapeFieldSlotProgram (wirePair (List.replicate outerW.length false)
        (wirePair (List.replicate mm false ++
          List.replicate (4 + j.val) false) (List.ofFn answers))) =
      List.ofFn (mipTapeSlots outerW.length
        (gapPCSQueryCount (mm + 2) (gridOf iota).card) answers
        (queryIdxEquiv (mm + 2) (gridOf iota).card
          (Sum.inr (Sum.inl j.castSucc)))) := by
    have ht := tapeFieldSlotProgram_reflect_wire answers
      (queryIdxEquiv (mm + 2) (gridOf iota).card
        (Sum.inr (Sum.inl j.castSucc)))
    simp only [queryIdxEquiv_matrix, Fin.val_castSucc] at ht
    have hindex : List.replicate mm false ++
        List.replicate (4 + j.val) false =
        List.replicate ((mm + 2) + 2 + j.val) false := by
      rw [← List.replicate_add]
      congr 1
      omega
    rw [hindex]
    exact ht
  have hfirstEq := hfirst pointRank answers frontier
  rw [hnode] at hfirstEq
  have hmatrixValues :
      (fun j : Fin 5 => AdjoinRoot.mk (modulus outerW)
        (decode (tapeFieldSlotProgram
          (wirePair (List.replicate outerW.length false)
            (wirePair (List.replicate mm false ++
              List.replicate (4 + j.val) false) (List.ofFn answers)))))) =
      (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc))) := by
    funext j
    rw [hmatrix j]
  rw [hmatrixValues] at hfirstEq
  have hfirstSemantic :
      first = [true] ↔
      w (Sum.inl (Fin.succ (0 : Fin (mm + 3)))) =
        MvPolynomial.eval
          (Fin.cons (MvPolynomial.eval x (apPrimeThat iota I))
            (Fin.snoc (fun j : Fin 5 =>
              w (Sum.inr (Sum.inl j.castSucc)))
              (MvPolynomial.eval x (apPrimeRhoLastHat iota I))))
          (apPrimePsiHat iota I) := by
    exact hfirstEq
  rw [hfirstSemantic, hterminal]
  rw [hamp]
  simp only [eval_apPrimeResidStep (mm + 2) (gridOf iota).card
    (apPrimeThat iota I) (apPrimePsiHat iota I)
    psiCircuit (apPrimeRhoLastHat iota I) hpsi,
    Fin.cases_succ, APPrimeConstraintHolds]
  constructor
  · rintro ⟨hfirst', hamp', hterminal'⟩
    refine ⟨hterminal', ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero]
      exact hfirst'
    · intro j
      simp only [Fin.cases_succ]
      exact hamp' j
  · rintro ⟨hterminal', hrows⟩
    refine ⟨hrows 0, ?_, hterminal'⟩
    intro j
    have hj := hrows j.succ
    simp only [Fin.cases_succ] at hj
    exact hj

end BinaryPolynomial
end
end PCP.HarshaSudan
