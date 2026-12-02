import PCP.BGHSV04.Bundle.Paper.Verifier
import PCP.BGHSV04.Common.WeightedProjection

/-!
# Weighted proof distance for a malformed bundled symbol

The proof symbols of the bundled verifier are complete Equation (5) bundles. If one of them does
not decode, the bundled local acceptance and decoding lemmas show that no accepting candidate
agrees with the actual local view on the repeated carrier slots of that symbol. The exact
weighted carrier identity then turns this into a lower bound `1 / N` on the weighted proof
relative distance, where `N` is the number of bundled proof positions.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- If the proof symbol of `π` at position `p` does not decode to a bundle, then every accepting
candidate `c` of the binary-lifted bundled verifier has weighted proof relative distance at least
`1 / N` from the actual local view, where `N` is the number of bundled proof positions. -/
theorem commonTwoIndexPaperBundled_invalid_weightedProofRelativeDistance_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (paperBundledProofLength F 1) → Fin answerBits → Bool)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : paperBundledOneDimensionalSlot (F := F))
    (hbad : paperBundleDecode (A := paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1)
        (Fin.ofBits (π p.1)) = none)
    (c : Fin (factorialQueryCount (2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexPaperBundledQueryVerifier
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
        hbits) X R) :
    (1 / (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ)) ≤
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R
        ((symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits).localView X y π R) c := by
  classical
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Fintype.card
    (paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint)
  let e := paperBundledOneDimensionalLocalSlot_equivFin direction pivot rX.lowLine inputPoint
  let hRepeat : N * factorialQueryRepeat (2 * Fintype.card F) N =
      factorialQueryCount (2 * Fintype.card F) := by
    dsimp [N]
    exact paperBundledOneDimensionalLocalSlot_repeat_spec direction pivot rX.lowLine
      inputPoint hinj
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  let embed : paperBundledOneDimensionalSlot (F := F) →
      paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint :=
    fun p' => Sum.inl p'
  let P : Fin N → Prop := fun i =>
    ∃ p' : paperBundledOneDimensionalSlot (F := F), e (embed p') = i
  let : DecidablePred P := fun i => Classical.propDecidable (P i)
  let idx : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin N := fun q =>
    (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
  have hslotQuery (q : Fin (factorialQueryCount (2 * Fintype.card F))) :
      QV.query X R q = paperBundledOneDimensionalLocalSlotPosition direction rX.lowLine
        inputPoint (e.symm (idx q)) := by
    rfl
  have hV : ∀ q, MV.query X R q = symbolQueryTarget (QV.query X R q) := by
    intro q
    rfl
  have hP : ∀ q, mixedQueryTargetIsProof (symbolQueryTarget (QV.query X R q)) ↔
      P (idx q) := by
    intro q
    rw [hslotQuery q]
    cases hs : e.symm (idx q) with
    | inl p' =>
        have hidx : e (embed p') = idx q := by
          simpa [embed] using (congrArg e hs).symm
        have hPidx : P (idx q) := ⟨p', hidx⟩
        simpa [P, paperBundledOneDimensionalLocalSlotPosition,
          symbolQueryTarget, mixedQueryTargetIsProof] using hPidx
    | inr i' =>
        have hidx : idx q = e (Sum.inr i') := by
          simpa using congrArg e hs
        have hnot : ¬ P (idx q) := by
          rintro ⟨p', hp'⟩
          have hsum : embed p' = Sum.inr i' := by
            apply e.injective
            exact hp'.trans hidx
          dsimp [embed] at hsum
          cases hsum
        simpa [P, paperBundledOneDimensionalLocalSlotPosition,
          symbolQueryTarget, mixedQueryTargetIsProof] using hnot
  have hQ : 0 < factorialQueryCount (2 * Fintype.card F) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat (2 * Fintype.card F) N := by
    rw [hRepeat]
    exact hQ
  have ht : 0 < factorialQueryRepeat (2 * Fintype.card F) N :=
    Nat.pos_of_mul_pos_left hprod
  have hPcard : 0 < (Finset.univ.filter P).card := by
    let s : paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint :=
      Sum.inl (paperBundledOneDimensionalSlotOfParameter (0 : F))
    have hs : P (e s) := by
      exact ⟨paperBundledOneDimensionalSlotOfParameter (0 : F), by
        dsimp [embed, s]⟩
    apply Finset.card_pos.mpr
    exact ⟨e s, by simp [hs]⟩
  have hc' : MV.acceptLocal X R c ∧ MV.queryCompatible X R c := by
    simpa [exactWeightedAcceptingBaseCandidates] using hc
  have hCaccept0 := hc'.1
  change
    (∀ q, mixedAnswerCompatible (symbolQueryTarget (QV.query X R q)) (c q)) ∧
      QV.acceptLocal X R (fun q => mixedSymbolAnswer hbits (c q)) at hCaccept0
  have hCaccept := hCaccept0.2
  have hXpos : 0 < hX := by
    exact inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
  change paperBundledOneDimensionalRepeatedAccepts basis hh4 inputPoint hbits
      assignmentDegree constraintDegree degreeBound (structuredHNodes basis hXf)
      direction pivot (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
      (structuredEdgeRule₀ basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
      rX hlX hRepeat (fun q => mixedSymbolAnswer hbits (c q)) at hCaccept
  obtain ⟨cLocal, hCacceptLocal, hCDecode⟩ := hCaccept
  have hCandDecode : ∀ p' : paperBundledOneDimensionalSlot (F := F),
      ∃ z : paperBundleAlphabet F (5 * hX) 1,
        paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
            (cLocal (Sum.inl p')) = some z := by
    intro p'
    exact paperBundledOneDimensionalProximityAccepts_bundle_decode basis hh4 inputPoint hbits
      degreeBound direction pivot rX.lowLine hlX (hdir rX.lowLine) cLocal hCacceptLocal.2 p'
  let uLocal : Fin N → Fin (2 ^ answerBits) := fun i =>
    match e.symm i with
    | Sum.inl p' => Fin.ofBits (π p'.1)
    | Sum.inr i' => boolSymbol hbits (y i'.1)
  let cLocalFin : Fin N → Fin (2 ^ answerBits) := fun i => cLocal (e.symm i)
  let sp : paperBundledOneDimensionalLocalSlot direction pivot rX.lowLine inputPoint :=
    embed p
  have hUCompat : ∀ q, mixedAnswerCompatible (symbolQueryTarget (QV.query X R q))
      (MV.localView X y π R q) := by
    intro q
    exact symbolQueryLift_localView_compatible QV hbits X y π R q
  have hCCompat : ∀ q, mixedAnswerCompatible (symbolQueryTarget (QV.query X R q)) (c q) := by
    intro q
    exact hCaccept0.1 q
  have hUDecode : ∀ q, mixedSymbolAnswer hbits (MV.localView X y π R q) = uLocal (idx q) := by
    intro q
    have hview := symbolQueryLift_localView_eq QV hbits X y π R
    calc
      mixedSymbolAnswer hbits (MV.localView X y π R q) =
          QV.localView X (Fin.append (fun i => boolSymbol hbits (y i))
            (fun i => Fin.ofBits (π i))) R q := by
        simpa [MV] using congrFun hview q
      _ = (Fin.append (fun i => boolSymbol hbits (y i))
          (fun i => Fin.ofBits (π i))) (QV.query X R q) := by
        rfl
      _ = uLocal (idx q) := by
        rw [hslotQuery q]
        cases hs : e.symm (idx q) with
        | inl p' => simp [uLocal, hs, paperBundledOneDimensionalLocalSlotPosition]
        | inr i' => simp [uLocal, hs, paperBundledOneDimensionalLocalSlotPosition]
  have hCDecode' : ∀ q, mixedSymbolAnswer hbits (c q) = cLocalFin (idx q) := by
    intro q
    simpa [cLocalFin, paperBundledOneDimensionalRepeatedView, idx] using hCDecode q
  have hEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (V := MV) (x := X) (R := R) (P := P)
    (T := fun q => symbolQueryTarget (QV.query X R q))
    hRepeat hV hP ht hProof hbits
    (MV.localView X y π R) c uLocal cLocalFin hUCompat hCCompat hUDecode hCDecode' hPcard
  have hlocalBad : paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1)
      (uLocal (e sp)) = none := by
    dsimp [uLocal]
    rw [e.symm_apply_apply sp]
    exact hbad
  have hneq : uLocal (e sp) ≠ cLocalFin (e sp) := by
    intro heq
    obtain ⟨z, hz⟩ := hCandDecode p
    have heq' : uLocal (e sp) = cLocal sp := by
      calc
        uLocal (e sp) = cLocalFin (e sp) := heq
        _ = cLocal sp := by
          dsimp [cLocalFin]
          rw [e.symm_apply_apply sp]
    rw [← heq', hlocalBad] at hz
    cases hz
  have hnum : 1 ≤ (Finset.univ.filter (fun i : Fin N =>
      P i ∧ uLocal i ≠ cLocalFin i)).card := by
    apply Finset.card_pos.mpr
    refine ⟨e sp, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨p, rfl⟩, hneq⟩
  have hdenR : (0 : ℝ) < (Finset.univ.filter P).card := by
    exact_mod_cast hPcard
  have hlower : 1 / ((Finset.univ.filter P).card : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocalFin i)).card : ℝ) /
        (Finset.univ.filter P).card := by
    rw [div_le_div_iff_of_pos_right hdenR]
    exact_mod_cast hnum
  have hcardEq : (Finset.univ.filter P).card =
      Fintype.card (paperBundledOneDimensionalSlot (F := F)) := by
    let esub : {i : Fin N // P i} ≃ paperBundledOneDimensionalSlot (F := F) :=
      { toFun := fun i => Classical.choose i.2
        invFun := fun p' => ⟨e (embed p'), by
          exact ⟨p', rfl⟩⟩
        left_inv := by
          intro i
          apply Subtype.ext
          exact Classical.choose_spec i.2
        right_inv := by
          intro p'
          apply Subtype.ext
          have hchoose := Classical.choose_spec
            (show P (e (embed p')) from ⟨p', rfl⟩)
          have hembed : embed (Classical.choose
              (show P (e (embed p')) from ⟨p', rfl⟩)) = embed p' :=
            e.injective hchoose
          dsimp [embed] at hembed
          exact congrArg Subtype.val (Sum.inl.inj hembed) }
    calc
      (Finset.univ.filter P).card = Fintype.card {i : Fin N // P i} :=
        (Fintype.card_subtype P).symm
      _ = Fintype.card (paperBundledOneDimensionalSlot (F := F)) :=
        Fintype.card_congr esub
  calc
    1 / (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) =
        1 / ((Finset.univ.filter P).card : ℝ) := by rw [hcardEq]
    _ ≤ ((Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocalFin i)).card : ℝ) /
        (Finset.univ.filter P).card := hlower
    _ = weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        MV X R (MV.localView X y π R) c := hEq.symm

/-- If the proof symbol of `π` at position `p` does not decode to a bundle and some accepting
candidate exists, the exact-weighted proof distance to acceptance at randomness `R` is at least
`1 / N`, where `N` is the number of bundled proof positions. -/
theorem commonTwoIndexPaperBundled_invalid_exactWeightedProofDistanceToAccept_ge
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (hProof : 0 < proofRepeat)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (π : Fin (paperBundledProofLength F 1) → Fin answerBits → Bool)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : paperBundledOneDimensionalSlot (F := F))
    (hbad : paperBundleDecode (A := paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1)
        (Fin.ofBits (π p.1)) = none)
    (hC : (exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexPaperBundledQueryVerifier
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
        hbits) X R).Nonempty) :
    1 / (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) ≤
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits) X R
        ((symbolQueryLift
          (commonTwoIndexPaperBundledQueryVerifier
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
          hbits).localView X y π R) := by
  classical
  let QV := commonTwoIndexPaperBundledQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let MV := symbolQueryLift QV hbits
  have hbase : ∀ c ∈ exactWeightedAcceptingBaseCandidates MV X R,
      1 / (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c := by
    intro c hc
    simpa [MV, QV] using
      (commonTwoIndexPaperBundled_invalid_weightedProofRelativeDistance_ge
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        hProof basis hh4 hBf hB hGateCardCommon hbits direction pivot X y π R hdir p hbad c hc)
  exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
    MV X R (MV.localView X y π R) hC hbase

end

end
end PCP.BGHSV04
