import PCP.BGHSV04.Bundle.Paper.ZeroDistance

/-!
# Zero-propagation distance on the repeated carrier, for one random string

For a proof that encodes the Equation (5) bundles of `assignment` and `constraint`, this file
bounds the distance of the zero-propagation field view from the accepted zero-propagation views
by the weighted proof relative distance of any accepting candidate on the repeated
exact-weighted carrier of the bundled two-index verifier. The two side queries and the
interpolation-node queries are counted separately, which gives the factor `3` in the bound.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- For a fixed random string `R` and an accepting candidate `c`: if `π` encodes the Equation (5)
bundles of `assignment` and `constraint`, then `|Q|` times the distance of the zero-propagation
field view from the accepted views is at most `3 * N` times the weighted proof relative distance
of `c` from the actual local view, where `Q` is the zero-propagation query index and `N` the
number of bundled proof positions. -/
theorem commonTwoIndexPaperBundled_valid_zero_weightedProofRelativeDistance_ge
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
    (hbundle : Fintype.card (paperBundleAlphabet F
        (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤
      2 ^ answerBits)
    (assignment : Fin (5 * RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hencode : ∀ p : paperBundledOneDimensionalSlot (F := F),
      paperBundleEncode hbundle
          (paperBundledFieldOracle assignment constraint
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
            (commonTwoIndexLayerPos X)
            ((Fintype.equivFin (Fin 1 → F)).symm p.1)) =
        Fin.ofBits (π p.1))
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (c : Fin (factorialQueryCount (2 * Fintype.card F)) → MixedQueryAnswer answerBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (symbolQueryLift
        (commonTwoIndexPaperBundledQueryVerifier
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot)
        hbits) X R) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    (Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
            algebraicZeroPropagationAccepts constraintDegree (structuredHNodes basis hXf) view}
          (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
            algebraicTestFieldView assignment constraint direction pivot
              (structuredHNodes basis hXf) (wrappedDeBruijnLayerSuccessor hlX)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf
                (Nat.succ_pos 0) (by omega) j.1 x)
              rX (Sum.inr (Sum.inr (Sum.inl q)))) ≤
      3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) *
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
  dsimp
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
  let uLocal : Fin N → Fin (2 ^ answerBits) := fun i =>
    match e.symm i with
    | Sum.inl p' => Fin.ofBits (π p'.1)
    | Sum.inr i' => boolSymbol hbits (y i'.1)
  let cLocalFin : Fin N → Fin (2 ^ answerBits) := fun i => cLocal (e.symm i)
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
  let uBundle : paperBundledOneDimensionalSlot (F := F) →
      paperBundleAlphabet F (5 * hX) 1 := fun p' =>
    paperBundledFieldOracle assignment constraint (5 * hX) hlX
      ((Fintype.equivFin (Fin 1 → F)).symm p'.1)
  let uProof : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits) := fun p' =>
    Fin.ofBits (π p'.1)
  let cProof : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits) := fun p' =>
    cLocal (Sum.inl p')
  have hu : ∀ p' : paperBundledOneDimensionalSlot (F := F),
      paperBundleDecode (A := paperBundleAlphabet F (5 * hX) 1) (uProof p') =
        some (uBundle p') := by
    intro p'
    dsimp [uProof, uBundle]
    rw [← hencode p']
    exact paperBundleDecode_encode hbundle _
  have hnodes : Function.Injective (structuredHNodes basis hXf) := by
    intro k₁ k₂ hk
    have hk' :
        (Fintype.equivFin (Fin hX → ZMod 2)).symm k₁ =
          (Fintype.equivFin (Fin hX → ZMod 2)).symm k₂ := by
      apply structuredBinaryBlockNode_injective basis hXf
      simpa [structuredHNodes] using hk
    simpa using congrArg (Fintype.equivFin (Fin hX → ZMod 2)) hk'
  have hZero := paperBundledOneDimensional_zeroDistance_le_relativeDistance
    assignmentDegree constraintDegree (structuredHNodes basis hXf)
    (structuredEdgeRule₀ basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    direction (wrappedDeBruijnLayerSuccessor hlX) (fun _ x => x)
    (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
    rX hnodes uBundle uProof cProof hu hCacceptLocal.1
  have hzeroView :
      (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
        algebraicTestFieldView assignment constraint direction pivot
          (structuredHNodes basis hXf) (wrappedDeBruijnLayerSuccessor hlX)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
          rX (Sum.inr (Sum.inr (Sum.inl q)))) =
      (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
        uBundle
          (paperBundledOneDimensionalSlotOfPoint
            (paperBundledAlgebraicPoint direction (structuredHNodes basis hXf)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
              rX (Sum.inr (Sum.inr (Sum.inl q)))))
          (paperBundledAlgebraicSlot (wrappedDeBruijnLayerSuccessor hlX) rX
            (Sum.inr (Sum.inr (Sum.inl q))))) := by
    funext q
    simp only [uBundle, paperBundledOneDimensionalSlotOfPoint_coe,
      Equiv.symm_apply_apply]
    rcases q with q | k
    · rcases q with ⟨side, t⟩
      fin_cases side <;>
        rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
      all_goals rw [paperCyclicShiftIterate_one_eq]
      all_goals rfl
    · rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
      rw [paperCyclicShiftIterate_one_eq]
      rfl
  have hactual (p' : paperBundledOneDimensionalSlot (F := F)) :
      uLocal (e (embed p')) = uProof p' := by
    have he : e.symm (e (embed p')) = embed p' := e.symm_apply_apply _
    simp [uLocal, uProof, embed, he]
  have hcand (p' : paperBundledOneDimensionalSlot (F := F)) :
      cLocalFin (e (embed p')) = cProof p' := by
    change cLocal (e.symm (e (embed p'))) = cLocal (embed p')
    rw [e.symm_apply_apply]
  let esub : {i : Fin N // P i} ≃ paperBundledOneDimensionalSlot (F := F) :=
    { toFun := fun i => Classical.choose i.2
      invFun := fun p' => ⟨e (embed p'), by exact ⟨p', rfl⟩⟩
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
  have hcardEq : (Finset.univ.filter P).card =
      Fintype.card (paperBundledOneDimensionalSlot (F := F)) := by
    calc
      (Finset.univ.filter P).card = Fintype.card {i : Fin N // P i} :=
        (Fintype.card_subtype P).symm
      _ = Fintype.card (paperBundledOneDimensionalSlot (F := F)) :=
        Fintype.card_congr esub
  have hmisEq :
      (Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocalFin i)).card =
        (Finset.univ.filter (fun p' : paperBundledOneDimensionalSlot (F := F) =>
          uProof p' ≠ cProof p')).card := by
    let emis :
      {i : Fin N // P i ∧ uLocal i ≠ cLocalFin i} ≃
          {p' : paperBundledOneDimensionalSlot (F := F) // uProof p' ≠ cProof p'} :=
      { toFun := fun i => by
          let pI : {i : Fin N // P i} := ⟨i.1, i.2.1⟩
          let p' := Classical.choose pI.2
          have hback : e (embed p') = i.1 := Classical.choose_spec pI.2
          refine ⟨p', by
            intro heq
            apply i.2.2
            calc
              uLocal i.1 = uLocal (e (embed p')) := by rw [hback]
              _ = uProof p' := hactual _
              _ = cProof p' := heq
              _ = cLocalFin (e (embed p')) := (hcand _).symm
              _ = cLocalFin i.1 := by rw [hback]⟩
        invFun := fun p' => by
          let i0 : {i : Fin N // P i} :=
            ⟨e (embed p'.1), ⟨p'.1, rfl⟩⟩
          have hne : uLocal i0.1 ≠ cLocalFin i0.1 := by
            intro heq
            apply p'.2
            calc
              uProof p'.1 = uLocal (e (embed p'.1)) := (hactual _).symm
              _ = cLocalFin (e (embed p'.1)) := heq
              _ = cProof p'.1 := hcand _
          let i1 : {i : Fin N // P i ∧ uLocal i ≠ cLocalFin i} :=
            ⟨i0.1, ⟨i0.2, hne⟩⟩
          exact i1
        left_inv := by
          intro i
          apply Subtype.ext
          exact Classical.choose_spec i.2.1
        right_inv := by
          intro p'
          apply Subtype.ext
          change Classical.choose
              (show P (e (embed p'.1)) from ⟨p'.1, rfl⟩) = p'.1
          have hchoose := Classical.choose_spec
            (show P (e (embed p'.1)) from ⟨p'.1, rfl⟩)
          have hembed : embed (Classical.choose
              (show P (e (embed p'.1)) from ⟨p'.1, rfl⟩)) = embed p'.1 :=
            e.injective hchoose
          dsimp [embed] at hembed
          exact Sum.inl.inj hembed }
    calc
      (Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocalFin i)).card =
          Fintype.card {i : Fin N // P i ∧ uLocal i ≠ cLocalFin i} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card
          {p' : paperBundledOneDimensionalSlot (F := F) // uProof p' ≠ cProof p'} :=
        Fintype.card_congr emis
      _ = (Finset.univ.filter (fun p' : paperBundledOneDimensionalSlot (F := F) =>
          uProof p' ≠ cProof p')).card := Fintype.card_subtype _
  have hproofRelative : relativeDistance uProof cProof =
      ((Finset.univ.filter (fun p' : paperBundledOneDimensionalSlot (F := F) =>
        uProof p' ≠ cProof p')).card : ℝ) /
        (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) := by
    unfold relativeDistance hammingDistance
    rfl
  have hweighted :
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c = relativeDistance uProof cProof := by
    calc
      _ = ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocalFin i)).card : ℝ) /
          (Finset.univ.filter P).card := hEq
      _ = ((Finset.univ.filter (fun p' : paperBundledOneDimensionalSlot (F := F) =>
          uProof p' ≠ cProof p')).card : ℝ) /
          (Finset.univ.filter P).card := by rw [hmisEq]
      _ = relativeDistance uProof cProof := by
        rw [hproofRelative, hcardEq]
  calc
    (Fintype.card (zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2))) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) → F |
            algebraicZeroPropagationAccepts constraintDegree (structuredHNodes basis hXf) view}
          (fun q : zeroPropagationQueryIndex F (Fintype.card (Fin hX → ZMod 2)) =>
            algebraicTestFieldView assignment constraint direction pivot
              (structuredHNodes basis hXf) (wrappedDeBruijnLayerSuccessor hlX)
              (fun _ x => x)
              (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
              rX (Sum.inr (Sum.inr (Sum.inl q)))) ≤
        3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) *
          relativeDistance uProof cProof := by
      rw [hzeroView]
      exact hZero
    _ = 3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          MV X R (MV.localView X y π R) c := by
      rw [hweighted]

end

end
end PCP.BGHSV04
