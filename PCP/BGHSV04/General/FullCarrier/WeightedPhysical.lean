import PCP.BGHSV04.General.FullCarrier.Shares
import PCP.BGHSV04.Binary.ExactWeightedDistance

/-!
# Algebraic-test distance in the exact-weighted verifier at general ambient dimension

In the soundness proof of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, four of the alternatives are charged to the algebraic tests, whose queries address
ambient points of the bundled proof (the "physical" queries, `bundledPhysicalGeneralQuerySlot`).
This file transfers a lower bound on their distance to the proof part of the exact-weighted
verifier: the mismatched algebraic queries remain proof queries through the factorial
repetition, after which the repetition factors cancel. The averaged form pays the factor
`spielmanRobustFactor bundleBits · proofRepeat / (M · (inputRepeat + proofRepeat))`, where `M` is
the size bound of the full query carrier.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 30000000 in
/-- If `physicalMass` is at most `|bundledPhysicalGeneralQuerySlot F h|` times the distance of the
algebraic-test view to its accepting code, then it is at most
`(|bundledPhysicalGeneralQuerySlot F h| + |F|)` times the weighted proof-part relative distance to
any accepting candidate `c` of the exact-weighted verifier. -/
theorem bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistance (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hProof : 0 < proofRepeat)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (c : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h)) →
      MixedQueryAnswer bundleBits)
    (R : GeneralTestRandom F Y l n h pivot)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R)
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q =>
            (Fin.append
              (fun i => boolSymbol hbits (binaryExtractInput z i))
              (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
            (Fin.natAdd K
              (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) :
    physicalMass ≤
      ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          (bundledPhysicalGeneralSymbolQueryVerifierRep rep
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          () R
          ((bundledPhysicalGeneralSymbolQueryVerifierRep rep
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint).localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
  classical
  let Vfull := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
  let N := Nat.card S
  let hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
    inputPoint R hinj
  let e : S ≃ Fin N :=
    bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj
  let ambient : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountRep rep F h) N
  have hRepeat' : N * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
    simpa [N, t] using hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
    exact Nat.factorial_pos _
  have hprod : 0 < N * t := by
    rw [hRepeat']
    exact hQ
  have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
  have hP : ∀ q, mixedQueryTargetIsProof
      (symbolQueryTarget (Vfull.query () R q)) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () R q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
          qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl qphys =>
        simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr qprox =>
        cases hqCase : qprox with
        | inl t =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hV : ∀ q, Vsym.query () R q = symbolQueryTarget (Vfull.query () R q) := by
    intro q
    rfl
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () R q))
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : Vsym.acceptLocal () R c ∧ Vsym.queryCompatible () R c := by
    change c ∈ exactWeightedAcceptingBaseCandidates Vsym () R at hc
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () R q)) (c q) := by
    intro q
    exact hc'.1.1 q
  have hacc := hc'.1
  change
    (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () R q)) (c q)) ∧
      Vfull.acceptLocal () R (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := congrFun (symbolQueryLift_localView_eq Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R) q
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
          qLocal := by
      rfl
    calc
      mixedSymbolAnswer hbits
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          Vfull.localView () ambient R q := hreadU
      _ = ambient (Vfull.query () R q) := rfl
      _ = ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint
          R qLocal) := by rw [hq]
      _ = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [uLocal, baseView, qLocal, PCP.RobustLTC.MProduct.reindexWord, e]
  have hCDecode : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    calc
      mixedSymbolAnswer hbits (c q) =
          bundledPhysicalGeneralFullRepeatedViewRep rep direction pivot inputPoint R hinj hRepeat
            view q := hread q
      _ = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [cLocal, PCP.RobustLTC.MProduct.reindexWord,
          bundledPhysicalGeneralFullRepeatedViewRep, e]
  have hPcard : 0 < (Finset.univ.filter P).card := by
    let s : S := Sum.inl (Sum.inl 0)
    have hs : localProofTag s := by simp [s, localProofTag]
    have hPes : P (e s) := by
      change localProofTag (e.symm (e s))
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa [P] using hPes⟩
  let weighted := weightedProofRelativeDistance (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) Vsym () R
    (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
  have hWeighted : weighted =
      ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := by
    dsimp [weighted]
    exact weightedProofRelativeDistance_eq_local_repeated
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (V := Vsym) (x := ()) (R := R) (P := P)
      (T := fun q => symbolQueryTarget (Vfull.query () R q))
      hRepeat' hV hP ht hProof hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
      uLocal cLocal hUCompat hCCompat hUDecode hCDecode hPcard
  let physWord : bundledPhysicalGeneralQuerySlot F h → Fin (2 ^ bundleBits) :=
    fun q => uLocal (e (Sum.inl q))
  let candidatePhysWord : bundledPhysicalGeneralQuerySlot F h → Fin (2 ^ bundleBits) :=
    fun q => cLocal (e (Sum.inl q))
  have hcphys : candidatePhysWord ∈
      bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1 := by
    have hviewPhys := hview.1
    change bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
        candidatePhysWord
    simpa [candidatePhysWord, cLocal, PCP.RobustLTC.MProduct.reindexWord, e] using hviewPhys
  have hbinaryLe : distanceToCode
      (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1) physWord ≤
      relativeDistance physWord candidatePhysWord :=
    distanceToCode_le hcphys
  have hPphysical : ∀ q : bundledPhysicalGeneralQuerySlot F h, P (e (Sum.inl q)) := by
    intro q
    simp [P, localProofTag]
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  have htagCard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F := by
    exact localProofTag_reindexed_card e
  have hmis :
      ((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
        (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocal i)).card := by
    let eA : bundledPhysicalGeneralQuerySlot F h ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
          (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter
            (fun i => P i ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hPphysical q, hq'⟩
    simpa [eA] using Finset.card_le_card hsub
  have hApos : (0 : ℝ) < Fintype.card (bundledPhysicalGeneralQuerySlot F h) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (bundledPhysicalGeneralQuerySlot F h))
  have htagPos : (0 : ℝ) < (Finset.univ.filter P).card := by
    exact_mod_cast hPcard
  have hcardMismatch :
      (((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
        (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hmis
  have hsource : physWord = fun q =>
      ambient (Fin.natAdd K
        (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)) := by
    funext q
    simp [physWord, uLocal, baseView, PCP.RobustLTC.MProduct.reindexWord, e,
      bundledPhysicalGeneralFullQueryPositionRep]
  have hphysical : physicalMass ≤
      ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
        weighted := by
    calc
      physicalMass ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
              physWord := by
        rw [hsource]
        simpa [ambient] using hphysicalMass
      _ ≤ (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          relativeDistance physWord candidatePhysWord :=
        mul_le_mul_of_nonneg_left hbinaryLe (by positivity)
      _ = (((Finset.univ : Finset (bundledPhysicalGeneralQuerySlot F h)).filter
          (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
        simp only [relativeDistance, hammingDistance, physWord, candidatePhysWord]
        field_simp [ne_of_gt hApos]
      _ ≤ ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := hcardMismatch
      _ = ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter P).card * ((Finset.univ.filter P).card : ℝ) := by
        field_simp [ne_of_gt htagPos]
      _ = weighted * ((Finset.univ.filter P).card : ℝ) := by
        rw [← hWeighted]
      _ = ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
          weighted := by
        rw [htagCard]
        ring
  simpa [weighted, Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierRep] using hphysical

set_option maxHeartbeats 30000000 in
/-- If `physicalMass` is at most `|bundledPhysicalGeneralQuerySlot F h|` times the average
algebraic-test distance to acceptance, then
`spielmanRobustFactor bundleBits · (proofRepeat / M / (inputRepeat + proofRepeat)) · physicalMass`
is at most the average binary local distance to acceptance of the exact-weighted mixed verifier,
where `M = bundledPhysicalGeneralFullQueryCountRep rep F h`. -/
theorem bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMass (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q =>
              (Fin.append
                (fun i => boolSymbol hbits (binaryExtractInput z i))
                (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
              (Fin.natAdd K
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))) :
    spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * physicalMass ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralSymbolQueryVerifierRep rep
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            hK (by
              rw [bundledProofLength_eq]
              positivity)
            hInput hProof)
          hA () z R) := by
  classical
  let Vfull := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let M := bundledPhysicalGeneralFullQueryCountRep rep F h
  let proofCard :=
    Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F
  let proofDecoded : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let branchMass : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
        (fun q => proofDecoded (Fin.natAdd K
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))
  have hQ : 0 < factorialQueryCount M := Nat.factorial_pos _
  have hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : (0 : ℝ) < inputRepeat + proofRepeat := by
    exact_mod_cast hsum
  have hMposNat : 0 < M := by
    dsimp [M, bundledPhysicalGeneralFullQueryCountRep]
    have hbase := bundledPhysicalGeneralQueryCount_pos F h
    omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hMposNat
  have hproofCard : (0 : ℝ) < proofCard := by
    dsimp [proofCard]
    positivity
  have hbranchNonneg (R : GeneralTestRandom F Y l n h pivot) : 0 ≤ branchMass R := by
    dsimp [branchMass]
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  have hC : ∀ R, (exactWeightedAcceptingBaseCandidates Vsym () R).Nonempty := by
    intro R
    rcases bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) rep basis hh4 hl inputPoint hinj hcard hbits shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
      with ⟨c, hacc, hcompat⟩
    refine ⟨c, ?_⟩
    simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hacc, hcompat⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card := by
    intro R
    let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    have hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
      inputPoint R hinj
    have hRepeat' : N * t = factorialQueryCount M := by
      simpa [N, t, M] using hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hcards := bundledPhysicalGeneral_weightedCarrier_cardsRep rep
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hcardEq : (weightedProofCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card =
        proofRepeat * t * proofCard := by
      simpa [Vsym, Vfull, M, N, t, proofCard,
        bundledPhysicalGeneralSymbolQueryVerifierRep] using hcards.1
    rw [hcardEq]
    exact Nat.mul_pos (Nat.mul_pos hProof ht) (by positivity)
  have hrho : ∀ R c, c ∈ exactWeightedAcceptingBaseCandidates Vsym () R →
      branchMass R / (proofCard : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () R
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
    intro R c hc
    have hfixed := bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistance
      rep (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hProof shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      z c R (by simpa [Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierRep] using hc)
      (branchMass R) (by
        dsimp [branchMass, proofDecoded]
        exact le_rfl)
    have hfixed' : branchMass R ≤ (proofCard : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () R
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
      simpa [proofCard, Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierRep] using hfixed
    apply (div_le_iff₀ hproofCard).2
    simpa only [mul_comm] using hfixed'
  have htransport :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      Vsym hQ hK hProofLen hInput hProof hA () (fun _ => z)
      (fun R => branchMass R / (proofCard : ℝ)) hC hP hrho
  have hcoef (R : GeneralTestRandom F Y l n h pivot) :
      (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (1 / (proofCard : ℝ)) := by
    let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    have hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
      inputPoint R hinj
    have hRepeat' : N * t = factorialQueryCount M := by
      simpa [N, t, M] using hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have hNpos : 0 < N := Nat.pos_of_mul_pos_right hprod
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hNbound : N ≤ M := by
      dsimp [N, M]
      exact bundledPhysicalGeneralFullQuerySlot_card_leRep rep direction pivot inputPoint R hinj
    have hNReal : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hNboundReal : (N : ℝ) ≤ M := by exact_mod_cast hNbound
    have hrepeatReal : (N : ℝ) * (t : ℝ) = factorialQueryCount M := by
      exact_mod_cast hRepeat'
    have hcards := bundledPhysicalGeneral_weightedCarrier_cardsRep rep
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hcardEq : (weightedProofCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card =
        proofRepeat * t * proofCard := by
      simpa [Vsym, Vfull, M, N, t, proofCard,
        bundledPhysicalGeneralSymbolQueryVerifierRep] using hcards.1
    have heq :
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
            (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
            (1 / (proofCard : ℝ)) =
          (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      rw [hcardEq]
      dsimp [weightedQueryCount]
      norm_num [Nat.cast_mul, Nat.cast_add]
      rw [← hrepeatReal]
      field_simp [ne_of_gt hNReal, ne_of_gt hsumReal, ne_of_gt ht, ne_of_gt hproofCard]
    calc
      (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
          (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
        apply div_le_div_of_nonneg_right
        · apply div_le_div_of_nonneg_left
          · positivity
          · exact hNReal
          · exact hNboundReal
        · exact hsumReal.le
      _ = _ := heq.symm
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          branchMass R ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (branchMass R / (proofCard : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (hcoef R) (hbranchNonneg R)
    calc
      ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          branchMass R ≤
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (1 / (proofCard : ℝ))) * branchMass R := hmul
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (branchMass R / (proofCard : ℝ)) := by ring
  have havgPoint := Probability.avg_le_avg hpoint
  have hmassAvg : physicalMass ≤ Probability.avg branchMass := by
    calc
      physicalMass ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
              distanceToCode
                (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                  constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
                (fun q => proofDecoded (Fin.natAdd K
                  (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) := by
        simpa [proofDecoded] using hphysicalMass
      _ = Probability.avg branchMass := by
        rw [Probability.avg_mul_left]
  have hcoefNonneg : 0 ≤
      (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
    positivity
  have hAvgCoef :
      Probability.avg (fun R =>
          ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
            branchMass R) =
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          Probability.avg branchMass :=
    Probability.avg_mul_left _ _
  calc
    spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) * physicalMass ≤
      spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          Probability.avg branchMass :=
      mul_le_mul_of_nonneg_left hmassAvg
        (mul_nonneg spielmanRobustFactor_nonneg hcoefNonneg)
    _ = spielmanRobustFactor bundleBits * Probability.avg (fun R =>
        ((proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
          branchMass R) := by
      rw [hAvgCoef]
      ring
    _ ≤ spielmanRobustFactor bundleBits * Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (branchMass R / (proofCard : ℝ))) :=
      mul_le_mul_of_nonneg_left havgPoint spielmanRobustFactor_nonneg
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier Vsym hK hProofLen hInput hProof)
          hA () z R) := htransport
    _ = _ := by
      rfl

end

end
end PCP.BGHSV04
