import PCP.BGHSV04.General.FullCarrier.Binary
import PCP.BGHSV04.Bundle.PCPP.WeightedRep
import PCP.BGHSV04.Binary.DummyFreeShare

/-!
# The Claim 8.5 split for the full general-`m` verifier

Part of the general-`m` soundness analysis of the Main Construct of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. This file
proves the local category split of Claim 8.5 on a good line
(`bundledPhysicalGeneral_goodLine_weightedCategorySplitRep`) for the general-`m` symbol-query
verifier, whose local view repeats every query of the full verifier the same number of times so
that all views have the same arity. The input queries remain those on the sampled canonical line.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open Classical

noncomputable section

set_option maxHeartbeats 24000000 in
/-- **The Claim 8.5 split on a good line.** Suppose the Claim 8.5 repair event holds with
tolerance `τ` on the canonical line of the random string `R`, and that line contains at least one
input point. Then every accepting candidate `c` of the symbol-query verifier differs from the
decoded local view either on the repeated input queries, by relative distance at least `τ`, or on
the proof queries, by relative distance at least `|F|/(|Q| + |F|) · 1/2` with
`Q = bundledPhysicalGeneralQuerySlot F h`. -/
theorem bundledPhysicalGeneral_goodLine_weightedCategorySplitRep (rep : ℕ) (hrep : 0 < rep)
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
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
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
    (R : GeneralTestRandom F Y l n h pivot)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (hcorrected : ∀ i : proximityInputSlot direction pivot R.1.lowLine inputPoint,
      ∀ t : F,
        inputPoint i.1 = canonicalLinePoint direction pivot R.1.lowLine t →
          correctedWord i.1 =
            if zmodTwoToBool (basis.repr (p₀.eval t) ⟨2, by omega⟩)
            then 1 else 0)
    {τ : ℝ}
    (hrepair : claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot R.1.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound τ R.1.lowLine)
    (c : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h)) → MixedQueryAnswer bundleBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint)) :
    let MV := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    (τ ≤ weightedInputRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat)
        MV () R (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) *
            (1 / 2 : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          MV () R (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c) := by
  classical
  dsimp only
  let Vfull := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let MV := symbolQueryLift Vfull hbits
  let I₀ := proximityInputSlot direction pivot R.1.lowLine inputPoint
  let I := proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint
  let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
  let N := Nat.card S
  let hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
    inputPoint R hinj
  let e : S ≃ Fin N :=
    bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj
  let eQ : (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I)) ≃ Fin N := by
    simpa [S, bundledPhysicalGeneralFullQuerySlotRep, proximityQuerySlotRep, I] using e
  let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountRep rep F h) N
  let actualInput : Fin K → Fin 2 := fun i => eccBoolToFinTwo (binaryExtractInput z i)
  let word₀ : I₀ → Fin 2 := fun i => actualInput i.1
  let corrected₀ : I₀ → Fin 2 := fun i => correctedWord i.1
  let word : I → Fin 2 := fun i => word₀ i.2
  let corrected : I → Fin 2 := fun i => corrected₀ i.2
  let actual : F → F := fun s =>
    decodedAt (canonicalLinePoint direction pivot R.1.lowLine s) (assignmentSlot ⟨0, hl⟩)
  let ambient : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (eQ.symm i)
  let PI : Fin N → Prop := fun i => localInputTag (eQ.symm i)
  let : Finite I₀ := proximityInputSlot_finite direction pivot R.1.lowLine inputPoint
  let : Fintype I₀ := Fintype.ofFinite _
  let : Fintype I := by
    unfold I proximityInputSlotRep
    infer_instance
  let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  let : Finite S := by
    dsimp [S, bundledPhysicalGeneralFullQuerySlotRep]
    infer_instance
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I)) := by
    infer_instance
  have hI₀pos : 0 < Fintype.card I₀ := by
    simpa [I₀, Nat.card_eq_fintype_card] using hIpos
  have hIRepPos : 0 < Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    show 0 < Nat.card (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint)
    rw [proximityInputSlotRep_card]
    exact Nat.mul_pos hrep (by simpa [Nat.card_eq_fintype_card] using hI₀pos)
  have hRepeat' : N * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
    simpa [N, t] using hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
    exact Nat.factorial_pos _
  have ht : 0 < t := by
    have : 0 < N * t := by rw [hRepeat']; exact hQ
    exact Nat.pos_of_mul_pos_left this
  let T : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h)) →
      MixedQueryTarget K (bundledProofLength F (n + 1)) :=
    fun q => symbolQueryTarget (Vfull.query () R q)
  have hV : ∀ q, MV.query () R q = T q := fun _ => rfl
  have hPInput : ∀ q, mixedQueryTargetIsInput (T q) ↔
      PI (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsInput (symbolQueryTarget (Vfull.query () R q)) ↔
      localInputTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R qLocal :=
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsInput, localInputTag]
    | inr q =>
        cases hq' : q with
        | inl s =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
  have hPProof : ∀ q, mixedQueryTargetIsProof (T q) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () R q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R qLocal :=
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hq' : q with
        | inl s =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hUCompat : ∀ q, mixedAnswerCompatible (T q)
      (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) := by
    intro q
    exact symbolQueryLift_localView_compatible Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R q
  have hc' : MV.acceptLocal () R c ∧ MV.queryCompatible () R c := by
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible (T q) (c q) := by
    intro q
    exact hc'.1.1 q
  have hacc := hc'.1
  change (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () R q)) (c q)) ∧
    Vfull.acceptLocal () R (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  rcases hview.2 with ⟨p, hpdeg, hpfield, hpinput⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := congrFun (symbolQueryLift_localView_eq Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) R) q
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R qLocal :=
      rfl
    calc
      mixedSymbolAnswer hbits
          (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R q) =
          Vfull.localView () ambient R q := by simpa [ambient, MV] using hreadU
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
  let source : (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I)) →
      Fin (2 ^ bundleBits) := fun s => uLocal (eQ s)
  let candidate : (bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I)) →
      Fin (2 ^ bundleBits) := fun s => cLocal (eQ s)
  have hsourceField : ∀ s : F,
      ∃ bundle : bundledProofAlphabet F l (n + 1),
        fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
            (source (Sum.inr (Sum.inl s))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = actual s := by
    intro s
    have heq : source (Sum.inr (Sum.inl s)) =
        ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
          (Sum.inr (Sum.inl s))) := by
      change ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes
          inputPoint R (eQ.symm (eQ (Sum.inr (Sum.inl s))))) =
        ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes
          inputPoint R (Sum.inr (Sum.inl s)))
      rw [eQ.symm_apply_apply]
      rfl
    refine ⟨decodedAt (canonicalLinePoint direction pivot R.1.lowLine s), ?_, rfl⟩
    rw [heq]
    simpa [ambient, bundledPhysicalGeneralFullQueryPositionRep] using
      hdecodeAt (canonicalLinePoint direction pivot R.1.lowLine s)
  have hcandidateField : ∀ s : F,
      ∃ bundle : bundledProofAlphabet F l (n + 1),
        fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
            (candidate (Sum.inr (Sum.inl s))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = p.eval s := by
    intro s
    rcases hpfield s with ⟨bundle, hdecode, hvalue⟩
    have heq : candidate (Sum.inr (Sum.inl s)) = view (Sum.inr (Sum.inl s)) := by
      change view (eQ.symm (eQ (Sum.inr (Sum.inl s)))) = view (Sum.inr (Sum.inl s))
      rw [eQ.symm_apply_apply]
      rfl
    exact ⟨bundle, heq ▸ hdecode, hvalue⟩
  have hsourceInput : ∀ i : I,
      source (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits (word i) := by
    intro i
    have heq : source (Sum.inr (Sum.inr i)) =
        ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
          (Sum.inr (Sum.inr i))) := by
      change ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes
          inputPoint R (eQ.symm (eQ (Sum.inr (Sum.inr i))))) =
        ambient (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes
          inputPoint R (Sum.inr (Sum.inr i)))
      rw [eQ.symm_apply_apply]
      rfl
    rw [heq]
    simp [ambient, bundledPhysicalGeneralFullQueryPositionRep, word, word₀, actualInput,
      binarySymbolEncode, boolSymbol, eccBoolToFinTwo]
  have hcandidateInput : p = p₀ → ∀ i : I,
      candidate (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits (corrected i) := by
    intro hp0 i
    rcases hpinput i.1 i.2 (proximityInputWitness i.2) (Classical.choose_spec i.2.2) with
      ⟨b, hcoord, hviewInput⟩
    rw [hp0] at hcoord
    have hbbool := zmodTwoToBool_eq_of_structuredBasisCoordinateValue_eq_binaryFieldValue
      basis ⟨2, by omega⟩ (p₀.eval (proximityInputWitness i.2)) b hcoord
    have hcorrected' : corrected i =
        if zmodTwoToBool (basis.repr (p₀.eval (proximityInputWitness i.2)) ⟨2, by omega⟩)
          then 1 else 0 := by
      simpa [corrected, corrected₀] using hcorrected i.2 (proximityInputWitness i.2)
        (Classical.choose_spec i.2.2)
    have henc : binarySymbolEncode hbits b = binarySymbolEncode hbits (corrected i) := by
      rw [hcorrected', hbbool]
      fin_cases b <;> rfl
    have heq : candidate (Sum.inr (Sum.inr i)) = view (Sum.inr (Sum.inr i)) := by
      change view (eQ.symm (eQ (Sum.inr (Sum.inr i)))) = view (Sum.inr (Sum.inr i))
      rw [eQ.symm_apply_apply]
      rfl
    rw [heq]
    exact hviewInput.trans henc
  have hrepair' :
      (p = p₀ → τ ≤
        ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
          Fintype.card I) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤ relativeDistance actual (fun s : F => p.eval s)) := by
    have hline := hrepair p hpdeg
    constructor
    · intro hp0
      have hinput := hline.1 hp0
      have heq := relativeDistance_proximityInputSlot_eq_claim85InputRepairDistance
        R.1.lowLine hdir inputPoint hinj actualInput correctedWord
      have hrepeat := relativeDistance_repeat_eq rep hrep hI₀pos
        (fun i : I₀ => actualInput i.1) (fun i : I₀ => correctedWord i.1)
      calc
        τ ≤ claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
              (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (inputMismatchEvent inputPoint actualInput correctedWord)
              direction (s.1, s.2.1)) R.1.lowLine := by
          simpa [claim85LocalRepairEvent] using hinput
        _ = relativeDistance (fun i : I₀ => actualInput i.1)
            (fun i : I₀ => correctedWord i.1) := heq.symm
        _ = relativeDistance (fun i : I => word i) (fun i : I => corrected i) := by
          exact hrepeat.symm
        _ = ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
            Fintype.card I := by simp [relativeDistance, hammingDistance]
    · intro hpne
      simpa [actual] using hline.2 hpne
  let encode := binarySymbolEncode hbits
  have hencode : Function.Injective encode := by
    intro x y hxy
    exact Fin.castLE_injective hbits hxy
  have hsplitLocal := bundledPhysicalShort_localClaim85CategorySplitRep
    (m := n + 1)
    (F := F) (A := bundledPhysicalGeneralQuerySlot F h) (I := I) hl source candidate
    encode hencode actual p p₀ word corrected τ hsourceField hcandidateField hsourceInput
    hcandidateInput hIRepPos hrepair'
  have hInputNum :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I) =>
        localInputTag s ∧ source s ≠ candidate s)).card =
      (Finset.univ.filter (fun i : Fin N =>
        localInputTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [source, candidate, Equiv.apply_symm_apply] using
      (card_filter_equivFin eQ (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I) =>
        localInputTag s ∧ uLocal (eQ s) ≠ cLocal (eQ s)))
  have hInputDen :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I) =>
        localInputTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localInputTag (eQ.symm i))).card :=
    card_filter_equivFin eQ _
  have hProofNum :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I) =>
        localProofTag s ∧ source s ≠ candidate s)).card =
      (Finset.univ.filter (fun i : Fin N =>
        localProofTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [source, candidate, Equiv.apply_symm_apply] using
      (card_filter_equivFin eQ (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I) =>
        localProofTag s ∧ uLocal (eQ s) ≠ cLocal (eQ s)))
  have hProofDen :
      (Finset.univ.filter (fun s : bundledPhysicalGeneralQuerySlot F h ⊕ (F ⊕ I) =>
        localProofTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localProofTag (eQ.symm i))).card :=
    card_filter_equivFin eQ _
  have hcat :
      (τ ≤ ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (eQ.symm i))).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) *
            (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (eQ.symm i))).card) := by
    simpa only [hInputNum, hInputDen, hProofNum, hProofDen] using hsplitLocal
  have hInputPcard : 0 < (Finset.univ.filter PI).card := by
    let i : I := Classical.choice ((Nat.card_pos_iff.mp
      (by rw [Nat.card_eq_fintype_card]; exact hIRepPos)).1)
    refine Finset.card_pos.mpr ⟨eQ (Sum.inr (Sum.inr i)), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change localInputTag (eQ.symm (eQ (Sum.inr (Sum.inr i))))
    rw [eQ.symm_apply_apply]
    simp [localInputTag]
  have hProofPcard : 0 < (Finset.univ.filter P).card := by
    refine Finset.card_pos.mpr ⟨eQ (Sum.inl (Sum.inl 0)), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change localProofTag (eQ.symm (eQ (Sum.inl (Sum.inl 0))))
    rw [eQ.symm_apply_apply]
    simp [localProofTag]
  have hweighted := bundledPhysicalShort_weightedClaim85CategorySplitRep
    (F := F) (A := bundledPhysicalGeneralQuerySlot F h) (I := I)
    (X := Unit) (Rand := GeneralTestRandom F Y l n h pivot)
    (K := K) (proofLen := bundledProofLength F (n + 1)) (bundleBits := bundleBits)
    (queryCount := factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) (N := N) (t := t)
    MV () R eQ T hRepeat' hV hPInput hPProof ht hInput hProof hbits
    (MV.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c
    uLocal cLocal hUCompat hCCompat hUDecode hCDecode hInputPcard hProofPcard hcat
  simpa [MV, bundledPhysicalGeneralSymbolQueryVerifierRep] using hweighted

end

end
end PCP.BGHSV04
