import PCP.BGHSV04.General.FullCarrier.Claim85Split

/-!
# Proof and input query counts of the repeated full query carrier

After factorial repetition (each query repeated `t` times) and weighting (input queries repeated
`inputRepeat` times, proof queries `proofRepeat` times), the general-dimensional verifier's view
splits into `weightedProofCarrier`, the queries to the proof, and `weightedInputCarrier`, the
queries to the input. This file counts both exactly; the counts enter the Claim 8.5 bound with a
seed-independent denominator.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 24000000 in
/-- After factorial repetition `t` and weighting, the proof queries number
`proofRepeat · t · (|bundledPhysicalGeneralQuerySlot F h| + |F|)` and the input queries number
`inputRepeat · t · |proximityInputSlotRep rep …|`. -/
theorem bundledPhysicalGeneral_weightedCarrier_cardsRep (rep : ℕ)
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
    (R : GeneralTestRandom F Y l n h pivot) :
    let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountRep rep F h)
      (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R))
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = proofRepeat * t *
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F)) ∧
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = inputRepeat * t *
          Nat.card (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint)) := by
  classical
  dsimp only
  let Vfull := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let V := symbolQueryLift Vfull hbits
  let I₀ := proximityInputSlot direction pivot R.1.lowLine inputPoint
  let I := proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint
  let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
  let N := Nat.card S
  let hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
    inputPoint R hinj
  let e : S ≃ Fin N :=
    bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj
  let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountRep rep F h) N
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let PI : Fin N → Prop := fun i => localInputTag (e.symm i)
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
  let : Finite {s : S // localInputTag s} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype {s : S // localInputTag s} := Fintype.ofFinite _
  have hRepeat' : N * t =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
    simpa [N, t] using hRepeat
  have hPcard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F := by
    exact localProofTag_reindexed_card e
  have hPIcard : (Finset.univ.filter PI).card = Nat.card I := by
    have hsubcard : Nat.card {s : S // localInputTag s} = Nat.card I := by
      simpa [S, bundledPhysicalGeneralFullQuerySlotRep, proximityQuerySlotRep, I] using
        (localInputTag_card
          (A := bundledPhysicalGeneralQuerySlot F h) (F := F) (I := I))
    calc
      (Finset.univ.filter PI).card =
          (Finset.univ.filter (fun s : S => localInputTag s)).card := by
        simpa [PI] using
          (card_filter_equivFin e (fun s : S => localInputTag s)).symm
      _ = Fintype.card {s : S // localInputTag s} :=
        (Fintype.card_subtype (fun s : S => localInputTag s)).symm
      _ = Nat.card {s : S // localInputTag s} := (Nat.card_eq_fintype_card).symm
      _ = Nat.card I := hsubcard
  let idx : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h)) →
      Fin N := fun q => (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
  let T : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h)) →
      MixedQueryTarget K (bundledProofLength F (n + 1)) :=
    fun q => symbolQueryTarget (Vfull.query () R q)
  have hV : ∀ q, V.query () R q = T q := fun _ => rfl
  have hPtag : ∀ q, mixedQueryTargetIsProof (T q) ↔ P (idx q) := by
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
        cases hqCase : q with
        | inl t =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hPItag : ∀ q, mixedQueryTargetIsInput (T q) ↔ PI (idx q) := by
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
        cases hqCase : q with
        | inl t =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
  have hProofCarrier := weightedProofCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V () R
    (fun q => P (idx q)) T hV hPtag
  have hInputCarrier := weightedInputCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V () R
    (fun q => PI (idx q)) T hV hPItag
  have hProofCarrierCard :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = proofRepeat * (Finset.univ.filter (fun q => P (idx q))).card := by
    rw [hProofCarrier]
    exact card_filter_proof_copies (fun q => P (idx q))
  have hInputCarrierCard :
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = inputRepeat * (Finset.univ.filter (fun q => PI (idx q))).card := by
    rw [hInputCarrier]
    exact card_filter_input_copies (fun q => PI (idx q))
  have hPRepeated : (Finset.univ.filter (fun q => P (idx q))).card =
      t * (Finset.univ.filter P).card := by
    simpa [idx] using card_filter_cast_repeated hRepeat' P
  have hPIRepeated : (Finset.univ.filter (fun q => PI (idx q))).card =
      t * (Finset.univ.filter PI).card := by
    simpa [idx] using card_filter_cast_repeated hRepeat' PI
  constructor
  · change (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V () R).card = _
    rw [hProofCarrierCard, hPRepeated, hPcard]
    simp only [t, N, S, Nat.mul_assoc]
  · change (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V () R).card = _
    rw [hInputCarrierCard, hPIRepeated, hPIcard]
    simp only [t, N, S, I, Nat.mul_assoc]

end

end
end PCP.BGHSV04
