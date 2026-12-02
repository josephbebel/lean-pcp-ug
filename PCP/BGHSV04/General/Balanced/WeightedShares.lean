import PCP.BGHSV04.General.Balanced.Carrier
import PCP.BGHSV04.Common.WeightedProjection
import PCP.BGHSV04.Verifier.BalancedCounts

/-!
# Exact input and proof counts for the balanced physical verifier

The `t` complete copies of the local carrier are counted separately from
the remainder. The extra reads inherit the category of the first slot in
the verifier's enumeration.
-/

namespace PCP.BGHSV04

open PCP.MRLowDegree PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section
open scoped Classical

theorem bundledPhysicalGeneralFullQueryPositionRep_tags (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F) (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (q : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) :
    let target := symbolQueryTarget
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R q)
    (mixedQueryTargetIsProof target ↔ localProofTag q) ∧
      (mixedQueryTargetIsInput target ↔ localInputTag q) := by
  rcases q with q | (t | i) <;>
    simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget,
      mixedQueryTargetIsProof, mixedQueryTargetIsInput, localProofTag, localInputTag]

/-- After balanced repetition and query weighting, the remainder contributes
to exactly the category of slot zero. -/
theorem bundledPhysicalGeneralBalanced_weightedCarrier_cardsRep (rep L : ℕ)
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
    let V := bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let M := bundledPhysicalGeneralFullQueryCountRep rep F h
    let N := Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)
    let t := balancedQueryRepeat M L N
    let s := balancedQueryRemainder M L N
    let hN := bundledPhysicalGeneralFullQuerySlot_card_posRep rep direction pivot inputPoint R hinj
    let e := bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj
    let firstSlot := e.symm ⟨0, hN⟩
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = proofRepeat *
          (t * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) +
            if localProofTag firstSlot then s else 0)) ∧
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = inputRepeat *
          (t * Nat.card (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint) +
            if localInputTag firstSlot then s else 0)) := by
  intro V M N t s hN e firstSlot
  let I₀ := proximityInputSlot direction pivot R.1.lowLine inputPoint
  let I := proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint
  let : Finite I₀ := proximityInputSlot_finite direction pivot R.1.lowLine inputPoint
  let : Fintype I₀ := Fintype.ofFinite _
  let : Fintype I := by unfold I proximityInputSlotRep; infer_instance
  let P (i : Fin N) := localProofTag (e.symm i)
  let PI (i : Fin N) := localInputTag (e.symm i)
  let idx := balancedQueryCountSlot M L hN
  let T (q : Fin (balancedQueryCount M L)) :=
    symbolQueryTarget
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
        (e.symm (idx q)))
  have hV (q : Fin (balancedQueryCount M L)) : V.query () R q = T q := rfl
  have htag (q : Fin (balancedQueryCount M L)) :
      (mixedQueryTargetIsProof (T q) ↔ P (idx q)) ∧
        (mixedQueryTargetIsInput (T q) ↔ PI (idx q)) :=
    bundledPhysicalGeneralFullQueryPositionRep_tags rep direction pivot nodes inputPoint R _
  have hP : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F :=
    localProofTag_reindexed_card (I := I) e
  have hPI : (Finset.univ.filter PI).card = Nat.card I := by
    let eI : {q : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R //
        localInputTag q} ≃ {i : Fin N // PI i} :=
      { toFun := fun q => ⟨e q, by simpa [PI] using q.property⟩
        invFun := fun i => ⟨e.symm i, i.property⟩
        left_inv := fun q => Subtype.ext (e.symm_apply_apply q)
        right_inv := fun i => Subtype.ext (e.apply_symm_apply i) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eI.symm]
    exact localInputTag_card (A := bundledPhysicalGeneralQuerySlot F h) (F := F) (I := I)
  have hp := weightedProofCarrier_eq_filter_of_queryTag (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) V () R (fun q => P (idx q)) T hV (fun q => (htag q).1)
  have hi := weightedInputCarrier_eq_filter_of_queryTag (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) V () R (fun q => PI (idx q)) T hV (fun q => (htag q).2)
  have hpp := card_filter_proof_copies (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (fun q => P (idx q))
  have hip := card_filter_input_copies (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (fun q => PI (idx q))
  have hpc := card_filter_balancedQueryCountSlot M L hN P
  have hic := card_filter_balancedQueryCountSlot M L hN PI
  rw [hP] at hpc
  rw [hPI] at hic
  constructor
  · exact (congrArg Finset.card hp).trans (hpp.trans (congrArg (proofRepeat * ·) hpc))
  · exact (congrArg Finset.card hi).trans (hip.trans (congrArg (inputRepeat * ·) hic))

end
end PCP.BGHSV04
