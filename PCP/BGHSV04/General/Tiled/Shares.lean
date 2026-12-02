import PCP.BGHSV04.General.Tiled.Claim85Weighted

/-!
# Exact proof and input shares of the tiled verifier

The fixed-width analogue of `bundledPhysicalGeneral_weightedCarrier_cardsRep`, with the same proof.
After factorial repetition the weighted input positions number `inputRepeat · t · w` on every
canonical line, whereas for the repeated verifier they number `inputRepeat · t · rep · |I₀(R)|`,
where `|I₀(R)|` is the size of the sampled line's input slot.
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
/-- **Exact proof and input position counts of the tiled verifier after factorial
repetition.**  On every random string `R`, the weighted proof positions number
`proofRepeat · t · (|bundledPhysicalGeneralQuerySlot F h| + |F|)` and the weighted input positions
number `inputRepeat · t · w`, where `t` is the factorial repetition factor. Neither count depends
on `R`. -/
theorem bundledPhysicalGeneral_weightedCarrier_cardsTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountTiled w F h)
      (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h))
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = proofRepeat * t *
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F)) ∧
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = inputRepeat * t * w) := by
  classical
  dsimp only
  let Vfull := bundledPhysicalGeneralFullQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let V := symbolQueryLift Vfull hbits
  let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
  let N := Nat.card S
  let hRepeat := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  let e : S ≃ Fin N := bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h
  let t := factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountTiled w F h) N
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let PI : Fin N → Prop := fun i => localInputTag (e.symm i)
  let : DecidablePred P := fun _ => Classical.propDecidable _
  let : DecidablePred PI := fun _ => Classical.propDecidable _
  let : DecidablePred (fun s : S => localInputTag s) := fun _ => Classical.propDecidable _
  have hRepeat' : N * t = factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) :=
    hRepeat
  have hPcard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F :=
    localProofTag_reindexed_card e
  have hPIcard : (Finset.univ.filter PI).card = w := by
    have hsubcard : Nat.card {s : S // localInputTag s} = w := by
      have := localInputTag_card (A := bundledPhysicalGeneralQuerySlot F h) (F := F)
        (I := proximityInputSlotTiled w)
      simpa [S, bundledPhysicalGeneralFullQuerySlotTiled, proximityQuerySlotTiled,
        proximityInputSlotTiled] using this
    calc
      (Finset.univ.filter PI).card =
          (Finset.univ.filter (fun s : S => localInputTag s)).card := by
        simpa [PI] using (card_filter_equivFin e (fun s : S => localInputTag s)).symm
      _ = Fintype.card {s : S // localInputTag s} :=
        (Fintype.card_subtype (fun s : S => localInputTag s)).symm
      _ = Nat.card {s : S // localInputTag s} := (Nat.card_eq_fintype_card).symm
      _ = w := hsubcard
  let idx : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h)) → Fin N :=
    fun q => (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
  let T : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h)) →
      MixedQueryTarget K (bundledProofLength F (n + 1)) :=
    fun q => symbolQueryTarget (Vfull.query () R q)
  have hV : ∀ q, V.query () R q = T q := fun _ => rfl
  have hPtag : ∀ q, mixedQueryTargetIsProof (T q) ↔ P (idx q) := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () R q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hqCase : q with
        | inl t =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hPItag : ∀ q, mixedQueryTargetIsInput (T q) ↔ PI (idx q) := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsInput (symbolQueryTarget (Vfull.query () R q)) ↔
      localInputTag qLocal
    have hq : Vfull.query () R q =
        bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
          qLocal := rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
          mixedQueryTargetIsInput, localInputTag]
    | inr q =>
        cases hqCase : q with
        | inl t =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget,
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
    simp only [t, N, S, Nat.mul_assoc]

end

end
end PCP.BGHSV04
