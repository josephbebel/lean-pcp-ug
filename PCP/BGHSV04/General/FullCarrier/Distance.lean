import PCP.BGHSV04.General.FullCarrier.Basic

/-!
# Distance under factorial repetition of the full query carrier

The full query carrier at general ambient dimension (the index set of one local view: the
algebraic-test queries, the Proximity line and `rep` input queries) depends on the random line,
so it is padded to the fixed arity `factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep
rep F h)` by repeating every query equally often. This file proves that the padded accepting code
has the same relative distance from a proof's view as the unpadded accepting code
`bundledPhysicalGeneralFullAcceptingCodeRep`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 12000000 in
/-- If the full accepting code at seed `R` is nonempty, the distance of a proof's padded view to
the padded accepting code equals the distance of its unpadded view to
`bundledPhysicalGeneralFullAcceptingCodeRep`. -/
theorem bundledPhysicalGeneralFullRepeatedAccepts_distanceToAccept_eqRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (proof : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits))
    (R : GeneralTestRandom F Y l n h pivot)
    [Fintype (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)]
    [DecidableEq (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)]
    (haccepted : ∃ localView :
      bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
        Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView) :
    distanceToCode
        {view : Fin (factorialQueryCount
          (bundledPhysicalGeneralFullQueryCountRep rep F h)) → Fin (2 ^ bundleBits) |
          ∃ localView :
              bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
                Fin (2 ^ bundleBits),
            bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
              assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ R localView ∧
            ∀ q, view q = bundledPhysicalGeneralFullRepeatedViewRep rep direction pivot
              inputPoint R hinj
              (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint
                R hinj) localView q}
        (fun q => proof (bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes
          inputPoint R hinj
          (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R
            hinj) q)) =
      distanceToCode
        (bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits shiftHeight
          assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
          edgeNudge edgeRule₀ edgeRule₁ R)
        (fun q => proof
          (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R q)) := by
  classical
  let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
  let N := Nat.card S
  let M := bundledPhysicalGeneralFullQueryCountRep rep F h
  let t := factorialQueryRepeat M N
  let Q := factorialQueryCount M
  let e : S ≃ Fin N :=
    bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  let C : Set (S → Fin (2 ^ bundleBits)) :=
    bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ R
  let baseView : S → Fin (2 ^ bundleBits) := fun q =>
    proof (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R q)
  let Cfin : Set (Fin N → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ R (fun q => view (e q))}
  have hC : C.Nonempty := by
    rcases haccepted with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hCfin : Cfin.Nonempty := by
    rcases hC with ⟨view, hview⟩
    change bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ R view at hview
    refine ⟨MProduct.reindexWord e view, ?_⟩
    simpa [C, Cfin, MProduct.reindexWord] using hview
  have hpre :
      {view : S → Fin (2 ^ bundleBits) | MProduct.reindexWord e view ∈ Cfin} = C := by
    have heq (view : S → Fin (2 ^ bundleBits)) :
        (fun q => MProduct.reindexWord e view (e q)) = view := by
      funext q
      simp [MProduct.reindexWord]
    ext view
    constructor
    · intro hv
      change bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R
        (fun q => MProduct.reindexWord e view (e q)) at hv
      rw [heq] at hv
      exact hv
    · intro hv
      change bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R view at hv
      change bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R
        (fun q => MProduct.reindexWord e view (e q))
      rw [heq]
      exact hv
  have hbase : distanceToCode C baseView =
      distanceToCode Cfin (MProduct.reindexWord e baseView) := by
    have h := MProduct.distanceToCode_reindex_eq e Cfin hCfin baseView
    rw [hpre] at h
    exact h
  have hN : 0 < N := by
    change 0 < Nat.card (bundledPhysicalGeneralQuerySlot F h ⊕
      proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint)
    rw [Nat.card_sum]
    have hphysical : 0 < Nat.card (bundledPhysicalGeneralQuerySlot F h) := by
      simp only [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    omega
  have hspec : N * t = Q :=
    bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj
  have hQ : 0 < Q := by
    dsimp [Q, factorialQueryCount]
    exact Nat.factorial_pos _
  have ht : 0 < t := by
    have hprod : 0 < N * t := by rw [hspec]; exact hQ
    exact Nat.pos_of_mul_pos_left hprod
  let repeatedCode : Set (Fin Q → Fin (2 ^ bundleBits)) :=
    {view | ∃ c ∈ Cfin, view = fun q => repeatQueryWord (t := t) c
      (Fin.cast hspec.symm q)}
  have hcode :
      {view : Fin Q → Fin (2 ^ bundleBits) |
          ∃ localView : S → Fin (2 ^ bundleBits),
            bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
              assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ R localView ∧
            ∀ q, view q = bundledPhysicalGeneralFullRepeatedViewRep rep direction pivot
              inputPoint R hinj hspec localView q} = repeatedCode := by
    ext view
    constructor
    · rintro ⟨localView, hlocal, hview⟩
      refine ⟨MProduct.reindexWord e localView, ?_, ?_⟩
      · simpa [Cfin, MProduct.reindexWord] using hlocal
      · funext q
        rw [hview]
        simp [bundledPhysicalGeneralFullRepeatedViewRep, repeatQueryWord,
          MProduct.reindexWord, e]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(fun q => c (e q)), ?_, ?_⟩
      · exact hc
      · intro q
        simp [bundledPhysicalGeneralFullRepeatedViewRep, repeatQueryWord, e]
  have hview :
      (fun q => proof (bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes
          inputPoint R hinj hspec q)) =
        (fun q => repeatQueryWord (t := t) (MProduct.reindexWord e baseView)
          (Fin.cast hspec.symm q)) := by
    funext q
    simp [bundledPhysicalGeneralFullRepeatedPositionRep, repeatQueryWord, baseView,
      MProduct.reindexWord, e]
  rw [hcode, hview]
  calc
    distanceToCode repeatedCode
        (fun q => repeatQueryWord (t := t) (MProduct.reindexWord e baseView)
          (Fin.cast hspec.symm q)) =
        distanceToCode Cfin (MProduct.reindexWord e baseView) := by
      exact repeatedQueryCode_cast_distanceToCode hN ht hspec Cfin
        (MProduct.reindexWord e baseView)
    _ = distanceToCode C baseView := hbase.symm

end

end
end PCP.BGHSV04
