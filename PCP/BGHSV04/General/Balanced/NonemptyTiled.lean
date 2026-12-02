import PCP.BGHSV04.General.Balanced.CarrierTiled
import PCP.BGHSV04.General.Tiled.Binary
import PCP.BGHSV04.General.Balanced.Nonempty

/-!
# A compatible accepted view for the fixed-width balanced verifier

The analogue of `PCP.BGHSV04.General.Balanced.Nonempty` for the fixed-width slot type
`bundledPhysicalGeneralFullQuerySlotTiled`.  The `m`-independent steps
`exactWeightedMixed_acceptLocal_nonempty_of_base` and
`exactWeightedBinaryQueryVerifier_acceptLocal_nonempty` apply unchanged.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section


/-- An accepted local view of `bundledPhysicalGeneralFullAcceptsTiled` in which every input slot
carries the zero symbol, as the weighted lift requires.

It is an accepted view of the line queries (`bundledPhysicalGeneralBinaryAcceptingCode_nonempty`)
extended by the all-zero view of the Proximity queries. -/
theorem exists_bundledPhysicalGeneralFullAcceptsTiled_zeroInput (w : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    ∃ localView : bundledPhysicalGeneralFullQuerySlotTiled w F h →
        Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView ∧
      ∀ i, localView (Sum.inr (Sum.inr i)) = boolSymbol hbits false := by
  classical
  obtain ⟨physicalView, hphysical⟩ :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  let proximityView :
      proximityQuerySlotTiled w F →
        Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  have hproximity :
      bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits degreeBound
        direction pivot R.1.lowLine proximityView := by
    refine ⟨0, by simp, ?_, ?_⟩
    · intro x
      exact ⟨fun _ => (0 : F), fieldSymbolDecode_encode hcard _, by simp⟩
    · intro i x _
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [proximityView, binarySymbolEncode]
  exact ⟨Sum.elim physicalView proximityView, ⟨hphysical, hproximity⟩, fun _ => rfl⟩

/-- **The fixed-width balanced verifier has a compatible accepted mixed view.**

The fixed-width balanced analogue of `bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty`: at
the random string `R`, the set `exactWeightedAcceptingBaseCandidates` of the balanced symbol
verifier, which `binaryAcceptLocal_nonempty_of_mixed_nonempty` takes as input, is nonempty. -/
theorem bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonemptyTiled (w L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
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
    (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R).Nonempty := by
  classical
  obtain ⟨localView, hlocal, hzero⟩ :=
    exists_bundledPhysicalGeneralFullAcceptsTiled_zeroInput w basis hh4 hl hK inputPoint hcard
      hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ R
  refine symbolQueryLift_exactWeightedAcceptingBaseCandidates_nonempty_of_local _ hbits () R
    (bundledPhysicalGeneralFullBalancedViewTiled w L localView)
    ⟨localView, hlocal, fun _ => rfl⟩ ?_
  intro q k hq
  set s := bundledPhysicalGeneralFullBalancedSlotTiled w L F h q
    with hs
  have hpos : (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).query () R q =
      bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R s := rfl
  rw [hpos] at hq
  match hcase : s with
  | Sum.inl p =>
      simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget] at hq
  | Sum.inr (Sum.inl t) =>
      simp [bundledPhysicalGeneralFullQueryPositionTiled, symbolQueryTarget] at hq
  | Sum.inr (Sum.inr i) =>
      show localView s = _
      rw [hcase]
      exact hzero i

end

end
end PCP.BGHSV04
