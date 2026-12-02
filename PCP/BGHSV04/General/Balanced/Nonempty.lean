import PCP.BGHSV04.General.Balanced.Carrier
import PCP.BGHSV04.General.FullCarrier.Binary
import PCP.BGHSV04.Bundle.PCPP.Weighted

/-!
# Nonempty local accepting sets for the balanced general-`m` verifier

The query-reduction step of Lemma 2.11 (`goldreichPoweredWalkHitterRepeat_of_parameters_le`) has a
hypothesis `hlocal`: at every random string the verifier's set of accepted local views is
nonempty.  For `m = 1` this is `bundledPhysicalAlgebraicVerifier_acceptLocal_nonempty`, lifted to
the binary verifier inside `exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier`.  This file
proves the corresponding statement for the balanced verifier of
`PCP.BGHSV04.General.Balanced.Carrier`, as used in `exists_generalMainConstructExpectedRobust`.

The steps above the slot level do not depend on `m`:

* `symbolQueryLift_exactWeightedAcceptingBaseCandidates_nonempty_of_local` lifts an accepted
  *symbol* view whose input positions carry the zero symbol to a compatible mixed candidate;
* `binaryAcceptLocal_nonempty_of_mixed_nonempty` passes through the binary error-correcting code;
* `PCPPVerifier.ofPointwise_acceptLocal` is `Iff.rfl`, so gluing the circuit-indexed family
  preserves nonemptiness.

What depends on the verifier is the accepted local view itself: the balanced verifier reads the
slots through `bundledPhysicalGeneralFullBalancedSlotRep` instead of
`bundledPhysicalGeneralFullFactorialSlotRep`.  Both verifiers are slot pullbacks of the same slots,
so the witness is the accepted slot view built in
`bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty`, read through the other slot map.  No
surjectivity is needed, only that the accepting predicate has the form
`∃ localView, Accepts localView ∧ view = localView ∘ slot`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### The two `m`-independent steps

These are the weighted and binary layers of `hlocal`; neither mentions the general-`m` slots. -/

/-- A compatible accepting *base* candidate lifts to a compatible accepting *weighted* one. -/
theorem exactWeightedMixed_acceptLocal_nonempty_of_base
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty) :
    Set.Nonempty {w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
        MixedQueryAnswer a |
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).acceptLocal x R w ∧
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).queryCompatible x R w} := by
  classical
  obtain ⟨c, hc⟩ := hC
  simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
    true_and] at hc
  refine ⟨exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R c, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [exactWeightedBaseView_lift_eq V hInput hProof x R c]
      exact hc.1
    · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hc.2
    · exact exactWeightedActiveAgreement_lift V hInput hProof x R c
  · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hc.2

/-- `hlocal` for the exact-weighted binary verifier, from a compatible accepted base candidate:
at `x` and `R`, `exactWeightedBinaryQueryVerifier` has a nonempty set of accepted local views.

`exactWeightedBinaryQueryVerifier` is `binaryProofQueryVerifier` of the weighted mixed verifier, so
`binaryAcceptLocal_nonempty_of_mixed_nonempty` applies. -/
theorem exactWeightedBinaryQueryVerifier_acceptLocal_nonempty
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X) (R : Rand)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty) :
    Set.Nonempty {w : Fin (binaryQueryCount a
        (weightedQueryCount queryCount inputRepeat proofRepeat)) → Fin (2 ^ 1) |
      (exactWeightedBinaryQueryVerifier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V hK hProofLen hInput hProof hA).acceptLocal x R w} :=
  binaryAcceptLocal_nonempty_of_mixed_nonempty _ hA x R
    (exactWeightedMixed_acceptLocal_nonempty_of_base V hK hProofLen hInput hProof x R hC)

/-- An accepted local view of `bundledPhysicalGeneralFullAcceptsRep` (line queries and Proximity
queries) in which every input slot carries the zero symbol, as the weighted lift requires.

This is the witness used in `bundledPhysicalGeneralFullAcceptingCodeRep_nonempty`, stated
separately so that it can be read through a different slot map. -/
theorem exists_bundledPhysicalGeneralFullAcceptsRep_zeroInput (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l n h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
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
    ∃ localView : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
        Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView ∧
      ∀ i, localView (Sum.inr (Sum.inr i)) = boolSymbol hbits false := by
  classical
  obtain ⟨physicalView, hphysical⟩ :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  let proximityView :
      proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint →
        Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  have hproximity :
      bundledPhysicalGeneralProximityAcceptsRep rep basis hh4 hl inputPoint hbits degreeBound
        direction pivot R.1.lowLine proximityView := by
    refine ⟨0, by simp, ?_, ?_⟩
    · intro x
      exact ⟨fun _ => (0 : F), fieldSymbolDecode_encode hcard _, by simp⟩
    · intro j i x _
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [proximityView, binarySymbolEncode]
  exact ⟨Sum.elim physicalView proximityView, ⟨hphysical, hproximity⟩, fun _ => rfl⟩

/-- **The balanced verifier has a compatible accepted mixed view.**

The balanced analogue of `bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty`: at the random
string `R`, the set `exactWeightedAcceptingBaseCandidates` of the balanced symbol verifier, which
`binaryAcceptLocal_nonempty_of_mixed_nonempty` takes as input, is nonempty. -/
theorem bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonempty (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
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
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (R : GeneralTestRandom F Y l n h pivot) :
    (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R).Nonempty := by
  classical
  obtain ⟨localView, hlocal, hzero⟩ :=
    exists_bundledPhysicalGeneralFullAcceptsRep_zeroInput rep basis hh4 hl inputPoint hcard hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ R
  refine symbolQueryLift_exactWeightedAcceptingBaseCandidates_nonempty_of_local _ hbits () R
    (bundledPhysicalGeneralFullBalancedViewRep rep L direction pivot inputPoint R hinj localView)
    ⟨localView, hlocal, fun _ => rfl⟩ ?_
  intro q k hq
  set s := bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj q
    with hs
  have hpos : (bundledPhysicalGeneralFullBalancedQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).query () R q =
      bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R s := rfl
  rw [hpos] at hq
  match hcase : s with
  | Sum.inl p =>
      simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget] at hq
  | Sum.inr (Sum.inl t) =>
      simp [bundledPhysicalGeneralFullQueryPositionRep, symbolQueryTarget] at hq
  | Sum.inr (Sum.inr i) =>
      show localView s = _
      rw [hcase]
      exact hzero i

end

end
end PCP.BGHSV04
