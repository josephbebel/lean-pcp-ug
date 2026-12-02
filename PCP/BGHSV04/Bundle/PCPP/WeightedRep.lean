import PCP.BGHSV04.Bundle.PCPP.Weighted
import PCP.BGHSV04.Bundle.Physical.FullCarrierRep
import PCP.BGHSV04.Bundle.PCPP.RepInputShare
import PCP.BGHSV04.Binary.ExactWeightedDistance
import PCP.BGHSV04.Common.WeightedProjection
import PCP.BGHSV04.Common.FixedCategoryProjection
import PCP.BGHSV04.Common.ExactWeightedAggregate

/-!
# The weighted binary verifier with independently repeated input queries

This file repeats the development of `PCP.BGHSV04.Bundle.PCPP.Weighted` for the carrier of
`PCP.BGHSV04.Bundle.Physical.FullCarrierRep`, in which the proximity input queries are repeated
`rep` times independently of the proof queries (Remark 7.3 of "Robust PCPs of Proximity",
BGHSV04). Without this repetition the robustness threshold is too weak to reach Theorem 3.1 of
the paper (`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness`); with it the
input share `rep·K / (Aalg + |F| + rep·K)` of the local view tends to `1` as `rep → ∞`.

As in `PCP.BGHSV04.Bundle.PCPP.Weighted`, the alphabet reduction of Section 8.3 is applied to the
bundled physical verifier on the full carrier. The implicit input is Boolean, each proof
position holds one whole `bundleBits`-bit bundle symbol, and the binary verifier repeats input
and proof query occurrences separately before attaching a Spielman-code block to each position.
The valid proofs of the final verifier `bundledPhysicalShortWeightedBinaryQueryVerifierRep` are
exactly the canonical augmented oracles `binaryAugmentedOracle y π`.

## Main results

* `bundledPhysicalShortWeightedRobustThresholdRep`,
  `bundledPhysicalShortWeightedRobustThresholdValidRep`: the six-way and five-way robustness
  thresholds.
* `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWayRep`: if every pair of decoded
  tables satisfies the case split `bundledPhysicalShortSixWayCaseRep`, the expected binary
  distance to acceptance is at least the six-way threshold.
* `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_fiveWayRep`: the same bound with the
  five-way threshold when the bundle alphabet has exactly `2 ^ bundleBits` elements.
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

/-- The bundled physical verifier with `rep`-fold repeated input queries, with Boolean input and
bundle-bit proof symbols: the symbol-valued verifier `bundledPhysicalShortQueryVerifierRep` lifted
to mixed answers by `symbolQueryLift`. -/
noncomputable def bundledPhysicalShortSymbolQueryVerifierRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    MixedQueryPCPVerifier Unit K (bundledProofLength F 1) bundleBits
      (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h))
      (AlgebraicTestRandom F Y l 0 h pivot) :=
  symbolQueryLift
    (bundledPhysicalShortQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) hbits

theorem bundledPhysicalShortSymbolQueryVerifier_decodedLocalView_eqRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h))) :
    mixedSymbolAnswer hbits
        ((bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
          () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
      (bundledPhysicalShortQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
        ()
        (Fin.append
          (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i))) r q := by
  let V := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes direction
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  change mixedSymbolAnswer hbits
      ((symbolQueryLift V hbits).localView () (binaryExtractInput z)
        (binaryDecodedProofNearest z) r q) =
    V.localView ()
      (Fin.append
        (fun i => boolSymbol hbits (binaryExtractInput z i))
        (fun i => Fin.ofBits (binaryDecodedProofNearest z i))) r q
  exact congrFun (symbolQueryLift_localView_eq V hbits () (binaryExtractInput z)
    (binaryDecodedProofNearest z) r) q

set_option maxHeartbeats 12000000 in
theorem bundledPhysicalShort_weightedProofRelativeDistance_ge_of_fieldDistanceRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (c : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      MixedQueryAnswer bundleBits)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) () r)
    (decoded : bundledPhysicalAlgebraicQuerySlot F h → bundledProofAlphabet F l 1)
    (fieldMass : ℝ)
    (hfieldMass : fieldMass ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          decoded)
    (hdecode : ∀ q : bundledPhysicalAlgebraicQuerySlot F h,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        ((Fin.append
          (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (Sum.inl q))) =
        some (decoded q)) :
    fieldMass ≤
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          () r
          ((bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
            () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c := by
  classical
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let N := Nat.card S
  let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  let e := bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
  let ambient : Fin (K + bundledProofLength F 1) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable _
  let t := factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N
  have hRepeat' : N * t = factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    simpa [N, t] using hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * t := by
    rw [hRepeat']
    exact hQ
  have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
  have hP : ∀ q, mixedQueryTargetIsProof
      (symbolQueryTarget (Vfull.query () r q)) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () r q)) ↔
      localProofTag qLocal
    have hq :
        Vfull.query () r q =
          bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hq' : q with
        | inl t =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hV : ∀ q, Vsym.query () r q =
      symbolQueryTarget (Vfull.query () r q) := by
    intro q
    rfl
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () r q))
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) := by
    intro q
    exact symbolQueryLift_localView_compatible Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) r q
  have hc' : Vsym.acceptLocal () r c ∧ Vsym.queryCompatible () r c := by
    change c ∈ exactWeightedAcceptingBaseCandidates Vsym () r at hc
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () r q)) (c q) := by
    intro q
    exact hc'.1.1 q
  have hacc := hc'.1
  change
    (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () r q)) (c q)) ∧
      Vfull.acceptLocal () r (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := bundledPhysicalShortSymbolQueryVerifier_decodedLocalView_eqRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z r q
    have hq :
        Vfull.query () r q =
          bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    calc
      mixedSymbolAnswer hbits
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
          Vfull.localView () ambient r q := hreadU
      _ = ambient (Vfull.query () r q) := rfl
      _ = ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal) := by rw [hq]
      _ = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [uLocal, baseView, qLocal, PCP.RobustLTC.MProduct.reindexWord, e]
  have hCDecode : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    calc
      mixedSymbolAnswer hbits (c q) =
          bundledPhysicalShortRepeatedViewRep (rep := rep) direction pivot assignmentPoint r hinj hRepeat
            view q := hread q
      _ = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [cLocal, PCP.RobustLTC.MProduct.reindexWord,
          bundledPhysicalShortRepeatedViewRep, e]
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
    (proofRepeat := proofRepeat) Vsym () r
    (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c
  have hWeighted : weighted =
      ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := by
    dsimp [weighted]
    exact weightedProofRelativeDistance_eq_local_repeated
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (V := Vsym) (x := ()) (R := r) (P := P)
      (T := fun q => symbolQueryTarget (Vfull.query () r q))
      hRepeat' hV hP ht hProof hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c
      uLocal cLocal hUCompat hCCompat hUDecode hCDecode hPcard
  let physWord : bundledPhysicalAlgebraicQuerySlot F h → Fin (2 ^ bundleBits) :=
    fun q => uLocal (e (Sum.inl q))
  let candidatePhysWord : bundledPhysicalAlgebraicQuerySlot F h → Fin (2 ^ bundleBits) :=
    fun q => cLocal (e (Sum.inl q))
  have hphysDecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (physWord q) = some (decoded q) := by
    intro q
    simpa [physWord, uLocal, baseView, PCP.RobustLTC.MProduct.reindexWord, e] using hdecode q
  have hcphys : candidatePhysWord ∈
      bundledPhysicalAlgebraicBinaryAcceptingCode pivot assignmentDegree constraintDegree
        nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r := by
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r candidatePhysWord
    have hviewPhys := hview.1
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r (fun q => view (Sum.inl q)) at hviewPhys
    simpa [candidatePhysWord, cLocal, PCP.RobustLTC.MProduct.reindexWord, e] using hviewPhys
  have hCphys :
      (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
        pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty :=
    ⟨candidatePhysWord, hcphys⟩
  have hfieldBinary := bundledPhysicalAlgebraicBinaryDistance_ge_fieldDistance_of_valid
    (n := 0) hcard pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
    physWord decoded hphysDecode hCphys
  have hbinaryLe : distanceToCode
      (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
        pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) physWord ≤
      relativeDistance physWord candidatePhysWord := by
    exact distanceToCode_le (C := bundledPhysicalAlgebraicBinaryAcceptingCode
      (bundleBits := bundleBits) pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r) (r := physWord) (c := candidatePhysWord) hcphys
  have hPfield : ∀ q : bundledPhysicalAlgebraicQuerySlot F h, P (e (Sum.inl q)) := by
    intro q
    simp [P, localProofTag]
  have htagCard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
      Finite.of_injective
        (proximityInputWitness (direction := direction) (pivot := pivot)
          (line := r.lowLine) (assignmentPoint := assignmentPoint))
        (proximityInputWitness_injective hinj)
    let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
      Fintype.ofFinite _
    let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
      unfold proximityInputSlotRep
      infer_instance
    exact localProofTag_reindexed_card e
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let : Finite (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Nonempty (bundledPhysicalAlgebraicQuerySlot F h) := by
    change Nonempty (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
    exact ⟨Sum.inl 0⟩
  have hfieldBinary' : distanceToCode
      (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree constraintDegree
        nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded ≤
      distanceToCode
        (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
          pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        (fun q => uLocal (e (Sum.inl q))) := by
    simpa [physWord] using hfieldBinary
  have hbinaryLe' : distanceToCode
      (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
        pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
      (fun q => uLocal (e (Sum.inl q))) ≤
      relativeDistance (fun q => uLocal (e (Sum.inl q)))
        (fun q => cLocal (e (Sum.inl q))) := by
    simpa [physWord, candidatePhysWord] using hbinaryLe
  have hmis :
      ((Finset.univ : Finset (bundledPhysicalAlgebraicQuerySlot F h)).filter
        (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card ≤
        (Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card := by
    let eA : bundledPhysicalAlgebraicQuerySlot F h ↪ Fin N :=
      ⟨fun q => e (Sum.inl q), by
        intro q₁ q₂ hq
        apply Sum.inl_injective
        exact e.injective hq⟩
    have hsub :
        ((Finset.univ : Finset (bundledPhysicalAlgebraicQuerySlot F h)).filter
          (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).map eA ⊆
          (Finset.univ : Finset (Fin N)).filter (fun i =>
            P i ∧ uLocal i ≠ cLocal i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨q, hq, rfl⟩
      have hq' : uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)) := by
        simpa using (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hPfield q, hq'⟩
    simpa [eA] using Finset.card_le_card hsub
  have hApos : (0 : ℝ) < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h))
  have hcardMismatch :
      (((Finset.univ : Finset (bundledPhysicalAlgebraicQuerySlot F h)).filter
        (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := by
    exact_mod_cast hmis
  have htagPos : (0 : ℝ) < (Finset.univ.filter P).card := by
    exact_mod_cast hPcard
  have hfield : fieldMass ≤
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
        weighted := by
    calc
      fieldMass ≤ (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded := hfieldMass
      _ ≤ (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
              pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => uLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hfieldBinary' (by positivity)
      _ ≤ (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          relativeDistance (fun q => uLocal (e (Sum.inl q)))
            (fun q => cLocal (e (Sum.inl q))) := by
        exact mul_le_mul_of_nonneg_left hbinaryLe' (by positivity)
      _ = (((Finset.univ : Finset (bundledPhysicalAlgebraicQuerySlot F h)).filter
          (fun q => uLocal (e (Sum.inl q)) ≠ cLocal (e (Sum.inl q)))).card : ℝ) := by
        simp only [relativeDistance, hammingDistance]
        field_simp [ne_of_gt hApos]
      _ ≤ ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) := hcardMismatch
      _ = ((Finset.univ.filter (fun i : Fin N =>
          P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter P).card * ((Finset.univ.filter P).card : ℝ) := by
        field_simp [ne_of_gt htagPos]
      _ = weighted * ((Finset.univ.filter P).card : ℝ) := by
        rw [← hWeighted]
      _ = ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
          weighted := by
        rw [htagCard]
        ring
  simpa [weighted, Vsym, Vfull, bundledPhysicalShortSymbolQueryVerifierRep] using hfield

set_option maxHeartbeats 12000000 in
theorem bundledPhysicalShort_validGlobal_weightedProofDistance_avg_ge_of_fieldMassRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof
            (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ)
    (hfieldMass : ∀ r,
      branchMass r ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)))
    (hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) () r).Nonempty) :
    spielmanRobustFactor bundleBits *
        Probability.avg (fun r =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
            () r).card : ℝ) /
            (weightedQueryCount (factorialQueryCount
              (bundledPhysicalShortQueryCountRep (rep := rep) F h)) inputRepeat proofRepeat : ℝ) *
            (branchMass r /
              (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) +
                Fintype.card F : ℕ))) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
            hK (by
              rw [bundledProofLength_eq]
              simpa using (Fintype.card_pos : 0 < Fintype.card F))
            hInput hProof)
          hA () z r) := by
  classical
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let cardDen : ℝ := (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) +
    Fintype.card F : ℕ)
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have hden : 0 < cardDen := by
    dsimp [cardDen]
    positivity
  have hdecode : ∀ (r : AlgebraicTestRandom F Y l 0 h pivot)
      (q : bundledPhysicalAlgebraicQuerySlot F h),
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        ((Fin.append
          (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (Sum.inl q))) =
        some (decodedAt
          (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)) := by
    intro r q
    have h := hdecodeAt
      (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)
    simpa [bundledPhysicalShortQueryPositionRep, bundledPhysicalAlgebraicQueryPosition,
      zeroInputBinaryProof, binaryDecodedProofNearest] using h
  have hP : ∀ r, 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) Vsym () r).card := by
    intro r
    let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
    let N := Nat.card S
    let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
    let e := bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
    let t := factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N
    have hRepeatProof : N * t = factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
      simpa [N, t] using hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeatProof]
      exact hQ
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    let P : Fin N → Prop := fun i => localProofTag (e.symm i)
    let : DecidablePred P := fun i => Classical.propDecidable _
    have hPcard : 0 < (Finset.univ.filter P).card := by
      let s : S := Sum.inl (Sum.inl 0)
      have hs : localProofTag s := by simp [s, localProofTag]
      have hPes : P (e s) := by
        change localProofTag (e.symm (e s))
        rw [e.symm_apply_apply]
        exact hs
      apply Finset.card_pos.mpr
      exact ⟨e s, by simpa [P] using hPes⟩
    let idx : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) → Fin N :=
      fun q => (finProdFinEquiv.symm (Fin.cast hRepeatProof.symm q)).1
    let T : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
        MixedQueryTarget K (bundledProofLength F 1) :=
      fun q => symbolQueryTarget (Vfull.query () r q)
    have hV : ∀ q, Vsym.query () r q = T q := by
      intro q
      rfl
    have hPtag : ∀ q, mixedQueryTargetIsProof (T q) ↔ P (idx q) := by
      intro q
      let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeatProof.symm q)).1
      change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () r q)) ↔
        localProofTag qLocal
      have hq :
          Vfull.query () r q =
            bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
        rfl
      rw [hq]
      cases hqLocal : qLocal with
      | inl q =>
          simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
            mixedQueryTargetIsProof, localProofTag]
      | inr q =>
          cases hqCase : q with
          | inl t =>
              simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
                mixedQueryTargetIsProof, localProofTag]
          | inr i =>
              simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
                mixedQueryTargetIsProof, localProofTag]
    have hcarrier := weightedProofCarrier_eq_filter_of_queryTag
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () r
      (fun q => P (idx q)) T hV hPtag
    have hcardcarrier :
        (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () r).card =
          proofRepeat * (Finset.univ.filter (fun q => P (idx q))).card := by
      rw [hcarrier]
      exact card_filter_proof_copies (fun q => P (idx q))
    have hqcard :
        (Finset.univ.filter (fun q => P (idx q))).card =
          t * (Finset.univ.filter P).card := by
      simpa [idx] using (card_filter_cast_repeated hRepeatProof P)
    rw [hcardcarrier, hqcard]
    exact Nat.mul_pos hProof (Nat.mul_pos ht hPcard)
  have hrho : ∀ r c, c ∈ exactWeightedAcceptingBaseCandidates Vsym () r →
      branchMass r / cardDen ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () r
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c := by
    intro r c hc
    have hfixed := bundledPhysicalShort_weightedProofRelativeDistance_ge_of_fieldDistanceRep (rep := rep)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hProof
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      z c r hc
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q))
      (branchMass r) (hfieldMass r)
      (hdecode r)
    have hfixedNormalized : branchMass r ≤ cardDen *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () r
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c := by
      simpa [cardDen, Vsym, bundledPhysicalShortSymbolQueryVerifierRep, Vfull] using hfixed
    apply (div_le_iff₀ hden).2
    exact hfixedNormalized.trans_eq (by ring)
  have htransport := exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
    Vsym hQ hK hProofLen hInput hProof hA ()
    (fun _ => z)
    (fun r => branchMass r / cardDen) hC hP hrho
  simpa [Vsym, bundledPhysicalShortSymbolQueryVerifierRep, Vfull, cardDen] using htransport

set_option maxHeartbeats 12000000 in
theorem bundledPhysicalShort_weightedProofCarrier_cardRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).card =
      proofRepeat * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
        (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) *
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let : Finite (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite S := by
    dsimp [S, bundledPhysicalShortQuerySlotRep]
    infer_instance
  let : Fintype S := Fintype.ofFinite _
  let N := Nat.card S
  let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  let e := bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
  let t := factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N
  have hRepeatProof : N * t =
      factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    simpa [N, t] using hRepeat
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable _
  have hPcard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    exact localProofTag_reindexed_card e
  let idx : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) → Fin N :=
    fun q => (finProdFinEquiv.symm (Fin.cast hRepeatProof.symm q)).1
  let T : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      MixedQueryTarget K (bundledProofLength F 1) :=
    fun q => symbolQueryTarget (Vfull.query () r q)
  have hV : ∀ q, Vsym.query () r q = T q := by
    intro q
    rfl
  have hPtag : ∀ q,
      mixedQueryTargetIsProof (T q) ↔ P (idx q) := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeatProof.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () r q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () r q =
        bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hqCase : q with
        | inl t =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hcarrier := weightedProofCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () r
    (fun q => P (idx q)) T hV hPtag
  have hcardcarrier :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vsym () r).card =
        proofRepeat * (Finset.univ.filter (fun q => P (idx q))).card := by
    rw [hcarrier]
    exact card_filter_proof_copies (fun q => P (idx q))
  have hqcard :
      (Finset.univ.filter (fun q => P (idx q))).card =
        t * (Finset.univ.filter P).card := by
    simpa [idx] using (card_filter_cast_repeated hRepeatProof P)
  rw [hcardcarrier, hqcard, hPcard]
  simp only [t, N, S, Nat.mul_assoc]

set_option maxHeartbeats 12000000 in
theorem bundledPhysicalShort_weightedInputCarrier_cardRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).card =
      inputRepeat * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
        (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) *
        Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let N := Nat.card S
  let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  let e := bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
  let t := factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N
  have hRepeatProof : N * t =
      factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    simpa [N, t] using hRepeat
  let P : Fin N → Prop := fun i => localInputTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable _
  let : Finite (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite S := by
    dsimp [S, bundledPhysicalShortQuerySlotRep]
    infer_instance
  let : Fintype S := Fintype.ofFinite _
  let : DecidablePred (fun s : S => localInputTag s) := fun s =>
    Classical.propDecidable _
  let : Finite {s : S // localInputTag s} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype {s : S // localInputTag s} := Fintype.ofFinite _
  have hPcard : (Finset.univ.filter P).card =
      Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    have hsubcard :
        Nat.card {s : S // localInputTag s} =
          Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
      simpa [S, bundledPhysicalShortQuerySlotRep, proximityQuerySlotRep] using
        (localInputTag_card
          (A := bundledPhysicalAlgebraicQuerySlot F h) (F := F)
          (I := proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint))
    calc
      (Finset.univ.filter P).card =
          (Finset.univ.filter (fun s : S => localInputTag s)).card := by
        simpa [P] using
          (card_filter_equivFin e (fun s : S => localInputTag s)).symm
      _ = Fintype.card {s : S // localInputTag s} :=
        (Fintype.card_subtype (fun s : S => localInputTag s)).symm
      _ = Nat.card {s : S // localInputTag s} := by
        exact (Nat.card_eq_fintype_card).symm
      _ = Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) :=
        hsubcard
  let idx : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) → Fin N :=
    fun q => (finProdFinEquiv.symm (Fin.cast hRepeatProof.symm q)).1
  let T : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      MixedQueryTarget K (bundledProofLength F 1) :=
    fun q => symbolQueryTarget (Vfull.query () r q)
  have hV : ∀ q, Vsym.query () r q = T q := by
    intro q
    rfl
  have hPtag : ∀ q, mixedQueryTargetIsInput (T q) ↔ P (idx q) := by
    intro q
    let qLocal : S := e.symm (finProdFinEquiv.symm (Fin.cast hRepeatProof.symm q)).1
    change mixedQueryTargetIsInput (symbolQueryTarget (Vfull.query () r q)) ↔
      localInputTag qLocal
    have hq : Vfull.query () r q =
        bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsInput, localInputTag]
    | inr q =>
        cases hqCase : q with
        | inl t =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
        | inr i =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
  have hcarrier := weightedInputCarrier_eq_filter_of_queryTag
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () r
    (fun q => P (idx q)) T hV hPtag
  have hcardcarrier :
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vsym () r).card =
        inputRepeat * (Finset.univ.filter (fun q => P (idx q))).card := by
    rw [hcarrier]
    exact card_filter_input_copies (fun q => P (idx q))
  have hqcard : (Finset.univ.filter (fun q => P (idx q))).card =
      t * (Finset.univ.filter P).card := by
    simpa [idx] using (card_filter_cast_repeated hRepeatProof P)
  rw [hcardcarrier, hqcard, hPcard]
  simp only [t, N, S, Nat.mul_assoc]

set_option maxHeartbeats 12000000 in
theorem bundledPhysicalShort_weightedProofCarrier_pointwise_lowerRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (proofRepeat : ℝ) / (bundledPhysicalShortQueryCountRep (rep := rep) F h : ℝ) /
        (inputRepeat + proofRepeat : ℝ) ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          () r).card : ℝ) /
          (weightedQueryCount (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h))
            inputRepeat proofRepeat : ℝ) *
          (1 / ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let N := Nat.card S
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  have hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  have hRepeat' : N * factorialQueryRepeat M N = factorialQueryCount M := by
    simpa [N, M] using hRepeat
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat M N := by
    rw [hRepeat']
    exact hQ
  have hNpos : 0 < N := Nat.pos_of_mul_pos_right hprod
  have ht : 0 < factorialQueryRepeat M N := Nat.pos_of_mul_pos_left hprod
  have hNbound : N ≤ M := by
    dsimp [N, M]
    exact bundledPhysicalShortQuerySlot_card_leRep (rep := rep) direction pivot assignmentPoint r hinj
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : 0 < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast hsum
  have hrepeatReal : (N : ℝ) * (factorialQueryRepeat M N : ℝ) = factorialQueryCount M := by
    exact_mod_cast hRepeat'
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hNboundReal : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNbound
  have hAF : 0 <
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) := by
    positivity
  have hPcard := bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes direction
    pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
  have hPcard' :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r).card =
        proofRepeat * factorialQueryRepeat M N *
          (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F) := by
    simpa [M, N, Nat.mul_assoc] using hPcard
  have hρeq :
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r).card : ℝ) / total *
          (1 / ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)) =
        (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
    rw [hPcard']
    dsimp [total, weightedQueryCount]
    norm_num [Nat.cast_mul, Nat.cast_add]
    rw [← hrepeatReal]
    field_simp [ne_of_gt hNReal, ne_of_gt hsumReal, ne_of_gt ht, ne_of_gt hAF]
  calc
    (proofRepeat : ℝ) / (M : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
        (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      apply div_le_div_of_nonneg_right
      · apply div_le_div_of_nonneg_left
        · positivity
        · exact hNReal
        · exact hNboundReal
      · exact le_of_lt hsumReal
    _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r).card : ℝ) / total *
          (1 / ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)) :=
      hρeq.symm

set_option maxHeartbeats 24000000 in
theorem bundledPhysicalShort_validGlobal_weightedProofDistance_avg_ge_of_branchMassRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof
            (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ)
    (hbranchNonneg : ∀ r, 0 ≤ branchMass r)
    (hfieldMass : ∀ r,
      branchMass r ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)))
    (hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) () r).Nonempty)
    {lowLower terminalLower zeroLower edgeLower : ℝ}
    (hbranch :
      lowLower ≤ Probability.avg branchMass ∨
      terminalLower ≤ Probability.avg branchMass ∨
      zeroLower ≤ Probability.avg branchMass ∨
      edgeLower ≤ Probability.avg branchMass) :
    (spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (bundledPhysicalShortQueryCountRep (rep := rep) F h : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * lowLower ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
            hK (by
              rw [bundledProofLength_eq]
              simpa using (Fintype.card_pos : 0 < Fintype.card F))
            hInput hProof)
          hA () z r)) ∨
    (spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (bundledPhysicalShortQueryCountRep (rep := rep) F h : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * terminalLower ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
            hK (by
              rw [bundledProofLength_eq]
              simpa using (Fintype.card_pos : 0 < Fintype.card F))
            hInput hProof)
          hA () z r)) ∨
    (spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (bundledPhysicalShortQueryCountRep (rep := rep) F h : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * zeroLower ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
            hK (by
              rw [bundledProofLength_eq]
              simpa using (Fintype.card_pos : 0 < Fintype.card F))
            hInput hProof)
          hA () z r)) ∨
    (spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (bundledPhysicalShortQueryCountRep (rep := rep) F h : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * edgeLower ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
            hK (by
              rw [bundledProofLength_eq]
              simpa using (Fintype.card_pos : 0 < Fintype.card F))
            hInput hProof)
          hA () z r)) := by
  classical
  let Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let cardDen : ℝ := (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) +
    Fintype.card F : ℕ)
  let total : ℝ := weightedQueryCount (factorialQueryCount
    (bundledPhysicalShortQueryCountRep (rep := rep) F h)) inputRepeat proofRepeat
  let beta : ℝ := (proofRepeat : ℝ) /
    (bundledPhysicalShortQueryCountRep (rep := rep) F h : ℝ) /
      (inputRepeat + proofRepeat : ℝ)
  let binaryDistance : ℝ := Probability.avg (fun r =>
    binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier Vsym hK (by
        rw [bundledProofLength_eq]
        simpa using (Fintype.card_pos : 0 < Fintype.card F)) hInput hProof)
      hA () z r)
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hden : 0 < cardDen := by
    dsimp [cardDen]
    positivity
  have htotal : 0 < total := by
    dsimp [total, weightedQueryCount]
    have hsum : 0 < inputRepeat + proofRepeat := by omega
    have hprod : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) *
        (inputRepeat + proofRepeat) := Nat.mul_pos hQ hsum
    exact_mod_cast hprod
  have hbeta : 0 ≤ beta := by
    dsimp [beta]
    positivity
  have hpoint : ∀ r, beta ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vsym () r).card : ℝ) / total * (1 / cardDen) := by
    intro r
    simpa [beta, cardDen, total, Vsym] using
      (bundledPhysicalShort_weightedProofCarrier_pointwise_lowerRep (rep := rep)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hInput hProof
        nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r)
  have hglobal := bundledPhysicalShort_validGlobal_weightedProofDistance_avg_ge_of_fieldMassRep (rep := rep)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof hA
    nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z
    decodedAt hdecodeAt branchMass hfieldMass hC
  have hglobal' : spielmanRobustFactor bundleBits *
      Probability.avg (fun r =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () r).card : ℝ) / total * (branchMass r / cardDen)) ≤ binaryDistance := by
    simpa [binaryDistance, total, cardDen, Vsym, hProofLen] using hglobal
  have hpointMass : ∀ r, beta * branchMass r ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vsym () r).card : ℝ) / total * (branchMass r / cardDen) := by
    intro r
    have hmul := mul_le_mul_of_nonneg_right (hpoint r) (hbranchNonneg r)
    calc
      beta * branchMass r ≤
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            Vsym () r).card : ℝ) / total * (1 / cardDen)) * branchMass r := hmul
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () r).card : ℝ) / total * (branchMass r / cardDen) := by ring
  have havg : beta * Probability.avg branchMass ≤
      Probability.avg (fun r =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () r).card : ℝ) / total * (branchMass r / cardDen)) := by
    calc
      beta * Probability.avg branchMass =
          Probability.avg (fun r => beta * branchMass r) := by
        simpa only [mul_assoc] using (Probability.avg_mul_left beta branchMass).symm
      _ ≤ _ := Probability.avg_le_avg hpointMass
  have hfactorAvg : spielmanRobustFactor bundleBits * beta * Probability.avg branchMass ≤
      binaryDistance := by
    calc
      spielmanRobustFactor bundleBits * beta * Probability.avg branchMass =
          spielmanRobustFactor bundleBits * (beta * Probability.avg branchMass) := by ring
      _ ≤ spielmanRobustFactor bundleBits * Probability.avg (fun r =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            Vsym () r).card : ℝ) / total * (branchMass r / cardDen)) :=
        mul_le_mul_of_nonneg_left havg spielmanRobustFactor_nonneg
      _ ≤ binaryDistance := hglobal'
  have hscale : 0 ≤ spielmanRobustFactor bundleBits * beta :=
    mul_nonneg spielmanRobustFactor_nonneg hbeta
  have hresult :
      (spielmanRobustFactor bundleBits * beta * lowLower ≤ binaryDistance) ∨
      (spielmanRobustFactor bundleBits * beta * terminalLower ≤ binaryDistance) ∨
      (spielmanRobustFactor bundleBits * beta * zeroLower ≤ binaryDistance) ∨
      (spielmanRobustFactor bundleBits * beta * edgeLower ≤ binaryDistance) := by
    rcases hbranch with hlow | hbranch
    · exact Or.inl ((mul_le_mul_of_nonneg_left hlow hscale).trans hfactorAvg)
    · rcases hbranch with hterminal | hbranch
      · exact Or.inr (Or.inl ((mul_le_mul_of_nonneg_left hterminal hscale).trans hfactorAvg))
      · rcases hbranch with hzero | hedge
        · exact Or.inr (Or.inr (Or.inl ((mul_le_mul_of_nonneg_left hzero hscale).trans hfactorAvg)))
        · exact Or.inr (Or.inr (Or.inr ((mul_le_mul_of_nonneg_left hedge hscale).trans hfactorAvg)))
  simpa [binaryDistance, beta, Vsym, hProofLen] using hresult

/-- Physical acceptance together with the zero proximity witness gives a compatible accepting
candidate for the full bundled carrier with repeated input queries. The proof table holds one
whole symbol at every physical and line query. -/
theorem bundledPhysicalShort_exactWeightedAcceptingBaseCandidates_nonempty_of_physicalRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hC : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty) :
    ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      (exactWeightedAcceptingBaseCandidates
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r).Nonempty := by
  intro r
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  let e := bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
  rcases bundledPhysicalProximityAccepts_nonemptyRep (rep := rep) basis hh4 hl assignmentPoint hbits degreeBound
      direction pivot r.lowLine hcard with
    ⟨proximityView, hproximity, hinputView⟩
  rcases hC r with ⟨physicalView, hphysical⟩
  let localView : S → Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl q => physicalView (Fintype.equivFin _ q)
    | Sum.inr q => proximityView q
  have hshort : bundledPhysicalShortAcceptsRep (rep := rep) basis hh4 hl assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r localView := by
    constructor
    · change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree
        nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
        (fun q => physicalView (Fintype.equivFin _ q)) at hphysical
      simpa [localView] using hphysical
    · simpa [localView] using hproximity
  let u : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      Fin (2 ^ bundleBits) := fun q =>
    bundledPhysicalShortRepeatedViewRep (rep := rep) direction pivot assignmentPoint r hinj hRepeat localView q
  have hu : Vfull.acceptLocal () r u := by
    refine ⟨localView, hshort, ?_⟩
    intro q
    rfl
  have hinput : ∀ q k, symbolQueryTarget (Vfull.query () r q) = Sum.inl k →
      u q = boolSymbol hbits false := by
    intro q k hq
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1
    have hquery :
        Vfull.query () r q =
          bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hquery] at hq
    cases hqLocal : qLocal with
    | inl qphys =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget, hqLocal] at hq
    | inr qprox =>
        cases hqprox : qprox with
        | inl t =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget, hqLocal, hqprox] at hq
        | inr i =>
            have huLocal : u q = localView qLocal := by
              simp [u, bundledPhysicalShortRepeatedViewRep, qLocal, e]
            calc
              u q = localView qLocal := huLocal
              _ = proximityView (Sum.inr i) := by rw [hqLocal, hqprox]
              _ = binarySymbolEncode hbits 0 := hinputView i.1 i.2
              _ = boolSymbol hbits false := by simp [binarySymbolEncode, boolSymbol]
  exact symbolQueryLift_exactWeightedAcceptingBaseCandidates_nonempty_of_local
    Vfull hbits () r u hu hinput

set_option maxHeartbeats 16000000 in
theorem bundledPhysicalShort_invalidProof_weightedRelativeDistance_geRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hdir : direction r.lowLine.1 (pivot r.lowLine.1) ≠ 0)
    (x : Fin 1 → F)
    (hbad : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (Fin.ofBits (binaryDecodedProofNearest
        (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
        (bundledProofPosition x))) = none)
    (c : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      MixedQueryAnswer bundleBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) () r) :
    1 / ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) ≤
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r
        ((bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
          () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c := by
  classical
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let N := Nat.card S
  let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  let e := bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
  let ambient : Fin (K + bundledProofLength F 1) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let : DecidablePred P := fun i => Classical.propDecidable _
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  have hRepeat' : N * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N =
      factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    simpa [N] using hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N := by
    rw [hRepeat']
    exact hQ
  have ht : 0 < factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N :=
    Nat.pos_of_mul_pos_left hprod
  have hP : ∀ q, mixedQueryTargetIsProof
      (symbolQueryTarget (Vfull.query () r q)) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () r q)) ↔
      localProofTag qLocal
    have hq :
        Vfull.query () r q =
          bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hq' : q with
        | inl t =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hV : ∀ q, Vsym.query () r q =
      symbolQueryTarget (Vfull.query () r q) := by
    intro q
    rfl
  have hUCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () r q))
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) := by
    intro q
    exact symbolQueryLift_localView_compatible Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) r q
  have hc' : Vsym.acceptLocal () r c ∧ Vsym.queryCompatible () r c := by
    change c ∈ exactWeightedAcceptingBaseCandidates Vsym () r at hc
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible
      (symbolQueryTarget (Vfull.query () r q)) (c q) := by
    intro q
    exact hc'.1.1 q
  have hacc := hc'.1
  change
    (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () r q)) (c q)) ∧
      Vfull.acceptLocal () r (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := bundledPhysicalShortSymbolQueryVerifier_decodedLocalView_eqRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z r q
    have hq :
        Vfull.query () r q =
          bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    calc
      mixedSymbolAnswer hbits
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
          Vfull.localView () ambient r q := hreadU
      _ = ambient (Vfull.query () r q) := rfl
      _ = ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal) := by rw [hq]
      _ = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [uLocal, baseView, qLocal, PCP.RobustLTC.MProduct.reindexWord, e]
  have hCDecode : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    calc
      mixedSymbolAnswer hbits (c q) =
          bundledPhysicalShortRepeatedViewRep (rep := rep) direction pivot assignmentPoint r hinj hRepeat
            view q := hread q
      _ = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [cLocal, PCP.RobustLTC.MProduct.reindexWord,
          bundledPhysicalShortRepeatedViewRep, e]
  have hPcard : 0 < (Finset.univ.filter P).card := by
    let s : S := Sum.inl (Sum.inl 0)
    have hs : localProofTag s := by simp [s, localProofTag]
    have hPes : P (e s) := by
      change localProofTag (e.symm (e s))
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa [P] using hPes⟩
  have htagCard : (Finset.univ.filter P).card =
      Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    exact localProofTag_reindexed_card e
  let weighted := weightedProofRelativeDistance (inputRepeat := inputRepeat)
    (proofRepeat := proofRepeat) Vsym () r
    (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c
  have hWeighted : weighted =
      ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := by
    dsimp [weighted]
    exact weightedProofRelativeDistance_eq_local_repeated
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (V := Vsym) (x := ()) (R := r) (P := P)
      (T := fun q => symbolQueryTarget (Vfull.query () r q))
      hRepeat' hV hP ht hProof hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c
      uLocal cLocal hUCompat hCCompat hUDecode hCDecode hPcard
  have hCandDecode : ∀ q : bundledPhysicalAlgebraicQuerySlot F h ⊕ F,
      ∃ z : bundledProofAlphabet F l 1, fieldSymbolDecode
        (F := bundledProofAlphabet F l 1)
        (cLocal (e (localProofCarrierEmbedding q))) = some z := by
    rcases hview with ⟨hphysical, hproximity⟩
    rcases hphysical with ⟨bundleView, hdecode, _⟩
    rcases hproximity with ⟨p, _, hpfield, _⟩
    intro q
    cases q with
    | inl q =>
        refine ⟨bundleView q, ?_⟩
        change fieldSymbolDecode (cLocal (e (Sum.inl q))) = some (bundleView q)
        have heq : cLocal (e (Sum.inl q)) = view (Sum.inl q) := by
          dsimp [cLocal, PCP.RobustLTC.MProduct.reindexWord]
          rw [e.symm_apply_apply]
        rw [heq]
        exact hdecode q
    | inr t =>
        rcases hpfield t with ⟨bundle, hdecode, _⟩
        refine ⟨bundle, ?_⟩
        change fieldSymbolDecode (cLocal (e (Sum.inr (Sum.inl t)))) = some bundle
        have heq : cLocal (e (Sum.inr (Sum.inl t))) = view (Sum.inr (Sum.inl t)) := by
          dsimp [cLocal, PCP.RobustLTC.MProduct.reindexWord]
          rw [e.symm_apply_apply]
        rw [heq]
        exact hdecode
  obtain ⟨t, htpoint⟩ :=
    canonicalLinePoint_surjective_dim_one direction pivot r.lowLine hdir x
  let qInvalid : bundledPhysicalAlgebraicQuerySlot F h := Sum.inl t
  let sInvalid : S := Sum.inl qInvalid
  have hlocalBad : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (uLocal (e (localProofCarrierEmbedding (Sum.inl qInvalid)))) = none := by
    have hlocalBad' : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (uLocal (e sInvalid)) = none := by
      have heq : uLocal (e sInvalid) = baseView sInvalid := by
        dsimp [uLocal, PCP.RobustLTC.MProduct.reindexWord]
        rw [e.symm_apply_apply]
      rw [heq]
      dsimp [baseView, ambient, sInvalid, qInvalid]
      simpa [bundledPhysicalShortQueryPositionRep, bundledPhysicalAlgebraicQueryPosition,
        bundledPhysicalAlgebraicPoint, zeroInputBinaryProof, binaryDecodedProofNearest,
        htpoint] using hbad
    simpa [sInvalid, localProofCarrierEmbedding, proximityQuerySlotRep] using hlocalBad'
  have hmis := bundledLocalProofMismatch_ge_inv_card_of_invalid
    e uLocal cLocal hCandDecode (Sum.inl qInvalid) hlocalBad
  calc
    1 / ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) =
        1 / ((Finset.univ.filter P).card : ℝ) := by rw [htagCard]
    _ ≤ ((Finset.univ.filter (fun i => P i ∧ uLocal i ≠ cLocal i)).card : ℝ) /
        (Finset.univ.filter P).card := hmis
    _ = weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        Vsym () r (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c :=
      hWeighted.symm

set_option maxHeartbeats 18000000 in
theorem bundledPhysicalShort_invalid_exactWeightedDistanceToCode_geRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hdir : direction r.lowLine.1 (pivot r.lowLine.1) ≠ 0)
    (x : Fin 1 → F)
    (hbad : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (Fin.ofBits (binaryDecodedProofNearest
        (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
        (bundledProofPosition x))) = none) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
    let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof () r w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V () r
          (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r)) := by
  classical
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have htotal : (0 : ℝ) < total := by
    dsimp [total, weightedQueryCount]
    have hsum : 0 < inputRepeat + proofRepeat := by omega
    exact_mod_cast Nat.mul_pos hQ hsum
  have hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V () r).card := by
    have hPcard := bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
    rw [hPcard]
    have hprod : 0 <
        Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r) *
          factorialQueryRepeat M
            (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) := by
      rw [bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj]
      exact hQ
    have ht : 0 < factorialQueryRepeat M
        (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) :=
      Nat.pos_of_mul_pos_left hprod
    have hAcard : 0 <
        Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
      positivity
    exact Nat.mul_pos (Nat.mul_pos hProof ht) hAcard
  have hC : (exactWeightedAcceptingBaseCandidates V () r).Nonempty := by
    simpa [V] using
      (bundledPhysicalShort_exactWeightedAcceptingBaseCandidates_nonempty_of_physicalRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
        hCphysical r)
  have hbase : ∀ c ∈ exactWeightedAcceptingBaseCandidates V () r,
      1 / ((Aalg + Fintype.card F : ℕ) : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V () r
          (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c := by
    intro c hc
    have hc' : c ∈ exactWeightedAcceptingBaseCandidates
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) () r := by
      simpa [V] using hc
    have hrel := bundledPhysicalShort_invalidProof_weightedRelativeDistance_geRep (rep := rep)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hProof nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z r hdir x
      hbad c hc'
    simpa [V, Aalg] using hrel
  have hproof := exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
    V () r (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r)
    hC hbase
  have hweight : 0 ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total := by
    exact div_nonneg (by positivity) (le_of_lt htotal)
  have hdist := exactWeightedDistanceToAccept_ge_of_proof_distance
    V hQ hK hProofLen hInput hProof () r
      (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) hP hC
  calc
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total *
        (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total *
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V () r
          (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) :=
      mul_le_mul_of_nonneg_left hproof hweight
    _ ≤ RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof () r w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V () r
          (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r)) := hdist

set_option maxHeartbeats 18000000 in
theorem bundledPhysicalShort_invalid_exactWeightedBinaryDistance_avg_geRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (x : Fin 1 → F)
    (hbad : fieldSymbolDecode (F := bundledProofAlphabet F l 1)
      (Fin.ofBits (binaryDecodedProofNearest
        (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
        (bundledProofPosition x))) = none) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
    let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    spielmanRobustFactor bundleBits *
        Probability.avg (fun r =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V () r).card : ℝ) / total *
            (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z r) := by
  classical
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hC : ∀ r, (exactWeightedAcceptingBaseCandidates V () r).Nonempty := by
    intro r
    simpa [V] using
      (bundledPhysicalShort_exactWeightedAcceptingBaseCandidates_nonempty_of_physicalRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
        hCphysical r)
  have hfixed : ∀ r,
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) ≤
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof () r w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V () r
            (V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r)) := by
    intro r
    have hfixedR := bundledPhysicalShort_invalid_exactWeightedDistanceToCode_geRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof nodes direction pivot
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint hCphysical z r
      (hdir r.lowLine) x hbad
    simpa [V, M, Aalg, total] using hfixedR
  have hCset : ∀ r, Set.Nonempty {c |
      V.acceptLocal () r c ∧ V.queryCompatible () r c} := by
    intro r
    rcases hC r with ⟨c, hc⟩
    exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
  let rho : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V () r).card : ℝ) / total *
      (1 / ((Aalg + Fintype.card F : ℕ) : ℝ))
  have hbin := exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    V hQ hK hProofLen hInput hProof hA () (fun _ => z) hfixed hCset
      (le_refl (Probability.avg rho))
  change spielmanRobustFactor bundleBits * Probability.avg rho ≤
    Probability.avg (fun r => binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA () z r)
  exact hbin

theorem bundledPhysicalShort_localProofMismatch_ge_half_of_assignmentDistanceRep
    {F A I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype A] [Fintype I]
    {l m bundleBits : ℕ}
    (hl : 0 < l)
    (source candidate : A ⊕ (F ⊕ I) → Fin (2 ^ bundleBits))
    (actual : F → F)
    (p : Polynomial F)
    (hsource : ∀ t : F,
      ∃ bundle : bundledProofAlphabet F l m,
        fieldSymbolDecode (F := bundledProofAlphabet F l m)
            (source (Sum.inr (Sum.inl t))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = actual t)
    (hcandidate : ∀ t : F,
      ∃ bundle : bundledProofAlphabet F l m,
        fieldSymbolDecode (F := bundledProofAlphabet F l m)
            (candidate (Sum.inr (Sum.inl t))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = p.eval t)
    (hfield : (1 / 2 : ℝ) ≤ relativeDistance actual (fun t : F => p.eval t)) :
    (Fintype.card F : ℝ) /
        (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
      ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
        localProofTag s ∧ source s ≠ candidate s)).card : ℝ) /
        (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card := by
  classical
  let e : F ↪ A ⊕ (F ⊕ I) :=
    ⟨fun t => Sum.inr (Sum.inl t), by
      intro x y hxy
      exact Sum.inl_injective (Sum.inr_injective hxy)⟩
  let mismatch : Finset (A ⊕ (F ⊕ I)) := Finset.univ.filter (fun s =>
    localProofTag s ∧ source s ≠ candidate s)
  have hsubset :
      (Finset.univ.filter (fun t : F => actual t ≠ p.eval t)).map e ⊆ mismatch := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · change localProofTag (Sum.inr (Sum.inl t))
      simp [localProofTag]
    · change source (Sum.inr (Sum.inl t)) ≠ candidate (Sum.inr (Sum.inl t))
      intro heq
      apply (Finset.mem_filter.mp ht).2
      rcases hsource t with ⟨sourceBundle, hsourceDecode, hsourceValue⟩
      rcases hcandidate t with ⟨candidateBundle, hcandidateDecode, hcandidateValue⟩
      have hbundle : sourceBundle = candidateBundle := by
        apply Option.some.inj
        calc
          some sourceBundle = fieldSymbolDecode (F := bundledProofAlphabet F l m)
              (source (Sum.inr (Sum.inl t))) := hsourceDecode.symm
          _ = fieldSymbolDecode (F := bundledProofAlphabet F l m)
              (candidate (Sum.inr (Sum.inl t))) := by rw [heq]
          _ = some candidateBundle := hcandidateDecode
      have hvalue := congrArg (fun bundle : bundledProofAlphabet F l m =>
        bundle (assignmentSlot ⟨0, hl⟩)) hbundle
      exact hsourceValue.symm.trans (hvalue.trans hcandidateValue)
  have hham : hammingDistance actual (fun t : F => p.eval t) ≤ mismatch.card := by
    have hcard := Finset.card_le_card hsubset
    simpa [hammingDistance, mismatch, e] using hcard
  have htagCard :
      (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card =
        Fintype.card A + Fintype.card F := by
    calc
      (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card =
          Fintype.card {s : A ⊕ (F ⊕ I) // localProofTag s} :=
        (Fintype.card_subtype localProofTag).symm
      _ = Nat.card {s : A ⊕ (F ⊕ I) // localProofTag s} :=
        (Nat.card_eq_fintype_card).symm
      _ = Fintype.card A + Fintype.card F := localProofTag_card
  have htagPos :
      0 < (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card := by
    rw [htagCard]
    exact Nat.add_pos_right _ Fintype.card_pos
  have hdenNat : 0 < Fintype.card A + Fintype.card F := by
    rw [← htagCard]
    exact htagPos
  have hdenPos : (0 : ℝ) < (Fintype.card A + Fintype.card F : ℕ) := by
    exact_mod_cast hdenNat
  have hcardFPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hratioNonneg :
      0 ≤ (Fintype.card F : ℝ) / (Fintype.card A + Fintype.card F : ℕ) := by
    positivity
  have hhamBound :
      ((hammingDistance actual (fun t : F => p.eval t) : ℝ) /
        (Fintype.card A + Fintype.card F : ℕ)) ≤
        (mismatch.card : ℝ) / (Fintype.card A + Fintype.card F : ℕ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hham) (le_of_lt hdenPos)
  have hmismatchCard :
      mismatch.card =
        (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
          localProofTag s ∧ source s ≠ candidate s)).card := by
    simp [mismatch]
  have hcore :
      (Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        (mismatch.card : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) := by
    calc
      (Fintype.card F : ℝ) /
            (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
          (Fintype.card F : ℝ) /
            (Fintype.card A + Fintype.card F : ℕ) *
              relativeDistance actual (fun t : F => p.eval t) :=
        mul_le_mul_of_nonneg_left hfield hratioNonneg
      _ = (hammingDistance actual (fun t : F => p.eval t) : ℝ) /
            (Fintype.card A + Fintype.card F : ℕ) := by
        unfold relativeDistance
        field_simp [ne_of_gt hcardFPos, ne_of_gt hdenPos]
      _ ≤ (mismatch.card : ℝ) /
            (Fintype.card A + Fintype.card F : ℕ) := hhamBound
  rw [htagCard]
  simpa only [hmismatchCard] using hcore

theorem bundledPhysicalShort_localClaim85CategorySplitRep
    {F A I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype A] [Fintype I]
    {l m bundleBits : ℕ}
    (hl : 0 < l)
    (source candidate : A ⊕ (F ⊕ I) → Fin (2 ^ bundleBits))
    (encode : Fin 2 → Fin (2 ^ bundleBits))
    (hencode : Function.Injective encode)
    (actual : F → F)
    (p p₀ : Polynomial F)
    (word corrected : I → Fin 2)
    (τ : ℝ)
    (hsource : ∀ t : F,
      ∃ bundle : bundledProofAlphabet F l m,
        fieldSymbolDecode (F := bundledProofAlphabet F l m)
            (source (Sum.inr (Sum.inl t))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = actual t)
    (hcandidate : ∀ t : F,
      ∃ bundle : bundledProofAlphabet F l m,
        fieldSymbolDecode (F := bundledProofAlphabet F l m)
            (candidate (Sum.inr (Sum.inl t))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = p.eval t)
    (hsourceInput : ∀ i : I,
      source (Sum.inr (Sum.inr i)) = encode (word i))
    (hcandidateInput : p = p₀ → ∀ i : I,
      candidate (Sum.inr (Sum.inr i)) = encode (corrected i))
    (hIpos : 0 < Fintype.card I)
    (hrepair :
      (p = p₀ → τ ≤
        ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
          Fintype.card I) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤
        relativeDistance actual (fun t : F => p.eval t))) :
    (τ ≤
        ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
          localInputTag s ∧ source s ≠ candidate s)).card : ℝ) /
          (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localInputTag s)).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun s : A ⊕ (F ⊕ I) =>
          localProofTag s ∧ source s ≠ candidate s)).card : ℝ) /
          (Finset.univ.filter (fun s : A ⊕ (F ⊕ I) => localProofTag s)).card) := by
  classical
  by_cases hp : p = p₀
  · left
    exact (hrepair.1 hp).trans
      (localInputMismatch_ge_of_encodedReadback source candidate encode hencode word corrected
        hsourceInput (hcandidateInput hp) hIpos)
  · right
    exact bundledPhysicalShort_localProofMismatch_ge_half_of_assignmentDistanceRep hl source candidate
      actual p hsource hcandidate (hrepair.2 hp)

theorem bundledPhysicalShort_weightedClaim85CategorySplitRep
    {F A I X Rand : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype A] [Fintype I] [Fintype Rand]
    {K proofLen bundleBits queryCount inputRepeat proofRepeat N t : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen bundleBits queryCount Rand)
    (x : X) (R : Rand)
    (e : (A ⊕ (F ⊕ I)) ≃ Fin N)
    (T : Fin queryCount → MixedQueryTarget K proofLen)
    (hRepeat : N * t = queryCount)
    (hV : ∀ q, V.query x R q = T q)
    (hPInput : ∀ q, mixedQueryTargetIsInput (T q) ↔
      localInputTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))
    (hPProof : ∀ q, mixedQueryTargetIsProof (T q) ↔
      localProofTag (e.symm (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))
    (ht : 0 < t) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (u c : Fin queryCount → MixedQueryAnswer bundleBits)
    (uLocal cLocal : Fin N → Fin (2 ^ bundleBits))
    (hUCompat : ∀ q, mixedAnswerCompatible (T q) (u q))
    (hCCompat : ∀ q, mixedAnswerCompatible (T q) (c q))
    (hUDecode : ∀ q, mixedSymbolAnswer hbits
      (u q) = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (hCDecode : ∀ q, mixedSymbolAnswer hbits
      (c q) = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
    (hInputPcard : 0 <
      (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card)
    (hProofPcard : 0 <
      (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card)
    {τ : ℝ}
    (hcat :
      (τ ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card)) :
    (τ ≤ weightedInputRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R u c) := by
  classical
  have hInputEq := weightedInputRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
    (P := fun i : Fin N => localInputTag (e.symm i)) T hRepeat hV hPInput ht hInput hbits
    u c uLocal cLocal hUCompat hCCompat hUDecode hCDecode hInputPcard
  have hProofEq := weightedProofRelativeDistance_eq_local_repeated
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
    (P := fun i : Fin N => localProofTag (e.symm i)) T hRepeat hV hPProof ht hProof hbits
    u c uLocal cLocal hUCompat hCCompat hUDecode hCDecode hProofPcard
  rcases hcat with hinput | hproof
  · left
    calc
      τ ≤
          ((Finset.univ.filter (fun i : Fin N =>
            localInputTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
            (Finset.univ.filter (fun i : Fin N => localInputTag (e.symm i))).card := hinput
      _ = weightedInputRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R u c := hInputEq.symm
  · right
    calc
      (Fintype.card F : ℝ) /
            (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin N =>
            localProofTag (e.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
            (Finset.univ.filter (fun i : Fin N => localProofTag (e.symm i))).card := hproof
      _ = weightedProofRelativeDistance (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R u c := hProofEq.symm

set_option maxHeartbeats 24000000 in
/-- Claim 8.5 on one line, for the carrier with repeated input queries: if the local repair event
`claim85LocalRepairEvent` with threshold `τ` holds on the low line of `r`, then every accepting
candidate is at input relative distance at least `τ` from the local view of `z`, or at proof
relative distance at least `|F| / (|A| + |F|) · 1/2`, as in
`bundledPhysicalShort_goodLine_weightedCategorySplit`. The decoded
proof keeps one whole bundle symbol at every physical and line query; only its assignment
coordinate enters the repair event. -/
theorem bundledPhysicalShort_goodLine_weightedCategorySplitRep (rep : ℕ)
    (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hdir : direction r.lowLine.1 (pivot r.lowLine.1) ≠ 0)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof
            (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (hcorrected : ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
      ∀ t : F,
        assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
          correctedWord i.1 =
            if zmodTwoToBool (basis.repr (p₀.eval t) ⟨2, by omega⟩)
            then 1 else 0)
    {τ : ℝ}
    (hrepair : claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot r.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent assignmentPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent assignmentPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound τ r.lowLine)
    (c : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      MixedQueryAnswer bundleBits)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) () r)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot r.lowLine assignmentPoint)) :
    (τ ≤ weightedInputRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r
        ((bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
          () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) *
            (1 / 2 : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat)
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          () r
          ((bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
            () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c) := by
  classical
  let Vfull := bundledPhysicalShortQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let I₀ := proximityInputSlot direction pivot r.lowLine assignmentPoint
  let I := proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint
  let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
  let N := Nat.card S
  let hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj
  let e : S ≃ Fin N :=
    bundledPhysicalShortQuerySlot_equivFinRep (rep := rep) direction pivot assignmentPoint r hinj
  let eQ : (bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I)) ≃ Fin N := by
    simpa [S, bundledPhysicalShortQuerySlotRep, proximityQuerySlotRep, I] using e
  let t := factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h) N
  let actualInput : Fin K → Fin 2 := fun i => eccBoolToFinTwo (binaryExtractInput z i)
  let word₀ : I₀ → Fin 2 := fun i => actualInput i.1
  let corrected₀ : I₀ → Fin 2 := fun i => correctedWord i.1
  let word : I → Fin 2 := fun i => word₀ i.2
  let corrected : I → Fin 2 := fun i => corrected₀ i.2
  let actual : F → F := fun s =>
    decodedAt (canonicalLinePoint direction pivot r.lowLine s) (assignmentSlot ⟨0, hl⟩)
  let ambient : Fin (K + bundledProofLength F 1) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let baseView : S → Fin (2 ^ bundleBits) := fun s =>
    ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r s)
  let uLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e baseView
  let P : Fin N → Prop := fun i => localProofTag (e.symm i)
  let PI : Fin N → Prop := fun i => localInputTag (e.symm i)
  let : Finite I₀ :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype I₀ := Fintype.ofFinite _
  let : Fintype I := by
    show Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint)
    unfold proximityInputSlotRep
    infer_instance
  let : Finite (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite S := by
    dsimp [S, bundledPhysicalShortQuerySlotRep]
    infer_instance
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I)) := by
    infer_instance
  let : DecidablePred P := fun i => Classical.propDecidable _
  let : DecidablePred PI := fun i => Classical.propDecidable _
  have hI₀pos : 0 < Fintype.card I₀ := by
    simpa [I₀, Nat.card_eq_fintype_card] using hIpos
  have hIRepPos : 0 < Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    show 0 < Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint)
    rw [proximityInputSlotRep_card]
    exact Nat.mul_pos hrep (by simpa [Nat.card_eq_fintype_card] using hI₀pos)
  have hRepeat' : N * t = factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    simpa [N, t] using hRepeat
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hprod : 0 < N * t := by
    rw [hRepeat']
    exact hQ
  have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
  let T : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)) →
      MixedQueryTarget K (bundledProofLength F 1) :=
    fun q => symbolQueryTarget (Vfull.query () r q)
  have hV : ∀ q, Vsym.query () r q = T q := by
    intro q
    rfl
  have hPInput : ∀ q, mixedQueryTargetIsInput (T q) ↔
      PI (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsInput (symbolQueryTarget (Vfull.query () r q)) ↔
      localInputTag qLocal
    have hq : Vfull.query () r q =
        bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsInput, localInputTag]
    | inr q =>
        cases hq' : q with
        | inl s =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
        | inr i =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsInput, localInputTag]
  have hPProof : ∀ q, mixedQueryTargetIsProof (T q) ↔
      P (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    change mixedQueryTargetIsProof (symbolQueryTarget (Vfull.query () r q)) ↔
      localProofTag qLocal
    have hq : Vfull.query () r q =
        bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    rw [hq]
    cases hqLocal : qLocal with
    | inl q =>
        simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
          mixedQueryTargetIsProof, localProofTag]
    | inr q =>
        cases hq' : q with
        | inl s =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
        | inr i =>
            simp [bundledPhysicalShortQueryPositionRep, symbolQueryTarget,
              mixedQueryTargetIsProof, localProofTag]
  have hUCompat : ∀ q, mixedAnswerCompatible (T q)
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) := by
    intro q
    change mixedAnswerCompatible (symbolQueryTarget (Vfull.query () r q)) _
    exact symbolQueryLift_localView_compatible Vfull hbits ()
      (binaryExtractInput z) (binaryDecodedProofNearest z) r q
  have hc' : Vsym.acceptLocal () r c ∧ Vsym.queryCompatible () r c := by
    change c ∈ exactWeightedAcceptingBaseCandidates Vsym () r at hc
    exact (Finset.mem_filter.mp hc).2
  have hCCompat : ∀ q, mixedAnswerCompatible (T q) (c q) := by
    intro q
    change mixedAnswerCompatible (symbolQueryTarget (Vfull.query () r q)) (c q)
    exact hc'.1.1 q
  have hacc := hc'.1
  change
    (∀ q, mixedAnswerCompatible (symbolQueryTarget (Vfull.query () r q)) (c q)) ∧
      Vfull.acceptLocal () r (fun q => mixedSymbolAnswer hbits (c q)) at hacc
  rcases hacc.2 with ⟨view, hview, hread⟩
  rcases hview with ⟨_, hproximity⟩
  rcases hproximity with ⟨p, hpdeg, hpfield, hpinput⟩
  let cLocal : Fin N → Fin (2 ^ bundleBits) :=
    PCP.RobustLTC.MProduct.reindexWord e view
  have hUDecode : ∀ q, mixedSymbolAnswer hbits
      (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
        uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    have hreadU := bundledPhysicalShortSymbolQueryVerifier_decodedLocalView_eqRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z r q
    have hq : Vfull.query () r q =
        bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal := by
      rfl
    calc
      mixedSymbolAnswer hbits
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
          Vfull.localView () ambient r q := hreadU
      _ = ambient (Vfull.query () r q) := rfl
      _ = ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r qLocal) := by rw [hq]
      _ = uLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [uLocal, baseView, qLocal, PCP.RobustLTC.MProduct.reindexWord, e]
  have hCDecode : ∀ q, mixedSymbolAnswer hbits (c q) =
      cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
    intro q
    let qLocal : S :=
      e.symm (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1
    calc
      mixedSymbolAnswer hbits (c q) =
          bundledPhysicalShortRepeatedViewRep (rep := rep) direction pivot assignmentPoint r hinj hRepeat
            view q := hread q
      _ = cLocal (finProdFinEquiv.symm (Fin.cast hRepeat'.symm q)).1 := by
        simp [cLocal, PCP.RobustLTC.MProduct.reindexWord,
          bundledPhysicalShortRepeatedViewRep, e]
  let source : (bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I)) →
      Fin (2 ^ bundleBits) := fun s => uLocal (eQ s)
  let candidate : (bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I)) →
      Fin (2 ^ bundleBits) := fun s => cLocal (eQ s)
  let hlineDecode : ∀ s : F,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        ((Fin.append
          (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (Sum.inr (Sum.inl s)))) =
        some (decodedAt (canonicalLinePoint direction pivot r.lowLine s)) := by
    intro s
    have h := hdecodeAt (canonicalLinePoint direction pivot r.lowLine s)
    simpa [bundledPhysicalShortQueryPositionRep, zeroInputBinaryProof,
      binaryDecodedProofNearest] using h
  have hsourceField : ∀ s : F,
      ∃ bundle : bundledProofAlphabet F l 1,
        fieldSymbolDecode (F := bundledProofAlphabet F l 1)
            (source (Sum.inr (Sum.inl s))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = actual s := by
    intro s
    have heq : source (Sum.inr (Sum.inl s)) =
        ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (Sum.inr (Sum.inl s))) := by
      dsimp [source, uLocal, baseView, PCP.RobustLTC.MProduct.reindexWord, eQ]
      change ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r
          (e.symm (e (show S from (Sum.inr (Sum.inl s)))))) =
        ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (show S from (Sum.inr (Sum.inl s))))
      exact congrArg (fun q : S =>
        ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r q)) (e.symm_apply_apply _)
    refine ⟨decodedAt (canonicalLinePoint direction pivot r.lowLine s), ?_, rfl⟩
    rw [heq]
    exact hlineDecode s
  have hcandidateField : ∀ s : F,
      ∃ bundle : bundledProofAlphabet F l 1,
        fieldSymbolDecode (F := bundledProofAlphabet F l 1)
            (candidate (Sum.inr (Sum.inl s))) = some bundle ∧
          bundle (assignmentSlot ⟨0, hl⟩) = p.eval s := by
    intro s
    rcases hpfield s with ⟨bundle, hdecode, hvalue⟩
    have heq : candidate (Sum.inr (Sum.inl s)) = view (Sum.inr (Sum.inl s)) := by
      dsimp [candidate, cLocal, PCP.RobustLTC.MProduct.reindexWord, eQ]
      change view (e.symm (e (show S from (Sum.inr (Sum.inl s))))) =
        view (show S from (Sum.inr (Sum.inl s)))
      exact congrArg (fun q : S => view q) (e.symm_apply_apply _)
    exact ⟨bundle, heq ▸ hdecode, hvalue⟩
  have hsourceInput : ∀ i : I,
      source (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits (word i) := by
    intro i
    have heq : source (Sum.inr (Sum.inr i)) =
        ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (Sum.inr (Sum.inr i))) := by
      dsimp [source, uLocal, baseView, PCP.RobustLTC.MProduct.reindexWord, eQ]
      change ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r
          (e.symm (e (show S from (Sum.inr (Sum.inr i)))))) =
        ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (show S from (Sum.inr (Sum.inr i))))
      exact congrArg (fun q : S =>
        ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r q)) (e.symm_apply_apply _)
    have hbool : boolSymbol hbits (binaryExtractInput z i.2.1) =
        binarySymbolEncode hbits (actualInput i.2.1) := by
      simp [actualInput, binarySymbolEncode, boolSymbol, eccBoolToFinTwo]
    calc
      source (Sum.inr (Sum.inr i)) =
          ambient (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes assignmentPoint r (Sum.inr (Sum.inr i))) := heq
      _ = boolSymbol hbits (binaryExtractInput z i.2.1) := by
        simp [ambient, bundledPhysicalShortQueryPositionRep]
      _ = binarySymbolEncode hbits (word i) := by
        simpa [word, word₀] using hbool
  have hcandidateInput : p = p₀ → ∀ i : I,
      candidate (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits (corrected i) := by
    intro hp0 i
    rcases hpinput i.1 i.2 (proximityInputWitness i.2) (Classical.choose_spec i.2.2) with
      ⟨b, hcoord, hview⟩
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
      dsimp [candidate, cLocal, PCP.RobustLTC.MProduct.reindexWord, eQ]
      change view (e.symm (e (show S from (Sum.inr (Sum.inr i))))) =
        view (show S from (Sum.inr (Sum.inr i)))
      exact congrArg (fun q : S => view q) (e.symm_apply_apply _)
    rw [heq]
    have hview' : view (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits b := hview
    exact hview'.trans henc
  have hrepair' :
      (p = p₀ → τ ≤
        ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
          Fintype.card I) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤
        relativeDistance actual (fun s : F => p.eval s)) := by
    have hline := hrepair p hpdeg
    constructor
    · intro hp0
      have hinput := hline.1 hp0
      have heq := relativeDistance_inputRestriction_eq_claim85InputRepairDistance
        r.lowLine hdir assignmentPoint hinj actualInput correctedWord
      have hrepeat := relativeDistance_repeat_eq rep hrep hI₀pos
        (fun i : I₀ => actualInput i.1) (fun i : I₀ => correctedWord i.1)
      calc
        τ ≤ claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity (inputLocationEvent assignmentPoint) direction
              (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (inputMismatchEvent assignmentPoint actualInput correctedWord)
              direction (s.1, s.2.1)) r.lowLine := by
          simpa [claim85LocalRepairEvent] using hinput
        _ = relativeDistance (fun i : I₀ => actualInput i.1)
            (fun i : I₀ => correctedWord i.1) := heq.symm
        _ = relativeDistance (fun i : I => word i) (fun i : I => corrected i) := by
          show relativeDistance (fun i : I₀ => actualInput i.1)
              (fun i : I₀ => correctedWord i.1) =
            relativeDistance (fun p : Fin rep × I₀ => actualInput p.2.1)
              (fun p : Fin rep × I₀ => correctedWord p.2.1)
          exact hrepeat.symm
        _ = ((Finset.univ.filter (fun i : I => word i ≠ corrected i)).card : ℝ) /
            Fintype.card I := by
          simp [relativeDistance, hammingDistance]
    · intro hpne
      simpa [actual] using hline.2 hpne
  let encode := binarySymbolEncode hbits
  have hencode : Function.Injective encode := by
    intro x y hxy
    exact Fin.castLE_injective hbits hxy
  let : DecidablePred (fun s : S =>
      localInputTag s ∧ source s ≠ candidate s) := fun s => Classical.propDecidable _
  let : DecidablePred (fun s : S =>
      localInputTag s) := fun s => Classical.propDecidable _
  let : DecidablePred (fun s : S =>
      localProofTag s ∧ source s ≠ candidate s) := fun s => Classical.propDecidable _
  let : DecidablePred (fun s : S =>
      localProofTag s) := fun s => Classical.propDecidable _
  have hsplitLocal := bundledPhysicalShort_localClaim85CategorySplitRep
    (F := F) (A := bundledPhysicalAlgebraicQuerySlot F h) (I := I) hl source candidate
    encode hencode actual p p₀ word corrected τ hsourceField hcandidateField hsourceInput
    hcandidateInput hIRepPos hrepair'
  have hInputNum :
      (Finset.univ.filter (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
        localInputTag s ∧ source s ≠ candidate s)).card =
      (Finset.univ.filter (fun i : Fin N =>
        localInputTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [source, candidate, Equiv.apply_symm_apply] using
      (card_filter_equivFin eQ (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
        localInputTag s ∧ uLocal (eQ s) ≠ cLocal (eQ s)))
  have hInputDen :
      (Finset.univ.filter (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
        localInputTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localInputTag (eQ.symm i))).card := by
    exact card_filter_equivFin eQ (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
      localInputTag s)
  have hProofNum :
      (Finset.univ.filter (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
        localProofTag s ∧ source s ≠ candidate s)).card =
      (Finset.univ.filter (fun i : Fin N =>
        localProofTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card := by
    simpa only [source, candidate, Equiv.apply_symm_apply] using
      (card_filter_equivFin eQ (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
        localProofTag s ∧ uLocal (eQ s) ≠ cLocal (eQ s)))
  have hProofDen :
      (Finset.univ.filter (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
        localProofTag s)).card =
      (Finset.univ.filter (fun i : Fin N => localProofTag (eQ.symm i))).card := by
    exact card_filter_equivFin eQ (fun s : bundledPhysicalAlgebraicQuerySlot F h ⊕ (F ⊕ I) =>
      localProofTag s)
  have hcat :
      (τ ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localInputTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localInputTag (eQ.symm i))).card) ∨
      ((Fintype.card F : ℝ) /
          (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) *
            (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N =>
          localProofTag (eQ.symm i) ∧ uLocal i ≠ cLocal i)).card : ℝ) /
          (Finset.univ.filter (fun i : Fin N => localProofTag (eQ.symm i))).card) := by
    simpa only [hInputNum, hInputDen, hProofNum, hProofDen] using hsplitLocal
  have hInputPcard : 0 < (Finset.univ.filter PI).card := by
    have hIpos' : 0 < Nat.card I := by
      rw [Nat.card_eq_fintype_card]; exact hIRepPos
    have hInonempty : Nonempty I := (Nat.card_pos_iff.mp hIpos').1
    let i : I := Classical.choice hInonempty
    let s : S := Sum.inr (Sum.inr i)
    have hs : localInputTag s := by simp [s, localInputTag]
    have hPs : PI (e s) := by
      change localInputTag (e.symm (e s))
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa [PI] using hPs⟩
  have hProofPcard : 0 < (Finset.univ.filter P).card := by
    let s : S := Sum.inl (Sum.inl 0)
    have hs : localProofTag s := by simp [s, localProofTag]
    have hPs : P (e s) := by
      change localProofTag (e.symm (e s))
      rw [e.symm_apply_apply]
      exact hs
    apply Finset.card_pos.mpr
    exact ⟨e s, by simpa [P] using hPs⟩
  have hweighted := bundledPhysicalShort_weightedClaim85CategorySplitRep
    (F := F) (A := bundledPhysicalAlgebraicQuerySlot F h) (I := I)
    (X := Unit) (Rand := AlgebraicTestRandom F Y l 0 h pivot)
    (K := K) (proofLen := bundledProofLength F 1) (bundleBits := bundleBits)
    (queryCount := factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h))
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) (N := N) (t := t)
    Vsym () r eQ T hRepeat' hV hPInput hPProof ht hInput hProof hbits
    (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c
    uLocal cLocal hUCompat hCCompat hUDecode hCDecode hInputPcard hProofPcard hcat
  simpa [Vsym, bundledPhysicalShortSymbolQueryVerifierRep] using hweighted

set_option maxHeartbeats 24000000 in
/-- Averaging the carrier-weighted lower bound over a good set of randomness of probability at
least `1 - samplingDelta / 3`, with the exact carrier `Aalg + |F| + rep·K`: the average of
`lower r` over good `r` (and `0` elsewhere) is at least `uniform * (1 - samplingDelta / 3)`. -/
theorem bundledPhysicalShort_goodLine_weightedCarrier_avg_geRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (good : AlgebraicTestRandom F Y l 0 h pivot → Prop)
    (hgood : 1 - samplingDelta / 3 ≤ Probability.eventProb good)
    (beta : ℝ) (hbeta : 0 ≤ beta) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
    let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let inputLower : ℝ := inputFarDelta - samplingDelta / 324
    let m : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
    let carrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
    let uniform : ℝ :=
      min
        (beta * ((Fintype.card F : ℝ) / carrier /
          (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)))
        ((Fintype.card F : ℝ) / carrier /
          (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * m * inputLower))
    let lower : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      min
        (beta *
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V () r).card : ℝ) / total *
            ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ))))
        (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card : ℝ) / total * inputLower)
    letI : DecidablePred good := fun _ => Classical.propDecidable _
    uniform * (1 - samplingDelta / 3) ≤
      Probability.avg (fun r => if good r then lower r else 0) := by
  classical
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let inputEvent := inputLocationEvent assignmentPoint
  let mismatchEvent := inputMismatchEvent assignmentPoint
    (fun i : Fin K => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let m : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let carrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
  let qProof : ℝ := (proofRepeat : ℝ) / 2
  let qInput : ℝ := (inputRepeat : ℝ) * m * inputLower
  let coef : ℝ := (Fintype.card F : ℝ) / carrier / (inputRepeat + proofRepeat : ℝ)
  let uniform : ℝ := min (beta * (coef * qProof)) (coef * qInput)
  let lower : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    min
      (beta *
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card : ℝ) / total *
          ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ))))
      (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total * inputLower)
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hF : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hsum : 0 < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast (show 0 < inputRepeat + proofRepeat by omega)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have htotal : 0 < (total : ℝ) := by
    dsimp [total, weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQ (by omega : 0 < inputRepeat + proofRepeat)
  have hmargin_nonneg : 0 ≤ m := by
    dsimp [m]
    positivity
  have hinputLower : 0 ≤ inputLower := by
    dsimp [inputLower]
    nlinarith [hsamplingDelta, hinput_lt]
  have hqInput : 0 ≤ qInput := by
    dsimp [qInput]
    exact mul_nonneg (mul_nonneg (by positivity) hmargin_nonneg) hinputLower
  have hqProof : 0 ≤ qProof := by
    dsimp [qProof]
    positivity
  have hcarrier : 0 < carrier := by
    dsimp [carrier]
    positivity
  have hpoint_good : ∀ r, good r → uniform ≤ lower r := by
    intro r hr
    dsimp [lower]
    let I₀ := proximityInputSlot direction pivot r.lowLine assignmentPoint
    let I := proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint
    let S := bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    let : Finite I₀ :=
      Finite.of_injective
        (proximityInputWitness (direction := direction) (pivot := pivot)
          (line := r.lowLine) (assignmentPoint := assignmentPoint))
        (proximityInputWitness_injective hinj)
    let : Fintype I₀ := Fintype.ofFinite _
    let : Fintype I := by
      show Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint)
      unfold proximityInputSlotRep
      infer_instance
    have hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep)
      direction pivot assignmentPoint r hinj
    have hRepeat' : N * t = factorialQueryCount M := by
      simpa [N, t, M] using hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have hNpos : 0 < N := Nat.pos_of_mul_pos_right hprod
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hPcard := bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
    have hIcard := bundledPhysicalShort_weightedInputCarrier_cardRep (rep := rep)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
    -- At ambient dimension one the sampled line is the whole space, so the input slot of the
    -- proximity test is the full input domain, repeated `rep` times. This is the weighting of
    -- Remark 7.3: the input-slot density is `rep * K / |F|`, adjustable through `rep`, instead
    -- of the fixed `K / |F|`. The relative distance `inputLower ≈ δ` on that slot is accounted
    -- for separately.
    have hIfull : Nat.card I = rep * K :=
      proximityInputSlotRep_card_dim_one rep r.lowLine (hdir r.lowLine) assignmentPoint
    have hIlower : (Fintype.card F : ℝ) * m ≤ (Nat.card I : ℝ) := by
      rw [hIfull]
      dsimp [m]
      push_cast
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hF)]
    -- The exact query-slot count at ambient dimension one. The general-dimension bound is
    -- `N ≤ Aalg + |F| + rep·|F|` (`bundledPhysicalShortQuerySlot_card_leRep`, which fixes the
    -- query count `M` in the verifier's type); here the input slot has exactly `rep·K` elements
    -- (`hIfull`), so `N = Aalg + |F| + rep·K`. This exact count is needed: the share
    -- `rep·K / (Aalg + |F| + rep·K)` tends to `1` as `rep → ∞`, while
    -- `rep·K / (Aalg + |F| + rep·|F|)` stays below `K / |F|`.
    have hNexact : N = Aalg + Fintype.card F + rep * K := by
      have hstep : Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
          assignmentPoint r) =
          Nat.card (bundledPhysicalAlgebraicQuerySlot F h) + (Nat.card F + Nat.card I) := by
        show Nat.card (bundledPhysicalAlgebraicQuerySlot F h ⊕
            (F ⊕ proximityInputSlotRep (rep := rep) direction pivot r.lowLine
              assignmentPoint)) = _
        simp only [Nat.card_sum]
        ring
      have hAalgNat : Nat.card (bundledPhysicalAlgebraicQuerySlot F h) = Aalg :=
        Nat.card_eq_fintype_card
      have hFNat : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
      show N = _
      rw [show N = _ from hstep, hAalgNat, hFNat, hIfull]
      ring
    have hNbound : N ≤ Aalg + Fintype.card F + rep * K := le_of_eq hNexact
    have hPcard' :
        (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card = proofRepeat * t * (Aalg + Fintype.card F) := by
      change (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card = proofRepeat * t * (Aalg + Fintype.card F) at hPcard
      exact hPcard
    have hIcard' :
        (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card = inputRepeat * t * Nat.card I := by
      change (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card = inputRepeat * t * Nat.card I at hIcard
      exact hIcard
    have hproofSplit := weightedCarrier_proofTerm_lower_of_carrierBound
      (fieldCard := Fintype.card F) (algebraicCard := Aalg)
      (carrierBound := Aalg + Fintype.card F + rep * K)
      (queryCard := N)
      (queryCount := factorialQueryCount M) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) (repeatCount := t)
      (proofCard := (weightedProofCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V () r).card)
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)) hNpos
      hNbound (by omega)
      (by exact Nat.factorial_pos _) hRepeat' hPcard'
    have hinputSplit := weightedCarrier_inputTerm_lower_of_carrierBound
      (fieldCard := Fintype.card F)
      (carrierBound := Aalg + Fintype.card F + rep * K)
      (queryCard := N)
      (queryCount := factorialQueryCount M) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) (repeatCount := t)
      (inputCard := (weightedInputCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V () r).card)
      (inputSlotCard := Nat.card I) (m := m) (inputLower := inputLower)
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)) hNpos
      hNbound (by omega)
      (by exact Nat.factorial_pos _) hRepeat' hIcard' hinputLower
      hmargin_nonneg hIlower
    dsimp [uniform, qProof, qInput, coef, carrier, total, weightedQueryCount]
    refine min_le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_add, Nat.cast_mul] using hproofSplit) hbeta
    · simpa only [Nat.cast_add, Nat.cast_mul] using hinputSplit
  have hpoint : ∀ r, (if good r then uniform else 0) ≤
      (if good r then lower r else 0) := by
    intro r
    by_cases hr : good r
    · simp only [ite_eq_left hr]
      exact hpoint_good r hr
    · simp [hr]
  have hmasked : Probability.avg (fun r => if good r then uniform else 0) ≤
      Probability.avg (fun r => if good r then lower r else 0) := Probability.avg_le_avg hpoint
  have hindicator : Probability.avg (fun r => if good r then 1 else 0) =
      Probability.eventProb good := by
    rfl
  have havguniform : Probability.avg (fun r => if good r then uniform else 0) =
      uniform * Probability.eventProb good := by
    calc
      Probability.avg (fun r => if good r then uniform else 0) =
          Probability.avg (fun r => uniform * (if good r then 1 else 0)) := by
        apply congrArg Probability.avg
        funext r
        by_cases hr : good r <;> simp [hr]
      _ = uniform * Probability.avg (fun r => if good r then 1 else 0) := by
        rw [Probability.avg_mul_left]
      _ = uniform * Probability.eventProb good := by rw [hindicator]
  have huniform_nonneg : 0 ≤ uniform := by
    dsimp [uniform]
    refine le_min (mul_nonneg hbeta ?_) ?_
    · dsimp [coef, qProof, carrier]
      positivity
    · dsimp [coef, qInput, carrier]
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by positivity) hmargin_nonneg) hinputLower)
  calc
    uniform * (1 - samplingDelta / 3) ≤ uniform * Probability.eventProb good :=
      mul_le_mul_of_nonneg_left hgood huniform_nonneg
    _ = Probability.avg (fun r => if good r then uniform else 0) := havguniform.symm
    _ ≤ Probability.avg (fun r => if good r then lower r else 0) := hmasked

set_option maxHeartbeats 24000000 in
/-- The input case of Claim 8.5, averaged, for the carrier with repeated input queries: if the
repair event holds on the low line of every randomness in a set `good` of probability at least
`1 - samplingDelta / 3`, then the expected binary distance to acceptance of the exact weighted
verifier is at least `uniform * (1 - samplingDelta / 3)`, where `uniform` is the minimum of the
proof-side and input-side bounds for the carrier `Aalg + |F| + rep·K`. -/
theorem bundledPhysicalShort_goodLine_weightedDistance_avg_geRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (correctedWord : Fin K → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (good : AlgebraicTestRandom F Y l 0 h pivot → Prop)
    (hgood : 1 - samplingDelta / 3 ≤ Probability.eventProb good)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof
            (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : AlgebraicTestRandom F Y l 0 h pivot → Polynomial F)
    (hcorrected : ∀ r, good r →
      ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
        ∀ t : F,
          assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((p₀ r).eval t) ⟨2, by omega⟩)
              then 1 else 0)
    (hrepair : ∀ r, good r → claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot r.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀ r)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent assignmentPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent assignmentPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound (inputFarDelta - samplingDelta / 324) r.lowLine)
    (hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).Nonempty) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
    let inputLower : ℝ := inputFarDelta - samplingDelta / 324
    let m : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
    let carrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
    let uniform : ℝ :=
      min
        (spielmanRobustFactor bundleBits *
          ((Fintype.card F : ℝ) / carrier / (inputRepeat + proofRepeat : ℝ) *
            ((proofRepeat : ℝ) / 2)))
        ((Fintype.card F : ℝ) / carrier / (inputRepeat + proofRepeat : ℝ) *
          ((inputRepeat : ℝ) * m * inputLower))
    letI : DecidablePred good := fun _ => Classical.propDecidable _
    uniform * (1 - samplingDelta / 3) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z r) := by
  classical
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let inputEvent := inputLocationEvent assignmentPoint
  let mismatchEvent := inputMismatchEvent assignmentPoint
    (fun i : Fin K => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let m : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let carrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
  let coef : ℝ := (Fintype.card F : ℝ) / carrier / (inputRepeat + proofRepeat : ℝ)
  let factor : ℝ := spielmanRobustFactor bundleBits
  let uniform : ℝ :=
    min (factor * (coef * ((proofRepeat : ℝ) / 2)))
      (coef * ((inputRepeat : ℝ) * m * inputLower))
  let lower : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
    min
      (factor *
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card : ℝ) / total *
          ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ))))
      (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total * inputLower)
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, bundledPhysicalShortQueryCountRep, factorialQueryCount]
    exact Nat.factorial_pos _
  have hC' : ∀ r, Set.Nonempty {c | V.acceptLocal () r c ∧ V.queryCompatible () r c} := by
    intro r
    rcases hC r with ⟨c, hc⟩
    exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
  have hcarrierLower := bundledPhysicalShort_goodLine_weightedCarrier_avg_geRep (rep := rep) (hrep := hrep)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound)
    basis hh4 hl assignmentPoint hinj hcard hbits hInput hProof nodes direction pivot
    nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z correctedWord hdir
    hsamplingDelta hinput_lt good hgood factor spielmanRobustFactor_nonneg
  have hfixed : ∀ r, (if good r then lower r else 0) ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA () z r := by
    intro r
    by_cases hr : good r
    · simp only [ite_eq_left hr]
      let I₀ := proximityInputSlot direction pivot r.lowLine assignmentPoint
      let I := proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint
      let inputCarrier := weightedInputCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V () r
      by_cases hI : 0 < inputCarrier.card
      ·
        have hIcard := bundledPhysicalShort_weightedInputCarrier_cardRep (rep := rep)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
        have hIpos : 0 < Nat.card I := by
          have hprod : 0 < inputRepeat * factorialQueryRepeat M
              (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) *
              Nat.card I := by
            rw [← hIcard]
            exact hI
          exact Nat.pos_of_mul_pos_left hprod
        have hI₀pos : 0 < Nat.card I₀ := by
          have : Nat.card I₀ = K :=
            proximityInputSlot_card_dim_one r.lowLine (hdir r.lowLine) assignmentPoint
          omega
        have hPcard := bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
        have hPpos : 0 <
            (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V () r).card := by
          have ht : 0 < factorialQueryRepeat M
              (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) := by
            apply Nat.pos_of_mul_pos_left
            rw [bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep) direction pivot assignmentPoint r hinj]
            exact hQ
          have hpt : 0 < proofRepeat * factorialQueryRepeat M
              (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot assignmentPoint r)) :=
            Nat.mul_pos hProof ht
          rw [hPcard]
          exact Nat.mul_pos hpt (by positivity)
        let u₀ := V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r
        have hC' : Set.Nonempty {c | V.acceptLocal () r c ∧ V.queryCompatible () r c} := by
          rcases hC r with ⟨c, hc⟩
          exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
        have hbase : ∀ c, V.acceptLocal () r c → V.queryCompatible () r c →
            ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V () r).card : ℝ) / total *
                ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ)) ≤
              weightedProofContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                V () r u₀ c ∨
            ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V () r).card : ℝ) / total * inputLower ≤
              weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                V () r u₀ c := by
          intro c hacc hcompat
          have hc : c ∈ exactWeightedAcceptingBaseCandidates V () r := by
            simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hacc, hcompat⟩
          have hcat := bundledPhysicalShort_goodLine_weightedCategorySplitRep (rep := rep) (hrep := hrep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) basis hh4 hl assignmentPoint hinj hcard hbits hInput hProof
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z r
            (hdir r.lowLine) decodedAt hdecodeAt (p₀ r) correctedWord
            (hcorrected r hr) (hrepair r hr) c hc hI₀pos
          have hweightP : 0 ≤
              ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                V () r).card : ℝ) / total := by positivity
          have hweightI : 0 ≤
              ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                V () r).card : ℝ) / total := by positivity
          rcases hcat with hin | hp
          · right
            have hcontrib := weightedInputContribution_eq_weight_mul_relativeDistance
              V hQ hInput hProof () r u₀ c
              (by simpa [inputCarrier] using hI)
            rw [hcontrib]
            exact mul_le_mul_of_nonneg_left hin hweightI
          · left
            have hcontrib := weightedProofContribution_eq_weight_mul_relativeDistance
              V hQ hInput hProof () r u₀ c hPpos
            rw [hcontrib]
            exact mul_le_mul_of_nonneg_left (by simpa [Aalg] using hp) hweightP
        have hdist := exactWeightedBinaryLocalDistToAccept_ge_of_separate_contributions
          V hQ hK hProofLen hInput hProof hA () z r
          (proofLower :=
            ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V () r).card : ℝ) / total *
              ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ)))
          (inputLower :=
            ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V () r).card : ℝ) / total * inputLower)
          hC' hbase
        simpa [lower, factor, u₀] using hdist
      · have hIzero :
          (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V () r).card = 0 := by
          simpa [inputCarrier] using (Nat.eq_zero_of_not_pos hI)
        have hproofNonneg : 0 ≤
            ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V () r).card : ℝ) / total *
              ((Fintype.card F : ℝ) / (Aalg + Fintype.card F) * (1 / 2 : ℝ)) := by
          positivity
        have hlower : lower r = 0 := by
          dsimp [lower]
          rw [hIzero]
          simp only [Nat.cast_zero, zero_div, zero_mul]
          exact min_eq_right (mul_nonneg spielmanRobustFactor_nonneg hproofNonneg)
        rw [hlower]
        exact RobustLTC.distanceToCode_nonneg _ _
    · simp [hr]
      exact RobustLTC.distanceToCode_nonneg _ _
  have hρ : uniform * (1 - samplingDelta / 3) ≤ Probability.avg
      (fun r => if good r then lower r else 0) := hcarrierLower
  have hfinal : Probability.avg (fun r => if good r then lower r else 0) ≤
      Probability.avg (fun r => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA () z r) :=
    Probability.avg_le_avg hfixed
  simpa [V, hProofLen, Aalg, M, total, inputLower, m, carrier, coef, factor, uniform, lower,
    bundledPhysicalShortQueryCountRep] using hρ.trans hfinal

/-- The case split for the bundled Section 8.3 verifier with repeated input queries; its
statement is the same as `bundledPhysicalShortSixWayCase`. Either there are polynomials `A`,
`P` (with `P` of total degree at most `constraintDegree`) such that one of the physical
alternatives holds (a table is `8ε`-far from low degree, a terminal constraint fails, a
zero-propagation equation fails, or an edge constraint fails with degree-bounded residuals), or
the input alternative of Claim 8.5 holds. -/
def bundledPhysicalShortSixWayCaseRep
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2) : Prop :=
  (∃ A : Fin l → MvPolynomial (Fin 1) F,
    ∃ P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
      (∀ i j b, (P i j b).totalDegree ≤ constraintDegree) ∧
      (((∃ i,
          (8 * ε : ℝ) ≤
            distanceToCode
              {v : (Fin 1 → F) → F |
                ∃ Q : MvPolynomial (Fin 1) F,
                  Q.totalDegree ≤ assignmentDegree ∧
                    v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
        (∃ i j b,
          (8 * ε : ℝ) ≤
            distanceToCode
              {v : (Fin 1 → F) → F |
                ∃ Q : MvPolynomial (Fin 1) F,
                  Q.totalDegree ≤ constraintDegree ∧
                    v = fun x => MvPolynomial.eval x Q} (constraint i j b))) ∨
        commonTwoIndexTerminalAlternative ε constraint P ∨
        (∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
          relativeDistance (constraint i j.succ b)
              (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
          relativeDistance (constraint i j.castSucc b)
              (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
          ¬ zeroPropagationEquation nodes j
            (fun x => MvPolynomial.eval x (P i j.castSucc b))
            (fun x => MvPolynomial.eval x (P i j.succ b))) ∨
        (∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
          relativeDistance (constraint i 0 0)
              (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
          relativeDistance (constraint i 0 1)
              (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
          relativeDistance (assignment i)
              (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
          Probability.eventProb (fun x : Fin 1 → F =>
            bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
                (assignmentSlot (nextLayer i)) ≠
              MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
          Probability.eventProb (fun x : Fin 1 → F =>
            bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
                (assignmentSlot (nextLayer i)) ≠
              MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
          (¬ ∀ x : Fin 1 → F,
            (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
              (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
               edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))) ∧
          (∀ x : Fin 1 → F,
            (q₀ i).eval (x 0) =
              MvPolynomial.eval x (P i 0 0) -
                edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                  (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                  (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
          (∀ x : Fin 1 → F,
            (q₁ i).eval (x 0) =
              MvPolynomial.eval x (P i 0 1) -
                edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                  (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                  (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
          (q₀ i).natDegree ≤ constraintDegree ∧ (q₁ i).natDegree ≤ constraintDegree))) ∨
  (∃ correctedWord : Fin K → Fin 2,
    inputFarDelta ≤
        relativeDistance
          (fun i : Fin K => eccBoolToFinTwo (binaryExtractInput z i))
          correctedWord ∧
    Probability.eventProb (inputLocationEvent assignmentPoint) ≤ (1 / 2 : ℝ) ∧
    ∃ good : AlgebraicTestRandom F Y l 0 h pivot → Prop,
      (1 - samplingDelta / 3 ≤ Probability.eventProb good) ∧
      (∀ r, good r →
        (inputFarDelta - samplingDelta / 648) *
            Probability.eventProb (inputLocationEvent assignmentPoint) ≤
          finiteFieldLineEventDensity
            (inputMismatchEvent assignmentPoint
              (fun i : Fin K => eccBoolToFinTwo (binaryExtractInput z i))
              correctedWord)
            direction (r.lowLine.1, r.lowLine.2.1)) ∧
      ∃ p₀ : AlgebraicTestRandom F Y l 0 h pivot → Polynomial F,
        (∀ r, good r →
          ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
            ∀ t : F,
              assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
                correctedWord i.1 =
                  if zmodTwoToBool (basis.repr ((p₀ r).eval t) ⟨2, by omega⟩)
                  then 1 else 0) ∧
        (∀ r, good r → claim85LocalRepairEvent
          (fun _ t => decodedAt (canonicalLinePoint direction pivot r.lowLine t)
            (assignmentSlot ⟨0, hl⟩))
          (fun _ => p₀ r)
          (fun s => claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity
              (inputLocationEvent assignmentPoint) direction (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (inputMismatchEvent assignmentPoint
                (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
              direction (s.1, s.2.1)) s)
          degreeBound (inputFarDelta - samplingDelta / 324) r.lowLine))

/-- The six-way robustness threshold for the bundled Section 8.3 verifier with `rep`-fold
repeated input queries: the minimum of the thresholds for a malformed proof symbol, a table far
from low degree, a terminal, zero-propagation or edge failure, and the input case. -/
def bundledPhysicalShortWeightedRobustThresholdRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    : ℝ :=
  let carrier : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
      rep * Fintype.card F : ℕ) : ℝ)
  -- The proof-side terms use the padded carrier `Aalg + |F| + rep·|F|`, which matches the query
  -- count `bundledPhysicalShortQueryCountRep` of the verifier. The input term uses the exact
  -- carrier `Aalg + |F| + rep·K`: at ambient dimension one the input slot has exactly `rep·K`
  -- elements (`proximityInputSlotRep_card_dim_one`), so this carrier is the one in the bound
  -- `bundledPhysicalShort_goodLine_weightedCarrier_avg_geRep`. Its input share
  -- `rep·K / inputCarrier` tends to `1` as `rep → ∞`, whereas with the padded carrier the share
  -- `rep·K / (Aalg + |F| + rep·|F|)` stays below `K / |F|`.
  let inputCarrier : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
      rep * K : ℕ) : ℝ)
  let totalRepeats : ℝ := (inputRepeat + proofRepeat : ℝ)
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let factor : ℝ := spielmanRobustFactor bundleBits
  let badThreshold : ℝ := factor * beta
  let lowThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) *
      (1 - 9 * ε)))
  let zeroThreshold : ℝ := factor *
    (beta * ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
      (((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2)))
  let edgeThreshold : ℝ := factor *
    (beta * (Fintype.card F : ℝ) *
      ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    min
      (factor * ((Fintype.card F : ℝ) / inputCarrier / totalRepeats * ((proofRepeat : ℝ) / 2)))
      ((Fintype.card F : ℝ) / inputCarrier / totalRepeats *
        ((inputRepeat : ℝ) * inputMargin * inputLower)) *
      (1 - samplingDelta / 3)
  min badThreshold (min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold))))

/-- The five-way threshold: `bundledPhysicalShortWeightedRobustThresholdRep` without the
malformed-symbol term.

The term `badThreshold` of the six-way threshold covers the case that some queried proof block
does not decode to a bundle symbol. It only certifies that *one* of the `carrier` queried
positions must change, so it is of order `1 / carrier`, far below every other term. The paper
has no such case: its binary proof oracle is the pair `(Π(x), Υ(x))`, whose first component is
always a bundle symbol. When the bundle alphabet has exactly `2 ^ bundleBits` elements the same
holds here (`bundledProof_no_invalid_symbol_of_card_eq`), and the robustness bound is the five-way
minimum. -/
def bundledPhysicalShortWeightedRobustThresholdValidRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    : ℝ :=
  let carrier : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
      rep * Fintype.card F : ℕ) : ℝ)
  let inputCarrier : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
      rep * K : ℕ) : ℝ)
  let totalRepeats : ℝ := (inputRepeat + proofRepeat : ℝ)
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let factor : ℝ := spielmanRobustFactor bundleBits
  let lowThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) *
      (1 - 9 * ε)))
  let zeroThreshold : ℝ := factor *
    (beta * ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
      (((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2)))
  let edgeThreshold : ℝ := factor *
    (beta * (Fintype.card F : ℝ) *
      ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    min
      (factor * ((Fintype.card F : ℝ) / inputCarrier / totalRepeats * ((proofRepeat : ℝ) / 2)))
      ((Fintype.card F : ℝ) / inputCarrier / totalRepeats *
        ((inputRepeat : ℝ) * inputMargin * inputLower)) *
      (1 - samplingDelta / 3)
  min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold)))

/-- The six-way threshold is at most the five-way one, since it is the minimum of the
malformed-symbol term and the five-way threshold. -/
theorem bundledPhysicalShortWeightedRobustThreshold_le_validRep (rep : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ} :
    bundledPhysicalShortWeightedRobustThresholdRep (rep := rep) (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) :=
  min_le_right _ _

set_option maxHeartbeats 60000000 in
/-- Robustness of the bundled Section 8.3 verifier with repeated input queries, when the proof
part of `z` decodes everywhere to the tables `assignment` and `constraint`: under the case split
for these tables, the expected binary distance to acceptance of the exact weighted verifier is
at least the five-way threshold `bundledPhysicalShortWeightedRobustThresholdValidRep`. -/
theorem bundledPhysicalShort_validGlobal_weightedBinaryDistance_avg_ge_of_sixWayRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof
            (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (hcase :
      (∃ A : Fin l → MvPolynomial (Fin 1) F,
        ∃ P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F,
          (∀ i j b, (P i j b).totalDegree ≤ constraintDegree) ∧
          (((∃ i,
              (8 * ε : ℝ) ≤
                distanceToCode
                  {v : (Fin 1 → F) → F |
                    ∃ Q : MvPolynomial (Fin 1) F,
                      Q.totalDegree ≤ assignmentDegree ∧
                        v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
            (∃ i j b,
              (8 * ε : ℝ) ≤
                distanceToCode
                  {v : (Fin 1 → F) → F |
                    ∃ Q : MvPolynomial (Fin 1) F,
                      Q.totalDegree ≤ constraintDegree ∧
                        v = fun x => MvPolynomial.eval x Q} (constraint i j b))) ∨
            commonTwoIndexTerminalAlternative ε constraint P ∨
            (∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
              relativeDistance (constraint i j.succ b)
                  (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
              relativeDistance (constraint i j.castSucc b)
                  (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
              ¬ zeroPropagationEquation nodes j
                (fun x => MvPolynomial.eval x (P i j.castSucc b))
                (fun x => MvPolynomial.eval x (P i j.succ b))) ∨
            (∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
              relativeDistance (constraint i 0 0)
                  (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
              relativeDistance (constraint i 0 1)
                  (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
              relativeDistance (assignment i)
                  (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
              Probability.eventProb (fun x : Fin 1 → F =>
                bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
                    (assignmentSlot (nextLayer i)) ≠
                  MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
              Probability.eventProb (fun x : Fin 1 → F =>
                bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
                    (assignmentSlot (nextLayer i)) ≠
                  MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
              (¬ ∀ x : Fin 1 → F,
                (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
                  (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                    (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                    (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
                   edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                    (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                    (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))) ∧
              (∀ x : Fin 1 → F,
                (q₀ i).eval (x 0) =
                  MvPolynomial.eval x (P i 0 0) -
                    edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                      (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                      (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
              (∀ x : Fin 1 → F,
                (q₁ i).eval (x 0) =
                  MvPolynomial.eval x (P i 0 1) -
                    edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                      (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                      (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
              (q₀ i).natDegree ≤ constraintDegree ∧ (q₁ i).natDegree ≤ constraintDegree))) ∨
      (∃ correctedWord : Fin K → Fin 2,
        inputFarDelta ≤
            relativeDistance
              (fun i : Fin K => eccBoolToFinTwo (binaryExtractInput z i))
              correctedWord ∧
        Probability.eventProb (inputLocationEvent assignmentPoint) ≤ (1 / 2 : ℝ) ∧
        ∃ good : AlgebraicTestRandom F Y l 0 h pivot → Prop,
          (1 - samplingDelta / 3 ≤ Probability.eventProb good) ∧
          (∀ r, good r →
            (inputFarDelta - samplingDelta / 648) *
                Probability.eventProb (inputLocationEvent assignmentPoint) ≤
              finiteFieldLineEventDensity
                (inputMismatchEvent assignmentPoint
                  (fun i : Fin K => eccBoolToFinTwo (binaryExtractInput z i))
                  correctedWord)
                direction (r.lowLine.1, r.lowLine.2.1)) ∧
          ∃ p₀ : AlgebraicTestRandom F Y l 0 h pivot → Polynomial F,
            (∀ r, good r →
              ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
                ∀ t : F,
                  assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
                    correctedWord i.1 =
                      if zmodTwoToBool (basis.repr ((p₀ r).eval t) ⟨2, by omega⟩)
                      then 1 else 0) ∧
            (∀ r, good r → claim85LocalRepairEvent
              (fun _ t => decodedAt (canonicalLinePoint direction pivot r.lowLine t)
                (assignmentSlot ⟨0, hl⟩))
              (fun _ => p₀ r)
              (fun s => claim85InputRepairDistance
                (fun s => finiteFieldLineEventDensity
                  (inputLocationEvent assignmentPoint) direction (s.1, s.2.1))
                (fun s => finiteFieldLineEventDensity
                  (inputMismatchEvent assignmentPoint
                    (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
                  direction (s.1, s.2.1)) s)
              degreeBound (inputFarDelta - samplingDelta / 324) r.lowLine))) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z r) := by
  classical
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let cardDen : ℝ := ((Aalg + Fintype.card F : ℕ) : ℝ)
  let total : ℝ := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let carrier : ℝ := ((Aalg + Fintype.card F + rep * Fintype.card F : ℕ) : ℝ)
  let inputCarrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
  let totalRepeats : ℝ := (inputRepeat + proofRepeat : ℝ)
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let factor : ℝ := spielmanRobustFactor bundleBits
  let lowThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) *
      (1 - 9 * ε)))
  let zeroThreshold : ℝ := factor *
    (beta * ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
      (((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2)))
  let edgeThreshold : ℝ := factor *
    (beta * (Fintype.card F : ℝ) *
      ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    min
      (factor * ((Fintype.card F : ℝ) / inputCarrier / totalRepeats * ((proofRepeat : ℝ) / 2)))
      ((Fintype.card F : ℝ) / inputCarrier / totalRepeats *
        ((inputRepeat : ℝ) * inputMargin * inputLower)) *
      (1 - samplingDelta / 3)
  let rho : ℝ := min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold)))
  let binaryDistance : ℝ := Probability.avg (fun r =>
    binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA () z r)
  have hthreshold :
      bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (h := h) (bundleBits := bundleBits)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) = rho := by
    rfl
  rw [hthreshold]
  change rho ≤ binaryDistance
  have hC : ∀ r, (exactWeightedAcceptingBaseCandidates V () r).Nonempty := by
    intro r
    simpa [V] using
      (bundledPhysicalShort_exactWeightedAcceptingBaseCandidates_nonempty_of_physicalRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
        hCphysical r)
  have hcarrierPoint : ∀ r, beta ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () r).card : ℝ) / total * (1 / cardDen) := by
    intro r
    simpa [beta, carrier, cardDen, total, M, Aalg, V, bundledPhysicalShortQueryCountRep] using
      (bundledPhysicalShort_weightedProofCarrier_pointwise_lowerRep (rep := rep)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hInput hProof
        nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r)
  have hfieldMass : ∀ (i : Fin l) (b : Fin 2) (r : AlgebraicTestRandom F Y l 0 h pivot),
      let dLow : ℝ := distanceToCode
        (bundledLowDegreeCode (F := F) (l := l) (m := 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
        (fun t : F => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))
      let dEdge : ℝ := distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))
      let dZero : ℝ := distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes w}
        (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
      let dIdentity : ℝ := distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b))
      let branchMass : ℝ :=
        (Fintype.card F : ℝ) * dLow +
          (Fintype.card F : ℝ) * dEdge +
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero +
          (Fintype.card F : ℝ) * dIdentity
      branchMass ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)) := by
    intro i b r
    have hCfield :
        (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty := by
      rcases hCphysical r with ⟨w, hw⟩
      change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
        nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r (fun q => w (Fintype.equivFin _ q)) at hw
      rcases hw with ⟨bundleView, hdecode, hfield⟩
      exact ⟨bundleView, hfield⟩
    exact bundledPhysicalAlgebraicFieldDistance_ge_componentBranch_sum
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r i b hCfield
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
  have hbranchNonneg : ∀ (i : Fin l) (b : Fin 2) (r : AlgebraicTestRandom F Y l 0 h pivot), 0 ≤
      let dLow : ℝ := distanceToCode
        (bundledLowDegreeCode (F := F) (l := l) (m := 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
        (fun t : F => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))
      let dEdge : ℝ := distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))
      let dZero : ℝ := distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes w}
        (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
      let dIdentity : ℝ := distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b))
      (Fintype.card F : ℝ) * dLow +
        (Fintype.card F : ℝ) * dEdge +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero +
        (Fintype.card F : ℝ) * dIdentity := by
    intro i b r
    dsimp
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg (by positivity) (distanceToCode_nonneg _ _))
          (mul_nonneg (by positivity) (distanceToCode_nonneg _ _)))
        (mul_nonneg
          (div_nonneg (by positivity) (by positivity))
          (distanceToCode_nonneg _ _)))
      (mul_nonneg (by positivity) (distanceToCode_nonneg _ _))
  have hphysicalCase : ∀ (A : Fin l → MvPolynomial (Fin 1) F)
      (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F),
      (∀ i j b, (P i j b).totalDegree ≤ constraintDegree) →
      ((∃ i,
          (8 * ε : ℝ) ≤
            distanceToCode
              {v : (Fin 1 → F) → F |
                ∃ Q : MvPolynomial (Fin 1) F,
                  Q.totalDegree ≤ assignmentDegree ∧
                    v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
        (∃ i j b,
          (8 * ε : ℝ) ≤
            distanceToCode
              {v : (Fin 1 → F) → F |
                ∃ Q : MvPolynomial (Fin 1) F,
                  Q.totalDegree ≤ constraintDegree ∧
                    v = fun x => MvPolynomial.eval x Q} (constraint i j b))) ∨
        commonTwoIndexTerminalAlternative ε constraint P ∨
        (∃ (i : Fin l) (j : Fin 1) (b : Fin 2),
          relativeDistance (constraint i j.succ b)
              (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
          relativeDistance (constraint i j.castSucc b)
              (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
          ¬ zeroPropagationEquation nodes j
            (fun x => MvPolynomial.eval x (P i j.castSucc b))
            (fun x => MvPolynomial.eval x (P i j.succ b))) ∨
        (∃ (i : Fin l) (q₀ q₁ : Fin l → Polynomial F),
          relativeDistance (constraint i 0 0)
              (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
          relativeDistance (constraint i 0 1)
              (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
          relativeDistance (assignment i)
              (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
          Probability.eventProb (fun x : Fin 1 → F =>
            bundledFieldOracle assignment constraint (edgeIdentityNeighbor i x)
                (assignmentSlot (nextLayer i)) ≠
              MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i))) ≤ 8 * ε ∧
          Probability.eventProb (fun x : Fin 1 → F =>
            bundledFieldOracle assignment constraint (edgeNudgeNeighbor edgeNudge i x)
                (assignmentSlot (nextLayer i)) ≠
              MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))) ≤ 8 * ε ∧
          (¬ ∀ x : Fin 1 → F,
            (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
              (edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))),
               edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i))))) ∧
          (∀ x : Fin 1 → F,
            (q₀ i).eval (x 0) =
              MvPolynomial.eval x (P i 0 0) -
                edgeRule₀ (i, x) (MvPolynomial.eval x (A i))
                  (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                  (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
          (∀ x : Fin 1 → F,
            (q₁ i).eval (x 0) =
              MvPolynomial.eval x (P i 0 1) -
                edgeRule₁ (i, x) (MvPolynomial.eval x (A i))
                  (MvPolynomial.eval (edgeIdentityNeighbor i x) (A (nextLayer i)))
                  (MvPolynomial.eval (edgeNudgeNeighbor edgeNudge i x) (A (nextLayer i)))) ∧
          (q₀ i).natDegree ≤ constraintDegree ∧ (q₁ i).natDegree ≤ constraintDegree) →
      (factor * (beta * ((Fintype.card F : ℝ) * (8 * ε))) ≤ binaryDistance ∨
        factor * (beta * ((Fintype.card F : ℝ) *
          (1 - 9 * ε))) ≤
          binaryDistance ∨
        factor * (beta * ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
          (((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
            ((1 - 19 * ε) / 2))) ≤ binaryDistance ∨
        factor * (beta * (Fintype.card F : ℝ) *
          ((1 - 41 * ε) / 5)) ≤
          binaryDistance) := by
    intro A P hdegree hbranch
    obtain ⟨i, b, hselector⟩ :=
      bundledPhysicalAlgebraicVerifier_componentBranchMass_avg_ge_of_corrected_alternatives
        (F := F) (Y := Y) (l := l) (h := h) (d := constraintDegree) (ε := ε)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        hl direction pivot hdir assignment constraint nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ A P hdegree hbranch hroot decodedAt hphysical
    let dLow : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        (bundledLowDegreeCode (F := F) (l := l) (m := 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
        (fun t : F => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r
            (Sum.inl t)))
    let dEdge : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))
    let dZero : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes w}
        (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
    let dIdentity : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b))
    let branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      (Fintype.card F : ℝ) * dLow r +
        (Fintype.card F : ℝ) * dEdge r +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero r +
        (Fintype.card F : ℝ) * dIdentity r
    have hbranchMass :
        ((Fintype.card F : ℝ) * (8 * ε) ≤ Probability.avg branchMass ∨
          (Fintype.card F : ℝ) *
              (1 - 9 * ε) ≤
            Probability.avg branchMass ∨
          ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
              (((Fintype.card (Fin 2 × F) : ℝ) /
                  (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
                ((1 - 19 * ε) / 2)) ≤ Probability.avg branchMass ∨
          (Fintype.card F : ℝ) *
              ((1 - 41 * ε) / 5) ≤
            Probability.avg branchMass) := by
      simpa [branchMass, dLow, dEdge, dZero, dIdentity] using hselector
    have hweighted := bundledPhysicalShort_validGlobal_weightedProofDistance_avg_ge_of_branchMassRep (rep := rep) (hrep := hrep)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof
      hA nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z
      decodedAt hdecodeAt branchMass (hbranchNonneg i b) (hfieldMass i b) hC
      (lowLower := (Fintype.card F : ℝ) * (8 * ε))
      (terminalLower := (Fintype.card F : ℝ) *
        (1 - 9 * ε))
      (zeroLower := ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
        (((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
          ((1 - 19 * ε) / 2)))
      (edgeLower := (Fintype.card F : ℝ) *
        ((1 - 41 * ε) / 5)) hbranchMass
    convert hweighted using 1 <;>
      simp [binaryDistance, V, beta, Aalg, carrier, totalRepeats, factor,
        bundledPhysicalShortQueryCountRep] <;>
      ring_nf
  have hρ_low : rho ≤ lowThreshold := by
    dsimp [rho]
    exact min_le_left _ _
  have hρ_terminal : rho ≤ terminalThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ_zero : rho ≤ zeroThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_edge : rho ≤ edgeThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_input : rho ≤ inputThreshold := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  rcases hcase with hphysicalCase | hinputCase
  · rcases hphysicalCase with ⟨A, P, hdegree, hbranch⟩
    have hphysicalBounds := hphysicalCase A P hdegree hbranch
    rcases hphysicalBounds with hlow | hphysicalBounds
    · exact hρ_low.trans hlow
    · rcases hphysicalBounds with hterminal | hphysicalBounds
      · exact hρ_terminal.trans hterminal
      · rcases hphysicalBounds with hzero | hedge
        · exact hρ_zero.trans hzero
        · exact hρ_edge.trans hedge
  · rcases hinputCase with
      ⟨correctedWord, hinput, hinput_half, good, hgood, hgoodDensity, p₀,
        hcorrected, hrepair⟩
    have hinputBound := bundledPhysicalShort_goodLine_weightedDistance_avg_geRep (rep := rep) (hrep := hrep)
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof
      hA nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z
      correctedWord hdir hsamplingDelta hinput_lt good hgood
      decodedAt hdecodeAt p₀ hcorrected hrepair hC
    have hinputBound' : inputThreshold ≤ binaryDistance := by
      convert hinputBound using 1
    exact hρ_input.trans hinputBound'

set_option maxHeartbeats 60000000 in
/-- Robustness of the bundled Section 8.3 verifier with repeated input queries (Lemma 8.11
aggregate). If every pair of assignment and constraint tables satisfies the case split
`bundledPhysicalShortSixWayCaseRep`, then the expected binary distance to acceptance of the
exact weighted verifier is at least the six-way threshold
`bundledPhysicalShortWeightedRobustThresholdRep`. -/
theorem bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWayRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (hcase : ∀ (assignment' : Fin l → (Fin 1 → F) → F)
      (constraint' : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F),
      bundledPhysicalShortSixWayCaseRep
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (bundleBits := bundleBits) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hl assignmentPoint nodes direction pivot nextLayer edgeNudge
        edgeRule₀ edgeRule₁ assignment' constraint'
        (fun x => bundledPhysicalFieldOracle 1 assignment' constraint' x) z) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    bundledPhysicalShortWeightedRobustThresholdRep (rep := rep) (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z r) := by
  classical
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) :=
    algebraicTestRandom_zero_nonempty pivot hl
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let cardDen : ℝ := ((Aalg + Fintype.card F : ℕ) : ℝ)
  let total : ℝ := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let carrier : ℝ := ((Aalg + Fintype.card F + rep * Fintype.card F : ℕ) : ℝ)
  let inputCarrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
  let totalRepeats : ℝ := (inputRepeat + proofRepeat : ℝ)
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let factor : ℝ := spielmanRobustFactor bundleBits
  let badThreshold : ℝ := factor * beta
  let lowThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) *
      (1 - 9 * ε)))
  let zeroThreshold : ℝ := factor *
    (beta * ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
      (((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2)))
  let edgeThreshold : ℝ := factor *
    (beta * (Fintype.card F : ℝ) *
      ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    min
      (factor * ((Fintype.card F : ℝ) / inputCarrier / totalRepeats * ((proofRepeat : ℝ) / 2)))
      ((Fintype.card F : ℝ) / inputCarrier / totalRepeats *
        ((inputRepeat : ℝ) * inputMargin * inputLower)) *
      (1 - samplingDelta / 3)
  let rho : ℝ := min badThreshold (min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold))))
  let binaryDistance : ℝ := Probability.avg (fun r =>
    binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA () z r)
  have hthreshold :
      bundledPhysicalShortWeightedRobustThresholdRep (rep := rep) (F := F) (K := K)
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (h := h) (bundleBits := bundleBits)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) = rho := by
    rfl
  rw [hthreshold]
  change rho ≤ binaryDistance
  let rawProof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits) := fun p =>
    Fin.ofBits (binaryDecodedProofNearest
      (zeroInputBinaryProof (fun q => z (Fin.natAdd K q))) p)
  rcases bundledPhysicalProof_unbundle_or_invalid hcard 1 rawProof with hbad | hvalid
  · rcases hbad with ⟨p, hp⟩
    let x : Fin 1 → F := (Fintype.equivFin (Fin 1 → F)).symm p
    have hx : bundledProofPosition x = p := by
      simp [x, bundledProofPosition]
    have hbadAt :
        fieldSymbolDecode (F := bundledProofAlphabet F l 1)
          (Fin.ofBits (binaryDecodedProofNearest
            (zeroInputBinaryProof (fun q => z (Fin.natAdd K q)))
            (bundledProofPosition x))) = none := by
      simpa [rawProof, hx] using hp
    have hbadBound := bundledPhysicalShort_invalid_exactWeightedBinaryDistance_avg_geRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof hA nodes direction pivot
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint hCphysical z hdir x hbadAt
    have hpoint : ∀ r, beta ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card : ℝ) / total * (1 / cardDen) := by
      intro r
      simpa [beta, carrier, cardDen, total, M, Aalg, V,
        bundledPhysicalShortQueryCountRep] using
        (bundledPhysicalShort_weightedProofCarrier_pointwise_lowerRep (rep := rep)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hInput hProof
          nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r)
    have hbadAvg : beta ≤ Probability.avg (fun r =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card : ℝ) / total * (1 / cardDen)) := by
      calc
        beta = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot => beta) := by
          exact (Probability.avg_const beta).symm
        _ ≤ _ := Probability.avg_le_avg hpoint
    have hbadBound' : factor * Probability.avg (fun r =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () r).card : ℝ) / total * (1 / cardDen)) ≤ binaryDistance := by
      simpa [factor, binaryDistance, V, hProofLen, M, Aalg, total, cardDen,
        bundledPhysicalShortQueryCountRep] using hbadBound
    calc
      rho ≤ badThreshold := min_le_left _ _
      _ = factor * beta := rfl
      _ ≤ factor * Probability.avg (fun r =>
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V () r).card : ℝ) / total * (1 / cardDen)) :=
        mul_le_mul_of_nonneg_left hbadAvg spielmanRobustFactor_nonneg
      _ ≤ binaryDistance := hbadBound'
  · rcases hvalid with ⟨assignment', constraint', hdecode, _hencode⟩
    let decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1 :=
      bundledPhysicalFieldOracle 1 assignment' constraint'
    have hdecodeAt : ∀ x,
        fieldSymbolDecode (F := bundledProofAlphabet F l 1)
          (Fin.ofBits (binaryDecodedProofNearest
            (zeroInputBinaryProof (fun q => z (Fin.natAdd K q)))
            (bundledProofPosition x))) = some (decodedAt x) := by
      intro x
      simpa [rawProof, decodedAt] using hdecode x
    have hphysical : ∀ x,
        bundledPhysicalFieldOracle 1 assignment' constraint' x = decodedAt x := by
      intro x
      rfl
    have hCphysical' : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
        ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment' constraint').acceptLocal () r w}).Nonempty := by
      intro r
      simpa [bundledPhysicalAlgebraicVerifier] using hCphysical r
    have hvalidBound := bundledPhysicalShort_validGlobal_weightedBinaryDistance_avg_ge_of_sixWayRep (rep := rep) (hrep := hrep)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof hA nodes direction pivot
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment' constraint' z hdir
      hsamplingDelta hinput_lt hroot decodedAt hdecodeAt hphysical hCphysical'
      (hcase assignment' constraint')
    have hVeq :
        bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment' constraint' =
          bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint := by
      rfl
    rw [hVeq] at hvalidBound
    rw [← hthreshold]
    refine le_trans (bundledPhysicalShortWeightedRobustThreshold_le_validRep
      (rep := rep) (F := F) (K := K)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (h := h) (bundleBits := bundleBits)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) ?_
    simpa [binaryDistance, V, hProofLen, bundledPhysicalShortSymbolQueryVerifierRep,
      bundledPhysicalShortQueryVerifierRep, bundledPhysicalShortAcceptsRep] using hvalidBound


set_option maxHeartbeats 60000000 in
/-- Robustness of the bundled Section 8.3 verifier with repeated input queries, for an exact
bundle alphabet.

When `Fintype.card (bundledProofAlphabet F l 1) = 2 ^ bundleBits`, no binary proof block can fail
to decode to a bundle symbol (`bundledProof_no_invalid_symbol_of_card_eq`), so the malformed-symbol
case of `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_sixWayRep` does not occur and the
robustness threshold is the five-way minimum
`bundledPhysicalShortWeightedRobustThresholdValidRep`, without the `1 / carrier`-sized
`badThreshold`. This is the situation of the paper, whose binary proof oracle is the pair
`(Π(x), Υ(x))` with `Π(x)` always a bundle symbol. -/
theorem bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_fiveWayRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card (bundledProofAlphabet F l 1) = 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (hcase : ∀ (assignment' : Fin l → (Fin 1 → F) → F)
      (constraint' : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F),
      bundledPhysicalShortSixWayCaseRep
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (bundleBits := bundleBits) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hl assignmentPoint nodes direction pivot nextLayer edgeNudge
        edgeRule₀ edgeRule₁ assignment' constraint'
        (fun x => bundledPhysicalFieldOracle 1 assignment' constraint' x) z) :
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z r) := by
  classical
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) :=
    algebraicTestRandom_zero_nonempty pivot hl
  dsimp
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  let M := bundledPhysicalShortQueryCountRep (rep := rep) F h
  let Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  let cardDen : ℝ := ((Aalg + Fintype.card F : ℕ) : ℝ)
  let total : ℝ := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let carrier : ℝ := ((Aalg + Fintype.card F + rep * Fintype.card F : ℕ) : ℝ)
  let inputCarrier : ℝ := ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ)
  let totalRepeats : ℝ := (inputRepeat + proofRepeat : ℝ)
  let beta : ℝ := (proofRepeat : ℝ) / carrier / totalRepeats
  let inputLower : ℝ := inputFarDelta - samplingDelta / 324
  let inputMargin : ℝ := ((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)
  let factor : ℝ := spielmanRobustFactor bundleBits
  let lowThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) * (8 * ε)))
  let terminalThreshold : ℝ := factor *
    (beta * ((Fintype.card F : ℝ) *
      (1 - 9 * ε)))
  let zeroThreshold : ℝ := factor *
    (beta * ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
      (((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2)))
  let edgeThreshold : ℝ := factor *
    (beta * (Fintype.card F : ℝ) *
      ((1 - 41 * ε) / 5))
  let inputThreshold : ℝ :=
    min
      (factor * ((Fintype.card F : ℝ) / inputCarrier / totalRepeats * ((proofRepeat : ℝ) / 2)))
      ((Fintype.card F : ℝ) / inputCarrier / totalRepeats *
        ((inputRepeat : ℝ) * inputMargin * inputLower)) *
      (1 - samplingDelta / 3)
  let rho : ℝ := min lowThreshold
    (min terminalThreshold (min zeroThreshold (min edgeThreshold inputThreshold)))
  let binaryDistance : ℝ := Probability.avg (fun r =>
    binaryLocalDistToAccept
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA () z r)
  have hthreshold :
      bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (h := h) (bundleBits := bundleBits)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) = rho := by
    rfl
  rw [hthreshold]
  change rho ≤ binaryDistance
  let rawProof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits) := fun p =>
    Fin.ofBits (binaryDecodedProofNearest
      (zeroInputBinaryProof (fun q => z (Fin.natAdd K q))) p)
  rcases bundledPhysicalProof_unbundle_or_invalid hcard 1 rawProof with hbad | hvalid
  · exact absurd hbad (bundledProof_no_invalid_symbol_of_card_eq hcardEq rawProof)
  · rcases hvalid with ⟨assignment', constraint', hdecode, _hencode⟩
    let decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1 :=
      bundledPhysicalFieldOracle 1 assignment' constraint'
    have hdecodeAt : ∀ x,
        fieldSymbolDecode (F := bundledProofAlphabet F l 1)
          (Fin.ofBits (binaryDecodedProofNearest
            (zeroInputBinaryProof (fun q => z (Fin.natAdd K q)))
            (bundledProofPosition x))) = some (decodedAt x) := by
      intro x
      simpa [rawProof, decodedAt] using hdecode x
    have hphysical : ∀ x,
        bundledPhysicalFieldOracle 1 assignment' constraint' x = decodedAt x := by
      intro x
      rfl
    have hCphysical' : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
        ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment' constraint').acceptLocal () r w}).Nonempty := by
      intro r
      simpa [bundledPhysicalAlgebraicVerifier] using hCphysical r
    have hvalidBound := bundledPhysicalShort_validGlobal_weightedBinaryDistance_avg_ge_of_sixWayRep (rep := rep) (hrep := hrep)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hK hInput hProof hA nodes direction pivot
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment' constraint' z hdir
      hsamplingDelta hinput_lt hroot decodedAt hdecodeAt hphysical hCphysical'
      (hcase assignment' constraint')
    have hVeq :
        bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment' constraint' =
          bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint := by
      rfl
    rw [hVeq] at hvalidBound
    rw [← hthreshold]
    simpa [binaryDistance, V, hProofLen, bundledPhysicalShortSymbolQueryVerifierRep,
      bundledPhysicalShortQueryVerifierRep, bundledPhysicalShortAcceptsRep] using hvalidBound

/-- The weighted binary verifier for the bundled physical carrier with repeated input queries:
the queries and local decision of `binaryProofQueryVerifier` applied to the exact weighted
verifier, with valid proofs the augmented oracles `binaryAugmentedOracle y π`. -/
noncomputable def bundledPhysicalShortWeightedBinaryQueryVerifierRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    QueryPCPVerifier Unit
      (K + binaryProofLength bundleBits (bundledProofLength F 1)) 1
      (binaryQueryCount bundleBits
        (weightedQueryCount
          (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h))
          inputRepeat proofRepeat))
      (AlgebraicTestRandom F Y l 0 h pivot) := by
  let M := exactWeightedMixedQueryVerifier
    (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
    hK hProofLen hInput hProof
  let B := binaryProofQueryVerifier M hA
  exact
    { query := B.query
      acceptLocal := B.acceptLocal
      validProof := fun _ proof =>
        ∃ y : Fin K → Bool,
          ∃ π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool,
            proof = binaryAugmentedOracle y π }

/-- Every augmented oracle `binaryAugmentedOracle y π` is a valid proof of the weighted binary
verifier with repeated input queries. -/
theorem bundledPhysicalShortWeightedBinaryQueryVerifier_validProof_canonicalRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool) :
    (bundledPhysicalShortWeightedBinaryQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hA hK
      hProofLen hInput hProof nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).validProof () (binaryAugmentedOracle y π) := by
  exact ⟨y, π, rfl⟩

/-- On an augmented oracle `binaryAugmentedOracle y π`, the weighted binary verifier with
repeated input queries accepts on randomness `r` exactly when the symbol verifier accepts on
input `y`, proof `π` and randomness `r`. -/
theorem bundledPhysicalShortWeightedBinaryQueryVerifier_accepts_augmented_iffRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (bundledPhysicalShortWeightedBinaryQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hA hK
      hProofLen hInput hProof nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).accepts () (binaryAugmentedOracle y π) r ↔
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).accepts
        () y π r := by
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes direction
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof
  let B := binaryProofQueryVerifier M hA
  change B.accepts () (binaryAugmentedOracle y π) r ↔ V.accepts () y π r
  exact exactWeightedBinaryQueryVerifier_accepts_augmented_iff V hK hProofLen hInput hProof hA
    () y π r

end

end
end PCP.BGHSV04
