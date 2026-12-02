import PCP.BGHSV04.General.FullCarrier.BlockedCompleteness
import PCP.BGHSV04.General.Tiled.Completeness

/-!
# Perfect completeness of the tiled general full-carrier verifier on padded circuits

The analogue of `PCP.BGHSV04.General.FullCarrier.BlockedCompleteness` for the fixed-width tiled
carrier: for a satisfying assignment of the padded fanout circuit, the canonical Equation (5)/(6)
proof is accepted by `bundledPhysicalGeneralSymbolQueryVerifierTiled` on every random string
(`padCanonical_bundledPhysicalGeneral_canonical_completenessTiled` at an arbitrary pad count, and
`blockedCanonical_bundledPhysicalGeneral_canonical_completenessTiled` at
`inputPaddedTranslatedCircuit`).  The argument is the same as in the repeated case:
`bundledPhysicalGeneralProximityAccepts_canonicalTiled` asks for the same hypothesis as its `Rep`
form (the input word agrees with the line polynomial at every input location on the line), so the
canonical blocked proof discharges it unchanged.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

variable {padCount : ℕ} [Fact (17 ≤ padCount)]

set_option maxHeartbeats 2400000 in
/-- The canonical blocked proof satisfies the tiled Proximity test, in the same raw coordinates as
the general soundness theorem, on every random string. -/
theorem blockedCanonical_bundledPhysicalGeneralProximityAcceptsTiled (w : ℕ)
    {inputN f n h bundleBits degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h) (hn : 0 < inputN)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h =
      RouteDimension (padTranslatedCircuitOf X padCount))
    (σ : Fin inputN → Bool)
    (hN : 5 ≤ RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
        2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
    (R : GeneralTestRandom F Y
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) n
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 (padTranslatedCircuitOf_layerPos X padCount) hn
      (padGeneralRawInputPoint basis hhf X hmh) hbits degreeBound direction pivot R.1.lowLine
      (fun q => bundledPhysicalGeneralCanonicalViewTiled w hcard hn h
        (structuredHNodes basis hhf) direction pivot
        (padCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
        (padCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)
        (padGeneralRawInputPoint basis hhf X hmh)
        (fun i => boolSymbol hbits (σ i)) R (Sum.inr q)) := by
  classical
  let A := structuredAssignmentInterpolants basis hh4 hhf
    (fullAssignmentTableBlocked (padTranslatedCircuitOf X padCount)
      hmh σ hN (canonicalFullEdge (padTranslatedCircuitOf X padCount) hN))
  let rawPolynomial := blockedGeneralRawCorrectedPolynomial A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩
  let p := canonicalLineRestriction R.1.lowLine.2.1
    (direction R.1.lowLine.1) rawPolynomial
  have hpoly : (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩).totalDegree ≤
      (n + 1) * Fintype.card (Fin h → ZMod 2) := by
    simpa [A, structuredAssignmentInterpolants] using
      (totalDegree_structuredInterpolation_le_card basis hhf (fun w =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1)
          ((fullAssignmentTableBlocked (padTranslatedCircuitOf X padCount)
            hmh σ hN (canonicalFullEdge
              (padTranslatedCircuitOf X padCount) hN))
            ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩ (structuredBlockFlatten w)) 0))
  have hp : p.natDegree ≤ degreeBound := by
    exact (canonicalLineRestriction_natDegree_le R.1.lowLine.2.1
      (direction R.1.lowLine.1) rawPolynomial).trans
        ((totalDegree_rename_cyclicShiftPerm_le 1
          (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩)).trans (hpoly.trans hdegree))
  refine bundledPhysicalGeneralProximityAccepts_canonicalTiled w basis hh4
    (padTranslatedCircuitOf_layerPos X padCount) hn (padGeneralRawInputPoint basis hhf X hmh) hcard hbits h
    (structuredHNodes basis hhf) direction pivot
    (padCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
    (padCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)
    (fun i => boolSymbol hbits (σ i)) R p hp ?_ ?_
  · intro t
    rw [canonicalLineRestriction_canonicalLinePoint_eval]
    simp only [bundledPhysicalFieldOracle, assignmentSlot, Nat.zero_div,
      rightCyclicShiftIterate, Function.iterate_zero_apply, padCanonicalRawAssignment]
    change MvPolynomial.aeval
        (rightCyclicShift (canonicalLinePoint direction pivot R.1.lowLine t))
          (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩) =
      MvPolynomial.aeval (canonicalLinePoint direction pivot R.1.lowLine t) rawPolynomial
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval]
    exact (eval_blockedGeneralRawCorrectedPolynomial A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩
      (canonicalLinePoint direction pivot R.1.lowLine t)).symm
  · intro i t hpoint
    let b : Fin 2 := if σ i.1 then 1 else 0
    refine ⟨b, ?_, ?_⟩
    have hpEval : p.eval t = MvPolynomial.eval
        (padGeneralRawInputPoint basis hhf X hmh i.1) rawPolynomial := by
      rw [canonicalLineRestriction_canonicalLinePoint_eval, ← hpoint]
      rfl
    have hcoord := blockedCanonicalRawZeroLayerInput_coordinate_two basis hh4 hhf X hmh σ hN i.1
    have hb : binaryFieldValue b =
        algebraMap (ZMod 2) F (boolToZMod2 (σ i.1)) := by
      cases hσ : σ i.1 <;> simp [b, binaryFieldValue, boolToZMod2, hσ]
    rw [hpEval, hb]
    simpa [rawPolynomial, A] using hcoord
    cases hσ : σ i.1 <;> simp [b, boolSymbol, binarySymbolEncode, hσ]

set_option maxHeartbeats 4800000 in
/-- **Perfect completeness of the tiled general full-carrier symbol verifier, at any pad count.**

For a satisfying Circuit Value assignment `σ` of `padTranslatedCircuitOf X padCount`, the canonical
raw Equation (5)/(6) proof passes both the complete blocked physical test and the tiled Proximity
test at every general random string. -/
theorem padCanonical_bundledPhysicalGeneral_canonical_completenessTiled (w : ℕ)
    {inputN f n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h) (hn : 0 < inputN)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h =
      RouteDimension (padTranslatedCircuitOf X padCount))
    (σ : Fin inputN → Bool)
    (houtput : (fanoutCircuit (padTranslatedCircuitOf X padCount)).eval σ
      (fanoutCircuit (padTranslatedCircuitOf X padCount)).output = true)
    (hN : 5 ≤ RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
        2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension
        (padTranslatedCircuitOf X padCount))) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
    (R : GeneralTestRandom F Y
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) n
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    (bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (padTranslatedCircuitOf_layerPos X padCount)
      hn (padGeneralRawInputPoint basis hhf X hmh) hcard hbits h
      (structuredHNodes basis hhf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) j))
      (bundledPhysicalEdgeBasisNudge
        (l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked
            (padTranslatedCircuitOf X padCount) hmh hN)))
      (padCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
      (padCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)).accepts
      () σ
      (fun q => symbolBits (bundledPhysicalBinaryProof hcard h
        (padCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
        (padCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN) q)) R := by
  classical
  let D := padTranslatedCircuitOf X padCount
  have hphysical : ∀ R' : GeneralTestRandom F Y
      (5 * RouteDimension D) n (Fintype.card (Fin h → ZMod 2)) pivot,
      bundledPhysicalGeneralBinaryAccepts pivot h assignmentDegree constraintDegree
        (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) j)
        (bundledPhysicalEdgeLineFlag h
          (fun j => wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) j))
        (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension D) basis hhf hh)
        (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked D hmh hN))) R'.1
        (fun q => bundledPhysicalGeneralCanonicalViewTiled w hcard hn h
          (structuredHNodes basis hhf) direction pivot
          (padCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
          (padCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)
          (padGeneralRawInputPoint basis hhf X hmh)
          (fun i => boolSymbol hbits (σ i)) R' (Sum.inl q)) := by
    intro R'
    simp only [bundledPhysicalGeneralCanonicalViewTiled]
    unfold padCanonicalRawAssignment padCanonicalRawConstraint
    simpa [D] using
      (structuredCanonical_bundledPhysicalGeneralBinaryAccepts_of_legal
        (c := 5 * (n + 1)) hcard basis hh4 hhf hh (padTranslatedCircuitOf_layerPos X padCount)
        (by omega) (by rw [← hmh]; ring) (by simp)
        (canonicalConstantGateNodesOf hGateCard)
        (canonicalConstantGateNodesOf_injective hGateCard)
        (constantGateRule (F := F))
        (canonicalConstantGateTableBlocked D hmh hN)
        (fullAssignmentTableBlocked D hmh σ hN (canonicalFullEdge D hN))
        (canonicalFullGateTable_constantGateLegalBlocked D (Nat.succ_pos n) hh hmh hN σ houtput)
        direction pivot R'.1 R'.2 hassignment hconstraint)
  exact bundledPhysicalGeneralSymbolQueryVerifier_accepts_canonicalTiled w basis hh4
    (padTranslatedCircuitOf_layerPos X padCount) hn (padGeneralRawInputPoint basis hhf X hmh) hcard hbits h
    (structuredHNodes basis hhf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) j)
    (bundledPhysicalEdgeLineFlag h
      (fun j => wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) j))
    (bundledPhysicalEdgeBasisNudge
      (l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)) basis hhf hh)
    (structuredEdgeRule₀ basis hh4)
    (structuredEdgeRule₁
      (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
        (constantGateRule (F := F)))
      (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
        (canonicalConstantGateTableBlocked
          (padTranslatedCircuitOf X padCount) hmh hN)))
    (padCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
    (padCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN) σ
    hphysical
    (blockedCanonical_bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hhf hh hn X hmh σ
      hN hGateCard hcard hbits direction pivot hdegree)
    R

/-- **Perfect completeness of the tiled general full-carrier symbol verifier** at the padded
instance `inputPaddedTranslatedCircuit X.2.1 X.1.2`: for a satisfying assignment `σ`, the
canonical blocked proof is accepted on every random string.  This is
`padCanonical_bundledPhysicalGeneral_canonical_completenessTiled` at that pad count. -/
theorem blockedCanonical_bundledPhysicalGeneral_canonical_completenessTiled (w : ℕ)
    {inputN f n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h) (hn : 0 < inputN)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h =
      RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (σ : Fin inputN → Bool)
    (houtput : (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).eval σ
      (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).output = true)
    (hN : 5 ≤ RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤
        2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
    (R : GeneralTestRandom F Y
      (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) n
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    (bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (commonTwoIndexLayerPos X)
      hn (blockedGeneralRawInputPoint basis hhf X hmh) hcard hbits h
      (structuredHNodes basis hhf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j))
      (bundledPhysicalEdgeBasisNudge
        (l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked
            (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh hN)))
      (blockedCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
      (blockedCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)).accepts
      () σ
      (fun q => symbolBits (bundledPhysicalBinaryProof hcard h
        (blockedCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
        (blockedCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN) q)) R :=
  padCanonical_bundledPhysicalGeneral_canonical_completenessTiled w basis hh4 hhf hh hn X hmh σ houtput hN hGateCard hcard hbits
    direction pivot hassignment hconstraint hdegree R

end

end
end PCP.BGHSV04
