import PCP.BGHSV04.General.Balanced.Completeness
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Balanced completeness at an arbitrary pad count

`PCP.BGHSV04.General.Balanced.Completeness` proves perfect completeness of the balanced verifier
for the circuit `inputPaddedTranslatedCircuit X.2.1 X.1.2` used at `m = 1`.  The general-`m` Main
Construct uses the circuit `padTranslatedCircuitOf X padCount`, padded so that its size is
divisible by `m` (`PCP.BGHSV04.Fanout.BlockPadding`), so the same statement is needed at an
arbitrary pad count `padCount ≥ 17`.

The proof is the same: `accepts_of_slotPullback_surjective` does not depend on the circuit, and is
applied to the factorial-arity statement
`padCanonical_bundledPhysicalGeneral_canonical_completenessRep`, which holds at every pad count.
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


set_option maxHeartbeats 1600000 in
/-- **Perfect completeness of the balanced general-`m` symbol verifier at pad count `padCount`.**

The balanced analogue of `padCanonical_bundledPhysicalGeneral_canonical_completenessRep`,
obtained from it by `accepts_of_slotPullback_surjective`: both verifiers are slot pullbacks of the
same slots at the same accepting predicate, so the canonical proof built from a satisfying
assignment `σ` is accepted by both. -/
theorem padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep (rep L : ℕ)
    {inputN f n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {padCount : ℕ} [Fact (17 ≤ padCount)]
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (σ : Fin inputN → Bool)
    (houtput : (fanoutCircuit (padTranslatedCircuitOf X padCount)).eval σ
      (fanoutCircuit (padTranslatedCircuitOf X padCount)).output = true)
    (hN : 5 ≤ RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤ 2 ^ bundleBits)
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
    (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (padTranslatedCircuitOf_layerPos X padCount)
      (padGeneralRawInputPoint basis hhf X hmh)
      (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits h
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
  have hfac := padCanonical_bundledPhysicalGeneral_canonical_completenessRep rep basis hh4
    hhf hh X hmh σ houtput hN hGateCard hcard hbits direction pivot hassignment hconstraint
    hdegree R
  rw [bundledPhysicalGeneralSymbolQueryVerifierRep, symbolQueryLift_accepts_iff] at hfac
  rw [bundledPhysicalGeneralBalancedSymbolQueryVerifierRep, symbolQueryLift_accepts_iff]
  exact accepts_of_slotPullback_surjective _ _
    (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot
      (structuredHNodes basis hhf) (padGeneralRawInputPoint basis hhf X hmh) R)
    (bundledPhysicalGeneralFullAcceptsRep rep basis hh4 (padTranslatedCircuitOf_layerPos X padCount)
      (padGeneralRawInputPoint basis hhf X hmh) hbits h assignmentDegree constraintDegree
      degreeBound (structuredHNodes basis hhf) direction pivot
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
            (padTranslatedCircuitOf X padCount) hmh hN))) R)
    (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot
      (padGeneralRawInputPoint basis hhf X hmh) R
      (padGeneralRawInputPoint_injective basis hhf X hmh))
    (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot
      (padGeneralRawInputPoint basis hhf X hmh) R
      (padGeneralRawInputPoint_injective basis hhf X hmh))
    R (fun _ => rfl) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    (bundledPhysicalGeneralFullFactorialSlotRep_surjective rep direction pivot
      (padGeneralRawInputPoint basis hhf X hmh) R
      (padGeneralRawInputPoint_injective basis hhf X hmh)) _ hfac


end

end
end PCP.BGHSV04
