import PCP.BGHSV04.General.Balanced.CompletenessTiled
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Completeness of the fixed-width balanced general-`m` verifier at an arbitrary pad count

The analogue of `PCP.BGHSV04.General.Balanced.PadCompleteness` for the fixed-width slot type
`bundledPhysicalGeneralFullQuerySlotTiled`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section


set_option maxHeartbeats 1600000 in
/-- **Perfect completeness of the fixed-width balanced general-`m` symbol verifier at pad count
`padCount`.**

The balanced analogue of `padCanonical_bundledPhysicalGeneral_canonical_completenessTiled`,
obtained from it by `accepts_of_slotPullback_surjective`: both verifiers are slot pullbacks of the
same slots at the same accepting predicate, so the canonical proof built from a satisfying
assignment `σ` is accepted by both. -/
theorem padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessTiled (w L : ℕ)
    {inputN f n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {padCount : ℕ} [Fact (17 ≤ padCount)]
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h) (hn : 0 < inputN)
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
    (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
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
  have hfac := padCanonical_bundledPhysicalGeneral_canonical_completenessTiled w basis hh4
    hhf hh hn X hmh σ houtput hN hGateCard hcard hbits direction pivot hassignment hconstraint
    hdegree R
  rw [bundledPhysicalGeneralSymbolQueryVerifierTiled, symbolQueryLift_accepts_iff] at hfac
  rw [bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled, symbolQueryLift_accepts_iff]
  exact accepts_of_slotPullback_surjective _ _
    (bundledPhysicalGeneralFullQueryPositionTiled w hn direction pivot
      (structuredHNodes basis hhf) (padGeneralRawInputPoint basis hhf X hmh) R)
    (bundledPhysicalGeneralFullAcceptsTiled w basis hh4
      (padTranslatedCircuitOf_layerPos X padCount) hn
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
    (bundledPhysicalGeneralFullFactorialSlotTiled w F (Fintype.card (Fin h → ZMod 2)))
    (bundledPhysicalGeneralFullBalancedSlotTiled w L F (Fintype.card (Fin h → ZMod 2)))
    R (fun _ => rfl) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    (bundledPhysicalGeneralFullFactorialSlotTiled_surjective w F
      (Fintype.card (Fin h → ZMod 2))) _ hfac

end

end
end PCP.BGHSV04
