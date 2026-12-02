import PCP.BGHSV04.General.PhysicalCompleteness
import PCP.BGHSV04.General.CanonicalCompleteness

/-!
# The general-`m` bundled physical verifier is complete on the blocked fanout circuit

`structuredCanonical_bundledPhysicalGeneralVerifier_completenessOne`
(`PCP.BGHSV04.General.PhysicalCompleteness`) proves perfect completeness of
`bundledPhysicalGeneralVerifier` for an abstract legal Structured-CktSAT instance, under two numeric
side conditions on the layer count (`l = h·c` with `c ≡ 0 mod m`) coming from the wrap-around layer
of the routing graph.

This file discharges those conditions and the legality hypothesis for the `(m, h)`-blocked
TwoIndex fanout circuit routed through `RouteDimension C`: there `l = 5·RouteDimension C = 5·(m·h)`,
so `c = 5m` and `c ≡ 0 (mod m)` holds; legality is
`canonicalFullGateTable_constantGateLegalBlocked`.

The instantiation also shows that the hypotheses of the abstract theorem are jointly satisfiable at
every ambient dimension.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

set_option maxHeartbeats 1600000 in
/-- **Perfect completeness of the general-`m` bundled physical verifier on the blocked fanout
circuit.**

The verifier reads `6|F| + |H|` bundle symbols, which is `O(n^{1/m})` in the paper's regime
(`bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight`), and accepts the canonical
Equation (5)/(6) proof oracle of a satisfied fanout circuit on every random string, at every
ambient dimension. -/
theorem blockedCanonical_bundledPhysicalGeneralVerifier_completenessOne
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f n h bundleBits assignmentDegree constraintDegree : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F (5 * RouteDimension C) (n + 1)) ≤ 2 ^ bundleBits)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h)
    (hmh : (n + 1) * h = RouteDimension C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    (bundledPhysicalGeneralVerifier hcard h direction pivot assignmentDegree constraintDegree
      (structuredHNodes basis hhf)
      (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked C hmh hN)))
      (fun j z => MvPolynomial.aeval (rightCyclicShift z)
        (structuredAssignmentInterpolants basis hh4 hhf
          (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN)) j))
      (fun j jj b z => conjugatedStageFamily (structuredHNodes basis hhf)
        (fun i : Fin (5 * RouteDimension C) => i.1 / h + 1)
        (structuredCanonicalConstraint₀ basis hh4 hhf hh
          (show 0 < 5 * RouteDimension C by omega)
          (canonicalConstantGateNodesOf hGateCard) (constantGateRule (F := F))
          (canonicalConstantGateTableBlocked C hmh hN)
          (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN)))
        (structuredCanonicalConstraint₁ basis hh4 hhf hh
          (show 0 < 5 * RouteDimension C by omega)
          (canonicalConstantGateNodesOf hGateCard) (constantGateRule (F := F))
          (canonicalConstantGateTableBlocked C hmh hN)
          (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN)))
        j jj b (rightCyclicShift z))).CompletenessOne :=
  structuredCanonical_bundledPhysicalGeneralVerifier_completenessOne
    (c := 5 * (n + 1)) hcard basis hh4 hhf hh (show 0 < 5 * RouteDimension C by omega)
    (by omega) (by rw [← hmh]; ring) (by simp)
    (canonicalConstantGateNodesOf hGateCard)
    (canonicalConstantGateNodesOf_injective hGateCard)
    (constantGateRule (F := F))
    (canonicalConstantGateTableBlocked C hmh hN)
    (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN))
    (canonicalFullGateTable_constantGateLegalBlocked C (Nat.succ_pos n) hh hmh hN σ houtput)
    direction pivot hassignment hconstraint

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
