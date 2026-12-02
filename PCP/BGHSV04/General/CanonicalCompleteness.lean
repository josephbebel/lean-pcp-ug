import PCP.BGHSV04.Fanout.BlockRegrouping
import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.Structured.CktSATProximity

/-!
# Completeness of the field-level algebraic tests at general ambient dimension

`canonicalFullGateTable_constantGateLegal` proves that the canonical gate and assignment tables of
the TwoIndex fanout circuit form a legal Structured-CktSAT instance, for node names written as a
single block of `RouteDimension C` bits (`m = 1`), which forces `|F| = Θ(n)`.

This file regroups the node names into `m` blocks of `h` bits with `structuredCktSatLegal_regroup`
(§6.2 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan), and applies the dimension-general
`structuredCanonical_algebraicTestFieldAccepts_of_legal` in that layout.

The result, `blockedCanonical_algebraicTestFieldAccepts`, is completeness at general `m` of the
four field-level algebraic tests (Low-Degree, Edge-Consistency, Zero-Propagation, Identity) for the
TwoIndex fanout circuit, at the paper's degree `d = m·|H|` instead of the degree `n` of the
`m = 1` case.  It concerns the field-valued view of the tests; completeness of the verifier that
reads bundled proof symbols also needs the Equation-(5) readbacks of
`PCP.BGHSV04.General.Edge.Readback`, `PCP.BGHSV04.General.Identity.Readback` and
`PCP.BGHSV04.General.Zero.QueryCarrier`, which relate the verifier's answers to this view.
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

/-- The canonical constant-gate table of the TwoIndex fanout circuit, with node names in `m` blocks
of `h` bits (`m * h = RouteDimension C`). -/
def canonicalConstantGateTableBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hN : 5 ≤ RouteDimension C) :
    Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → ConstantGateType :=
  fun i v => canonicalConstantGateTable C hN i (fullWordToBlock C (routeBlockToWord C hmh v))

set_option maxHeartbeats 1200000 in
/-- **The canonical TwoIndex tables are Structured-CktSAT legal for every block layout.**

For a satisfying assignment `σ` of `fanoutCircuit C` and any factorization
`m · h = RouteDimension C` with `m, h > 0`, the blocked canonical gate and assignment tables are
legal for `constantGateRule`.  `canonicalFullGateTable_constantGateLegal` proves this for the
single-block layout, and `structuredCktSatLegal_regroup` (§6.2) transfers it.  This is what lets
`h`, and hence the field, have size `Θ(n^{1/m})` instead of `Θ(n)`. -/
theorem canonicalFullGateTable_constantGateLegalBlocked
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (hmh : m * h = RouteDimension C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true) :
    structuredCktSatLegal hm hh (show 0 < 5 * RouteDimension C by omega)
      (constantGateRule (F := F))
      (canonicalConstantGateTableBlocked C hmh hN)
      (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN)) := by
  have hsize : m * h = 1 * RouteDimension C := by omega
  exact structuredCktSatLegal_regroup (m := 1) (h := RouteDimension C) (m' := m) (h' := h)
    Nat.one_pos (by omega) hm hh (by omega) hsize
    (constantGateRule (F := F))
    (canonicalConstantGateTable C hN)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN))
    (canonicalFullGateTable_constantGateLegal (F := F) C hN σ houtput)

set_option maxHeartbeats 1200000 in
/-- **Completeness of the four field-level algebraic tests at general `m`.**

For a satisfying assignment `σ`, the canonical assignment and constraint polynomials of the
blocked TwoIndex tables pass the Low-Degree, Edge-Consistency, Zero-Propagation and Identity tests
at the random choice `r`.  The degree hypotheses are the paper's: assignment degree at least
`d = m·|H|` and constraint degree the corresponding `κ·d`.

This is the general-`m` analogue, at the level of field values, of
`bundledCanonical_algebraicTestFieldAccepts`. -/
theorem blockedCanonical_algebraicTestFieldAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f n h assignmentDegree constraintDegree : ℕ}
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
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) n
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
      (structuredHNodes basis hhf)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked C hmh hN)))
      r
      (fun q => algebraicTestFieldView
        (fun j x => MvPolynomial.aeval x
          (structuredAssignmentInterpolants basis hh4 hhf
            (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN)) j))
        (fun j' k b x => structuredConstraintFamily (structuredHNodes basis hhf)
          (structuredCanonicalConstraint₀ basis hh4 hhf hh
            (show 0 < 5 * RouteDimension C by omega)
            (canonicalConstantGateNodesOf hGateCard) (constantGateRule (F := F))
            (canonicalConstantGateTableBlocked C hmh hN)
            (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN)))
          (structuredCanonicalConstraint₁ basis hh4 hhf hh
            (show 0 < 5 * RouteDimension C by omega)
            (canonicalConstantGateNodesOf hGateCard) (constantGateRule (F := F))
            (canonicalConstantGateTableBlocked C hmh hN)
            (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN))) j' k b x)
        direction pivot (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hh j.1 x)
        r q) :=
  structuredCanonical_algebraicTestFieldAccepts_of_legal
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    basis hh4 hhf hh (show 0 < 5 * RouteDimension C by omega)
    (canonicalConstantGateNodesOf hGateCard)
    (canonicalConstantGateNodesOf_injective hGateCard)
    (constantGateRule (F := F))
    (canonicalConstantGateTableBlocked C hmh hN)
    (fullAssignmentTableBlocked C hmh σ hN (canonicalFullEdge C hN))
    (canonicalFullGateTable_constantGateLegalBlocked C (Nat.succ_pos n) hh hmh hN σ houtput)
    direction pivot r hassignment hconstraint

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
