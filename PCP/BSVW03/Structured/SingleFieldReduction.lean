import PCP.BGHSV04.General.CanonicalCompleteness
import PCP.BGHSV04.General.AllGoodInput
import PCP.BGHSV04.Structured.ASCktSAT

/-!
# The single-field structured-circuit reduction

This is the satisfiability-preserving part of Harsha–Sudan, *Small PCPs with low query
complexity*, Proposition 6.11, used in Section 6.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03).
A routed circuit is arranged as `m` coordinates of `h` bits, its canonical gate table is
interpolated over one field of characteristic two, and the resulting algebraic
circuit-satisfiability (AS-CktSAT) instance is satisfiable exactly when the original circuit is
satisfiable (`canonicalStructuredASCktSatYes_iff_satisfiable`).

The soundness argument uses the reverse implication: an algebraic witness is decoded to a legal
structured assignment table, from which the canonical routing reads an accepting Boolean
assignment of the circuit. The construction itself does not depend on whether the circuit is
satisfiable.
-/

namespace PCP.BSVW03
section

open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- **Harsha–Sudan Proposition 6.11, algebraization step.**

For every factorization `m * h` of the canonical route dimension, the single-field structured
AS-CktSAT instance obtained from the canonical routed gate table is satisfiable exactly when the
circuit is satisfiable. The degree `m * |𝔽₂^h|` is the paper's interpolation degree.
-/
theorem canonicalStructuredASCktSatYes_iff_satisfiable
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f m h nNodes nVars : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F) :
    structuredASCktSatYes basis hh4 hhf hm hhh
        (show 0 < 5 * RouteDimension C by omega)
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf
          (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked C hmh hN))
        (m * Fintype.card (Fin h → ZMod 2)) ↔
      C.Satisfiable := by
  let hl : 0 < 5 * RouteDimension C := by omega
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  have hgate : Set.InjOn gateNodes (Set.univ : Set ConstantGateType) := by
    exact canonicalConstantGateNodesOf_injective hGateCard
  let gateTable : Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → ConstantGateType :=
    canonicalConstantGateTableBlocked C hmh hN
  constructor
  · intro hyes
    have hyes' : structuredASCktSatYes basis hh4 hhf hm hhh hl
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf gateNodes gateTable)
        (m * Fintype.card (Fin h → ZMod 2)) := by
      simpa [hl, gateNodes, gateTable] using hyes
    obtain ⟨assignmentTable, hlegal⟩ :=
      structuredASCktSatYes_implies_exists_structuredCktSatLegal
        basis hh4 hhf hm hhh hl gateNodes hgate
        (constantGateRule (F := F)) gateTable hyes'
    have hlegalFull : structuredCktSatLegal hm hhh hl
        (paddedFourGateRule (F := F))
        (canonicalFullGateTableBlocked C hmh hN) assignmentTable := by
      apply structuredCktSatLegal_paddedFourGateRule_of_constantGateRule
        C hm hhh hl (canonicalFullGateTableBlocked C hmh hN) assignmentTable
      simpa [gateTable, paddedGateToConstantType_canonicalFullGateTableBlocked] using hlegal
    have hlegalZ : structuredCktSatLegal hm hhh hl
        (paddedFourGateRule (F := ZMod 2))
        (canonicalFullGateTableBlocked C hmh hN) assignmentTable :=
      structuredCktSatLegal_paddedFourGateRule_zmodTwo
        (F := F) C hm hhh hl _ _ hlegalFull
    obtain ⟨sigma, hsigma, _⟩ :=
      canonicalFullGateTableBlocked_reverse_witness
        C hm hhh hmh hNF hN assignmentTable hlegalZ
    exact ⟨sigma, hsigma⟩
  · rintro ⟨sigma, hsigma⟩
    have houtput :
        (fanoutCircuit C).eval sigma (fanoutCircuit C).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hsigma
    have hlegal := canonicalFullGateTable_constantGateLegalBlocked
      (F := F) C hm hhh hmh hN sigma houtput
    have hresult := structuredCktSatLegal_implies_structuredASCktSatYes
      basis hh4 hhf hm hhh hl gateNodes hgate
      (constantGateRule (F := F)) gateTable
      (fullAssignmentTableBlocked C hmh sigma hN (canonicalFullEdge C hN)) (by
        simpa [gateTable] using hlegal)
    simpa [hl, gateNodes, gateTable] using hresult

end

end
end PCP.BSVW03
