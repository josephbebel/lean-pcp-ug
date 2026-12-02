import PCP.BGHSV04.Circuit.StraightLine
import PCP.BGHSV04.Fanout.StructuredFull

/-!
# Straight-line Circuit Value as a structured CktSAT table

The Circuit Value language is stated for the straight-line `PCP.Circuit` representation, while the
routing and Structured-CktSAT construction of the paper uses `PCP.BGHSV04.TwoIndex.Circuit`. This
file combines the satisfiability-preserving translation `translatedCircuit` (module
`PCP.BGHSV04.Circuit.StraightLine`) with the routed structured table of
`FanoutCircuit.exists_padded_normalized_fullStructuredCktSat_iff`.
-/

namespace PCP.BGHSV04.TwoIndex

open PCP

open PCP.BGHSV04

namespace StraightLineBridge

open CircuitNormalization
open CircuitPadding
open FanoutCircuit
open FanoutRoute

noncomputable section

/-- The two-index circuit attached to a straight-line circuit `C`: its translation, normalized,
with `17` padding nodes appended. -/
def translatedPaddedCircuit {n : ℕ} (C : PCP.Circuit n) :
    Circuit (n + (C.numVars + 2) + 17) n :=
  CircuitPadding.appendCircuit
    (CircuitNormalization.normalizeCircuit (translatedCircuit C)) 17

/-- For `D = translatedPaddedCircuit C` there is a gate table such that the straight-line circuit
`C` is satisfiable if and only if the structured CktSAT instance with `m = 1`,
`h = RouteDimension D`, `l = 5 * h`, this gate table and the padded four-variable gate rule over
`ZMod 2` has a legal assignment table. -/
theorem exists_translatedPadded_fullStructuredCktSat_iff
    {n : ℕ} (C : PCP.Circuit n) :
    ∃ gateTable : Fin (5 * RouteDimension (translatedPaddedCircuit C)) →
        (Fin (1 * RouteDimension (translatedPaddedCircuit C)) → ZMod 2) →
          PaddedGateOf (translatedPaddedCircuit C),
      C.Satisfiable ↔
        ∃ assignmentTable : Fin (5 * RouteDimension (translatedPaddedCircuit C)) →
            (Fin (1 * RouteDimension (translatedPaddedCircuit C)) → ZMod 2) →
              (Fin 4 → ZMod 2),
          structuredCktSatLegal (m := 1)
            (h := RouteDimension (translatedPaddedCircuit C))
            (l := 5 * RouteDimension (translatedPaddedCircuit C))
            (by decide)
            (CircuitPadding.appendCircuit_routeDimension_pos
              (CircuitNormalization.normalizeCircuit (translatedCircuit C)) 17 le_rfl)
            (Nat.mul_pos (by decide)
              (CircuitPadding.appendCircuit_routeDimension_pos
                (CircuitNormalization.normalizeCircuit (translatedCircuit C)) 17 le_rfl))
            (paddedFourGateRule (F := ZMod 2))
            gateTable assignmentTable := by
  let D : Circuit (n + (C.numVars + 2) + 17) n := translatedPaddedCircuit C
  have hroute := FanoutCircuit.exists_padded_normalized_fullStructuredCktSat_iff
    (C := translatedCircuit C) 17 le_rfl
  rcases hroute with ⟨gateTable, htable⟩
  refine ⟨gateTable, ?_⟩
  have hbridge : (translatedCircuit C).Satisfiable ↔ C.Satisfiable :=
    translatedCircuit_satisfiable_iff C
  exact hbridge.symm.trans htable

end

end StraightLineBridge

end PCP.BGHSV04.TwoIndex
