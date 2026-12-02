import PCP.Dinur.LongCode.FKN
import PCP.Dinur.LongCode.AssignmentTester

/-!
# The long-code assignment tester over the alphabet `Fin 8` (Dinur, Section 7)

This file instantiates the fixed-source-alphabet long-code tester of
`PCP.Dinur.LongCode.AssignmentTester` with the Friedgut–Kalai–Naor theorem
`fkn_FirstTwoLevels`, giving an `AssignmentTester` that takes no hypotheses beyond the source
alphabet `S`.

Its soundness factor `beta` is `betaS (S := S) ...`, positive for each `S` but not a uniform
constant over all long-code input dimensions. Dinur's Theorem 5.1 / Lemma 1.8 needs an
assignment tester whose rejection constant is uniform; this file does not provide one.
-/

namespace PCP.Dinur
section
namespace LongCode

open PCP.Dinur.ConstraintGraph

universe u v

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/--
**The long-code list-decoder tester over `Fin 8`**: `longCodeListDecoderTester` with its FKN
hypothesis discharged by `fkn_FirstTwoLevels`.
-/
noncomputable def concreteLongCodeListDecoderTester :
    ConstraintGraph.ListDecoderTester V S (GVar V S) (Fin 8) :=
  longCodeListDecoderTester (V := V) (S := S) fkn_FirstTwoLevels

/--
**The long-code assignment tester over `Fin 8`**, with its FKN hypothesis discharged by
`fkn_FirstTwoLevels`. Its soundness factor is positive for the fixed source alphabet `S`; it is
not the uniform constant-rejection tester of Dinur's main step.
-/
noncomputable def concreteLongCodeAssignmentTester :
    ConstraintGraph.AssignmentTester V S (GVar V S) (Fin 8) :=
  longCodeAssignmentTester (V := V) (S := S) fkn_FirstTwoLevels

/-- The two-sided composition bound for `concreteLongCodeAssignmentTester`:
`beta · UNSAT G ≤ UNSAT (G ∘ P) ≤ UNSAT G`. -/
theorem concreteLongCodeAssignmentTester_unsat_bounds (G : ConstraintGraph V S) :
    (concreteLongCodeAssignmentTester (V := V) (S := S)).beta * G.UNSAT ≤
        (compose (V := V) (S := S) (V' := GVar V S) (S0 := Fin 8)
          G (concreteLongCodeAssignmentTester (V := V) (S := S))).UNSAT ∧
      (compose (V := V) (S := S) (V' := GVar V S) (S0 := Fin 8)
          G (concreteLongCodeAssignmentTester (V := V) (S := S))).UNSAT ≤ G.UNSAT :=
  (compose_unsat_bounds (V := V) (S := S) (V' := GVar V S) (S0 := Fin 8)
    G (concreteLongCodeAssignmentTester (V := V) (S := S))).2

end LongCode
end
end PCP.Dinur
