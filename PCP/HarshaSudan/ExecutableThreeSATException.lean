import PCP.Verifier.ThreeSAT
import PCP.HarshaSudan.Encoded.FrontierCNFEval

/-!
# A brute-force 3SAT decider for small instances

The MIP verifiers of Lemma 4 handle instances below a size threshold with
`MIPVerifier.exactVerifier`, which accepts exactly the true statements and needs a decision
procedure for them. For 3SAT this file supplies one that enumerates all assignments
(`threeSATAssignments`) and evaluates every clause (`evalThreeSAT`). For a fixed size threshold
`N`, the bitstring program `boundedEncodedDecision N`, which decides encoded formulas of size at
most `N` and rejects all others, runs in polynomial time in Frontier's model because it differs
from the constant `[false]` on only finitely many inputs.
-/

namespace PCP.HarshaSudan
section
open Games


theorem threeSATAssignments_length_le {n N : ℕ}
    (φ : PCP.SizedThreeSAT n) (hn : n ≤ N) :
    (threeSATAssignments φ.1.numVars).length ≤ 2 ^ N := by
  rw [threeSATAssignments_length]
  apply Nat.pow_le_pow_right (by omega)
  have hsize := φ.2
  dsimp [PCP.threeSATSize] at hsize
  omega

/-- The Boolean value of one three-literal clause. -/
def evalThreeSATClause {φ : ThreeSAT}
    (a : ThreeSAT.Assignment φ) (c : Clause φ.numVars) : Bool :=
  ThreeSAT.evalLiteral a c.lit1 ||
    ThreeSAT.evalLiteral a c.lit2 ||
    ThreeSAT.evalLiteral a c.lit3

theorem evalThreeSATClause_eq_true_iff {φ : ThreeSAT}
    (a : ThreeSAT.Assignment φ) (c : Clause φ.numVars) :
    evalThreeSATClause a c = true ↔ ThreeSAT.satisfiesClause a c := by
  simp [evalThreeSATClause, ThreeSAT.satisfiesClause, or_assoc]

/-- Evaluate every clause under one assignment. -/
def evalThreeSATFormula (φ : ThreeSAT)
    (a : ThreeSAT.Assignment φ) : Bool :=
  φ.clauses.all (evalThreeSATClause a)

theorem evalThreeSATFormula_eq_true_iff (φ : ThreeSAT)
    (a : ThreeSAT.Assignment φ) :
    evalThreeSATFormula φ a = true ↔ φ.satisfies a := by
  simp [evalThreeSATFormula, ThreeSAT.satisfies,
    evalThreeSATClause_eq_true_iff]

/-- Exact Boolean satisfiability evaluator, using an explicit assignment list. -/
def evalThreeSAT (φ : ThreeSAT) : Bool :=
  (threeSATAssignments φ.numVars).any (evalThreeSATFormula φ)

theorem evalThreeSAT_eq_true_iff (φ : ThreeSAT) :
    evalThreeSAT φ = true ↔ φ.IsSatisfiable := by
  change (threeSATAssignments φ.numVars).any
    (fun a : Fin φ.numVars → Bool => evalThreeSATFormula φ a) = true ↔ φ.IsSatisfiable
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, (evalThreeSATFormula_eq_true_iff φ a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, mem_threeSATAssignments _ a,
      (evalThreeSATFormula_eq_true_iff φ a).mpr ha⟩

/-- Constructive decision procedure for a sized 3SAT statement. -/
def sizedThreeSATDecision {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    Decidable (PCP.sizedThreeSATSatisfiable φ) :=
  decidable_of_iff (evalThreeSAT φ.1 = true)
    (evalThreeSAT_eq_true_iff φ.1)

theorem sizedThreeSATDecision_decide {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    @decide (PCP.sizedThreeSATSatisfiable φ) (sizedThreeSATDecision φ) =
      evalThreeSAT φ.1 := by
  cases h : evalThreeSAT φ.1 with
  | false =>
      have hno : ¬ PCP.sizedThreeSATSatisfiable φ := by
        intro hsat
        have hh := (evalThreeSAT_eq_true_iff φ.1).mpr hsat
        rw [h] at hh
        cases hh
      simp [hno]
  | true =>
      have hyes : PCP.sizedThreeSATSatisfiable φ :=
        (evalThreeSAT_eq_true_iff φ.1).mp h
      simp [hyes]

end
end PCP.HarshaSudan
