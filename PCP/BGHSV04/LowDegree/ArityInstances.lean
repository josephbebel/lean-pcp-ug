import PCP.BGHSV04.LowDegree.WindowNondegeneracy

/-!
# The arity obstruction at the verifier's three degree parameters

`card_le_of_lowDegreeLineAccepts_arity` and the related lemmas in
`PCP.BGHSV04.LowDegree.ArityObstruction` are stated for a generic degree `d` with
`d + 1 < Fintype.card F`.  `succ_lt_card_assignmentDegree`, `succ_lt_card_constraintDegree` and
`succ_lt_card_degreeBound` prove that inequality for each degree used by
`PCP.BGHSV04.generalAlgebraicTestFieldAccepts`, from the hypotheses of the general-`m` Main
Construct of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan.  This file composes the two:

* the assignment lines run `lowDegreeLineAccepts dA`, and `hdA`, `hassignment` suffice;
* the constraint lines run `lowDegreeLineAccepts dP`, and `hl`, `hdP`, `hconstraint` suffice;
* the residual degree `degreeBound` needs only `hdegree_param`.

In each case `PCP.BGHSV05.linearCircuitPresented_of_boundedArity` does not apply to the general-`m`
Main Construct's verifier: a selector deciding any one of these low-degree tests must read at least
`Fintype.card F` symbols of a single line.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-! ### The assignment-line test, at `assignmentDegree := dA` -/

section Assignment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n h dA : ℕ}
  (hdA : 5 * dA ≤ Fintype.card F)
  (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)

include hdA hassignment

/-- A one-point spike is not an accepting assignment line. -/
theorem not_lowDegreeLineAccepts_pointIndicator_assignmentDegree (t₀ : F) :
    ¬ lowDegreeLineAccepts dA (pointIndicator t₀) :=
  not_lowDegreeLineAccepts_pointIndicator (succ_lt_card_assignmentDegree hdA hassignment) t₀

/-- The assignment-line test is sensitive at every point of the line: changing one value can
change its verdict. -/
theorem lowDegreeLineAccepts_sensitive_assignmentDegree (t₀ : F) :
    ∃ u v : F → F, (∀ t, t ≠ t₀ → u t = v t) ∧
      lowDegreeLineAccepts dA u ∧ ¬ lowDegreeLineAccepts dA v :=
  lowDegreeLineAccepts_sensitive (succ_lt_card_assignmentDegree hdA hassignment) t₀

/-- Any selector deciding the assignment-line test has arity at least `Fintype.card F`. -/
theorem card_le_of_lowDegreeLineAccepts_arity_assignmentDegree {k : ℕ}
    (sel : Fin k → F) (P : (Fin k → F) → Prop)
    (hP : ∀ values : F → F, lowDegreeLineAccepts dA values ↔ P fun i => values (sel i)) :
    Fintype.card F ≤ k :=
  card_le_of_lowDegreeLineAccepts_arity (succ_lt_card_assignmentDegree hdA hassignment) sel P hP

end Assignment

/-! ### The constraint-line test, at `constraintDegree := dP` -/

section Constraint

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l n h dP : ℕ} (hl : 0 < l)
  (hdP : 5 * dP ≤ Fintype.card F)
  (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
    (if b = 0 then
        Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2))
      else
        ((Fintype.card ConstantGateType - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
          ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
      (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)

include hl hdP hconstraint

/-- A one-point spike is not an accepting constraint line. -/
theorem not_lowDegreeLineAccepts_pointIndicator_constraintDegree (t₀ : F) :
    ¬ lowDegreeLineAccepts dP (pointIndicator t₀) :=
  not_lowDegreeLineAccepts_pointIndicator (succ_lt_card_constraintDegree hl hdP hconstraint) t₀

/-- The constraint-line test is sensitive at every point of the line: changing one value can
change its verdict. -/
theorem lowDegreeLineAccepts_sensitive_constraintDegree (t₀ : F) :
    ∃ u v : F → F, (∀ t, t ≠ t₀ → u t = v t) ∧
      lowDegreeLineAccepts dP u ∧ ¬ lowDegreeLineAccepts dP v :=
  lowDegreeLineAccepts_sensitive (succ_lt_card_constraintDegree hl hdP hconstraint) t₀

/-- Any selector deciding the constraint-line test has arity at least `Fintype.card F`. -/
theorem card_le_of_lowDegreeLineAccepts_arity_constraintDegree {k : ℕ}
    (sel : Fin k → F) (P : (Fin k → F) → Prop)
    (hP : ∀ values : F → F, lowDegreeLineAccepts dP values ↔ P fun i => values (sel i)) :
    Fintype.card F ≤ k :=
  card_le_of_lowDegreeLineAccepts_arity (succ_lt_card_constraintDegree hl hdP hconstraint) sel P hP

end Constraint

/-! ### The residual-degree test, at `degreeBound` -/

section DegreeBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {degreeBound : ℕ}
  (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)

include hdegree_param

/-- A one-point spike is not accepted at the residual degree bound. -/
theorem not_lowDegreeLineAccepts_pointIndicator_degreeBound (t₀ : F) :
    ¬ lowDegreeLineAccepts degreeBound (pointIndicator t₀) :=
  not_lowDegreeLineAccepts_pointIndicator (succ_lt_card_degreeBound hdegree_param) t₀

/-- The residual-degree test is sensitive at every point of the line: changing one value can
change its verdict. -/
theorem lowDegreeLineAccepts_sensitive_degreeBound (t₀ : F) :
    ∃ u v : F → F, (∀ t, t ≠ t₀ → u t = v t) ∧
      lowDegreeLineAccepts degreeBound u ∧ ¬ lowDegreeLineAccepts degreeBound v :=
  lowDegreeLineAccepts_sensitive (succ_lt_card_degreeBound hdegree_param) t₀

/-- Any selector deciding the residual-degree test has arity at least `Fintype.card F`. -/
theorem card_le_of_lowDegreeLineAccepts_arity_degreeBound {k : ℕ}
    (sel : Fin k → F) (P : (Fin k → F) → Prop)
    (hP : ∀ values : F → F, lowDegreeLineAccepts degreeBound values ↔ P fun i => values (sel i)) :
    Fintype.card F ≤ k :=
  card_le_of_lowDegreeLineAccepts_arity (succ_lt_card_degreeBound hdegree_param) sel P hP

end DegreeBound

end

end
end PCP.BGHSV04
