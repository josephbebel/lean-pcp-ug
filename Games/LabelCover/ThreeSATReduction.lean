import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Defs
import Games.LabelCover.Basic

/-!
# Finite satisfiability reduction from 3SAT to Label Cover

This file formalizes the direct finite reduction from 3SAT to Label Cover and proves that it
preserves satisfiability in both directions. It is a statement about finite instances; it does not
give an encoded polynomial-time reduction.

## Overview

The reduction works as follows:
1. **Graph structure**: variables on the left, clauses on the right. Edge (xᵢ, Cⱼ) exists
   iff variable xᵢ appears in clause Cⱼ.
2. **Label sets**: variables get labels {0, 1} (truth values). Clauses get labels in
   `Bool × Bool × Bool`, a value for each of their three literal positions.
3. **Constraints**: for edge (xᵢ, Cⱼ), the constraint requires that the clause label satisfies
   Cⱼ and agrees with the variable's truth value at every position where xᵢ occurs in Cⱼ.

## Main results

* `Games.ThreeSAT`: a 3SAT formula.
* `Games.ThreeSATReduction.labelCoverOfThreeSAT`: the Label Cover instance built from a formula.
* `Games.ThreeSATReduction.completeness`: satisfiable 3SAT → satisfiable Label Cover.
* `Games.ThreeSATReduction.soundness`: satisfiable Label Cover → satisfiable 3SAT.
* `Games.ThreeSATReduction.sat_iff_labelCover_sat`: the two satisfiability notions agree.

The edge set is a `Finset` of variable–clause pairs, so repeated occurrences of a variable in one
clause become one edge; `edgeConstraint` checks all such positions at once. This does not affect
satisfiability, but an occurrence-weighted gap argument needs a representation that keeps
occurrences.

This is the standard consistency-checking reduction. Unlike PCP-based reductions, it produces no
gap between satisfiable and unsatisfiable cases.
-/

namespace Games
open Finset

/-!
## 3SAT Definition

A 3SAT instance consists of:
- n variables
- m clauses, each with exactly 3 literals
- Each literal is a variable or its negation
-/

/-- A literal is either a variable or its negation. -/
structure Literal (n : ℕ) where
  /-- The variable index -/
  var : Fin n
  /-- True if the literal is positive (xᵢ), false if negated (¬xᵢ) -/
  polarity : Bool
  deriving DecidableEq

/-- A clause is a disjunction of exactly 3 literals. -/
structure Clause (n : ℕ) where
  /-- First literal -/
  lit1 : Literal n
  /-- Second literal -/
  lit2 : Literal n
  /-- Third literal -/
  lit3 : Literal n
  deriving DecidableEq

/-- A 3SAT formula with n variables and m clauses. -/
structure ThreeSAT where
  /-- Number of variables -/
  numVars : ℕ
  /-- The clauses -/
  clauses : List (Clause numVars)
  /-- There is at least one clause -/
  clauses_nonempty : clauses ≠ []

namespace ThreeSAT

/-- A truth assignment is a function from variable indices to Boolean values. -/
def Assignment (φ : ThreeSAT) := Fin φ.numVars → Bool

/-- Evaluate a literal under an assignment. -/
def evalLiteral (a : Assignment φ) (l : Literal φ.numVars) : Bool :=
  if l.polarity then a l.var else !a l.var

/-- A clause is satisfied if at least one of its literals evaluates to true. -/
def satisfiesClause (a : Assignment φ) (c : Clause φ.numVars) : Prop :=
  evalLiteral a c.lit1 = true ∨ evalLiteral a c.lit2 = true ∨ evalLiteral a c.lit3 = true

instance (a : Assignment φ) (c : Clause φ.numVars) : Decidable (satisfiesClause a c) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- A formula is satisfiable if some assignment satisfies all clauses. -/
def IsSatisfiable (φ : ThreeSAT) : Prop :=
  ∃ a : Assignment φ, ∀ c ∈ φ.clauses, satisfiesClause a c

/-- A formula is satisfied by assignment a if all clauses are satisfied. -/
def satisfies (φ : ThreeSAT) (a : Assignment φ) : Prop :=
  ∀ c ∈ φ.clauses, satisfiesClause a c

end ThreeSAT

/-!
## The Reduction

We now construct a Label Cover instance from a 3SAT formula.
-/

namespace ThreeSATReduction

variable (φ : ThreeSAT)

/-- Variables are indexed by Fin φ.numVars -/
abbrev VarVertex := Fin φ.numVars

/-- Clauses are indexed by Fin (φ.clauses.length) -/
abbrev ClauseVertex := Fin φ.clauses.length

/-- Variable labels are Boolean (truth values). -/
abbrev VarLabel := Bool

/-- A local assignment to a clause's 3 literals. -/
structure ClauseAssignment (c : Clause φ.numVars) where
  /-- Value assigned to first literal's variable -/
  val1 : Bool
  /-- Value assigned to second literal's variable -/
  val2 : Bool
  /-- Value assigned to third literal's variable -/
  val3 : Bool
  deriving DecidableEq

/-- Fintype instance for ClauseAssignment via equivalence to Bool × Bool × Bool. -/
instance {c : Clause φ.numVars} : Fintype (ClauseAssignment φ c) :=
  Fintype.ofEquiv (Bool × Bool × Bool) {
    toFun := fun ⟨b1, b2, b3⟩ => ⟨b1, b2, b3⟩
    invFun := fun ca => (ca.val1, ca.val2, ca.val3)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

/-- Check if a clause assignment satisfies the clause. -/
def ClauseAssignment.satisfies {c : Clause φ.numVars} (ca : ClauseAssignment φ c) : Prop :=
  let v1 := if c.lit1.polarity then ca.val1 else !ca.val1
  let v2 := if c.lit2.polarity then ca.val2 else !ca.val2
  let v3 := if c.lit3.polarity then ca.val3 else !ca.val3
  v1 = true ∨ v2 = true ∨ v3 = true

instance {c : Clause φ.numVars} (ca : ClauseAssignment φ c) :
    Decidable (ClauseAssignment.satisfies φ ca) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The set of satisfying assignments to a clause. -/
def satisfyingAssignments (c : Clause φ.numVars) : Finset (ClauseAssignment φ c) :=
  Finset.univ.filter fun ca => ClauseAssignment.satisfies φ ca

/-- A variable appears in a clause if it's one of the three literals. -/
def appearsIn (v : Fin φ.numVars) (c : Clause φ.numVars) : Prop :=
  c.lit1.var = v ∨ c.lit2.var = v ∨ c.lit3.var = v

instance (v : Fin φ.numVars) (c : Clause φ.numVars) : Decidable (appearsIn φ v c) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Get the clause at index j. -/
def getClause (j : ClauseVertex φ) : Clause φ.numVars :=
  φ.clauses[j.val]'(j.isLt)

/-- The edges of the bipartite graph: (variable, clause) where variable appears in clause. -/
def edges : Finset (VarVertex φ × ClauseVertex φ) :=
  Finset.univ.filter fun ⟨v, j⟩ => appearsIn φ v (getClause φ j)

/-- For the Label Cover instance, we use a common label set for clauses.
    A clause label is a triple of Booleans representing values for its 3 literals. -/
abbrev ClauseLabelRaw := Bool × Bool × Bool

/-- Check if a raw clause label satisfies a given clause. -/
def satisfiesRaw (c : Clause φ.numVars) (l : ClauseLabelRaw) : Prop :=
  let v1 := if c.lit1.polarity then l.1 else !l.1
  let v2 := if c.lit2.polarity then l.2.1 else !l.2.1
  let v3 := if c.lit3.polarity then l.2.2 else !l.2.2
  v1 = true ∨ v2 = true ∨ v3 = true

instance (c : Clause φ.numVars) (l : ClauseLabelRaw) : Decidable (satisfiesRaw φ c l) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Extract the value for a specific variable from a clause label, given which position
    (1, 2, or 3) that variable occupies in the clause. -/
def extractValue (l : ClauseLabelRaw) (pos : Fin 3) : Bool :=
  match pos with
  | ⟨0, _⟩ => l.1
  | ⟨1, _⟩ => l.2.1
  | ⟨2, _⟩ => l.2.2

/-- Find which position a variable occupies in a clause (if any).
    Returns 0 for lit1, 1 for lit2, 2 for lit3. -/
def findPosition (v : Fin φ.numVars) (c : Clause φ.numVars) : Option (Fin 3) :=
  if c.lit1.var = v then some ⟨0, by omega⟩
  else if c.lit2.var = v then some ⟨1, by omega⟩
  else if c.lit3.var = v then some ⟨2, by omega⟩
  else none

/-- Check if all positions where a variable appears have the matching value. -/
def allPositionsMatch (l : ClauseLabelRaw) (b : VarLabel) (v : Fin n) (c : Clause n) : Bool :=
  (if c.lit1.var = v then l.1 == b else true) &&
  (if c.lit2.var = v then l.2.1 == b else true) &&
  (if c.lit3.var = v then l.2.2 == b else true)

/-- The constraint for an edge (v, j): pairs (b, l) where b is the variable's value
    and l is a satisfying clause label that has value b at every position where v occurs. -/
def edgeConstraint (v : VarVertex φ) (j : ClauseVertex φ) : Finset (VarLabel × ClauseLabelRaw) :=
  let c := getClause φ j
  Finset.univ.filter fun ⟨b, l⟩ =>
    satisfiesRaw φ c l ∧ allPositionsMatch l b v c

/-- The edge set is nonempty when the formula has at least one clause. -/
lemma edges_nonempty (hφ : φ.clauses.length > 0) (_hv : φ.numVars > 0) :
    (edges φ).Nonempty := by
  -- Pick the first clause and its first literal's variable
  let c0 := φ.clauses[0]'hφ
  let v := c0.lit1.var
  let jIdx : ClauseVertex φ := ⟨0, hφ⟩
  refine ⟨(v, jIdx), ?_⟩
  simp only [edges, mem_filter, Finset.mem_univ, true_and]
  unfold appearsIn getClause
  left
  rfl

/-- The Label Cover instance constructed from a 3SAT formula. -/
noncomputable def labelCoverOfThreeSAT (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0) :
    LabelCover (VarVertex φ) (ClauseVertex φ) VarLabel ClauseLabelRaw where
  edges := edges φ
  constraint := fun ⟨v, j⟩ => edgeConstraint φ v j
  edges_nonempty := edges_nonempty φ hφ hv

/-!
## Completeness

If the 3SAT formula is satisfiable, then the Label Cover instance is satisfiable.
-/

/-- Convert a 3SAT assignment to a Label Cover assignment. -/
noncomputable def toLabelCoverAssignment (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0)
    (a : ThreeSAT.Assignment φ) :
    LabelCover.Assignment (labelCoverOfThreeSAT φ hφ hv) where
  labelA := fun v => a v
  labelB := fun j =>
    let c := getClause φ j
    (a c.lit1.var, a c.lit2.var, a c.lit3.var)

/-- Completeness: A satisfying 3SAT assignment yields a satisfying Label Cover assignment. -/
theorem completeness (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0)
    (a : ThreeSAT.Assignment φ) (ha : ThreeSAT.satisfies φ a) :
    ∀ e ∈ (labelCoverOfThreeSAT φ hφ hv).edges,
      (labelCoverOfThreeSAT φ hφ hv).satisfies (toLabelCoverAssignment φ hφ hv a) e := by
  intro ⟨v, j⟩ he
  simp only [LabelCover.satisfies, labelCoverOfThreeSAT, toLabelCoverAssignment]
  simp only [edgeConstraint, mem_filter, Finset.mem_univ, true_and]
  constructor
  · -- The clause label satisfies the clause
    let c := getClause φ j
    have hc : c ∈ φ.clauses := List.getElem_mem j.isLt
    have hsat := ha c hc
    simp only [ThreeSAT.satisfiesClause, ThreeSAT.evalLiteral] at hsat
    simp only [satisfiesRaw]
    rcases hsat with h1 | h2 | h3
    · left
      simp only [c] at h1
      split_ifs at h1 ⊢ <;> simp_all
    · right; left
      simp only [c] at h2
      split_ifs at h2 ⊢ <;> simp_all
    · right; right
      simp only [c] at h3
      split_ifs at h3 ⊢ <;> simp_all
  · -- All positions where the variable appears have the matching value
    simp only [labelCoverOfThreeSAT, edges, mem_filter, Finset.mem_univ, true_and] at he
    unfold appearsIn getClause at he
    unfold allPositionsMatch getClause
    split_ifs <;> simp_all

/-- Completeness stated in terms of satisfiability. -/
theorem completeness' (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0)
    (hsat : ThreeSAT.IsSatisfiable φ) :
    (labelCoverOfThreeSAT φ hφ hv).IsSatisfiable := by
  obtain ⟨a, ha⟩ := hsat
  exact ⟨toLabelCoverAssignment φ hφ hv a, completeness φ hφ hv a ha⟩

/-!
## Soundness

If the Label Cover instance is satisfiable, then the 3SAT formula is satisfiable.
-/

/-- Convert a Label Cover assignment to a 3SAT assignment. -/
noncomputable def toThreeSATAssignment (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0)
    (c : LabelCover.Assignment (labelCoverOfThreeSAT φ hφ hv)) :
    ThreeSAT.Assignment φ :=
  fun v => c.labelA v

/-- If a clause label matches `b` at every position of `c.lit1.var` in `c`, then its first
    component is `b`. -/
lemma allPositionsMatch_lit1 {l : ClauseLabelRaw} {b : VarLabel} {c : Clause n}
    (h : allPositionsMatch l b c.lit1.var c = true) : l.1 = b := by
  simp only [allPositionsMatch, Bool.and_eq_true, ite_true] at h
  exact eq_of_beq h.1.1

/-- Helper lemma for the second literal position. -/
lemma allPositionsMatch_lit2 {l : ClauseLabelRaw} {b : VarLabel} {c : Clause n}
    (h : allPositionsMatch l b c.lit2.var c = true) : l.2.1 = b := by
  simp only [allPositionsMatch, Bool.and_eq_true, ite_true] at h
  exact eq_of_beq h.1.2

/-- Helper lemma for the third literal position. -/
lemma allPositionsMatch_lit3 {l : ClauseLabelRaw} {b : VarLabel} {c : Clause n}
    (h : allPositionsMatch l b c.lit3.var c = true) : l.2.2 = b := by
  simp only [allPositionsMatch, Bool.and_eq_true, ite_true] at h
  exact eq_of_beq h.2

/-- Soundness: A satisfying Label Cover assignment yields a satisfying 3SAT assignment. -/
theorem soundness (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0)
    (lc : LabelCover.Assignment (labelCoverOfThreeSAT φ hφ hv))
    (hlc : ∀ e ∈ (labelCoverOfThreeSAT φ hφ hv).edges,
      (labelCoverOfThreeSAT φ hφ hv).satisfies lc e) :
    ThreeSAT.satisfies φ (toThreeSATAssignment φ hφ hv lc) := by
  intro clause hclause
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hclause
  have heq : φ.clauses[j.val]'(j.isLt) = clause := by rw [← List.get_eq_getElem]; exact hj
  -- the three edges at clause `j`
  have hv1_edge : (clause.lit1.var, j) ∈ (labelCoverOfThreeSAT φ hφ hv).edges := by
    simp only [labelCoverOfThreeSAT, edges, mem_filter, Finset.mem_univ, true_and]
    unfold appearsIn getClause; left; exact heq ▸ rfl
  have hv2_edge : (clause.lit2.var, j) ∈ (labelCoverOfThreeSAT φ hφ hv).edges := by
    simp only [labelCoverOfThreeSAT, edges, mem_filter, Finset.mem_univ, true_and]
    unfold appearsIn getClause; right; left; exact heq ▸ rfl
  have hv3_edge : (clause.lit3.var, j) ∈ (labelCoverOfThreeSAT φ hφ hv).edges := by
    simp only [labelCoverOfThreeSAT, edges, mem_filter, Finset.mem_univ, true_and]
    unfold appearsIn getClause; right; right; exact heq ▸ rfl
  have hsat1 := hlc (clause.lit1.var, j) hv1_edge
  have hsat2 := hlc (clause.lit2.var, j) hv2_edge
  have hsat3 := hlc (clause.lit3.var, j) hv3_edge
  simp only [LabelCover.satisfies, labelCoverOfThreeSAT, edgeConstraint,
    mem_filter, Finset.mem_univ, true_and, getClause, heq] at hsat1 hsat2 hsat3
  obtain ⟨hsat_clause, hpos1⟩ := hsat1
  obtain ⟨_, hpos2⟩ := hsat2
  obtain ⟨_, hpos3⟩ := hsat3
  have hm1 : (lc.labelB j).1 = lc.labelA clause.lit1.var := allPositionsMatch_lit1 hpos1
  have hm2 : (lc.labelB j).2.1 = lc.labelA clause.lit2.var := allPositionsMatch_lit2 hpos2
  have hm3 : (lc.labelB j).2.2 = lc.labelA clause.lit3.var := allPositionsMatch_lit3 hpos3
  simp only [satisfiesRaw] at hsat_clause
  simp only [ThreeSAT.satisfiesClause, ThreeSAT.evalLiteral, toThreeSATAssignment]
  -- case split on which literal the clause label satisfies
  rcases hsat_clause with h1 | h2 | h3
  · -- First literal satisfied
    left
    rw [hm1] at h1
    split_ifs at h1 ⊢ <;> simp_all
  · -- Second literal satisfied
    right; left
    rw [hm2] at h2
    split_ifs at h2 ⊢ <;> simp_all
  · -- Third literal satisfied
    right; right
    rw [hm3] at h3
    split_ifs at h3 ⊢ <;> simp_all

/-- Soundness stated in terms of satisfiability. -/
theorem soundness' (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0)
    (hsat : (labelCoverOfThreeSAT φ hφ hv).IsSatisfiable) :
    ThreeSAT.IsSatisfiable φ := by
  obtain ⟨c, hc⟩ := hsat
  exact ⟨toThreeSATAssignment φ hφ hv c, soundness φ hφ hv c hc⟩

/-!
## Main Result: Equivalence
-/

/-- The 3SAT formula is satisfiable iff the Label Cover instance is satisfiable. -/
theorem sat_iff_labelCover_sat (hφ : φ.clauses.length > 0) (hv : φ.numVars > 0) :
    ThreeSAT.IsSatisfiable φ ↔ (labelCoverOfThreeSAT φ hφ hv).IsSatisfiable :=
  ⟨completeness' φ hφ hv, soundness' φ hφ hv⟩

end ThreeSATReduction

/-!
## Computational scope

`sat_iff_labelCover_sat` is an equivalence between finite instances; this file gives no
bit-string encoding or `Complexity.FP` program, so it does not by itself establish NP-hardness.
The edge set also merges repeated variable–clause pairs. A label-cover instance that keeps
occurrences, with a constant gap, is `Hardness.Feige.feigeLabelCover` (module
`Hardness.Feige.BaseGame.LabelCoverSeam`).
-/
end Games
