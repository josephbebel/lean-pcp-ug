import PCP.Dinur.Unsat
import PCP.Verifier.ThreeSAT
import Mathlib.Tactic

/-!
# The direct constraint graph of a 3SAT formula

From a finite 3SAT formula `phi` this file builds a constraint graph `ofThreeSAT phi` with

* one vertex for each variable and one vertex for each clause;
* common alphabet `Bool ⊕ (Bool × Bool × Bool)`;
* three edges per clause, checking that the variable endpoint agrees with the
  corresponding coordinate of a satisfying local assignment at the clause endpoint.

The construction is a direct finite CSP encoding, not a PCP theorem.  It proves:

* satisfiability is equivalent to satisfiability of the original 3SAT formula
  (`satisfiable_ofThreeSAT_iff`);
* the graph has exactly `3 * number_of_clauses` edges, hence positive edge count;
* an unsatisfiable formula has `UNSAT ≥ 1 / numEdges`, since some edge is violated by every
  assignment (`one_div_numEdges_le_UNSAT_ofThreeSAT_of_unsat`).

`PCP.Dinur.ShortPCP.Seed` uses this graph as the linear-size, `1 / |E|`-gap comparison point
for the short-PCP seed of Dinur's Lemma 8.3.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
open Games

open scoped BigOperators

/-! ## Vertices, alphabet and clause data -/

/-- Vertices of the direct 3SAT constraint graph: variables on the left, clauses on the right. -/
abbrev ThreeSATVertex (phi : ThreeSAT) :=
  Fin phi.numVars ⊕ Fin phi.clauses.length

/-- Common alphabet for variables and clauses.

Variable vertices must use `Sum.inl b`; clause vertices must use
`Sum.inr (b1, b2, b3)`.  The edge relations enforce these tags. -/
abbrev ThreeSATSymbol :=
  Bool ⊕ (Bool × Bool × Bool)

/-- The `j`-th clause of a formula. -/
def clauseAt (phi : ThreeSAT) (j : Fin phi.clauses.length) : Clause phi.numVars :=
  phi.clauses[j.val]'j.isLt

theorem clauseAt_mem (phi : ThreeSAT) (j : Fin phi.clauses.length) :
    clauseAt phi j ∈ phi.clauses := by
  unfold clauseAt
  exact List.getElem_mem j.isLt

/-- The literal in position `i` of a clause. -/
def literalAt {n : ℕ} (c : Clause n) (i : Fin 3) : Literal n :=
  if i = 0 then
    c.lit1
  else if i = 1 then
    c.lit2
  else
    c.lit3

/-- The coordinate in a clause-local assignment corresponding to position `i`. -/
def tripleCoord (t : Bool × Bool × Bool) (i : Fin 3) : Bool :=
  if i = 0 then
    t.1
  else if i = 1 then
    t.2.1
  else
    t.2.2

/-- The local triple induced on a clause by a global Boolean assignment. -/
def tripleOfAssignment {n : ℕ} (a : Fin n → Bool) (c : Clause n) : Bool × Bool × Bool :=
  (a c.lit1.var, a c.lit2.var, a c.lit3.var)

@[simp]
theorem literalAt_zero {n : ℕ} (c : Clause n) : literalAt c 0 = c.lit1 := by
  simp [literalAt]

@[simp]
theorem literalAt_one {n : ℕ} (c : Clause n) : literalAt c 1 = c.lit2 := by
  simp [literalAt]

@[simp]
theorem literalAt_two {n : ℕ} (c : Clause n) : literalAt c 2 = c.lit3 := by
  simp [literalAt]

@[simp]
theorem tripleCoord_zero (t : Bool × Bool × Bool) : tripleCoord t 0 = t.1 := by
  simp [tripleCoord]

@[simp]
theorem tripleCoord_one (t : Bool × Bool × Bool) : tripleCoord t 1 = t.2.1 := by
  simp [tripleCoord]

@[simp]
theorem tripleCoord_two (t : Bool × Bool × Bool) : tripleCoord t 2 = t.2.2 := by
  simp [tripleCoord]

theorem tripleCoord_tripleOfAssignment_literalAt {n : ℕ} (a : Fin n → Bool)
    (c : Clause n) (i : Fin 3) :
    tripleCoord (tripleOfAssignment a c) i = a (literalAt c i).var := by
  fin_cases i <;> simp [tripleOfAssignment]

/-! ## Clause relations and graph construction -/

/-- A local clause triple satisfies the clause under the literal polarities. -/
def tripleSatisfiesClause {n : ℕ} (c : Clause n) (t : Bool × Bool × Bool) : Prop :=
  (if c.lit1.polarity then t.1 else !t.1) = true ∨
    (if c.lit2.polarity then t.2.1 else !t.2.1) = true ∨
      (if c.lit3.polarity then t.2.2 else !t.2.2) = true

theorem tripleOfAssignment_satisfiesClause_iff (phi : ThreeSAT)
    (a : ThreeSAT.Assignment phi) (c : Clause phi.numVars) :
    tripleSatisfiesClause c (tripleOfAssignment a c) ↔ ThreeSAT.satisfiesClause a c := by
  rfl

/-- The edge relation for the `i`-th literal edge of a clause. -/
noncomputable def threeSATRel {n : ℕ} (c : Clause n) (i : Fin 3) :
    Finset (ThreeSATSymbol × ThreeSATSymbol) := by
  classical
  exact Finset.univ.filter fun p =>
    match p with
    | (Sum.inl b, Sum.inr t) => tripleSatisfiesClause c t ∧ tripleCoord t i = b
    | _ => False

@[simp]
theorem mem_threeSATRel {n : ℕ} {c : Clause n} {i : Fin 3}
    {b : Bool} {t : Bool × Bool × Bool} :
    (Sum.inl b, Sum.inr t) ∈ threeSATRel c i ↔
      tripleSatisfiesClause c t ∧ tripleCoord t i = b := by
  simp [threeSATRel]

@[simp]
theorem mem_threeSATRel_inr_left {n : ℕ} {c : Clause n} {i : Fin 3}
    {t : Bool × Bool × Bool} {y : ThreeSATSymbol} :
    (Sum.inr t, y) ∈ threeSATRel c i ↔ False := by
  cases y <;> simp [threeSATRel]

@[simp]
theorem mem_threeSATRel_inl_inl {n : ℕ} {c : Clause n} {i : Fin 3}
    {b b' : Bool} :
    (Sum.inl b, Sum.inl b') ∈ threeSATRel c i ↔ False := by
  simp [threeSATRel]

/-- The edge corresponding to the `i`-th literal of the `j`-th clause. -/
noncomputable def threeSATEdge (phi : ThreeSAT) (j : Fin phi.clauses.length) (i : Fin 3) :
    ConstraintEdge (ThreeSATVertex phi) ThreeSATSymbol :=
  let c := clauseAt phi j
  { fst := Sum.inl (literalAt c i).var
    snd := Sum.inr j
    rel := threeSATRel c i }

/-- The direct 3SAT constraint graph. -/
noncomputable def ofThreeSAT (phi : ThreeSAT) :
    ConstraintGraph (ThreeSATVertex phi) ThreeSATSymbol where
  edges :=
    (Finset.univ : Finset (Fin phi.clauses.length × Fin 3)).val.map
      (fun ji => threeSATEdge phi ji.1 ji.2)

@[simp]
theorem numEdges_ofThreeSAT (phi : ThreeSAT) :
    (ofThreeSAT phi).numEdges = phi.clauses.length * 3 := by
  simp [ofThreeSAT, numEdges]

theorem numEdges_ofThreeSAT_pos (phi : ThreeSAT) :
    0 < (ofThreeSAT phi).numEdges := by
  rw [numEdges_ofThreeSAT]
  have hlen : 0 < phi.clauses.length := by
    exact Nat.pos_of_ne_zero (fun h => phi.clauses_nonempty (List.length_eq_zero_iff.mp h))
  omega

@[simp]
theorem size_ofThreeSAT (phi : ThreeSAT) :
    (ofThreeSAT phi).size = phi.numVars + 4 * phi.clauses.length := by
  unfold ConstraintGraph.size ThreeSATVertex
  simp [ofThreeSAT, Fintype.card_sum, Fintype.card_fin]
  omega

theorem size_ofThreeSAT_le_four_mul_sized {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    (ofThreeSAT phi.1).size ≤ 4 * n := by
  rw [size_ofThreeSAT]
  have hsize := phi.2
  simp [PCP.threeSATSize] at hsize
  omega

/-! ## Completeness and soundness of the source encoding -/

/-- The graph assignment induced by a Boolean assignment `a`: each variable vertex gets
`Sum.inl` of its value and each clause vertex the triple of its literals' variable values. -/
def sourceAssignmentOfThreeSATAssignment (phi : ThreeSAT) (a : ThreeSAT.Assignment phi) :
    Assignment (ThreeSATVertex phi) ThreeSATSymbol
  | Sum.inl v => Sum.inl (a v)
  | Sum.inr j =>
      let c := clauseAt phi j
      Sum.inr (tripleOfAssignment a c)

theorem sourceAssignment_satisfies (phi : ThreeSAT) (a : ThreeSAT.Assignment phi)
    (ha : ThreeSAT.satisfies phi a) :
    (ofThreeSAT phi).Satisfies (sourceAssignmentOfThreeSATAssignment phi a) := by
  intro e he
  unfold ofThreeSAT at he
  rw [Multiset.mem_map] at he
  obtain ⟨ji, _hji, rfl⟩ := he
  rcases ji with ⟨j, i⟩
  unfold SatisfiesEdge sourceAssignmentOfThreeSATAssignment threeSATEdge
  rw [mem_threeSATRel]
  constructor
  · exact (tripleOfAssignment_satisfiesClause_iff phi a (clauseAt phi j)).mpr
      (ha (clauseAt phi j) (clauseAt_mem phi j))
  · exact tripleCoord_tripleOfAssignment_literalAt a (clauseAt phi j) i

theorem satisfiable_ofThreeSAT_of_satisfiable (phi : ThreeSAT)
    (hphi : ThreeSAT.IsSatisfiable phi) :
    (ofThreeSAT phi).Satisfiable := by
  rcases hphi with ⟨a, ha⟩
  exact ⟨sourceAssignmentOfThreeSATAssignment phi a, sourceAssignment_satisfies phi a ha⟩

/-- The Boolean assignment read off the variable vertices of a graph assignment (a vertex
carrying a clause triple reads as `false`). -/
def threeSATAssignmentOfSourceAssignment (phi : ThreeSAT)
    (sigma : Assignment (ThreeSATVertex phi) ThreeSATSymbol) : ThreeSAT.Assignment phi :=
  fun v =>
    match sigma (Sum.inl v) with
    | Sum.inl b => b
    | Sum.inr _ => false

theorem edge_mem_ofThreeSAT (phi : ThreeSAT) (j : Fin phi.clauses.length) (i : Fin 3) :
    threeSATEdge phi j i ∈ (ofThreeSAT phi).edges := by
  unfold ofThreeSAT
  rw [Multiset.mem_map]
  exact ⟨(j, i), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

/-- What a satisfied clause edge forces: the variable endpoint carries a Boolean tag, the
clause endpoint carries a triple satisfying the clause, and the two agree in the edge's
coordinate. -/
theorem exists_edgeData_of_satisfies_threeSATEdge (phi : ThreeSAT)
    (sigma : Assignment (ThreeSATVertex phi) ThreeSATSymbol)
    (j : Fin phi.clauses.length) (i : Fin 3)
    (h : SatisfiesEdge sigma (threeSATEdge phi j i)) :
    ∃ (b : Bool) (t : Bool × Bool × Bool),
      sigma (Sum.inl (literalAt (clauseAt phi j) i).var) = Sum.inl b ∧
        sigma (Sum.inr j) = Sum.inr t ∧
          tripleSatisfiesClause (clauseAt phi j) t ∧ tripleCoord t i = b := by
  cases hsVar : sigma (Sum.inl (literalAt (clauseAt phi j) i).var) with
  | inr tv =>
      have hfalse : False := by
        simp [SatisfiesEdge, threeSATEdge, hsVar] at h
      exact False.elim hfalse
  | inl b =>
      cases hsClause : sigma (Sum.inr j) with
      | inl bc =>
          have hfalse : False := by
            simp [SatisfiesEdge, threeSATEdge, hsVar, hsClause] at h
          exact False.elim hfalse
      | inr t =>
          have hrel :
              tripleSatisfiesClause (clauseAt phi j) t ∧ tripleCoord t i = b := by
            simpa [SatisfiesEdge, threeSATEdge, hsVar, hsClause] using h
          exact ⟨b, t, rfl, rfl, hrel.1, hrel.2⟩

theorem satisfies_clauseAt_of_source_satisfies (phi : ThreeSAT)
    (sigma : Assignment (ThreeSATVertex phi) ThreeSATSymbol)
    (hsigma : (ofThreeSAT phi).Satisfies sigma) (j : Fin phi.clauses.length) :
    ThreeSAT.satisfiesClause (threeSATAssignmentOfSourceAssignment phi sigma)
      (clauseAt phi j) := by
  let c := clauseAt phi j
  have h0 := hsigma (threeSATEdge phi j 0) (edge_mem_ofThreeSAT phi j 0)
  have h1 := hsigma (threeSATEdge phi j 1) (edge_mem_ofThreeSAT phi j 1)
  have h2 := hsigma (threeSATEdge phi j 2) (edge_mem_ofThreeSAT phi j 2)
  obtain ⟨b0, t0, hv0, hc0, ht0, hcoord0⟩ :=
    exists_edgeData_of_satisfies_threeSATEdge phi sigma j 0 h0
  obtain ⟨b1, t1, hv1, hc1, _ht1, hcoord1⟩ :=
    exists_edgeData_of_satisfies_threeSATEdge phi sigma j 1 h1
  obtain ⟨b2, t2, hv2, hc2, _ht2, hcoord2⟩ :=
    exists_edgeData_of_satisfies_threeSATEdge phi sigma j 2 h2
  have ht1eq : t1 = t0 := by
    simpa [hc0] using hc1.symm
  have ht2eq : t2 = t0 := by
    simpa [hc0] using hc2.symm
  have hcoord1' : t0.2.1 = b1 := by
    simpa [ht1eq] using hcoord1
  have hcoord2' : t0.2.2 = b2 := by
    simpa [ht2eq] using hcoord2
  have hv0' : sigma (Sum.inl c.lit1.var) = Sum.inl b0 := by
    simpa [c] using hv0
  have hv1' : sigma (Sum.inl c.lit2.var) = Sum.inl b1 := by
    simpa [c] using hv1
  have hv2' : sigma (Sum.inl c.lit3.var) = Sum.inl b2 := by
    simpa [c] using hv2
  change ThreeSAT.satisfiesClause (threeSATAssignmentOfSourceAssignment phi sigma) c
  rw [← tripleOfAssignment_satisfiesClause_iff phi]
  simpa [tripleOfAssignment, threeSATAssignmentOfSourceAssignment, c, hv0', hv1', hv2',
    hcoord0.symm, hcoord1'.symm, hcoord2'.symm] using ht0

theorem satisfiable_of_satisfiable_ofThreeSAT (phi : ThreeSAT)
    (hG : (ofThreeSAT phi).Satisfiable) :
    ThreeSAT.IsSatisfiable phi := by
  rcases hG with ⟨sigma, hsigma⟩
  refine ⟨threeSATAssignmentOfSourceAssignment phi sigma, ?_⟩
  intro c hc
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hc
  let jfin : Fin phi.clauses.length := ⟨j, hj_lt⟩
  have hc_eq : clauseAt phi jfin = c := by
    unfold clauseAt
    exact hj_eq
  rw [← hc_eq]
  exact satisfies_clauseAt_of_source_satisfies phi sigma hsigma jfin

/-- The source graph is satisfiable exactly when the original 3SAT formula is satisfiable. -/
theorem satisfiable_ofThreeSAT_iff (phi : ThreeSAT) :
    (ofThreeSAT phi).Satisfiable ↔ ThreeSAT.IsSatisfiable phi :=
  ⟨satisfiable_of_satisfiable_ofThreeSAT phi, satisfiable_ofThreeSAT_of_satisfiable phi⟩

theorem UNSAT_ofThreeSAT_eq_zero_iff (phi : ThreeSAT) :
    (ofThreeSAT phi).UNSAT = 0 ↔ ThreeSAT.IsSatisfiable phi := by
  rw [UNSAT_eq_zero_iff_satisfiable, satisfiable_ofThreeSAT_iff]

/-- An unsatisfiable 3SAT formula gives `1 / numEdges ≤ UNSAT (ofThreeSAT phi)`. -/
theorem one_div_numEdges_le_UNSAT_ofThreeSAT_of_unsat (phi : ThreeSAT)
    (hunsat : ¬ ThreeSAT.IsSatisfiable phi) :
    1 / ((ofThreeSAT phi).numEdges : ℝ) ≤ (ofThreeSAT phi).UNSAT := by
  have hne : (ofThreeSAT phi).UNSAT ≠ 0 :=
    fun hzero => hunsat ((UNSAT_ofThreeSAT_eq_zero_iff phi).mp hzero)
  exact one_div_numEdges_le_UNSAT_of_pos _
    (lt_of_le_of_ne (UNSAT_nonneg _) (Ne.symm hne))

end ConstraintGraph
end
end PCP.Dinur
