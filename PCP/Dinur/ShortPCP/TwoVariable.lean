import PCP.Dinur.Unsat
import PCP.HPS.SatReduction
import Mathlib.Tactic

/-!
# The two-variable reduction in Dinur's Lemma 8.3

This file formalizes the finite combinatorial step in the proof of Lemma 8.3 of Dinur,
*The PCP theorem by gap amplification*: given a Boolean constraint system whose constraints
query at most `q` variables, introduce one "big" variable for each constraint
occurrence and replace that constraint by `q` binary consistency checks.

The Ben-Sasson–Sudan high-arity PCP theorem is a separate input (the
`PCP.Dinur.BenSassonSudan.*` modules), and the final constant-alphabet composition is
`PCP.Dinur.ShortPCP.Composition`; this file is the reduction between them, proved directly
over finite constraint graphs. A high-arity constraint keeps a Boolean circuit for its local
predicate rather than only its truth table, because the composition step replaces each
predicate by a circuit-trace graph whose size is linear in that circuit's size.

## Main results

* `twoVariableGraph`: the binary constraint graph of a high-arity CSP.
* `source_unsatCount_le_twoVariableGraph_unsatCount`: every rejected source constraint of the
  decoded assignment yields a distinct rejected binary edge.
* `twoVariableGraph_UNSAT_ge_of_half_reject`: if every assignment violates at least half of
  the constraints, the two-variable graph has `UNSAT ≥ 1/(2q)`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace ShortPCPSeed

open scoped BigOperators

/-! ## High-arity Boolean CSPs -/

/-- A Boolean constraint of arity `q`: the `q` queried variables and a straight-line Boolean
circuit computing the local predicate. The circuit, not only its truth table, is kept
because the composition step of Dinur's Lemma 8.3 (`PCP.Dinur.ShortPCP.Composition`) needs a
size bound on it. -/
structure BoolConstraint (X : Type*) (q : ℕ) where
  /-- The queried source variable at each arity position. -/
  vars : Fin q → X
  /-- The local acceptance predicate, as a circuit on the `q` queried bits. -/
  predicate : PCP.Circuit q

namespace BoolConstraint

variable {X : Type*} {q : ℕ}

/-- A source assignment satisfies a high-arity constraint if its local word is
accepted by the constraint circuit. -/
def Satisfies (c : BoolConstraint X q) (σ : X → Bool) : Prop :=
  c.predicate.satByInput (fun i => σ (c.vars i))

instance (c : BoolConstraint X q) (σ : X → Bool) : Decidable (c.Satisfies σ) :=
  inferInstanceAs (Decidable (_ = true))

end BoolConstraint

/-- A finite list of fixed-arity Boolean constraints.  The list keeps occurrence
multiplicity, matching the paper's constraint-system counting. -/
structure BoolCSP (X : Type*) (q : ℕ) where
  constraints : List (BoolConstraint X q)

namespace BoolCSP

variable {X : Type*} {q : ℕ}

/-- The `j`-th constraint occurrence. -/
def constraintAt (Ψ : BoolCSP X q) (j : Fin Ψ.constraints.length) :
    BoolConstraint X q :=
  Ψ.constraints[j.val]'j.isLt

/-- A source assignment satisfies every constraint occurrence. -/
def Satisfies (Ψ : BoolCSP X q) (σ : X → Bool) : Prop :=
  ∀ j : Fin Ψ.constraints.length, (Ψ.constraintAt j).Satisfies σ

/-- Satisfiability of a high-arity Boolean constraint system. -/
def Satisfiable (Ψ : BoolCSP X q) : Prop :=
  ∃ σ : X → Bool, Ψ.Satisfies σ

/-- Number of constraint occurrences rejected by a source assignment. -/
def unsatCount (Ψ : BoolCSP X q) (σ : X → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin Ψ.constraints.length)).filter
    (fun j => ¬ (Ψ.constraintAt j).Satisfies σ)).card

theorem unsatCount_eq_zero_iff_satisfies (Ψ : BoolCSP X q) (σ : X → Bool) :
    Ψ.unsatCount σ = 0 ↔ Ψ.Satisfies σ := by
  classical
  unfold unsatCount Satisfies
  rw [Finset.card_eq_zero]
  constructor
  · intro h j
    have hj : j ∉ (Finset.univ : Finset (Fin Ψ.constraints.length)).filter
        (fun j => ¬ (Ψ.constraintAt j).Satisfies σ) := by
      simp [h]
    simpa using hj
  · intro h
    ext j
    simp [h j]

end BoolCSP

/-! ## Binary graph produced by the two-variable reduction -/

/-- Vertices of the two-variable reduction: original variables plus one big
variable for each high-arity constraint occurrence. -/
abbrev TwoVariableVertex (Ψ : BoolCSP X q) :=
  X ⊕ Fin Ψ.constraints.length

/-- The uniform alphabet used by the two-variable reduction.  Original vertices
use `Sum.inl b`; big constraint vertices use `Sum.inr localWord`. -/
abbrev TwoVariableSymbol (q : ℕ) :=
  Bool ⊕ (Fin q → Bool)

variable {X : Type*} {q : ℕ}

/-- The binary consistency relation for queried position `i` of a constraint `c`: the
variable endpoint carries a bit `b`, the big-variable endpoint carries a local word `a`
accepted by `c`'s predicate, and `a i = b`. -/
noncomputable def twoVariableRel (c : BoolConstraint X q) (i : Fin q) :
    Finset (TwoVariableSymbol q × TwoVariableSymbol q) := by
  classical
  exact Finset.univ.filter fun p =>
    match p with
    | (Sum.inl b, Sum.inr a) => c.predicate.satByInput a ∧ a i = b
    | _ => False

@[simp]
theorem mem_twoVariableRel {c : BoolConstraint X q} {i : Fin q}
    {b : Bool} {a : Fin q → Bool} :
    (Sum.inl b, Sum.inr a) ∈ twoVariableRel c i ↔
      c.predicate.satByInput a ∧ a i = b := by
  simp [twoVariableRel]

@[simp]
theorem mem_twoVariableRel_inr_left {c : BoolConstraint X q} {i : Fin q}
    {a : Fin q → Bool} {y : TwoVariableSymbol q} :
    (Sum.inr a, y) ∈ twoVariableRel c i ↔ False := by
  cases y <;> simp [twoVariableRel]

@[simp]
theorem mem_twoVariableRel_inl_inl {c : BoolConstraint X q} {i : Fin q}
    {b b' : Bool} :
    (Sum.inl b, Sum.inl b') ∈ twoVariableRel c i ↔ False := by
  simp [twoVariableRel]

/-- The binary edge for position `i` of constraint occurrence `j`. -/
noncomputable def twoVariableEdge (Ψ : BoolCSP X q)
    (j : Fin Ψ.constraints.length) (i : Fin q) :
    ConstraintEdge (TwoVariableVertex Ψ) (TwoVariableSymbol q) :=
  let c := Ψ.constraintAt j
  { fst := Sum.inl (c.vars i)
    snd := Sum.inr j
    rel := twoVariableRel c i }

/-- The graph obtained by replacing every high-arity constraint occurrence by
its binary consistency checks. -/
noncomputable def twoVariableGraph (Ψ : BoolCSP X q) :
    ConstraintGraph (TwoVariableVertex Ψ) (TwoVariableSymbol q) where
  edges :=
    (Finset.univ : Finset (Fin Ψ.constraints.length × Fin q)).val.map
      (fun ji => twoVariableEdge Ψ ji.1 ji.2)

@[simp]
theorem twoVariableGraph_numEdges (Ψ : BoolCSP X q) :
    (twoVariableGraph Ψ).numEdges = Ψ.constraints.length * q := by
  simp [twoVariableGraph, ConstraintGraph.numEdges]

theorem twoVariableGraph_numEdges_pos (Ψ : BoolCSP X q)
    (hconstraints : 0 < Ψ.constraints.length) (hq : 0 < q) :
    0 < (twoVariableGraph Ψ).numEdges := by
  rw [twoVariableGraph_numEdges]
  exact Nat.mul_pos hconstraints hq

@[simp]
theorem twoVariableGraph_size [Fintype X] (Ψ : BoolCSP X q) :
    (twoVariableGraph Ψ).size =
      Fintype.card X + Ψ.constraints.length + Ψ.constraints.length * q := by
  unfold ConstraintGraph.size TwoVariableVertex
  simp [twoVariableGraph, Fintype.card_sum, Fintype.card_fin]

/-! ## Completeness and decoding -/

/-- The two-variable assignment induced by a source assignment `σ`: each original vertex
gets `σ x` and each constraint vertex the local word `σ` gives that constraint. -/
def twoVariableLift (Ψ : BoolCSP X q) (σ : X → Bool) :
    Assignment (TwoVariableVertex Ψ) (TwoVariableSymbol q)
  | Sum.inl x => Sum.inl (σ x)
  | Sum.inr j => Sum.inr (fun i => σ ((Ψ.constraintAt j).vars i))

theorem twoVariableEdge_satisfies_lift (Ψ : BoolCSP X q) (σ : X → Bool)
    (j : Fin Ψ.constraints.length) (i : Fin q)
    (hσ : (Ψ.constraintAt j).Satisfies σ) :
    SatisfiesEdge (twoVariableLift Ψ σ) (twoVariableEdge Ψ j i) := by
  simp [SatisfiesEdge, twoVariableEdge, twoVariableLift, BoolConstraint.Satisfies] at hσ ⊢
  exact hσ

theorem twoVariableGraph_satisfies_lift (Ψ : BoolCSP X q) (σ : X → Bool)
    (hσ : Ψ.Satisfies σ) :
    (twoVariableGraph Ψ).Satisfies (twoVariableLift Ψ σ) := by
  intro e he
  rw [twoVariableGraph, Multiset.mem_map] at he
  obtain ⟨ji, _hji, rfl⟩ := he
  exact twoVariableEdge_satisfies_lift Ψ σ ji.1 ji.2 (hσ ji.1)

theorem twoVariableGraph_satisfiable_of_source (Ψ : BoolCSP X q)
    (hΨ : Ψ.Satisfiable) :
    (twoVariableGraph Ψ).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hΨ
  exact ⟨twoVariableLift Ψ σ, twoVariableGraph_satisfies_lift Ψ σ hσ⟩

/-- Decode the original Boolean variables from an arbitrary assignment to the
two-variable graph.  Malformed original vertices decode to `false`. -/
def decodeSmall (Ψ : BoolCSP X q)
    (τ : Assignment (TwoVariableVertex Ψ) (TwoVariableSymbol q)) : X → Bool :=
  fun x =>
    match τ (Sum.inl x) with
    | Sum.inl b => b
    | Sum.inr _ => false

theorem constraint_satisfied_of_all_twoVariableEdges_satisfied
    (Ψ : BoolCSP X q) (hq : 0 < q)
    (τ : Assignment (TwoVariableVertex Ψ) (TwoVariableSymbol q))
    (j : Fin Ψ.constraints.length)
    (hall : ∀ i : Fin q, SatisfiesEdge τ (twoVariableEdge Ψ j i)) :
    (Ψ.constraintAt j).Satisfies (decodeSmall Ψ τ) := by
  classical
  let c := Ψ.constraintAt j
  let i0 : Fin q := ⟨0, hq⟩
  have h0 := hall i0
  dsimp [SatisfiesEdge, twoVariableEdge] at h0
  change (τ (Sum.inl (c.vars i0)), τ (Sum.inr j)) ∈ twoVariableRel c i0 at h0
  cases hsmall0 : τ (Sum.inl (c.vars i0)) with
  | inl b0 =>
      cases hbig : τ (Sum.inr j) with
      | inl bbig =>
          simp [twoVariableRel, hsmall0, hbig] at h0
      | inr a =>
          have h0' : c.predicate.satByInput a ∧ a i0 = b0 := by
            simpa [twoVariableRel, hsmall0, hbig] using h0
          have ha_accept : c.predicate.satByInput a := h0'.1
          have hword : (fun i => decodeSmall Ψ τ (c.vars i)) = a := by
            funext i
            have hi := hall i
            dsimp [SatisfiesEdge, twoVariableEdge] at hi
            change (τ (Sum.inl (c.vars i)), τ (Sum.inr j)) ∈ twoVariableRel c i at hi
            rw [hbig] at hi
            cases hsmall : τ (Sum.inl (c.vars i)) with
            | inl b =>
                have hi' : c.predicate.satByInput a ∧ a i = b := by
                  simpa [twoVariableRel, hsmall] using hi
                have hib : a i = b := by
                  exact hi'.2
                simp [decodeSmall, hsmall, hib]
            | inr word =>
                simp [twoVariableRel, hsmall] at hi
          simpa [BoolConstraint.Satisfies, c, hword] using ha_accept
  | inr word =>
      cases hbig : τ (Sum.inr j) with
      | inl bbig =>
          simp [twoVariableRel, hsmall0, hbig] at h0
      | inr a =>
          simp [twoVariableRel, hsmall0, hbig] at h0

theorem exists_unsatisfied_twoVariableEdge_of_constraint_unsat
    (Ψ : BoolCSP X q) (hq : 0 < q)
    (τ : Assignment (TwoVariableVertex Ψ) (TwoVariableSymbol q))
    {j : Fin Ψ.constraints.length}
    (hj : ¬ (Ψ.constraintAt j).Satisfies (decodeSmall Ψ τ)) :
    ∃ i : Fin q, ¬ SatisfiesEdge τ (twoVariableEdge Ψ j i) := by
  classical
  by_contra hnone
  push Not at hnone
  exact hj (constraint_satisfied_of_all_twoVariableEdges_satisfied Ψ hq τ j hnone)

theorem source_satisfies_of_twoVariableGraph_satisfies
    (Ψ : BoolCSP X q) (hq : 0 < q)
    (τ : Assignment (TwoVariableVertex Ψ) (TwoVariableSymbol q))
    (hτ : (twoVariableGraph Ψ).Satisfies τ) :
    Ψ.Satisfies (decodeSmall Ψ τ) := by
  intro j
  refine constraint_satisfied_of_all_twoVariableEdges_satisfied Ψ hq τ j ?_
  intro i
  exact hτ (twoVariableEdge Ψ j i) (by
    simp [twoVariableGraph])

theorem source_satisfiable_of_twoVariableGraph_satisfiable
    (Ψ : BoolCSP X q) (hq : 0 < q)
    (hG : (twoVariableGraph Ψ).Satisfiable) :
    Ψ.Satisfiable := by
  obtain ⟨τ, hτ⟩ := hG
  exact ⟨decodeSmall Ψ τ, source_satisfies_of_twoVariableGraph_satisfies Ψ hq τ hτ⟩

theorem twoVariableGraph_satisfiable_iff
    (Ψ : BoolCSP X q) (hq : 0 < q) :
    (twoVariableGraph Ψ).Satisfiable ↔ Ψ.Satisfiable :=
  ⟨source_satisfiable_of_twoVariableGraph_satisfiable Ψ hq,
    twoVariableGraph_satisfiable_of_source Ψ⟩

/-! ## Soundness counting -/

theorem source_unsatCount_le_twoVariableGraph_unsatCount
    (Ψ : BoolCSP X q) (hq : 0 < q)
    (τ : Assignment (TwoVariableVertex Ψ) (TwoVariableSymbol q)) :
    Ψ.unsatCount (decodeSmall Ψ τ) ≤ (twoVariableGraph Ψ).unsatCount τ := by
  classical
  let badC : Finset (Fin Ψ.constraints.length) :=
    (Finset.univ : Finset (Fin Ψ.constraints.length)).filter
      (fun j => ¬ (Ψ.constraintAt j).Satisfies (decodeSmall Ψ τ))
  let badE : Finset (Fin Ψ.constraints.length × Fin q) :=
    (Finset.univ : Finset (Fin Ψ.constraints.length × Fin q)).filter
      (fun ji => ¬ SatisfiesEdge τ (twoVariableEdge Ψ ji.1 ji.2))
  have hexists : ∀ j ∈ badC, ∃ i : Fin q, (j, i) ∈ badE := by
    intro j hj
    have hbad : ¬ (Ψ.constraintAt j).Satisfies (decodeSmall Ψ τ) := by
      simpa [badC] using hj
    obtain ⟨i, hi⟩ := exists_unsatisfied_twoVariableEdge_of_constraint_unsat Ψ hq τ hbad
    exact ⟨i, by simp [badE, hi]⟩
  have hle_bad : badC.card ≤ badE.card := by
    let charge : {j // j ∈ badC} → Fin Ψ.constraints.length × Fin q :=
      fun j => (j.1, Classical.choose (hexists j.1 j.2))
    have hsub :
        (Finset.univ : Finset {j // j ∈ badC}).card ≤ badE.card := by
      refine Finset.card_le_card_of_injOn charge ?_ ?_
      · intro j _hj
        exact Classical.choose_spec (hexists j.1 j.2)
      · intro j _hj k _hk h
        exact Subtype.ext ((Prod.ext_iff.mp h).1)
    simpa using hsub
  have hbadC : Ψ.unsatCount (decodeSmall Ψ τ) = badC.card := by
    rfl
  have hbadE : (twoVariableGraph Ψ).unsatCount τ = badE.card := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges twoVariableGraph badE
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  omega

theorem UNSAT_ge_of_forall_unsatCount_ge
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {u : ℕ}
    (hE : 0 < G.numEdges)
    (hcount : ∀ τ : Assignment V S, u ≤ G.unsatCount τ) :
    (u : ℝ) / (G.numEdges : ℝ) ≤ G.UNSAT := by
  classical
  unfold UNSAT
  refine Finset.le_inf' _ _ ?_
  intro τ _hτ
  unfold unsatFracOn
  have hden : 0 < (G.numEdges : ℝ) := by exact_mod_cast hE
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount τ) hden.le

/-- If every source assignment violates at least `u` high-arity constraints,
then the two-variable graph has `UNSAT ≥ u / (m*q)`, where `m` is the number of constraint
occurrences. -/
theorem twoVariableGraph_UNSAT_ge_of_source_unsatCount
    [Fintype X] [DecidableEq X] (Ψ : BoolCSP X q)
    {u : ℕ} (hconstraints : 0 < Ψ.constraints.length) (hq : 0 < q)
    (hcount : ∀ σ : X → Bool, u ≤ Ψ.unsatCount σ) :
    (u : ℝ) / ((Ψ.constraints.length * q : ℕ) : ℝ) ≤
      (twoVariableGraph Ψ).UNSAT := by
  have hE : 0 < (twoVariableGraph Ψ).numEdges :=
    twoVariableGraph_numEdges_pos Ψ hconstraints hq
  rw [← twoVariableGraph_numEdges Ψ]
  refine UNSAT_ge_of_forall_unsatCount_ge (twoVariableGraph Ψ) hE ?_
  intro τ
  exact le_trans (hcount (decodeSmall Ψ τ))
    (source_unsatCount_le_twoVariableGraph_unsatCount Ψ hq τ)

/-- The two-variable soundness bound used in Lemma 8.3: if every source assignment
violates at least half of the high-arity constraints (`m ≤ 2 · unsatCount σ`), then after
replacing each constraint by `q` binary checks the resulting graph has `UNSAT ≥ 1/(2q)`. -/
theorem twoVariableGraph_UNSAT_ge_of_half_reject
    [Fintype X] [DecidableEq X] (Ψ : BoolCSP X q)
    (hconstraints : 0 < Ψ.constraints.length) (hq : 0 < q)
    (hhalf : ∀ σ : X → Bool, Ψ.constraints.length ≤ 2 * Ψ.unsatCount σ) :
    (1 : ℝ) / (2 * (q : ℝ)) ≤ (twoVariableGraph Ψ).UNSAT := by
  classical
  unfold UNSAT
  refine Finset.le_inf' _ _ ?_
  intro τ _hτ
  unfold unsatFracOn
  rw [twoVariableGraph_numEdges]
  have hsource_le :
      Ψ.unsatCount (decodeSmall Ψ τ) ≤ (twoVariableGraph Ψ).unsatCount τ :=
    source_unsatCount_le_twoVariableGraph_unsatCount Ψ hq τ
  have hcount_nat :
      Ψ.constraints.length ≤ 2 * (twoVariableGraph Ψ).unsatCount τ := by
    exact le_trans (hhalf (decodeSmall Ψ τ)) (Nat.mul_le_mul_left 2 hsource_le)
  have hm_pos : (0 : ℝ) < (Ψ.constraints.length : ℝ) := by
    exact_mod_cast hconstraints
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq
  have hcount_real :
      (Ψ.constraints.length : ℝ) ≤
        2 * ((twoVariableGraph Ψ).unsatCount τ : ℝ) := by
    exact_mod_cast hcount_nat
  rw [Nat.cast_mul]
  field_simp [hm_pos.ne', hq_pos.ne']
  nlinarith

end ShortPCPSeed
end ConstraintGraph
end
end PCP.Dinur
