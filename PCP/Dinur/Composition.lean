import PCP.Dinur.ConstraintGraph
import PCP.Dinur.Unsat
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Alphabet reduction by composition (Dinur, Section 5 / Lemma 1.8)

Composition replaces the large alphabet `S` of a constraint graph `G` by a fixed small alphabet
`S0` (`|S0| = O(1)`), at the cost of only a constant-factor change in the unsat-value:
`β₃ · UNSAT(G) ≤ UNSAT(G ∘ P) ≤ UNSAT(G)` (Dinur Lemma 1.8).

The reduction is performed by an **assignment tester** (a PCP of proximity, Dinur
Definition 2.2 / Section 5): a gadget that turns a single large-alphabet constraint into a
small constraint graph over `S0`, run on every edge of `G` in a consistent way (gadgets for
incident edges share the vertices encoding their common endpoint).

## The structure `AssignmentTester`

An `AssignmentTester` consists of

* a per-edge gadget `test : ConstraintEdge V S → ConstraintGraph V' S0`;
* a uniform bound `edgeBound` on the number of gadget edges;
* a completeness lift `lift : Assignment V S → Assignment V' S0` with `lift_satisfies`: if `σ`
  satisfies an edge `e`, then `lift σ` satisfies the gadget `test e`. This is the completeness
  half of Definition 2.2; global consistency is automatic because the lift is one fixed
  assignment of `V'`;
* a soundness factor `β₃ > 0` (`beta`) and the two-sided bound of Lemma 1.8 on the composed
  graph, `unsat_lb` (`β₃ · UNSAT G ≤ UNSAT (composeWith test G)`) and `unsat_ub`
  (`UNSAT (composeWith test G) ≤ UNSAT G`).

## Main results

* `compose`: the composed graph `G ∘ P`.
* `compose_numEdges`, `compose_size_le`: size bounds from the gadget edge bound.
* `compose_completeness`: `UNSAT G = 0 → UNSAT (compose G P) = 0`, from `lift_satisfies`.
* `compose_unsat_bounds`: the two-sided bound of Lemma 1.8, read off the fields `unsat_lb` and
  `unsat_ub`.

This file constructs no tester. `ConstraintGraph.ListDecoderTester.toAssignmentTester`
(`PCP.Dinur.AssignmentTester`) derives the two soundness fields from per-gadget soundness, and
`LongCode.concreteLongCodeAssignmentTester` (`PCP.Dinur.LongCode.AssignmentTesterConcrete`) is
an instance over the alphabet `Fin 8` whose factor `beta` depends on the source alphabet `S`. It
is not the uniform constant-rejection tester of Lemma 1.8.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

/-! ### The composed graph as a function of a raw per-edge gadget

The construction is first defined for a bare per-edge gadget `test`, so that the soundness
fields of `AssignmentTester` can be stated about the graph `composeWith test G`. -/

variable {V S V' S0 : Type*}

/-- The composed graph built from a raw per-edge gadget `test`: run it on every edge
of `G` and take the multiset union of all resulting gadget edges (Dinur Def. 5.1). -/
def composeWith (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) : ConstraintGraph V' S0 where
  edges := G.edges.bind (fun e => (test e).edges)

/-! ### The supplied assignment tester -/

/--
**Assignment tester** (Dinur Definition 2.2 / Section 5), the gadget driving
alphabet reduction by composition (Lemma 1.8).

It turns each large-alphabet constraint edge into a small constraint graph over the
fixed alphabet `S0`, with:

* `test`: the per-edge gadget;
* `edgeBound`/`test_numEdges`: a uniform bound on the gadget's edge count;
* `lift`/`lift_satisfies`: the completeness lift, a single map from assignments of `V` to
  assignments of `V'` sending any large-alphabet assignment to one satisfying every gadget
  whose source edge it satisfies;
* `beta`/`beta_pos`/`unsat_lb`/`unsat_ub`: the soundness factor `β₃ > 0` and the
  two-sided unsat-value bound of Lemma 1.8 for `composeWith test`. -/
structure AssignmentTester (V S V' S0 : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0] where
  /-- The per-edge gadget over the small alphabet `S0`. -/
  test : ConstraintEdge V S → ConstraintGraph V' S0
  /-- A uniform bound on the number of gadget edges. -/
  edgeBound : ℕ
  /-- The gadget edge count is bounded by `edgeBound`, uniformly over the input edge. -/
  test_numEdges : ∀ e : ConstraintEdge V S, (test e).numEdges ≤ edgeBound
  /-- The completeness lift: a fixed map from large-alphabet assignments to
  small-alphabet ones. Being a *single* map guarantees global consistency between
  gadgets that share vertices. -/
  lift : Assignment V S → Assignment V' S0
  /-- Completeness of the tester (Definition 2.2): if `σ` satisfies the edge `e`,
  then the lifted assignment satisfies the whole gadget `test e`. -/
  lift_satisfies : ∀ (σ : Assignment V S) (e : ConstraintEdge V S),
    SatisfiesEdge σ e → (test e).Satisfies (lift σ)
  /-- The soundness factor `β₃` of Lemma 1.8. -/
  beta : ℝ
  /-- `β₃` is positive. -/
  beta_pos : 0 < beta
  /-- **Soundness lower bound** (Dinur Lemma 1.8, main inequality): composition loses
  at most the factor `β₃` in the unsat-value. -/
  unsat_lb : ∀ G : ConstraintGraph V S, beta * G.UNSAT ≤ (composeWith test G).UNSAT
  /-- **Upper bound** (Dinur Lemma 1.8): composition does not increase the unsat-value. -/
  unsat_ub : ∀ G : ConstraintGraph V S, (composeWith test G).UNSAT ≤ G.UNSAT

/-! ### The composition construction `G ∘ P` -/

variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0]

/-- **Composition** `G ∘ P` (Dinur Definition 5.1): run the assignment tester `P`
on every edge of `G` and take the multiset union of all the resulting gadget edges
(`composeWith P.test G`). -/
def compose (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    ConstraintGraph V' S0 :=
  composeWith P.test G

@[simp] theorem compose_edges (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    (compose G P).edges = G.edges.bind (fun e => (P.test e).edges) := rfl

/-! ### Size bookkeeping from the gadget edge bound -/

/-- An edge of the composed graph belongs to one of the gadgets `test e`. -/
theorem mem_compose_edges {G : ConstraintGraph V S} {P : AssignmentTester V S V' S0}
    {f : ConstraintEdge V' S0} :
    f ∈ (compose G P).edges ↔ ∃ e ∈ G.edges, f ∈ (P.test e).edges := by
  simp [compose, composeWith, Multiset.mem_bind]

/-- **Linear size blowup in edge count** (Dinur Lemma 1.8: `size(G') = c(P,|Σ|)·size(G)`).
The composed graph has at most `edgeBound · |E(G)|` edges. -/
theorem compose_numEdges (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    (compose G P).numEdges ≤ P.edgeBound * G.numEdges := by
  unfold numEdges compose composeWith
  rw [Multiset.card_bind]
  -- `∑_{e ∈ edges} card (test e) ≤ card edges • edgeBound = edgeBound * numEdges`.
  refine le_trans (Multiset.sum_le_card_nsmul _ P.edgeBound ?_) ?_
  · intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨e, _, rfl⟩ := hx
    exact P.test_numEdges e
  · rw [Multiset.card_map, smul_eq_mul, Nat.mul_comm]

/-- The size of the composed graph is bounded by `|V'| + edgeBound · |E(G)|`. -/
theorem compose_size_le (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    (compose G P).size ≤ Fintype.card V' + P.edgeBound * G.numEdges := by
  unfold size
  have h : Multiset.card (compose G P).edges ≤ P.edgeBound * G.numEdges :=
    compose_numEdges G P
  omega

/-! ### Completeness from the supplied lift -/

/-- The lifted assignment `P.lift σ` satisfies the composed graph whenever `σ`
satisfies `G`, by the tester's per-edge completeness field `lift_satisfies`. -/
theorem lift_satisfies_compose (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0)
    (σ : Assignment V S) (hσ : G.Satisfies σ) :
    (compose G P).Satisfies (P.lift σ) := by
  intro f hf
  rw [mem_compose_edges] at hf
  obtain ⟨e, he, hfe⟩ := hf
  exact P.lift_satisfies σ e (hσ e he) f hfe

/-- If `G` is satisfiable then so is the composed graph `G ∘ P`. -/
theorem compose_satisfiable (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0)
    (hG : G.Satisfiable) : (compose G P).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hG
  exact ⟨P.lift σ, lift_satisfies_compose G P σ hσ⟩

/-- **Completeness of composition** (Dinur Lemma 1.8, the easy `UNSAT(G')≤UNSAT(G)`
direction at `UNSAT(G)=0`): satisfiability (`UNSAT = 0`) is preserved by composition.
Proved from the tester's completeness lift. -/
theorem compose_completeness (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0)
    (hG : G.UNSAT = 0) : (compose G P).UNSAT = 0 := by
  rw [UNSAT_eq_zero_iff_satisfiable] at hG ⊢
  exact compose_satisfiable G P hG

/-! ### The composition bounds of Lemma 1.8

The lemmas below specialise the fields `unsat_lb`/`unsat_ub` to `compose`. -/

/-- **Soundness lower bound of composition** (Dinur Lemma 1.8, the main inequality
`β₃ · UNSAT(G) ≤ UNSAT(G ∘ P)`): composition loses at most the factor `β₃ = P.beta > 0`. -/
theorem compose_unsat_lb (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    P.beta * G.UNSAT ≤ (compose G P).UNSAT :=
  P.unsat_lb G

/-- **Soundness upper bound of composition** (Dinur Lemma 1.8, `UNSAT(G ∘ P) ≤ UNSAT(G)`):
composition does not increase the unsat-value. This is the tester's `unsat_ub` field. -/
theorem compose_unsat_ub (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    (compose G P).UNSAT ≤ G.UNSAT :=
  P.unsat_ub G

/-- The two-sided composition bound of Dinur Lemma 1.8, in one statement:
`β₃ · UNSAT(G) ≤ UNSAT(G ∘ P) ≤ UNSAT(G)` with `β₃ > 0`. -/
theorem compose_unsat_bounds (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    0 < P.beta ∧ P.beta * G.UNSAT ≤ (compose G P).UNSAT ∧ (compose G P).UNSAT ≤ G.UNSAT :=
  ⟨P.beta_pos, P.unsat_lb G, P.unsat_ub G⟩

end ConstraintGraph
end
end PCP.Dinur
