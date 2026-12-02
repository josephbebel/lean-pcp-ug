import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Arithmetic

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open WellFounded
open Nat
open Classical

universe u

/-!
# Boolean circuits with separate node indices and variable labels

The two-index circuit model used in the BGHSV04 formalization (Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*); it is a
variant of the single-index model `PCP.BGHSV04.Circuit.SingleIndex.Basic`:

- Nodes are indexed by `Fin nNodes`.
- Input variables are labels `Fin nVars`.
- An input-node is a node of the form `NodeKind.var i` for some `i : Fin nVars`.
- Assignments and restrictions are on variable labels (`Fin nVars`), not on node indices.

Keeping the two index sets separate lets the number of gates be much larger than the number of
input variables. The file defines evaluation, satisfiability, the sets `OUT_C` and `IN_C`,
restrictions, and constant propagation.
-/

namespace PCP.BGHSV04.TwoIndex

/-- A binary gate‐label is a function `Bool → Bool → Bool`. -/
def GateLabel : Type := Bool → Bool → Bool

namespace GateLabel
/-- Evaluate the gate on its two inputs. -/
def eval (l : GateLabel) (x y : Bool) : Bool := l x y
end GateLabel

/-- The AND gate. -/
def andGate : Bool → Bool → Bool := fun x y => x && y
/-- The OR gate. -/
def orGate : Bool → Bool → Bool := fun x y => x || y
/-- The NAND gate. -/
def nandGate : Bool → Bool → Bool := fun x y => !(x && y)
/-- The NOR gate. -/
def norGate : Bool → Bool → Bool := fun x y => !(x || y)
/-- The XOR function (a gate label outside the basis `U₂`). -/
def xorFun : Bool → Bool → Bool := fun x y => x ^^ y
/-- The XNOR function (a gate label outside the basis `U₂`). -/
def xnorFun : Bool → Bool → Bool := fun x y => !(x ^^ y)

/-- Nodes are either variables, constants, or a binary gate (with two parents, which are nodes). -/
inductive NodeKind (nNodes nVars : ℕ)
| var   (i : Fin nVars)
| const (b : Bool)
| gate  (l : GateLabel) (left right : Fin nNodes)

/-- Fan-in-2 predicate: `True` iff the node is a gate node. -/
def isGate {nNodes nVars : ℕ} (node : Fin nNodes → NodeKind nNodes nVars) (g : Fin nNodes) : Prop :=
  match node g with
  | NodeKind.gate _ _ _ => True
  | _                   => False

/-- Edge relation induced by a node-labeling function. -/
def nodeEdgeTo {nNodes nVars : ℕ} (node : Fin nNodes → NodeKind nNodes nVars) (u v : Fin nNodes) : Prop :=
  match node v with
  | NodeKind.gate _ l r => u = l ∨ u = r
  | _                   => False

/-- Ancestor relation induced by `nodeEdgeTo` (transitive closure). -/
def nodeAncestor {nNodes nVars : ℕ} (node : Fin nNodes → NodeKind nNodes nVars) (h g : Fin nNodes) : Prop :=
  Relation.TransGen (nodeEdgeTo node) h g

/-- A Boolean circuit with `nNodes` nodes and `nVars` input-variable labels. -/
structure Circuit (nNodes nVars : ℕ) where
  node   : Fin nNodes → NodeKind nNodes nVars
  output : Fin nNodes
  gates  : Finset (Fin nNodes)
  gates_are_gates : ∀ g ∈ gates, isGate node g
  gates_complete : ∀ g, isGate node g → g ∈ gates
  output_in_gates : output ∈ gates
  acyclic : ∀ g, ¬ nodeAncestor node g g

namespace Circuit

variable {nNodes nVars : ℕ} (C : Circuit nNodes nVars)

/-- Circuit size is the number of gate-nodes (as in the paper). -/
def size : ℕ := C.gates.card

/-- `edgeTo C u v` means “node `u` is directly connected to one input of gate-node `v`”. -/
def edgeTo (u v : Fin nNodes) : Prop :=
  match C.node v with
  | NodeKind.gate _ l r => u = l ∨ u = r
  | _                   => False

/-- A non-empty feed-path following the circuit edges. -/
def Descendant (g h : Fin nNodes) : Prop :=
  Relation.TransGen (edgeTo C) g h

/-- `Ancestor C h g` ≡ “there is a feed-path from `h` into `g`”. -/
def Ancestor (h g : Fin nNodes) : Prop :=
  Descendant C h g

/-- Acyclicity for the `edgeTo` relation (derived from the `acyclic` field of `Circuit`). -/
lemma circuit_acyclic : ∀ g, ¬ C.Ancestor g g := by
  intro g
  have h_equiv : C.Ancestor g g ↔ nodeAncestor C.node g g := by
    -- pointwise equivalence between `edgeTo` and `nodeEdgeTo`
    have h_edge : ∀ u v, C.edgeTo u v ↔ nodeEdgeTo C.node u v := by
      intro u v
      simp [Circuit.edgeTo, nodeEdgeTo]
    constructor
    · intro h_trans
      have : Relation.TransGen (nodeEdgeTo C.node) g g :=
        Relation.TransGen.mono (fun u v huv => (h_edge u v).1 huv) _ _ h_trans
      exact this
    · intro h_trans
      have : Relation.TransGen (C.edgeTo) g g :=
        Relation.TransGen.mono (fun u v huv => (h_edge u v).2 huv) _ _ h_trans
      exact this
  intro h
  have : nodeAncestor C.node g g := (h_equiv).1 h
  exact C.acyclic g this

/-- Well-foundedness of `Relation.TransGen C.edgeTo` on a finite type. -/
lemma circuit_well_founded : WellFounded (Relation.TransGen C.edgeTo) := by
  -- show transitive closure is irreflexive
  have h_irrefl : Std.Irrefl (Relation.TransGen C.edgeTo) := ⟨by
    intro g hgg
    exact (circuit_acyclic (C := C) g) hgg
  ⟩
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen C.edgeTo)

/-- Well-founded evaluation using the circuit's DAG structure. -/
noncomputable def eval (σ : Fin nVars → Bool) (g : Fin nNodes) : Bool :=
  WellFounded.fix (circuit_well_founded (C := C))
    (fun g' rec =>
      match hg : C.node g' with
      | NodeKind.var j      => σ j
      | NodeKind.const b    => b
      | NodeKind.gate l u v =>
          let l_edgeTo : C.edgeTo u g' := by simp [Circuit.edgeTo, hg]
          let r_edgeTo : C.edgeTo v g' := by simp [Circuit.edgeTo, hg]
          let u_up : Ancestor C u g' := Relation.TransGen.single l_edgeTo
          let v_up : Ancestor C v g' := Relation.TransGen.single r_edgeTo
          l.eval (rec u u_up) (rec v v_up)
    ) g

theorem eval_eq (σ : Fin nVars → Bool) (g : Fin nNodes) :
    C.eval σ g =
      match C.node g with
      | NodeKind.var j      => σ j
      | NodeKind.const b    => b
      | NodeKind.gate l u v => l.eval (C.eval σ u) (C.eval σ v) := by
  unfold Circuit.eval
  rw [WellFounded.fix_eq]
  split <;> simp_all []

@[simp] lemma eval_var_general {σ : Fin nVars → Bool} {i : Fin nNodes} {j : Fin nVars}
    (hnode : C.node i = NodeKind.var j) :
    C.eval σ i = σ j := by
  rw [eval_eq (C := C) σ i, hnode]

@[simp] lemma eval_const {σ : Fin nVars → Bool} {i : Fin nNodes} {b : Bool}
    (hnode : C.node i = NodeKind.const b) :
    C.eval σ i = b := by
  rw [eval_eq (C := C) σ i, hnode]

lemma eval_gate {σ : Fin nVars → Bool} {g l r : Fin nNodes} {label : GateLabel}
    (hnode : C.node g = NodeKind.gate label l r) :
    C.eval σ g = label.eval (C.eval σ l) (C.eval σ r) := by
  rw [eval_eq (C := C) σ g, hnode]

/-- The paper's CktSAT predicate: some Boolean input assignment makes the output gate equal `1`. -/
def Satisfiable : Prop :=
  ∃ σ : Fin nVars → Bool, C.eval σ C.output = true

/-- OUT_C(v): gate-nodes that node `v` feeds into directly. -/
noncomputable def OUT_C (v : Fin nNodes) : Finset (Fin nNodes) :=
  C.gates.filter (fun u => C.edgeTo v u)

/-- Out-degree: number of gates a node feeds into directly. -/
noncomputable def outDegree (v : Fin nNodes) : ℕ :=
  (C.OUT_C v).card

lemma mem_OUT_C_iff {u v : Fin nNodes} :
    u ∈ C.OUT_C v ↔ u ∈ C.gates ∧ C.edgeTo v u := by
  simp [Circuit.OUT_C, Finset.mem_filter]

/-- Any ancestor path has a first edge out of the source node. -/
lemma Ancestor.exists_first_edge {a b : Fin nNodes} (hab : C.Ancestor a b) :
    ∃ z : Fin nNodes, C.edgeTo a z := by
  -- `Relation.TransGen.tail` appends edges at the end, so the base `single` contains the first edge.
  let rec aux {a b : Fin nNodes} (h : Relation.TransGen C.edgeTo a b) : ∃ z, C.edgeTo a z := by
    match h with
    | Relation.TransGen.single h_edge => exact ⟨b, h_edge⟩
    | Relation.TransGen.tail h_path _ => exact aux h_path
  exact aux hab

/-- Strengthening of `Ancestor.exists_first_edge`: the remainder of the path from the first successor
to the target can be taken as a reflexive transitive closure. -/
lemma Ancestor.exists_first_edge_and_reflTail {a b : Fin nNodes} (hab : C.Ancestor a b) :
    ∃ z : Fin nNodes, C.edgeTo a z ∧ Relation.ReflTransGen C.edgeTo z b := by
  let rec aux {a b : Fin nNodes} (h : Relation.TransGen C.edgeTo a b) :
      ∃ z : Fin nNodes, C.edgeTo a z ∧ Relation.ReflTransGen C.edgeTo z b := by
    match h with
    | Relation.TransGen.single h_edge =>
      refine ⟨b, h_edge, ?_⟩
      exact Relation.ReflTransGen.refl
    | Relation.TransGen.tail h_path h_edge =>
      rcases aux h_path with ⟨z, haz, hzb⟩
      refine ⟨z, haz, ?_⟩
      exact Relation.ReflTransGen.tail hzb h_edge
  exact aux hab

/-- IN_C(v): variable labels `i` that have some input-node labeled `i` feeding (via a path) into `v`. -/
noncomputable def IN_C (v : Fin nNodes) : Finset (Fin nVars) :=
  Finset.univ.filter (fun i => ∃ x : Fin nNodes, C.node x = NodeKind.var i ∧ C.Ancestor x v)

lemma mem_IN_C_iff {i : Fin nVars} {v : Fin nNodes} :
    i ∈ C.IN_C v ↔ ∃ x : Fin nNodes, C.node x = NodeKind.var i ∧ C.Ancestor x v := by
  simp [Circuit.IN_C, Finset.mem_filter]

/-- `IN_C0(v)`: variable labels that reach `v` by a (possibly empty) feed-path.

This matches the paper’s `INC(v)` convention that includes the variable itself when `v` is
an input-variable node. (`IN_C` uses `Ancestor` which is non-reflexive.) -/
noncomputable def IN_C0 (v : Fin nNodes) : Finset (Fin nVars) :=
  Finset.univ.filter (fun i =>
    ∃ x : Fin nNodes, C.node x = NodeKind.var i ∧ Relation.ReflTransGen C.edgeTo x v)

lemma mem_IN_C0_iff {i : Fin nVars} {v : Fin nNodes} :
    i ∈ C.IN_C0 v ↔ ∃ x : Fin nNodes, C.node x = NodeKind.var i ∧ Relation.ReflTransGen C.edgeTo x v := by
  simp [Circuit.IN_C0, Finset.mem_filter]

/-- A restriction assigns some variable labels and leaves others free (`none`). -/
abbrev Restriction (nVars : ℕ) := Fin nVars → Option Bool

/-- Free variable labels under a restriction. -/
def FreeSet {nVars : ℕ} (ρ : Restriction nVars) : Finset (Fin nVars) :=
  Finset.univ.filter fun i => ρ i = none

lemma mem_FreeSet_iff {nVars : ℕ} {ρ : Restriction nVars} {i : Fin nVars} :
    i ∈ FreeSet ρ ↔ ρ i = none := by
  simp [FreeSet, Finset.mem_filter]

/-- Combine two restrictions, preferring the first when both are defined. -/
def combine_restrictions {nVars : ℕ} (ρ₁ ρ₂ : Restriction nVars) : Restriction nVars :=
  fun i => if (ρ₁ i).isSome then ρ₁ i else ρ₂ i

/-- Transform a single node under a restriction (acts only on variable labels). -/
def restrictNode {nNodes nVars : ℕ} (origNode : NodeKind nNodes nVars) (ρ : Restriction nVars) :
    NodeKind nNodes nVars :=
  match origNode with
  | NodeKind.var j =>
      match ρ j with
      | some b => NodeKind.const b
      | none   => NodeKind.var j
  | NodeKind.const b => NodeKind.const b
  | NodeKind.gate lab l r => NodeKind.gate lab l r

@[simp] lemma restrictNode_var {nNodes nVars : ℕ} (j : Fin nVars) (ρ : Restriction nVars) :
  restrictNode (NodeKind.var (nNodes := nNodes) j) ρ =
    match ρ j with | some b => NodeKind.const b | none => NodeKind.var j := rfl

@[simp] lemma restrictNode_const {nNodes nVars : ℕ} (b : Bool) (ρ : Restriction nVars) :
  restrictNode (NodeKind.const (nNodes := nNodes) (nVars := nVars) b) ρ = NodeKind.const b := rfl

@[simp] lemma restrictNode_gate {nNodes nVars : ℕ} (lab : GateLabel) (l r : Fin nNodes) (ρ : Restriction nVars) :
  restrictNode (NodeKind.gate (nVars := nVars) lab l r) ρ = NodeKind.gate lab l r := rfl

/-- Apply a restriction by turning variable-labeled input nodes into constants. -/
noncomputable def restrictCircuit (ρ : Restriction nVars) : Circuit nNodes nVars where
  node := fun i => restrictNode (C.node i) ρ
  output := C.output
  gates := C.gates
  gates_are_gates := by
    intro g hg
    have h_gate : isGate C.node g := C.gates_are_gates g hg
    -- on gates, restrictNode preserves gate-shape
    cases hnode : C.node g with
    | var j => simp [isGate, hnode] at h_gate
    | const b => simp [isGate, hnode] at h_gate
    | gate lab l r =>
      simp [Circuit.restrictNode, isGate, hnode]
  gates_complete := by
    intro g hg
    -- If restricted node is a gate, then original node was a gate (since restrictNode can't create gates)
    cases hnode : C.node g with
    | var j =>
      cases hρ : ρ j <;>
        (exfalso; simp [isGate, Circuit.restrictNode, hnode, hρ] at hg)
    | const b =>
      exfalso
      simp [isGate, Circuit.restrictNode, hnode] at hg
    | gate lab l r =>
      -- restrictNode keeps it a gate
      exact C.gates_complete g (by simp [isGate, hnode])
  output_in_gates := C.output_in_gates
  acyclic := by
    intro g hcycle
    -- edges are preserved because gates are preserved
    have h_edge : ∀ u v, nodeEdgeTo (fun i => restrictNode (C.node i) ρ) u v ↔ nodeEdgeTo C.node u v := by
      intro u v
      cases h : C.node v with
      | var i =>
        cases hρ : ρ i <;> simp [nodeEdgeTo, Circuit.restrictNode, h, hρ]
      | const b =>
        simp [nodeEdgeTo, Circuit.restrictNode, h]
      | gate lab l r =>
        simp [nodeEdgeTo, Circuit.restrictNode, h]
    have : nodeAncestor C.node g g :=
      Relation.TransGen.mono (fun u v huv => (h_edge u v).1 huv) _ _ hcycle
    exact C.acyclic g this

/-- Restriction rewrites nodes but leaves the output and gate set alone. -/
@[simp] lemma restrictCircuit_output (ρ : Restriction nVars) :
    (C.restrictCircuit ρ).output = C.output := rfl

@[simp] lemma restrictCircuit_gates (ρ : Restriction nVars) :
    (C.restrictCircuit ρ).gates = C.gates := rfl

/-- Evaluating a restricted circuit agrees with evaluating the original circuit
on the assignment where fixed variables are overwritten by the restriction. -/
theorem restrictCircuit_eval (ρ : Restriction nVars) (σ : Fin nVars → Bool) (g : Fin nNodes) :
    (C.restrictCircuit ρ).eval σ g = C.eval (fun i => (ρ i).getD (σ i)) g := by
  classical
  let σ' : Fin nVars → Bool := fun i => (ρ i).getD (σ i)
  -- Prove by well-founded induction on the circuit DAG.
  induction g using (Circuit.circuit_well_founded (C := C)).induction with
  | _ g ih =>
    cases hnode : C.node g with
    | var j =>
      cases hρ : ρ j with
      | none =>
        have hnode' : (C.restrictCircuit ρ).node g = NodeKind.var j := by
          simp [Circuit.restrictCircuit, Circuit.restrictNode, hnode, hρ]
        -- LHS reads `σ j`, RHS reads `σ' j = σ j`.
        simp [ Circuit.eval_var_general, hnode', hnode, hρ]
      | some b =>
        have hnode' : (C.restrictCircuit ρ).node g = NodeKind.const b := by
          simp [Circuit.restrictCircuit, Circuit.restrictNode, hnode, hρ]
        -- LHS is constant `b`, RHS reads `σ' j = b`.
        simp [ Circuit.eval_const, Circuit.eval_var_general, hnode', hnode, hρ]
    | const b =>
      have hnode' : (C.restrictCircuit ρ).node g = NodeKind.const b := by
        simp [Circuit.restrictCircuit, Circuit.restrictNode, hnode]
      simp [ Circuit.eval_const, hnode', hnode]
    | gate label l r =>
      have hnode' : (C.restrictCircuit ρ).node g = NodeKind.gate label l r := by
        simp [Circuit.restrictCircuit, Circuit.restrictNode, hnode]
      rw [Circuit.eval_gate (C := C.restrictCircuit ρ) (σ := σ) hnode']
      rw [Circuit.eval_gate (C := C) (σ := σ') hnode]
      -- Apply IH to the two parents.
      have hl : (C.restrictCircuit ρ).eval σ l = C.eval σ' l := by
        apply ih l
        apply Relation.TransGen.single
        simp [Circuit.edgeTo,  hnode]
      have hr : (C.restrictCircuit ρ).eval σ r = C.eval σ' r := by
        apply ih r
        apply Relation.TransGen.single
        simp [Circuit.edgeTo,  hnode]
      simp [hl, hr]

/-- A gate computes a constant if its output is the same for all assignments. -/
def computesConstant (g : Fin nNodes) : Prop :=
  ∃ b : Bool, ∀ σ : Fin nVars → Bool, C.eval σ g = b

/-- The constant value of a gate that computes a constant. -/
noncomputable def getConstantValue (g : Fin nNodes) (h : C.computesConstant g) : Bool :=
  Classical.choose h

/-- A circuit computes a non-constant function. -/
def computesNonConstantFunction : Prop :=
  ∃ σ₁ σ₂ : Fin nVars → Bool, C.eval σ₁ C.output ≠ C.eval σ₂ C.output

lemma output_not_constant_of_non_constant_function
    (h : C.computesNonConstantFunction) : ¬C.computesConstant C.output := by
  intro h_const
  obtain ⟨b, hb⟩ := h_const
  obtain ⟨σ₁, σ₂, h_ne⟩ := h
  have h1 : C.eval σ₁ C.output = b := hb σ₁
  have h2 : C.eval σ₂ C.output = b := hb σ₂
  rw [h1, h2] at h_ne
  exact h_ne rfl

/-- Constant propagation: replace constant gates with constant nodes, and drop them from `gates`. -/
@[reducible]
noncomputable def propagateConstants (h_non_const : C.computesNonConstantFunction) : Circuit nNodes nVars where
  node := fun i =>
    if h : C.computesConstant i ∧ isGate C.node i then
      NodeKind.const (getConstantValue (C := C) i h.1)
    else
      C.node i
  output := C.output
  gates := C.gates.filter fun g => ¬C.computesConstant g
  gates_are_gates := by
    intro g hg
    have h_in_gates : g ∈ C.gates := (Finset.mem_filter.1 hg).1
    have h_not_const : ¬C.computesConstant g := (Finset.mem_filter.1 hg).2
    have h_orig_gate : isGate C.node g := C.gates_are_gates g h_in_gates
    have h_cond_false : ¬(C.computesConstant g ∧ isGate C.node g) := by
      intro h_and; exact h_not_const h_and.1
    have h_node_eq :
        (if h : C.computesConstant g ∧ isGate C.node g then
            NodeKind.const (getConstantValue (C := C) g h.1)
         else C.node g) = C.node g := by
      simp [h_cond_false]
    rw [isGate, h_node_eq]
    exact h_orig_gate
  gates_complete := by
    intro g hg_gate
    -- show `¬C.computesConstant g`, else new node at g is const, contradicting hg_gate
    have h_not_const : ¬ C.computesConstant g := by
      intro h_const
      by_cases h_orig_gate : isGate C.node g
      · have h_cond_true : C.computesConstant g ∧ isGate C.node g := ⟨h_const, h_orig_gate⟩
        have h_node_eq :
            (if h : C.computesConstant g ∧ isGate C.node g then
                NodeKind.const (getConstantValue (C := C) g h.1)
             else C.node g) =
              NodeKind.const (getConstantValue (C := C) g h_const) := by
          simp [h_cond_true]
        rw [isGate, h_node_eq] at hg_gate
        simp at hg_gate
      · have h_cond_false : ¬(C.computesConstant g ∧ isGate C.node g) := by
          intro h_and; exact h_orig_gate h_and.2
        have h_node_eq :
            (if h : C.computesConstant g ∧ isGate C.node g then
                NodeKind.const (getConstantValue (C := C) g h.1)
             else C.node g) = C.node g := by
          simp [h_cond_false]
        rw [isGate, h_node_eq] at hg_gate
        exact h_orig_gate hg_gate
    have h_in_orig : g ∈ C.gates := by
      -- If `C.node g` is not a gate, the propagated node at g is also not a gate
      -- (the `if` branch only ever produces a constant), contradicting `hg_gate`.
      cases hnode : C.node g with
      | var j =>
        have h_cond_false : ¬(C.computesConstant g ∧ isGate C.node g) := by
          intro h_and
          -- `isGate C.node g` is impossible for a var node.
          simpa [isGate, hnode] using h_and.2
        exfalso
        -- the propagated node at `g` is still a non-gate, contradicting `hg_gate`
        simp [isGate, hnode] at hg_gate
      | const b =>
        have h_cond_false : ¬(C.computesConstant g ∧ isGate C.node g) := by
          intro h_and
          simpa [isGate, hnode] using h_and.2
        exfalso
        simp [isGate, hnode] at hg_gate
      | gate lab l r =>
        exact C.gates_complete g (by simp [isGate, hnode])
    exact Finset.mem_filter.2 ⟨h_in_orig, h_not_const⟩
  output_in_gates := by
    have h_out_not_const : ¬C.computesConstant C.output :=
      output_not_constant_of_non_constant_function (C := C) h_non_const
    exact Finset.mem_filter.2 ⟨C.output_in_gates, h_out_not_const⟩
  acyclic := by
    intro g hcycle
    -- Replacing some gates by constants only removes edges, so a cycle would already exist in C.
    have h_edge : ∀ u v,
        nodeEdgeTo (fun i =>
          if h : C.computesConstant i ∧ isGate C.node i then
            NodeKind.const (getConstantValue (C := C) i h.1)
          else C.node i) u v → nodeEdgeTo C.node u v := by
      intro u v huv
      unfold nodeEdgeTo at huv ⊢
      by_cases hv : C.computesConstant v ∧ isGate C.node v
      · -- then new node at v is const, so no edges into v
        have : False := by
          cases hnode : C.node v <;> simp [hv, ] at huv
        exact this.elim
      · -- else, new node at v is C.node v, so edges match
        cases hnode : C.node v <;> (simp [hv,  hnode] at huv <;> simp [ ] <;> try exact huv)
    have : nodeAncestor C.node g g :=
      Relation.TransGen.mono (fun u v huv => h_edge u v huv) _ _ hcycle
    exact C.acyclic g this

end Circuit

/-! ### Elementary node facts

Small structural facts about `NodeKind`/`edgeTo` that are used pervasively.  They live outside
the `Circuit` namespace because they take the circuit explicitly. -/

variable {nNodes nVars : ℕ}

/-- If `g` is a gate, extract its label and inputs. -/
lemma gate_has_inputs (C : Circuit nNodes nVars) {g : Fin nNodes}
    (hg : isGate C.node g) :
    ∃ label l r, C.node g = NodeKind.gate label l r := by
  simp only [isGate] at hg
  cases hnode : C.node g with
  | var _ => simp [hnode] at hg
  | const _ => simp [hnode] at hg
  | gate label l r => exact ⟨label, l, r, rfl⟩

/-- A node is a variable-node if its `NodeKind` is `var`. -/
def isVarNode (C : Circuit nNodes nVars) (x : Fin nNodes) : Prop :=
  ∃ i : Fin nVars, C.node x = NodeKind.var i

/-- No node feeds itself: an edge relates two distinct nodes, by acyclicity. -/
lemma edgeTo_ne {C : Circuit nNodes nVars} {u v : Fin nNodes} (h : C.edgeTo u v) : u ≠ v := by
  intro huv
  subst huv
  have h_edge : nodeEdgeTo C.node u u := by
    simpa [Circuit.edgeTo, nodeEdgeTo] using h
  have h_cycle : nodeAncestor C.node u u := Relation.TransGen.single h_edge
  exact C.acyclic u h_cycle

/-- A variable-node is never a gate-node. -/
lemma varNode_not_gate {C : Circuit nNodes nVars} {x : Fin nNodes}
    (hvar : isVarNode C x) (hgate : isGate C.node x) : False := by
  rcases hvar with ⟨i, hi⟩
  unfold isGate at hgate
  simp [hi] at hgate

/-- An input of a gate is not fed by that gate: edges run one way. -/
lemma not_Ancestor_of_gate_to_its_input {C : Circuit nNodes nVars}
    {w v : Fin nNodes} (h_edge : C.edgeTo w v) :
    ¬ C.Ancestor v w := by
  intro h_anc
  have h_cycle : C.Ancestor v v :=
    Relation.TransGen.trans h_anc (Relation.TransGen.single h_edge)
  exact (Circuit.circuit_acyclic (C := C) v) h_cycle

end PCP.BGHSV04.TwoIndex
