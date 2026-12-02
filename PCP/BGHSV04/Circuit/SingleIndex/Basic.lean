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

/-!
# Fan-in-two Boolean circuits

Boolean circuits on `n` nodes, each node a variable, a constant or a gate with two inputs and an
arbitrary binary label, with the acyclicity and reachability conditions built into `Circuit`.
The file defines well-founded evaluation, restrictions (`restrictCircuit`) and the semantic
`support` of a node, the pruning transformations (constant propagation, dead-gate elimination,
redundant fan-in elimination, duplicate-gate merging) and the reduction of circuit lower bounds
to minimum-size circuits (`wlog_isPruned`, `lower_bound_wlog_pruned`), and the `Critical` gates
used in gate-elimination counting.
-/

namespace PCP.BGHSV04.SingleIndex
set_option linter.unusedVariables false
set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open WellFounded
open Nat
open Classical

universe u

/-! ## Circuit definitions -/

/-- A binary gate label is a function `Bool → Bool → Bool`. -/
def GateLabel : Type := Bool → Bool → Bool

namespace GateLabel
/-- Evaluate the gate on its two inputs. -/
def eval (l : GateLabel) (x y : Bool) : Bool := l x y
end GateLabel

/-- Over `Bool`, an infimum is `false` when one term is `false` and all others are `true`. -/
lemma iInf_bool_diff {α} [Fintype α] {β : α → Bool} {a : α}
    (ha : β a = false) (hb : ∀ x, x ≠ a → β x = true) :
    (⨅ x, β x) = false := by
  -- Over `Bool`, `iInf` is a conjunction.

  -- The iInf is at most β a (since a is one of the elements)
  have h_le : (⨅ x, β x) ≤ β a := iInf_le β a

  rw [ha] at h_le

  have h_bool_le_false : ∀ b : Bool, b ≤ false → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true =>
      exfalso
      have : ¬(true ≤ false) := by simp
      exact this h

  exact h_bool_le_false (⨅ x, β x) h_le

/-- The gate label ignores its left input. -/
def constant_on_left (label : GateLabel) : Prop :=
  ∀ a a' b, GateLabel.eval label a b = GateLabel.eval label a' b

/-- The gate label ignores its right input. -/
def constant_on_right (label : GateLabel) : Prop :=
  ∀ a b b', GateLabel.eval label a b = GateLabel.eval label a b'

/-- Nodes are either variables, constants, or a binary gate (with two parents, which are nodes). -/
inductive NodeKind (n : ℕ)
| var   (i : Fin n)
| const (b : Bool)
| gate  (l : GateLabel) (left right : Fin n)

/-- The node `g` is a gate node (fan-in two is built into `NodeKind.gate`). -/
def isGate {n} (node : Fin n → NodeKind n) (g : Fin n) : Prop :=
  match node g with
  | NodeKind.gate _ _ _ => True
  | _                   => False

/-- Edge relation induced by a node-labeling function: `u` is an input of the gate `v`. -/
def nodeEdgeTo {n : ℕ} (node : Fin n → NodeKind n) (u v : Fin n) : Prop :=
  match node v with
  | NodeKind.gate _ l r => u = l ∨ u = r
  | _                   => False

/-- Ancestor relation induced by a node-labeling function (transitive closure of edges). -/
def nodeAncestor {n : ℕ} (node : Fin n → NodeKind n) (h g : Fin n) : Prop :=
  Relation.TransGen (nodeEdgeTo node) h g

/-- A gate label is input-sensitive if, for every fixed value of one input, the output depends
on the other input. -/
def inputSensitive (f : GateLabel) : Prop :=
  (∀ y, ∃ x, f x y ≠ f (!x) y) ∧ (∀ x, ∃ y, f x y ≠ f x (!y))

/-- A gate label is `inputSensitive` iff it is `xor` or `xnor`, i.e.
`f x y = x ⊕ y ⊕ f false false`.

Over `Bool`, `∃ x, f x y ≠ f (!x) y` is just `f false y ≠ f true y`, so `inputSensitive f` says
that `f` is a bijection in each argument separately, which forces this form.  In particular
`and`, `or` and the two projections are *not* `inputSensitive`; the condition is much stronger
than "the gate is non-degenerate".

Consequence: a circuit satisfying `pruned_input_sensitive` has only `xor`/`xnor` gates and hence
computes a `GF(2)`-affine function of its inputs, so the conjunction of the syntactic pruning
predicates is unattainable for circuits computing non-affine functions.  For this reason
`pruned_input_sensitive` is only a standalone characterization, and `isPruned` below is the
semantic minimum-size property used in the WLOG lower-bound argument. -/
theorem inputSensitive_iff (f : GateLabel) :
    inputSensitive f ↔ ∀ x y, f x y = Bool.xor (Bool.xor x y) (f false false) := by
  constructor
  · rintro ⟨h1, h2⟩
    have key1 : ∀ b : Bool, f false b ≠ f true b := by
      intro b
      obtain ⟨c, hc⟩ := h1 b
      cases c with
      | false => simpa using hc
      | true => simpa using hc.symm
    have key2 : ∀ a : Bool, f a false ≠ f a true := by
      intro a
      obtain ⟨c, hc⟩ := h2 a
      cases c with
      | false => simpa using hc
      | true => simpa using hc.symm
    have h01 : f false true = !(f false false) :=
      Bool.eq_not_of_ne (key2 false).symm
    have h10 : f true false = !(f false false) :=
      Bool.eq_not_of_ne (key1 false).symm
    have h11 : f true true = f false false := by
      have h := Bool.eq_not_of_ne (key2 true).symm
      rw [h10] at h
      simpa using h
    intro x y
    cases x <;> cases y <;> simp [h01, h10, h11]
  · intro h
    constructor
    · intro y
      refine ⟨false, ?_⟩
      simp only [Bool.not_false]
      rw [h false y, h true y]
      cases y <;> cases hc : f false false <;> simp
    · intro x
      refine ⟨false, ?_⟩
      simp only [Bool.not_false]
      rw [h x false, h x true]
      cases x <;> cases hc : f false false <;> simp

/-- `target` is reachable from `g` along edges of the node function (possibly `g = target`). -/
def nodeReachable {n : ℕ} (node : Fin n → NodeKind n) (g target : Fin n) : Prop :=
  g = target ∨ nodeAncestor node g target

/-- A Boolean circuit on `n` nodes; every gate has exactly two inputs.
The field `gates` lists the gate nodes, and circuit size (`Circuit.size`) is `gates.card`, not
the total node count `n`. The structure requires acyclicity and that every gate reaches the
output. -/
structure Circuit (n : ℕ) where
  node   : Fin n → NodeKind n
  output : Fin n
  gates  : Finset (Fin n)
  gates_are_gates : ∀ g ∈ gates, isGate node g
  gates_complete : ∀ g, isGate node g → g ∈ gates
  output_in_gates : output ∈ gates
  -- The node graph is acyclic.
  acyclic : ∀ g, ¬ nodeAncestor node g g
  -- Every gate has a path to the output.
  all_gates_reachable : ∀ g ∈ gates, nodeReachable node g output
  -- `output_is_gate` follows from `output_in_gates` and `gates_are_gates`.

namespace Circuit
variable {n : ℕ} (C : Circuit n)

/-- The size of a circuit is the number of gates it contains. -/
def size : ℕ := C.gates.card

/-- A node satisfying `isGate` lies in `gates`. -/
lemma gate_in_gates {g : Fin n} (h : isGate C.node g) : g ∈ C.gates := by
  exact C.gates_complete g h


/-- `edgeTo C u v`: node `u` is one of the two inputs of gate `v`. -/
def edgeTo (u v : Fin n) : Prop :=
  match C.node v with
  | NodeKind.gate _ l r => u = l ∨ u = r
  | _                   => False

/-- If `c` is one of the parents of a gate `p`, then there is a data-flow edge `edgeTo C c p`. -/
lemma feed_from_parent {n : ℕ} {C : Circuit n}
    {p c : Fin n} {label : GateLabel} {l r : Fin n}
    (hnode  : C.node p = NodeKind.gate label l r)
    (hparent : c = l ∨ c = r) :
    Circuit.edgeTo C c p := by
  cases hparent with
  | inl hl => subst hl; simp [Circuit.edgeTo, hnode]
  | inr hr => subst hr; simp [Circuit.edgeTo, hnode]

/-- `Descendant C g h`: there is a non-empty feed path `g ↠ h` following the circuit's data-flow
direction. -/
def Descendant (g h : Fin n) : Prop :=
  Relation.TransGen (edgeTo C) g h   -- g →* h, at least one step

/-- `Ancestor C h g`: there is a non-empty feed path from `h` (possibly via several gates) into
`g`. -/
def Ancestor (h g : Fin n) : Prop :=
  Descendant C h g        --  NB: *not*  `Descendant C g h`

lemma Descendant_as_Ancestor {g h : Fin n}
    (hpath : Descendant C g h) : Ancestor C g h :=
  hpath

lemma Ancestor_as_Descendant {g h : Fin n}
    (hpath : Ancestor C g h) : Descendant C g h :=
  hpath

/-- A circuit has no cycles: no node is its own ancestor. -/
lemma circuit_acyclic {n : ℕ} (C : Circuit n) : ∀ g, ¬ C.Ancestor g g := by
  intro g
  -- `C.Ancestor g g ↔ nodeAncestor C.node g g`
  have h_equiv : C.Ancestor g g ↔ nodeAncestor C.node g g := by
    simp [Ancestor, Descendant]
    -- Show that C.edgeTo = nodeEdgeTo C.node
    have h_edge : ∀ u v, C.edgeTo u v ↔ nodeEdgeTo C.node u v := by
      intros u v
      simp [edgeTo, nodeEdgeTo]
    constructor
    · intro h_trans
      apply Relation.TransGen.mono
      · exact fun u v h => (h_edge u v).mp h
      · exact h_trans
    · intro h_trans
      apply Relation.TransGen.mono
      · exact fun u v h => (h_edge u v).mpr h
      · exact h_trans
  rw [h_equiv]
  exact C.acyclic g

/-- No node has a non-empty feed path to itself: the transitive closure of `edgeTo` is
irreflexive. -/
@[aesop safe]
theorem circuit_acyclic' : ∀ g : Fin n, ¬ Relation.TransGen C.edgeTo g g := by
  intro g hgt
  simpa [Circuit.Ancestor] using (circuit_acyclic C g) hgt

/-- The transitive closure of `edgeTo` is well-founded (acyclicity on a finite type). -/
lemma circuit_well_founded :
    WellFounded (Relation.TransGen C.edgeTo) := by
  -- `TransGen C.edgeTo` is a strict order.
  have h_irrefl : Std.Irrefl (Relation.TransGen C.edgeTo) := ⟨circuit_acyclic' C⟩
  have h_trans : IsTrans (Fin n) (Relation.TransGen C.edgeTo) :=
    ⟨fun _ _ _ => Relation.TransGen.trans⟩
  -- A strict order on a finite type is well-founded.
  exact @Finite.wellFounded_of_trans_of_irrefl (Fin n) inferInstance
    (Relation.TransGen C.edgeTo) h_trans h_irrefl

/-- Well-founded evaluation using the circuit's DAG structure. -/
noncomputable def eval (C : Circuit n) (σ : Fin n → Bool) (g : Fin n) : Bool :=
  WellFounded.fix (circuit_well_founded C)
    (fun g' rec =>
      match hg : C.node g' with
      | NodeKind.var j      => σ j
      | NodeKind.const b    => b
      | NodeKind.gate l u v =>
          -- The `rec` function requires proofs that its arguments are "smaller".
          let l_edgeTo : C.edgeTo u g' := by simp [edgeTo, hg]
          let r_edgeTo : C.edgeTo v g' := by simp [edgeTo, hg]
          let u_up : Ancestor C u g' := Relation.TransGen.single l_edgeTo
          let v_up : Ancestor C v g' := Relation.TransGen.single r_edgeTo
          l.eval (rec u u_up) (rec v v_up)
    ) g

/-- A named synonym for `eval`, which avoids ambiguity with `Function.eval`. -/
noncomputable def circEval {n : ℕ} (C : Circuit n) (σ : Fin n → Bool) : Fin n → Bool := eval C σ
attribute [simp] circEval   -- so that `simp` unfolds `circEval` to `eval`

-- Basic evaluation lemmas with the well-founded definition
theorem eval_eq (C : Circuit n) (σ : Fin n → Bool) (g : Fin n) :
    eval C σ g = match C.node g with
    | NodeKind.var j      => σ j
    | NodeKind.const b    => b
    | NodeKind.gate l u v => l.eval (eval C σ u) (eval C σ v) := by
  unfold eval
  rw [WellFounded.fix_eq]
  split <;> simp_all

@[simp] lemma eval_var_general {n : ℕ} {C : Circuit n} {σ : Fin n → Bool} {i j : Fin n}
    (hnode : C.node i = NodeKind.var j) :
    eval C σ i = σ j := by
  rw [eval_eq]
  rw [hnode]

@[simp] lemma eval_const {n : ℕ} {C : Circuit n} {σ : Fin n → Bool} {j : Fin n} {b : Bool}
    (hnode : C.node j = NodeKind.const b) :
    eval C σ j = b := by
  rw [eval_eq]
  rw [hnode]

@[simp] lemma eval_var {n : ℕ} {C : Circuit n} {σ : Fin n → Bool} {i : Fin n}
    (hnode : C.node i = NodeKind.var i) :
    eval C σ i = σ i := by
  rw [eval_eq]
  rw [hnode]

lemma eval_gate {n : ℕ} {C : Circuit n} {σ : Fin n → Bool} {g l r : Fin n} {label : GateLabel}
    (hnode : C.node g = NodeKind.gate label l r) :
    eval C σ g = label.eval (eval C σ l) (eval C σ r) := by
  rw [eval_eq]
  rw [hnode]

/-- A restriction pins some inputs to 0/1 and leaves others free (`none`). -/
abbrev Restriction (n : ℕ) := Fin n → Option Bool

/-- The set of free inputs under `ρ`. -/
def FreeSet {n} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = none

/-- Transform a single node under a restriction (acts only on variables). -/
def restrictNode {n} (origNode : NodeKind n) (ρ : Restriction n) : NodeKind n :=
  match origNode with
  | NodeKind.var j =>
    match ρ j with
    | some b => NodeKind.const b
    | none   => NodeKind.var j
  | NodeKind.const b    => NodeKind.const b
  | NodeKind.gate l u v => NodeKind.gate l u v

-- Simp lemmas for restrictNode to help with unfolding
@[simp] lemma restrictNode_var {n} (j : Fin n) (ρ : Restriction n) :
  restrictNode (NodeKind.var j) ρ = match ρ j with | some b => NodeKind.const b | none => NodeKind.var j := rfl

@[simp] lemma restrictNode_const {n} (b : Bool) (ρ : Restriction n) :
  restrictNode (NodeKind.const b) ρ = NodeKind.const b := rfl

@[simp] lemma restrictNode_gate {n} (lab : GateLabel) (l r : Fin n) (ρ : Restriction n) :
  restrictNode (NodeKind.gate lab l r) ρ = NodeKind.gate lab l r := rfl

/-- Apply `ρ`: turn any `var i` with `ρ i = some b` into `const b`. -/
noncomputable def restrictCircuit {n} (C : Circuit n) (ρ : Restriction n) : Circuit n where
  node := fun i => restrictNode (C.node i) ρ
  output := C.output
  gates := C.gates
  gates_are_gates := by
    intro g hg
    have h_orig := C.gates_are_gates g hg
    simp only [isGate] at h_orig ⊢
    cases h_node : C.node g with
    | var j => simp [h_node] at h_orig
    | const b => simp [h_node] at h_orig
    | gate l u v =>
      -- For gates, restrictCircuit preserves the gate structure
      simp
  gates_complete := by
    intro g hg
    -- If g is a gate in the restricted circuit, it was a gate in the original
    simp only [isGate] at hg
    have h_orig : isGate C.node g := by
      cases h_node : C.node g with
      | var j =>
        -- Variable nodes remain variables or become constants - never gates
        cases h_rho : ρ j with
        | none =>
          simp [h_node, h_rho] at hg
        | some b =>
          simp [h_node, h_rho] at hg
      | const b =>
        -- Constant nodes remain constants - never gates
        simp [h_node] at hg
      | gate l u v =>
        -- Gate nodes remain gates
        simp only [h_node, isGate]
    exact C.gates_complete g h_orig
  output_in_gates := C.output_in_gates
  acyclic := by
    -- Restricting variables to constants preserves the DAG structure,
    -- since gates maintain their exact edge structure, and variables have no outgoing edges
    intro g h_ancestor
    have h_edge_preserved : ∀ u v, nodeEdgeTo (fun i => restrictNode (C.node i) ρ) u v ↔ nodeEdgeTo C.node u v := by
      intro u v
      simp only [nodeEdgeTo]
      cases h_node : C.node v with
      | var j =>
        -- Variables become either constants or remain variables
        -- In both cases, they have no outgoing edges
        simp only [restrictNode_var]
        cases h_rho : ρ j with
        | some b =>
          simp
        | none =>
          simp
      | const b =>
        -- Constants remain constants with no outgoing edges
        simp only [restrictNode_const]
      | gate l u' v' =>
        -- Gates preserve their structure exactly
        simp only [restrictNode_gate]
    have h_orig_ancestor : nodeAncestor C.node g g := by
      -- `Relation.TransGen.mono : r ≤ p → TransGen r ≤ TransGen p`; the `≤` on relations
      -- unfolds to `∀ a b, _ a b → _ a b`, so the two endpoints are explicit arguments.
      exact Relation.TransGen.mono (fun u v h => (h_edge_preserved u v).mp h) _ _ h_ancestor
    exact C.acyclic g h_orig_ancestor
  all_gates_reachable := by
    -- Restriction preserves reachability to output
    intro g hg
    have h_orig_reach := C.all_gates_reachable g hg
    have h_edge_preserved : ∀ u v,
        nodeEdgeTo (fun i => restrictNode (C.node i) ρ) u v ↔
          nodeEdgeTo C.node u v := by
      intro u v
      simp only [nodeEdgeTo]
      cases h_node : C.node v with
      | var j =>
        cases h_rho : ρ j <;> simp [restrictNode, h_rho]
      | const b =>
        simp [restrictNode]
      | gate l r s =>
        simp [restrictNode]
    rcases h_orig_reach with h_eq | h_ancestor
    · exact Or.inl h_eq
    · exact Or.inr (Relation.TransGen.mono
        (fun u v h => (h_edge_preserved u v).mpr h) _ _ h_ancestor)

/-- Semantic support: variable `i` is in the support of node `g` when two assignments that
differ only at `i` give `g` different values. -/
def support {n : ℕ} (C : Circuit n) (g : Fin n) (i : Fin n) : Prop :=
  ∃ σ₁ σ₂ : Fin n → Bool,
    (∀ j, j ≠ i → σ₁ j = σ₂ j) ∧  -- σ₁ and σ₂ differ only at position i
    eval C σ₁ g ≠ eval C σ₂ g      -- and this changes g's output

/-- `W` is a `T.t`-element subset of `B`. -/
def WitnessSet {n} (B : Finset (Fin n)) (T : TwoOrMore) (W : Finset (Fin n)) : Prop :=
  W ⊆ B ∧ W.card = T.t


/-- The output of a circuit is a gate, not a variable or constant. -/
lemma output_is_gate {n : ℕ} (C : Circuit n) : isGate C.node C.output := by
  have h1 : C.output ∈ C.gates := C.output_in_gates
  have h2 : ∀ g ∈ C.gates, isGate C.node g := C.gates_are_gates
  exact h2 C.output h1

/-- Gate `g` computes a constant function (`False` for non-gate nodes). -/
def canPropagateConstant {n} (C : Circuit n) (g : Fin n) : Prop :=
  match C.node g with
  | NodeKind.gate _ _ _ => ∃ c, ∀ σ, eval C σ g = c
  | _                   => False

/-- A constant gate can be collapsed without stranding a live gate when it has no gate ancestor. -/
def canSafelyPropagateConstant {n} (C : Circuit n) (g : Fin n) : Prop :=
  canPropagateConstant C g ∧
    ∀ a, isGate C.node a → ¬ nodeAncestor C.node a g

/-- Circuit has no constant gate that can be collapsed without stranding another live gate. -/
def pruned_constant_propagation {n} (C : Circuit n) : Prop :=
  ¬ ∃ g, canSafelyPropagateConstant C g

/-- Gate `g` has an input whose semantic support equals that of `g` (`False` for non-gate
nodes). -/
def canEliminateRedundantFanin {n} (C : Circuit n) (g : Fin n) : Prop :=
  match C.node g with
  | NodeKind.gate _ u v =>
    (∀ i, support C u i ↔ support C g i) ∨
    (∀ i, support C v i ↔ support C g i)
  | _ => False

/-- Circuit has no redundantly‐wired gate. -/
def pruned_redundant_fanin {n} (C : Circuit n) : Prop :=
  ¬ ∃ g, canEliminateRedundantFanin C g

/-- The two parents of a gate, or `[]` otherwise. -/
def parent {n} (C : Circuit n) (h : Fin n) : List (Fin n) :=
  match C.node h with
  | NodeKind.gate _ u v => [u, v]
  | _                   => []

/-- A node is reachable if it's the output or has a path to the output. -/
def reachable {n} (C : Circuit n) (g : Fin n) : Prop :=
  g = C.output ∨ C.Ancestor g C.output

/-- Convert `nodeReachable` to `reachable`. -/
lemma reachable_from_nodeReachable {n : ℕ} {C : Circuit n} {g : Fin n} 
    (h : nodeReachable C.node g C.output) : reachable C g := by
  cases h with
  | inl h_eq => left; exact h_eq
  | inr h_ancestor => 
    right
    simp [Ancestor, Descendant]
    exact h_ancestor

/-- All gates in a circuit are reachable from the output -/
lemma gate_reachable {n : ℕ} (C : Circuit n) {g : Fin n} (hg : g ∈ C.gates) : 
    reachable C g := by
  exact reachable_from_nodeReachable (C.all_gates_reachable g hg)

/-- If a gate's evaluation changes, then either the output changes or the first
    downstream node with equal evaluations is a blocker.  The blocker may be
    the output itself when the path has length one. -/
lemma eval_changes_if_reachable_gate_changes {n : ℕ} {C : Circuit n} {g : Fin n} 
    {σ₁ σ₂ : Fin n → Bool}
    (h_reach : reachable C g)
    (h_diff : C.eval σ₁ g ≠ C.eval σ₂ g) :
    C.eval σ₁ C.output ≠ C.eval σ₂ C.output ∨ 
    ∃ blocker : Fin n, blocker ≠ g ∧ C.eval σ₁ blocker = C.eval σ₂ blocker ∧ 
                       C.Ancestor g blocker ∧
                       (blocker = C.output ∨ C.Ancestor blocker C.output) := by
  rcases h_reach with h_eq | h_path
  · exact Or.inl (h_eq ▸ h_diff)
  · have aux : ∀ {a b : Fin n}, C.Ancestor g a → C.Ancestor a b →
        C.eval σ₁ a ≠ C.eval σ₂ a →
          C.eval σ₁ b ≠ C.eval σ₂ b ∨
          ∃ blocker : Fin n, blocker ≠ g ∧
            C.eval σ₁ blocker = C.eval σ₂ blocker ∧
            C.Ancestor g blocker ∧
            (blocker = b ∨ C.Ancestor blocker b) := by
      intro a b hga hab
      induction hab with
      | single h_edge =>
          rename_i endpoint
          intro hdiff_a
          by_cases hdiff_endpoint : C.eval σ₁ endpoint ≠ C.eval σ₂ endpoint
          · exact Or.inl hdiff_endpoint
          · right
            refine ⟨endpoint, ?_, Classical.not_not.mp hdiff_endpoint, ?_, Or.inl rfl⟩
            · intro hendpointg
              subst endpoint
              exact (circuit_acyclic C g)
                (Relation.TransGen.trans hga (Relation.TransGen.single h_edge))
            · exact Relation.TransGen.trans hga (Relation.TransGen.single h_edge)
      | tail h_ab h_edge ih =>
          rename_i middle endpoint
          intro hdiff_a
          rcases ih hdiff_a with hdiff_middle | hblock
          · by_cases hdiff_endpoint : C.eval σ₁ endpoint ≠ C.eval σ₂ endpoint
            · exact Or.inl hdiff_endpoint
            · right
              refine ⟨endpoint, ?_, Classical.not_not.mp hdiff_endpoint, ?_, Or.inl rfl⟩
              · intro hendpointg
                subst endpoint
                exact (circuit_acyclic C g)
                  (Relation.TransGen.trans
                    (Relation.TransGen.trans hga h_ab)
                    (Relation.TransGen.single h_edge))
              · exact Relation.TransGen.trans
                  (Relation.TransGen.trans hga h_ab)
                  (Relation.TransGen.single h_edge)
          · rcases hblock with ⟨blocker, hblocker_g, hblocker_eq,
              h_g_blocker, h_blocker_b⟩
            right
            refine ⟨blocker, hblocker_g, hblocker_eq, h_g_blocker, ?_⟩
            rcases h_blocker_b with rfl | h_blocker_b
            · exact Or.inr (Relation.TransGen.single h_edge)
            · exact Or.inr (Relation.TransGen.trans h_blocker_b
                (Relation.TransGen.single h_edge))
    rcases Relation.TransGen.head'_iff.mp h_path with ⟨blocker, h_edge, h_tail⟩
    have h_tail' : blocker = C.output ∨ C.Ancestor blocker C.output := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h_tail with h_eq | h_ancestor
      · exact Or.inl h_eq.symm
      · exact Or.inr h_ancestor
    by_cases hdiff_blocker : C.eval σ₁ blocker ≠ C.eval σ₂ blocker
    · rcases h_tail' with rfl | h_tail
      · exact Or.inl hdiff_blocker
      · exact aux (Relation.TransGen.single h_edge) h_tail hdiff_blocker
    · right
      refine ⟨blocker, ?_, Classical.not_not.mp hdiff_blocker,
        Relation.TransGen.single h_edge, ?_⟩
      · intro hbg
        subst blocker
        exact (circuit_acyclic C g) (Relation.TransGen.single h_edge)
      · exact h_tail'

/-- A gate not reachable from `output`. -/
def isDeadGate {n} (C : Circuit n) (g : Fin n) : Prop :=
  match C.node g with
  | NodeKind.gate _ _ _ => ¬ reachable C g
  | _                   => False

/-- Any node (not just gates) that is not reachable from output. -/
def isDead {n} (C : Circuit n) (g : Fin n) : Prop :=
  ¬ reachable C g

/-- A variable node whose variable is free under `ρ` is unchanged by the restriction. -/
lemma restrict_var_free {n : ℕ} {C : Circuit n} {ρ : Restriction n} {i : Fin n}
    (hnode : C.node i = NodeKind.var i)
    (hfree : i ∈ FreeSet ρ) :
    (restrictCircuit C ρ).node i = NodeKind.var i := by
  simp [restrictCircuit, hnode]
  simp [FreeSet, Finset.mem_filter] at hfree
  rw [hfree]

lemma restrict_var_bound {n : ℕ} {C : Circuit n} {ρ : Restriction n} {i : Fin n} {b : Bool}
    (hnode : C.node i = NodeKind.var i)
    (hbound : ρ i = some b) :
    (restrictCircuit C ρ).node i = NodeKind.const b := by
  simp [restrictCircuit, hnode, hbound]

lemma mem_FreeSet_iff {n : ℕ} {ρ : Restriction n} {i : Fin n} :
    i ∈ FreeSet ρ ↔ ρ i = none := by
  simp [FreeSet, Finset.mem_filter]

/-- If `restrictCircuit` produces a var node, the original was the same var node. -/
lemma restrict_var_implies_orig_var {n : ℕ} {C : Circuit n} {ρ : Restriction n} {i : Fin n}
    (hrestrict : (restrictCircuit C ρ).node i = NodeKind.var i) :
    C.node i = NodeKind.var i := by
  cases h_orig : C.node i with
  | var j =>
    -- restrictCircuit only preserves var j as var j when ρ j = none and j = i
    simp [restrictCircuit, h_orig] at hrestrict
    split at hrestrict
    next h =>
      -- Case: ρ j = some b, so restrictCircuit makes it const b
      cases hrestrict
    next h =>
      -- Case: ρ j = none, so restrictCircuit keeps it as var j
      injection hrestrict with h_eq
      simp [h_eq]
  | const b =>
    -- restrictCircuit keeps const as const
    simp [restrictCircuit, h_orig] at hrestrict
  | gate label l r =>
    -- restrictCircuit keeps gate as gate
    simp [restrictCircuit, h_orig] at hrestrict

/-- Circuit has no dead gates. -/
def pruned_dead_gate {n} (C : Circuit n) : Prop :=
  ¬ ∃ g, isDeadGate C g

/-- Circuit has no dead nodes at all (stronger than pruned_dead_gate). -/
def pruned_dead {n} (C : Circuit n) : Prop :=
  ¬ ∃ g, isDead C g

/-- In a pruned circuit with no dead nodes, every node is reachable. -/
lemma reachable_of_pruned {n} {C : Circuit n} (hPr : pruned_dead C) (g : Fin n) :
    reachable C g := by
  by_contra h
  have : isDead C g := h
  have : ∃ g, isDead C g := ⟨g, this⟩
  exact hPr this

/-- Two distinct gates with identical label and ordered parents. -/
def isDuplicateGate {n} (C : Circuit n) (g g' : Fin n) : Prop :=
  g ≠ g' ∧
  match C.node g, C.node g' with
  | NodeKind.gate l u v, NodeKind.gate l' u' v' =>
    l = l' ∧ u = u' ∧ v = v'
  | _, _ => False

/-- Circuit has no duplicate gates. -/
def pruned_duplicate_gate {n} (C : Circuit n) : Prop :=
  ¬ ∃ g g', isDuplicateGate C g g'

/-- All gates are input-sensitive (`inputSensitive`; by `inputSensitive_iff`, `xor` or `xnor`). -/
def pruned_input_sensitive {n} (C : Circuit n) : Prop :=
  ∀ g ∈ C.gates, ∀ label l r,
    C.node g = NodeKind.gate label l r → inputSensitive label

/-- Two circuits on the same carrier compute the same output function. -/
def FunctionallyEquivalent {n} (C C' : Circuit n) : Prop :=
  ∀ σ, C.eval σ C.output = C'.eval σ C'.output

/-- A pruned circuit has minimum gate count in its functional-equivalence class. -/
def isPruned {n} (C : Circuit n) : Prop :=
  ∀ C' : Circuit n, FunctionallyEquivalent C' C → C.size ≤ C'.size

section CircuitPruning

/-- A gate computes a constant if its output is the same for all inputs -/
def computesConstant {n : ℕ} (C : Circuit n) (g : Fin n) : Prop :=
  ∃ b : Bool, ∀ σ : Fin n → Bool, C.eval σ g = b

lemma computesConstant_of_canPropagateConstant {n : ℕ} {C : Circuit n} {g : Fin n}
    (h : canPropagateConstant C g) : computesConstant C g := by
  cases hnode : C.node g with
  | var _ => simp [canPropagateConstant, hnode] at h
  | const _ => simp [canPropagateConstant, hnode] at h
  | gate _ _ _ => simpa [canPropagateConstant, computesConstant, hnode] using h

/-- Get the constant value computed by a gate (if it computes a constant) -/
noncomputable def getConstantValue {n : ℕ} (C : Circuit n) (g : Fin n)
    (h : computesConstant C g) : Bool :=
  Classical.choose h

/-- A gate is redundant if it just copies one of its inputs -/
def isRedundantGate {n : ℕ} (C : Circuit n) (g : Fin n) : Prop :=
  match C.node g with
  | NodeKind.gate _ l r =>
      (∀ σ, C.eval σ g = C.eval σ l) ∨ (∀ σ, C.eval σ g = C.eval σ r)
  | _ => False

/-- The parent whose value is copied by a semantically redundant gate. -/
noncomputable def redundantFaninParent {n : ℕ} (C : Circuit n) (g : Fin n) : Fin n :=
  match C.node g with
  | NodeKind.gate _ l r =>
      if ∀ σ, C.eval σ g = C.eval σ l then l else r
  | _ => g

/-- A redundant gate can be collapsed locally when it is not the output and has no gate ancestor. -/
def canSafelyEliminateRedundantFanin {n : ℕ} (C : Circuit n) (g : Fin n) : Prop :=
  isRedundantGate C g ∧ g ≠ C.output ∧
    ∀ a, isGate C.node a → ¬ nodeAncestor C.node a g

lemma redundantFaninParent_edge {n : ℕ} {C : Circuit n} {g : Fin n}
    (h : isRedundantGate C g) :
    nodeEdgeTo C.node (redundantFaninParent C g) g := by
  cases hnode : C.node g with
  | var _ => simp [isRedundantGate, hnode] at h
  | const _ => simp [isRedundantGate, hnode] at h
  | gate label l r =>
      by_cases hl : ∀ σ, C.eval σ g = C.eval σ l
      · simp [redundantFaninParent, nodeEdgeTo, hnode, hl]
      · simp [redundantFaninParent, nodeEdgeTo, hnode, hl]

lemma redundantFaninParent_eval_eq {n : ℕ} {C : Circuit n} {g : Fin n}
    (h : isRedundantGate C g) (σ : Fin n → Bool) :
    C.eval σ g = C.eval σ (redundantFaninParent C g) := by
  cases hnode : C.node g with
  | var _ => simp [isRedundantGate, hnode] at h
  | const _ => simp [isRedundantGate, hnode] at h
  | gate label l r =>
      simp only [isRedundantGate, hnode] at h
      by_cases hl : ∀ σ, C.eval σ g = C.eval σ l
      · simp [redundantFaninParent, hnode, hl]
      · rcases h with h | h
        · exact (hl h).elim
        · simpa [redundantFaninParent, hnode, hl] using h σ

/-- Two gates are duplicates if they compute the same function -/
def areDuplicateGates {n : ℕ} (C : Circuit n) (g₁ g₂ : Fin n) : Prop :=
  g₁ ≠ g₂ ∧ isGate C.node g₁ ∧ isGate C.node g₂ ∧
  ∀ σ : Fin n → Bool, C.eval σ g₁ = C.eval σ g₂

/-- A circuit computes a non-constant function -/
def computesNonConstantFunction {n : ℕ} (C : Circuit n) : Prop :=
  ∃ σ₁ σ₂ : Fin n → Bool, C.eval σ₁ C.output ≠ C.eval σ₂ C.output

/-- If a circuit computes a non-constant function, its output doesn't compute a constant -/
lemma output_not_constant_of_non_constant_function {n : ℕ} (C : Circuit n)
    (h : computesNonConstantFunction C) : ¬computesConstant C C.output := by
  intro h_const
  obtain ⟨b, hb⟩ := h_const
  obtain ⟨σ₁, σ₂, h_ne⟩ := h
  have h1 : C.eval σ₁ C.output = b := hb σ₁
  have h2 : C.eval σ₂ C.output = b := hb σ₂
  rw [h1, h2] at h_ne
  exact h_ne rfl

/-- Step 1: safely propagate constant gates having no gate ancestor.
    The ancestor guard ensures that collapsing the gate cannot sever another live gate's path. -/
@[reducible]
noncomputable def propagateConstants {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) : Circuit n where
  node := fun i =>
    if h : canSafelyPropagateConstant C i then
      NodeKind.const (getConstantValue C i
        (computesConstant_of_canPropagateConstant h.1))
    else
      C.node i
  output := C.output
  gates := C.gates.filter fun g => ¬canSafelyPropagateConstant C g
  gates_are_gates := by
    intro g hg
    simp [Finset.mem_filter] at hg
    obtain ⟨hg_in, hg_not_safe⟩ := hg
    have hg_gate : isGate C.node g := C.gates_are_gates g hg_in
    have hnode :
        (if h : canSafelyPropagateConstant C g then
            NodeKind.const (getConstantValue C g
              (computesConstant_of_canPropagateConstant h.1))
          else C.node g) = C.node g := by
        simp [hg_not_safe]
    unfold isGate
    change (match (if h : canSafelyPropagateConstant C g then
        NodeKind.const (getConstantValue C g
          (computesConstant_of_canPropagateConstant h.1))
      else C.node g) with
      | NodeKind.gate _ _ _ => True
      | _ => False)
    rw [hnode]
    exact hg_gate
  gates_complete := by
    intro g hg_new_gate
    simp [Finset.mem_filter]
    by_cases hcond : canSafelyPropagateConstant C g
    · have hnode :
          (if h : canSafelyPropagateConstant C g then
              NodeKind.const (getConstantValue C g
                (computesConstant_of_canPropagateConstant h.1))
            else C.node g) =
            NodeKind.const (getConstantValue C g
              (computesConstant_of_canPropagateConstant hcond.1)) := by
        simp [hcond]
      unfold isGate at hg_new_gate
      change (match (if h : canSafelyPropagateConstant C g then
          NodeKind.const (getConstantValue C g
            (computesConstant_of_canPropagateConstant h.1))
        else C.node g) with
        | NodeKind.gate _ _ _ => True
        | _ => False) at hg_new_gate
      rw [hnode] at hg_new_gate
      cases hg_new_gate
    · have hnode :
          (if h : canSafelyPropagateConstant C g then
              NodeKind.const (getConstantValue C g
                (computesConstant_of_canPropagateConstant h.1))
            else C.node g) = C.node g := by
        simp [hcond]
      unfold isGate at hg_new_gate
      change (match (if h : canSafelyPropagateConstant C g then
          NodeKind.const (getConstantValue C g
            (computesConstant_of_canPropagateConstant h.1))
        else C.node g) with
        | NodeKind.gate _ _ _ => True
        | _ => False) at hg_new_gate
      rw [hnode] at hg_new_gate
      have hg_orig : isGate C.node g := hg_new_gate
      constructor
      · exact C.gates_complete g hg_orig
      · exact hcond
  output_in_gates := by
    simp [Finset.mem_filter]
    constructor
    · exact C.output_in_gates
    · intro hsafe
      exact output_not_constant_of_non_constant_function C h_non_const
        (computesConstant_of_canPropagateConstant hsafe.1)
  acyclic := by
    -- The node structure is preserved except constant gates become const nodes
    -- This preserves acyclicity because edges are only removed, not added
    intro g h_cycle
    have h_edge_preserved : ∀ u v,
        nodeEdgeTo (fun i => if h : canSafelyPropagateConstant C i then
                                NodeKind.const (getConstantValue C i
                                  (computesConstant_of_canPropagateConstant h.1))
                              else C.node i) u v →
        nodeEdgeTo C.node u v := by
      intro u v h_edge
      simp [nodeEdgeTo] at h_edge ⊢
      by_cases h_v : canSafelyPropagateConstant C v
      · -- v was transformed to const, has no children
        simp [h_v] at h_edge
      · -- v wasn't transformed
        simp [h_v] at h_edge
        exact h_edge
    have h_orig_cycle : nodeAncestor C.node g g := by
      -- `Relation.TransGen.mono : r ≤ p → TransGen r ≤ TransGen p`; the two endpoints of
      -- the walk are explicit arguments of the resulting `≤`.
      exact Relation.TransGen.mono h_edge_preserved _ _ h_cycle
    exact C.acyclic g h_orig_cycle
  all_gates_reachable := by
    intro g hg
    simp [Finset.mem_filter] at hg
    obtain ⟨hg_in, hg_not_safe⟩ := hg
    have hg_gate : isGate C.node g := C.gates_are_gates g hg_in
    have edge_target_gate : ∀ {u v}, nodeEdgeTo C.node u v → isGate C.node v := by
      intro u v huv
      cases hnode : C.node v with
      | var _ => simp [nodeEdgeTo, hnode] at huv
      | const _ => simp [nodeEdgeTo, hnode] at huv
      | gate _ _ _ => simp [isGate, hnode]
    have ancestor_target_gate : ∀ {u v},
        nodeAncestor C.node u v → isGate C.node v := by
      intro u v huv
      induction huv with
      | single hedge => exact edge_target_gate hedge
      | tail _ hedge _ => exact edge_target_gate hedge
    have edge_preserved_of_gate : ∀ {u v}, isGate C.node u →
        nodeEdgeTo C.node u v →
        nodeEdgeTo
          (fun i => if h : canSafelyPropagateConstant C i then
              NodeKind.const (getConstantValue C i
                (computesConstant_of_canPropagateConstant h.1))
            else C.node i) u v := by
      intro u v hu huv
      have hv_not_safe : ¬ canSafelyPropagateConstant C v := by
        intro hv
        exact hv.2 u hu (Relation.TransGen.single huv)
      simpa [hv_not_safe, nodeEdgeTo] using huv
    have path_preserved_from_gate : ∀ {u v}, isGate C.node u →
        nodeAncestor C.node u v →
        nodeAncestor
          (fun i => if h : canSafelyPropagateConstant C i then
              NodeKind.const (getConstantValue C i
                (computesConstant_of_canPropagateConstant h.1))
            else C.node i) u v := by
      intro u v hu huv
      induction huv with
      | single huv =>
          exact Relation.TransGen.single (edge_preserved_of_gate hu huv)
      | tail hpath hedge ih =>
          exact Relation.TransGen.tail ih
            (edge_preserved_of_gate (ancestor_target_gate hpath) hedge)
    rcases C.all_gates_reachable g hg_in with rfl | hpath
    · exact Or.inl rfl
    · exact Or.inr (path_preserved_from_gate hg_gate hpath)

/-- Evaluating any node after constant propagation gives the same result. -/
lemma propagateConstants_eval_eq {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) (σ : Fin n → Bool) (i : Fin n) :
    (propagateConstants C h_non_const).eval σ i = C.eval σ i := by
  -- Well-founded induction on the circuit DAG.
  have := circuit_well_founded C
  apply WellFounded.induction this i
  intro g ih
  rw [eval_eq]
  simp only [propagateConstants]
  split_ifs with h
  · -- Case: `g` is a safely propagatable constant gate.
    simp
    let hc : computesConstant C g := computesConstant_of_canPropagateConstant h.1
    have hval : getConstantValue C g hc = Classical.choose hc := rfl
    rw [hval]
    exact (Classical.choose_spec hc σ).symm
  · -- Case: g doesn't compute a constant or isn't a gate
    rw [eval_eq]
    cases hnode : C.node g with
    | var j => simp
    | const b => simp
    | gate label l r =>
      simp only [GateLabel.eval]
      congr 1
      · -- Left input
        apply ih
        exact Relation.TransGen.single (by simp [edgeTo, hnode] : C.edgeTo l g)
      · -- Right input
        apply ih
        exact Relation.TransGen.single (by simp [edgeTo, hnode] : C.edgeTo r g)

/-- Constant propagation preserves the circuit function -/
lemma propagateConstants_preserves_function {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) :
    ∀ σ, (propagateConstants C h_non_const).eval σ (propagateConstants C h_non_const).output = C.eval σ C.output := by
  intro σ
  simp [propagateConstants]
  exact propagateConstants_eval_eq C h_non_const σ C.output

/-- Constant propagation doesn't increase circuit size -/
lemma propagateConstants_size {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) :
    (propagateConstants C h_non_const).size ≤ C.size := by
  unfold Circuit.size
  simp
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Remove dead gates from the circuit -/
noncomputable def eliminateDeadGates {n : ℕ} (C : Circuit n) : Circuit n where
  node := C.node
  output := C.output
  gates := C.gates.filter fun g => ¬isDeadGate C g
  gates_are_gates := by
    intro g hg
    simp [Finset.mem_filter] at hg
    exact C.gates_are_gates g hg.1
  gates_complete := by
    intro g hg
    simp [Finset.mem_filter]
    constructor
    · exact C.gates_complete g hg
    · have hgates : g ∈ C.gates := C.gates_complete g hg
      have hgate : isGate C.node g := hg
      have hreachable : reachable C g :=
        reachable_from_nodeReachable (C.all_gates_reachable g hgates)
      intro hdead
      cases hnode : C.node g with
      | var _ => simp [isGate, hnode] at hgate
      | const _ => simp [isGate, hnode] at hgate
      | gate _ _ _ =>
        simp [isDeadGate, hnode] at hdead
        exact hdead hreachable
  output_in_gates := by
    simp [Finset.mem_filter]
    constructor
    · exact C.output_in_gates
    · intro h_dead
      simp [isDeadGate] at h_dead
      -- The output is always reachable from itself
      have h_reach : reachable C C.output := by
        left
        rfl
      have h_gate : isGate C.node C.output := output_is_gate C
      cases h_node : C.node C.output with
      | gate _ _ _ =>
        simp [h_node] at h_dead
        exact h_dead h_reach
      | var _ => simp [isGate, h_node] at h_gate
      | const _ => simp [isGate, h_node] at h_gate
  acyclic := by
    -- Node structure is unchanged, so acyclicity is preserved
    intro g h_cycle
    exact C.acyclic g h_cycle
  all_gates_reachable := by
    intro g hg
    simp [Finset.mem_filter] at hg
    obtain ⟨hg_in, h_not_dead⟩ := hg
    have h_orig := C.all_gates_reachable g hg_in
    -- Reachability is unchanged since node structure is unchanged
    exact h_orig

/-- Dead gate elimination preserves evaluation for all nodes -/
lemma eliminateDeadGates_eval_eq {n : ℕ} (C : Circuit n) (σ : Fin n → Bool) (i : Fin n) :
    (eliminateDeadGates C).eval σ i = C.eval σ i := by
  -- The node function is unchanged, so evaluation is unchanged
  -- Well-founded induction on the circuit DAG.
  have := circuit_well_founded C
  apply WellFounded.induction this i
  intro g ih
  rw [eval_eq]
  simp only [eliminateDeadGates]
  rw [eval_eq]
  -- The node function is identical in both circuits
  cases hnode : C.node g with
  | var j => rfl
  | const b => rfl
  | gate label l r =>
    simp only [GateLabel.eval]
    have h1 : (eliminateDeadGates C).eval σ l = C.eval σ l := by
      apply ih
      apply Relation.TransGen.single
      simp [edgeTo, hnode]
    have h2 : (eliminateDeadGates C).eval σ r = C.eval σ r := by
      apply ih
      apply Relation.TransGen.single
      simp [edgeTo, hnode]
    simp only [eliminateDeadGates] at h1 h2
    rw [h1, h2]

/-- Dead gate elimination preserves the circuit function -/
lemma eliminateDeadGates_preserves_function {n : ℕ} (C : Circuit n) :
    ∀ σ, (eliminateDeadGates C).eval σ (eliminateDeadGates C).output = C.eval σ C.output := by
  intro σ
  simp [eliminateDeadGates]
  exact eliminateDeadGates_eval_eq C σ C.output

/-- Dead gate elimination doesn't increase circuit size -/
lemma eliminateDeadGates_size {n : ℕ} (C : Circuit n) :
    (eliminateDeadGates C).size ≤ C.size := by
  unfold Circuit.size
  simp [eliminateDeadGates]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Dead gate elimination removes all dead gates -/
lemma eliminateDeadGates_no_dead_gates {n : ℕ} (C : Circuit n) :
    pruned_dead_gate (eliminateDeadGates C) := by
  intro hdead
  obtain ⟨g, hg⟩ := hdead
  have hnode : isGate C.node g := by
    cases hnode : C.node g with
    | var _ => simp [eliminateDeadGates, isDeadGate, hnode] at hg
    | const _ => simp [eliminateDeadGates, isDeadGate, hnode] at hg
    | gate _ _ _ => simp [isGate, hnode]
  have hgates : g ∈ C.gates := C.gates_complete g hnode
  have hreachable : reachable C g :=
    reachable_from_nodeReachable (C.all_gates_reachable g hgates)
  cases hnode' : C.node g with
  | var _ => simp [isGate, hnode'] at hnode
  | const _ => simp [isGate, hnode'] at hnode
  | gate _ _ _ =>
    simp [eliminateDeadGates, isDeadGate, hnode'] at hg
    exact hg hreachable

/-- Step 2: collapse every safe redundant gate to the node of the parent that it copies. -/
noncomputable def eliminateRedundantFanin {n : ℕ} (C : Circuit n) : Circuit n where
  node := fun i =>
    if canSafelyEliminateRedundantFanin C i then
      C.node (redundantFaninParent C i)
    else C.node i
  output := C.output
  gates := C.gates.filter fun g => ¬canSafelyEliminateRedundantFanin C g
  gates_are_gates := by
    intro g hg
    simp [Finset.mem_filter] at hg
    obtain ⟨hgates, hg_not_safe⟩ := hg
    simpa [isGate, hg_not_safe] using C.gates_are_gates g hgates
  gates_complete := by
    intro g hg
    simp [Finset.mem_filter]
    by_cases hsafe : canSafelyEliminateRedundantFanin C g
    · have hp_not_gate : ¬ isGate C.node (redundantFaninParent C g) := by
        intro hp
        exact hsafe.2.2 (redundantFaninParent C g) hp
          (Relation.TransGen.single (redundantFaninParent_edge hsafe.1))
      have : ¬ isGate
          (fun i => if canSafelyEliminateRedundantFanin C i then
            C.node (redundantFaninParent C i) else C.node i) g := by
        simpa [isGate, hsafe] using hp_not_gate
      exact (this hg).elim
    · have hg_orig : isGate C.node g := by
        simpa [isGate, hsafe] using hg
      exact ⟨C.gates_complete g hg_orig, hsafe⟩
  output_in_gates := by
    simp [Finset.mem_filter]
    refine ⟨C.output_in_gates, ?_⟩
    intro hsafe
    exact hsafe.2.1 rfl
  acyclic := by
    intro g hcycle
    have edge_lift : ∀ {u v},
        nodeEdgeTo
          (fun i => if canSafelyEliminateRedundantFanin C i then
            C.node (redundantFaninParent C i) else C.node i) u v →
        nodeAncestor C.node u v := by
      intro u v huv
      by_cases hsafe : canSafelyEliminateRedundantFanin C v
      · have hup : nodeEdgeTo C.node u (redundantFaninParent C v) := by
          simp only [nodeEdgeTo, ite_eq_left hsafe] at huv
          exact huv
        exact Relation.TransGen.tail (Relation.TransGen.single hup)
          (redundantFaninParent_edge hsafe.1)
      · simp only [nodeEdgeTo, ite_eq_right hsafe] at huv
        exact Relation.TransGen.single huv
    exact C.acyclic g
      (Relation.TransGen.closed (fun _ _ h => edge_lift h) _ _ hcycle)
  all_gates_reachable := by
    intro g hg
    simp [Finset.mem_filter] at hg
    obtain ⟨hgates, hg_not_safe⟩ := hg
    have hg_gate : isGate C.node g := C.gates_are_gates g hgates
    have edge_preserved_of_gate : ∀ {u v}, isGate C.node u →
        nodeEdgeTo C.node u v →
        nodeEdgeTo
          (fun i => if canSafelyEliminateRedundantFanin C i then
            C.node (redundantFaninParent C i) else C.node i) u v := by
      intro u v hu huv
      have hv_not_safe : ¬ canSafelyEliminateRedundantFanin C v := by
        intro hv
        exact hv.2.2 u hu (Relation.TransGen.single huv)
      simp only [nodeEdgeTo, ite_eq_right hv_not_safe]
      exact huv
    have edge_target_gate : ∀ {u v}, nodeEdgeTo C.node u v → isGate C.node v := by
      intro u v huv
      cases hnode : C.node v with
      | var _ => simp [nodeEdgeTo, hnode] at huv
      | const _ => simp [nodeEdgeTo, hnode] at huv
      | gate _ _ _ => simp [isGate, hnode]
    have ancestor_target_gate : ∀ {u v},
        nodeAncestor C.node u v → isGate C.node v := by
      intro u v huv
      induction huv with
      | single hedge => exact edge_target_gate hedge
      | tail _ hedge _ => exact edge_target_gate hedge
    have path_preserved_from_gate : ∀ {u v}, isGate C.node u →
        nodeAncestor C.node u v →
        nodeAncestor
          (fun i => if canSafelyEliminateRedundantFanin C i then
            C.node (redundantFaninParent C i) else C.node i) u v := by
      intro u v hu huv
      induction huv with
      | single hedge =>
          exact Relation.TransGen.single (edge_preserved_of_gate hu hedge)
      | tail hpath hedge ih =>
          exact Relation.TransGen.tail ih
            (edge_preserved_of_gate (ancestor_target_gate hpath) hedge)
    rcases C.all_gates_reachable g hgates with rfl | hpath
    · exact Or.inl rfl
    · exact Or.inr (path_preserved_from_gate hg_gate hpath)

/-- Redundant fanin elimination preserves evaluation -/
lemma eliminateRedundantFanin_eval_eq {n : ℕ} (C : Circuit n) (σ : Fin n → Bool) (i : Fin n) :
    (eliminateRedundantFanin C).eval σ i = C.eval σ i := by
  apply WellFounded.induction (circuit_well_founded C) i
  intro g ih
  rw [eval_eq]
  simp only [eliminateRedundantFanin]
  split_ifs with hsafe
  · have hp_not_gate : ¬ isGate C.node (redundantFaninParent C g) := by
      intro hp
      exact hsafe.2.2 (redundantFaninParent C g) hp
        (Relation.TransGen.single (redundantFaninParent_edge hsafe.1))
    have hcopy := redundantFaninParent_eval_eq hsafe.1 σ
    cases hparent : C.node (redundantFaninParent C g) with
    | var j =>
        change σ j = C.eval σ g
        have hp_eval : C.eval σ (redundantFaninParent C g) = σ j := by
          rw [eval_eq]
          simp only [hparent]
        exact hp_eval.symm.trans hcopy.symm
    | const b =>
        change b = C.eval σ g
        have hp_eval : C.eval σ (redundantFaninParent C g) = b := by
          rw [eval_eq]
          simp only [hparent]
        exact hp_eval.symm.trans hcopy.symm
    | gate label l r =>
        exact (hp_not_gate (by simp [isGate, hparent])).elim
  · rw [eval_eq]
    cases hnode : C.node g with
    | var j => simp
    | const b => simp
    | gate label l r =>
      simp only [GateLabel.eval]
      congr 1
      · exact ih l (Relation.TransGen.single (by simp [edgeTo, hnode]))
      · exact ih r (Relation.TransGen.single (by simp [edgeTo, hnode]))

/-- Redundant fanin elimination preserves circuit function -/
lemma eliminateRedundantFanin_preserves_function {n : ℕ} (C : Circuit n) :
    ∀ σ, (eliminateRedundantFanin C).eval σ (eliminateRedundantFanin C).output = C.eval σ C.output := by
  intro σ
  simp [eliminateRedundantFanin]
  exact eliminateRedundantFanin_eval_eq C σ C.output

/-- Redundant fanin elimination doesn't increase size -/
lemma eliminateRedundantFanin_size {n : ℕ} (C : Circuit n) :
    (eliminateRedundantFanin C).size ≤ C.size := by
  unfold Circuit.size
  simp [eliminateRedundantFanin]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The duplicate gate `drop` (not the output) may be merged into `keep`: every gate fed by `drop`
is already fed by `keep`. -/
def safelyMergeableDuplicate {n : ℕ} (C : Circuit n) (keep drop : Fin n) : Prop :=
  isDuplicateGate C keep drop ∧ drop ≠ C.output ∧
    ∀ v, nodeEdgeTo C.node drop v → nodeEdgeTo C.node keep v

/-- The circuit contains a pair of gates that `safelyMergeableDuplicate` allows to merge. -/
def hasSafelyMergeableDuplicate {n : ℕ} (C : Circuit n) : Prop :=
  ∃ keep drop, safelyMergeableDuplicate C keep drop

/-- The kept gate of a chosen mergeable duplicate pair (the output if there is none). -/
noncomputable def mergeDuplicateKeep {n : ℕ} (C : Circuit n) : Fin n :=
  if h : hasSafelyMergeableDuplicate C then Classical.choose h else C.output

/-- The dropped gate of a chosen mergeable duplicate pair (the output if there is none). -/
noncomputable def mergeDuplicateDrop {n : ℕ} (C : Circuit n) : Fin n :=
  if h : hasSafelyMergeableDuplicate C then
    Classical.choose (Classical.choose_spec h)
  else C.output

lemma mergeDuplicateChoice_spec {n : ℕ} (C : Circuit n)
    (h : hasSafelyMergeableDuplicate C) :
    safelyMergeableDuplicate C (mergeDuplicateKeep C) (mergeDuplicateDrop C) := by
  simp only [mergeDuplicateKeep, mergeDuplicateDrop, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Redirect a reference to `drop` to `keep`; other nodes are unchanged. -/
def mergeDuplicateVertex {n : ℕ} (keep drop i : Fin n) : Fin n :=
  if i = drop then keep else i

/-- Node map after merging `drop` into `keep`: `drop` becomes the constant `false`, and the
inputs of every other gate are redirected by `mergeDuplicateVertex`. -/
def mergeDuplicateNodeAt {n : ℕ} (C : Circuit n) (keep drop i : Fin n) : NodeKind n :=
  if i = drop then NodeKind.const false else
    match C.node i with
    | NodeKind.gate label l r =>
        NodeKind.gate label (mergeDuplicateVertex keep drop l)
          (mergeDuplicateVertex keep drop r)
    | node => node

lemma isDuplicateGate_node_eq {n : ℕ} {C : Circuit n} {keep drop : Fin n}
    (h : isDuplicateGate C keep drop) : C.node keep = C.node drop := by
  rcases h with ⟨_, h⟩
  cases hkeep : C.node keep <;> cases hdrop : C.node drop <;>
    simp [hkeep, hdrop] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

lemma isDuplicateGate_eval_eq {n : ℕ} {C : Circuit n} {keep drop : Fin n}
    (h : isDuplicateGate C keep drop) (σ : Fin n → Bool) :
    C.eval σ keep = C.eval σ drop := by
  rw [eval_eq, eval_eq, isDuplicateGate_node_eq h]

lemma mergeDuplicateNodeAt_edge_to_original {n : ℕ} {C : Circuit n}
    {keep drop u v : Fin n} (h : safelyMergeableDuplicate C keep drop)
    (huv : nodeEdgeTo (mergeDuplicateNodeAt C keep drop) u v) :
    nodeEdgeTo C.node u v := by
  by_cases hv : v = drop
  · subst v
    simp [mergeDuplicateNodeAt, nodeEdgeTo] at huv
  · cases hnode : C.node v with
    | var i => simp [mergeDuplicateNodeAt, nodeEdgeTo, hv, hnode] at huv
    | const b => simp [mergeDuplicateNodeAt, nodeEdgeTo, hv, hnode] at huv
    | gate label l r =>
        simp only [nodeEdgeTo, mergeDuplicateNodeAt, ite_eq_right hv, hnode] at huv
        simp only [nodeEdgeTo, hnode]
        rcases huv with hul | hur
        · by_cases hl : l = drop
          · have hu : u = keep := by
              simpa [mergeDuplicateVertex, hl] using hul
            subst u
            have hkedge := h.2.2 v (by simp [nodeEdgeTo, hnode, hl])
            simpa only [mergeDuplicateVertex, ite_eq_left hl, nodeEdgeTo, hnode] using hkedge
          · exact Or.inl (by simpa [mergeDuplicateVertex, hl] using hul)
        · by_cases hr : r = drop
          · have hu : u = keep := by
              simpa [mergeDuplicateVertex, hr] using hur
            subst u
            have hkedge := h.2.2 v (by simp [nodeEdgeTo, hnode, hr])
            simpa only [mergeDuplicateVertex, ite_eq_left hr, nodeEdgeTo, hnode] using hkedge
          · exact Or.inr (by simpa [mergeDuplicateVertex, hr] using hur)

lemma mergeDuplicateNodeAt_lift_edge {n : ℕ} {C : Circuit n}
    {keep drop u v : Fin n} (h : safelyMergeableDuplicate C keep drop)
    (huv : nodeEdgeTo C.node u v) :
    nodeEdgeTo (mergeDuplicateNodeAt C keep drop)
      (mergeDuplicateVertex keep drop u) (mergeDuplicateVertex keep drop v) := by
  have hkdrop : keep ≠ drop := h.1.1
  by_cases hv : v = drop
  · subst v
    have hnodes := isDuplicateGate_node_eq h.1
    cases hdrop : C.node drop with
    | var i => simp [nodeEdgeTo, hdrop] at huv
    | const b => simp [nodeEdgeTo, hdrop] at huv
    | gate label l r =>
        have hkeep : C.node keep = NodeKind.gate label l r := by
          rw [hnodes, hdrop]
        simp only [nodeEdgeTo, hdrop] at huv
        rcases huv with rfl | rfl <;>
          simp [nodeEdgeTo, mergeDuplicateNodeAt, mergeDuplicateVertex, hkdrop, hkeep]
  · cases hnode : C.node v with
    | var i => simp [nodeEdgeTo, hnode] at huv
    | const b => simp [nodeEdgeTo, hnode] at huv
    | gate label l r =>
        simp only [nodeEdgeTo, hnode] at huv
        rcases huv with rfl | rfl <;>
          simp [nodeEdgeTo, mergeDuplicateNodeAt, mergeDuplicateVertex, hv, hnode]

/-- Erase one safely mergeable structural duplicate and redirect its incident uses. -/
noncomputable def mergeDuplicateGatesAt {n : ℕ} (C : Circuit n) (keep drop : Fin n)
    (h : safelyMergeableDuplicate C keep drop) : Circuit n where
  node := mergeDuplicateNodeAt C keep drop
  output := C.output
  gates := C.gates.erase drop
  gates_are_gates := by
    intro g hg
    have hgates : g ∈ C.gates := Finset.mem_of_mem_erase hg
    have hgdrop : g ≠ drop := (Finset.mem_erase.mp hg).1
    have hgate := C.gates_are_gates g hgates
    cases hnode : C.node g with
    | var i => simp [isGate, hnode] at hgate
    | const b => simp [isGate, hnode] at hgate
    | gate label l r => simp [isGate, mergeDuplicateNodeAt, hgdrop, hnode]
  gates_complete := by
    intro g hg
    have hgdrop : g ≠ drop := by
      intro hgd
      subst g
      simp [isGate, mergeDuplicateNodeAt] at hg
    apply Finset.mem_erase.mpr
    refine ⟨hgdrop, C.gates_complete g ?_⟩
    cases hnode : C.node g with
    | var i => simp [isGate, mergeDuplicateNodeAt, hgdrop, hnode] at hg
    | const b => simp [isGate, mergeDuplicateNodeAt, hgdrop, hnode] at hg
    | gate label l r => simp [isGate, hnode]
  output_in_gates := by
    exact Finset.mem_erase.mpr ⟨h.2.1.symm, C.output_in_gates⟩
  acyclic := by
    intro g hcycle
    exact C.acyclic g (Relation.TransGen.mono
      (fun _ _ hedge => mergeDuplicateNodeAt_edge_to_original h hedge) _ _ hcycle)
  all_gates_reachable := by
    intro g hg
    have hgates : g ∈ C.gates := Finset.mem_of_mem_erase hg
    have hgdrop : g ≠ drop := (Finset.mem_erase.mp hg).1
    rcases C.all_gates_reachable g hgates with hgo | hpath
    · exact Or.inl hgo
    · have hlift := Relation.TransGen.lift (mergeDuplicateVertex keep drop)
          (fun _ _ hedge => mergeDuplicateNodeAt_lift_edge h hedge) _ _ hpath
      have hout : mergeDuplicateVertex keep drop C.output = C.output := by
        simp [mergeDuplicateVertex, h.2.1.symm]
      have hgfix : mergeDuplicateVertex keep drop g = g := by
        simp [mergeDuplicateVertex, hgdrop]
      change nodeAncestor (mergeDuplicateNodeAt C keep drop)
        (mergeDuplicateVertex keep drop g)
        (mergeDuplicateVertex keep drop C.output) at hlift
      rw [hgfix, hout] at hlift
      exact Or.inr hlift

lemma mergeDuplicateGatesAt_eval_eq {n : ℕ} (C : Circuit n) (keep drop : Fin n)
    (h : safelyMergeableDuplicate C keep drop) (σ : Fin n → Bool) :
    ∀ i, i ≠ drop → (mergeDuplicateGatesAt C keep drop h).eval σ i = C.eval σ i := by
  intro i
  apply WellFounded.induction (circuit_well_founded C) i
  intro g ih hgdrop
  rw [eval_eq]
  simp only [mergeDuplicateGatesAt, mergeDuplicateNodeAt, ite_eq_right hgdrop]
  rw [eval_eq]
  cases hnode : C.node g with
  | var j => rfl
  | const b => rfl
  | gate label l r =>
      simp only [GateLabel.eval]
      congr 1
      · have hedge : nodeEdgeTo C.node (mergeDuplicateVertex keep drop l) g := by
          by_cases hl : l = drop
          · simpa [mergeDuplicateVertex, hl] using h.2.2 g (by simp [nodeEdgeTo, hnode, hl])
          · simp [mergeDuplicateVertex, hl, nodeEdgeTo, hnode]
        have hreplace_ne : mergeDuplicateVertex keep drop l ≠ drop := by
          by_cases hl : l = drop
          · simpa [mergeDuplicateVertex, hl] using h.1.1
          · simp [mergeDuplicateVertex, hl]
        calc
          _ = C.eval σ (mergeDuplicateVertex keep drop l) :=
            ih (mergeDuplicateVertex keep drop l)
              (Relation.TransGen.single hedge) hreplace_ne
          _ = C.eval σ l := by
            by_cases hl : l = drop
            · subst l
              simpa [mergeDuplicateVertex] using isDuplicateGate_eval_eq h.1 σ
            · simp [mergeDuplicateVertex, hl]
      · have hedge : nodeEdgeTo C.node (mergeDuplicateVertex keep drop r) g := by
          by_cases hr : r = drop
          · simpa [mergeDuplicateVertex, hr] using h.2.2 g (by simp [nodeEdgeTo, hnode, hr])
          · simp [mergeDuplicateVertex, hr, nodeEdgeTo, hnode]
        have hreplace_ne : mergeDuplicateVertex keep drop r ≠ drop := by
          by_cases hr : r = drop
          · simpa [mergeDuplicateVertex, hr] using h.1.1
          · simp [mergeDuplicateVertex, hr]
        calc
          _ = C.eval σ (mergeDuplicateVertex keep drop r) :=
            ih (mergeDuplicateVertex keep drop r)
              (Relation.TransGen.single hedge) hreplace_ne
          _ = C.eval σ r := by
            by_cases hr : r = drop
            · subst r
              simpa [mergeDuplicateVertex] using isDuplicateGate_eval_eq h.1 σ
            · simp [mergeDuplicateVertex, hr]

/-- Step 3: merge one structurally duplicate gate when the surgery is edge-safe. -/
noncomputable def mergeDuplicateGates {n : ℕ} (C : Circuit n) : Circuit n :=
  if h : hasSafelyMergeableDuplicate C then
    mergeDuplicateGatesAt C (mergeDuplicateKeep C) (mergeDuplicateDrop C)
      (mergeDuplicateChoice_spec C h)
  else C

/-- Duplicate gate merging preserves the value at the output.  Equality fails in general at the
erased node, which becomes a constant. -/
lemma mergeDuplicateGates_eval_eq {n : ℕ} (C : Circuit n) (σ : Fin n → Bool) :
    (mergeDuplicateGates C).eval σ (mergeDuplicateGates C).output = C.eval σ C.output := by
  unfold mergeDuplicateGates
  split_ifs with h
  · apply mergeDuplicateGatesAt_eval_eq
    exact (mergeDuplicateChoice_spec C h).2.1.symm
  · rfl

/-- Duplicate gate merging preserves circuit function -/
lemma mergeDuplicateGates_preserves_function {n : ℕ} (C : Circuit n) :
    ∀ σ, (mergeDuplicateGates C).eval σ (mergeDuplicateGates C).output = C.eval σ C.output := by
  exact mergeDuplicateGates_eval_eq C

/-- Duplicate gate merging doesn't increase size -/
lemma mergeDuplicateGates_size {n : ℕ} (C : Circuit n) :
    (mergeDuplicateGates C).size ≤ C.size := by
  unfold mergeDuplicateGates
  split_ifs
  · unfold Circuit.size mergeDuplicateGatesAt
    exact Finset.card_le_card (Finset.erase_subset _ _)
  · exact le_rfl

/-- Full pruning: constant propagation, dead-gate elimination, redundant fan-in elimination and
one duplicate-gate merge, in that order. -/
noncomputable def fullPruneCircuit {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) : Circuit n :=
  let C1 := propagateConstants C h_non_const
  let C2 := eliminateDeadGates C1
  let C3 := eliminateRedundantFanin C2
  let C4 := mergeDuplicateGates C3
  C4

/-- Full pruning preserves circuit function -/
theorem fullPruneCircuit_preserves_function {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) :
    ∀ σ, (fullPruneCircuit C h_non_const).eval σ (fullPruneCircuit C h_non_const).output =
         C.eval σ C.output := by
  intro σ
  simp [fullPruneCircuit]
  rw [mergeDuplicateGates_preserves_function]
  rw [eliminateRedundantFanin_preserves_function]
  rw [eliminateDeadGates_preserves_function]
  rw [propagateConstants_preserves_function]

/-- Full pruning doesn't increase size -/
theorem fullPruneCircuit_size {n : ℕ} (C : Circuit n)
    (h_non_const : computesNonConstantFunction C) :
    (fullPruneCircuit C h_non_const).size ≤ C.size := by
  simp [fullPruneCircuit]
  calc (mergeDuplicateGates (eliminateRedundantFanin (eliminateDeadGates (propagateConstants C h_non_const)))).size
      ≤ (eliminateRedundantFanin (eliminateDeadGates (propagateConstants C h_non_const))).size :=
        mergeDuplicateGates_size _
    _ ≤ (eliminateDeadGates (propagateConstants C h_non_const)).size :=
        eliminateRedundantFanin_size _
    _ ≤ (propagateConstants C h_non_const).size :=
        eliminateDeadGates_size _
    _ ≤ C.size :=
        propagateConstants_size C h_non_const

/-- Every circuit has a functionally equivalent minimum-size representative. -/
theorem exists_pruned_circuit {n : ℕ} (C : Circuit n) :
    ∃ C' : Circuit n,
      isPruned C' ∧
      (∀ σ, C'.eval σ C'.output = C.eval σ C.output) ∧
      C'.size ≤ C.size := by
  let P : ℕ → Prop := fun k =>
    ∃ D : Circuit n, FunctionallyEquivalent D C ∧ D.size = k
  have hP : ∃ k, P k := by
    exact ⟨C.size, C, fun _ => rfl, rfl⟩
  have hmin_spec : P (Nat.find hP) := Nat.find_spec hP
  obtain ⟨C', hC'eq, hC'size⟩ := hmin_spec
  refine ⟨C', ?_, hC'eq, ?_⟩
  · intro D hDeq
    have hDC : FunctionallyEquivalent D C := by
      intro σ
      exact (hDeq σ).trans (hC'eq σ)
    have hDP : P D.size := ⟨D, hDC, rfl⟩
    have hleast : Nat.find hP ≤ D.size := Nat.find_min' hP hDP
    simpa [hC'size] using hleast
  · have hCP : P C.size := ⟨C, fun _ => rfl, rfl⟩
    have hleast : Nat.find hP ≤ C.size := Nat.find_min' hP hCP
    simpa [hC'size] using hleast

end CircuitPruning

/-- A realizable function has a pruned minimum-size circuit. -/
theorem minimal_circuit_is_pruned {n : ℕ} (f : (Fin n → Bool) → Bool)
    (C₀ : Circuit n) (hC₀ : ∀ σ, C₀.eval σ C₀.output = f σ) :
    ∃ C : Circuit n,
      isPruned C ∧
      (∀ σ, C.eval σ C.output = f σ) ∧
      (∀ C' : Circuit n, (∀ σ, C'.eval σ C'.output = f σ) → C.size ≤ C'.size) := by
  obtain ⟨C, hPruned, hEq, _⟩ := exists_pruned_circuit C₀
  refine ⟨C, hPruned, ?_, ?_⟩
  · intro σ
    exact (hEq σ).trans (hC₀ σ)
  · intro C' hC'
    apply hPruned C'
    intro σ
    calc
      C'.eval σ C'.output = f σ := hC' σ
      _ = C₀.eval σ C₀.output := (hC₀ σ).symm
      _ = C.eval σ C.output := (hEq σ).symm

/-- WLOG circuits are pruned: a property `P` that holds for all pruned (minimum-size) circuits and
transfers from a smaller functionally equivalent circuit to a larger one holds for all circuits. -/
theorem wlog_isPruned {P : ∀ {n : ℕ}, Circuit n → Prop}
    (h_monotone : ∀ {n} {C C' : Circuit n},
      (∀ σ, C'.eval σ C'.output = C.eval σ C.output) →
      C'.size ≤ C.size → P C' → P C)
    (h_pruned : ∀ {n} {C : Circuit n}, isPruned C → P C) :
    ∀ {n} (C : Circuit n), P C := by
  intro n C
  -- Pass to a pruned equivalent circuit.
  obtain ⟨C', hC'_pruned, hC'_eq, hC'_size⟩ := exists_pruned_circuit C
  have hPC' : P C' := h_pruned hC'_pruned
  exact h_monotone hC'_eq hC'_size hPC'

/-- A lower bound on the size of pruned circuits computing `f` is a lower bound on the size of
all circuits computing `f`. -/
theorem lower_bound_wlog_pruned {n : ℕ} (f : (Fin n → Bool) → Bool) (L : ℕ)
    (h : ∀ C : Circuit n, isPruned C → (∀ σ, C.eval σ C.output = f σ) → L ≤ C.size) :
    ∀ C : Circuit n, (∀ σ, C.eval σ C.output = f σ) → L ≤ C.size := by
  intro C hC_computes_f
  obtain ⟨C', hC'_pruned, hC'_eq, hC'_size⟩ := exists_pruned_circuit C
  have hC'_computes_f : ∀ σ, C'.eval σ C'.output = f σ := by
    intro σ
    rw [hC'_eq σ, hC_computes_f σ]
  have hL_le_C' : L ≤ C'.size := h C' hC'_pruned hC'_computes_f
  exact le_trans hL_le_C' hC'_size

lemma isGate_of_nodeKind {n : ℕ} {node : Fin n → NodeKind n} {g : Fin n}
    {label : GateLabel} {l r : Fin n}
    (h : node g = NodeKind.gate label l r) : isGate node g := by
  simp [isGate, h]

lemma exists_parent {n : ℕ} (C : Circuit n) {g : Fin n}
    (hg : isGate C.node g) :
    ∃ label l r, C.node g = NodeKind.gate label l r := by
  simp only [isGate] at hg
  cases hnode : C.node g with
  | var _ => simp [hnode] at hg
  | const _ => simp [hnode] at hg
  | gate label l r => exact ⟨label, l, r, rfl⟩

lemma restrict_preserves_gate {n : ℕ} (C : Circuit n) {g : Fin n} {ρ : Restriction n}
    {label : GateLabel} {l r : Fin n}
    (hnode : C.node g = NodeKind.gate label l r) :
    (restrictCircuit C ρ).node g = NodeKind.gate label l r := by
  simp [restrictCircuit, hnode]

lemma gate_of_restrict_gate
    {n} {C : Circuit n} {ρ : Restriction n}
    {g l r : Fin n} {label : GateLabel}
    (h : (restrictCircuit C ρ).node g = NodeKind.gate label l r) :
    C.node g = NodeKind.gate label l r := by
  -- the restriction only rewrites *variables* to constants
  -- so if we still see a `gate` after restriction,
  -- the original must already have been that very gate
  cases h0 : C.node g with
  | gate label' l' r' =>
      simpa [restrictCircuit, h0] using h
  | var j =>
      simp [restrictCircuit, h0] at h
      split at h <;> simp at h
  | const _ =>
      simp [restrictCircuit, h0] at h

/-- `restrictCircuit` acts nodewise by `restrictNode`. -/
@[simp] lemma restrictCircuit_node {n} (C : Circuit n) (ρ : Restriction n) (i : Fin n) :
  (restrictCircuit C ρ).node i = restrictNode (C.node i) ρ := rfl

lemma restrictCircuit_node_var {n : ℕ} (C : Circuit n) (ρ : Restriction n) (g : Fin n)
    (hnode : C.node g = NodeKind.var g) :
    (restrictCircuit C ρ).node g = NodeKind.var g ∨ ∃ b, (restrictCircuit C ρ).node g = NodeKind.const b := by
  cases hρ : ρ g with
  | none =>
    left
    simp only [restrictCircuit_node, restrictNode_var, hnode, hρ]
  | some b =>
    right
    use b
    simp only [restrictCircuit_node, restrictNode_var, hnode, hρ]

/-- Gate `g` is critical for witness set `W` inside free set `B` under `ρ`: `B` is the free set of
`ρ`, `W` is a witness set in `B`, and `g` supports every variable of `W` in the restricted circuit
while no ancestor of `g` does. -/
def isCriticalGate {n}
    (C : Circuit n)
    (B : Finset (Fin n)) (ρ : Restriction n) (T : TwoOrMore)
    (W : Finset (Fin n)) (g : Fin n) : Prop :=
  FreeSet ρ = B ∧
  WitnessSet B T W ∧
  isGate C.node g ∧
  (∀ i, i ∈ W → support (restrictCircuit C ρ) g i) ∧
  (∀ h, Circuit.Ancestor C h g → ¬ (∀ i, i ∈ W → support (restrictCircuit C ρ) h i))

/-- A gate `g` is *critical* for witness set `W` under restriction `ρ` with free set `B` when
`W` is a witness set in `B`, `g` supports all variables of `W` in the restricted circuit, and no
proper ancestor of `g` does (minimality).

This is the concept behind the counting argument: each block has critical gates for its witness
sets, and these gates are disjoint across different blocks. -/
structure Critical {n}
    (C : Circuit n) (B : Finset (Fin n)) (ρ : Restriction n)
    (T : TwoOrMore) (W : Finset (Fin n)) (g : Fin n) : Prop where
  free    : FreeSet ρ = B
  witness : WitnessSet B T W
  gate    : isGate C.node g
  supp    : ∀ i, i ∈ W → support (restrictCircuit C ρ) g i
  minimal : ∀ h,                 -- any ancestor gate of `g`
              Circuit.Ancestor C h g →
              ¬ (∀ i, i ∈ W → support (restrictCircuit C ρ) h i)

/-- For a witness set that has some critical gate, the smallest critical gate in the order
of `Fin n`. -/
noncomputable def canonCritical
    {n : ℕ} {C : Circuit n} {B : Finset (Fin n)}
    (ρ : Restriction n) (T : TwoOrMore) (W : Finset (Fin n))
    (h_ex : ∃ g, Critical C B ρ T W g) : Fin n := by
  -- The critical gates.
  let cand : Finset (Fin n) :=
    (Finset.univ.filter (fun g => Critical C B ρ T W g))
  have h_nonempty : cand.Nonempty := by
    rcases h_ex with ⟨g, hg⟩
    exact ⟨g, by simp [cand, hg]⟩
  -- Among the candidates take the Fin.min'
  exact Finset.min' cand h_nonempty

lemma canonCritical_is_critical
    {n} {C : Circuit n} {B} {ρ} {T} {W}
    (h : ∃ g, Critical C B ρ T W g) :
  Critical C B ρ T W (canonCritical ρ T W h) := by
  unfold canonCritical
  have : (canonCritical ρ T W h) ∈ Finset.univ.filter (fun g => Critical C B ρ T W g) := by
    apply Finset.min'_mem
  simp at this
  exact this

lemma ancestor_forbidden_of_all_ancestors_forbidden
    {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {W : Finset (Fin n)} {g h : Fin n}
    (hPath : Circuit.Ancestor C h g)
    (hNo : ∀ z, Circuit.Ancestor C z g →
                ¬ ∀ i ∈ W, support (restrictCircuit C ρ) z i) :
    ¬ ∀ i ∈ W, support (restrictCircuit C ρ) h i :=
  hNo h hPath

/-- A computation followed by a proof that
    `P y` holds and that no strictly smaller `z`
    satisfies `P`. -/
private structure MinResult {α : Type _} {r : α → α → Prop} (P : α → Prop) where
  val    : α
  prop   : P val
  minimal: ∀ z, r z val → ¬ P z

open Classical

/-- Given a well-founded relation `r` and `x` with `P x`, an element `y` satisfying `P` that is
*minimal* for `r` (no `z` with `r z y` satisfies `P`), by `WellFounded.fix`. -/
noncomputable def minimalAux
    {α : Type _} {r : α → α → Prop} {P : α → Prop}
    (wf : WellFounded r) :
    (x : α) → P x → {y // P y ∧ ∀ z, r z y → ¬ P z} :=
  WellFounded.fix wf (fun x rec hx =>
    if h : ∃ z, r z x ∧ P z then
      let z := Classical.choose h
      let rzx := (Classical.choose_spec h).1
      let hPz := (Classical.choose_spec h).2
      rec z rzx hPz
    else
      let hmin : ∀ z, r z x → ¬ P z := fun z rzx hPz => (h ⟨z, rzx, hPz⟩).elim
      ⟨x, And.intro hx hmin⟩
  )

/--
Given a well-founded relation `r` and the fact that `P` is inhabited,
pick a *minimal* witness for `P` with respect to `r`.
-/
lemma exists_minimal
    {α : Type _} {r : α → α → Prop} {P : α → Prop}
    (wf : WellFounded r) :
    (∃ x, P x) → ∃ y, P y ∧ ∀ z, r z y → ¬ P z :=
by
  rintro ⟨x₀, hx₀⟩
  rcases minimalAux wf x₀ hx₀ with ⟨y, ⟨hPy, hmin⟩⟩
  exact ⟨y, hPy, hmin⟩

open Classical Circuit

set_option maxHeartbeats 400000 in

/-- Every gate in a circuit is connected to its output. -/
lemma all_nodes_connected_to_output_in_pruned
  {n : ℕ} {C : Circuit n} (_hPruned : isPruned C) (g : Fin n) (hg : g ∈ C.gates) :
  g = C.output ∨ C.Ancestor g C.output := by
  exact C.all_gates_reachable g hg

/-- Extract the first edge from a `TransGen` path. -/
lemma TransGen.first {α} {r : α → α → Prop}
      {a b : α} (h : Relation.TransGen r a b) :
    ∃ c, r a c ∧ (c = b ∨ Relation.TransGen r c b) := by
  induction h with
  | single hab => exact ⟨_, hab, Or.inl rfl⟩
  | tail _ hbc ih =>
      obtain ⟨c, hac, htail⟩ := ih
      exact ⟨c, hac, htail.elim (fun heq => Or.inr (heq ▸ Relation.TransGen.single hbc))
                                (fun hcb => Or.inr (Relation.TransGen.tail hcb hbc))⟩

/-- Every non-output gate in a pruned circuit has at least one child. -/
lemma has_child_of_not_output {n : ℕ} {C : Circuit n}
    (hPruned : isPruned C) {v : Fin n} (hvGate : v ∈ C.gates)
    (hv : v ≠ C.output) :
    ∃ p, C.edgeTo v p := by
  have h_reach := all_nodes_connected_to_output_in_pruned hPruned v hvGate
  cases h_reach with
  | inl heq => exact (hv heq).elim
  | inr h_anc =>
    -- Extract the first edge from the path
    obtain ⟨p, hp_edge, _⟩ := TransGen.first h_anc
    exact ⟨p, hp_edge⟩


/-- `g` is a parent of `h` iff `edgeTo C g h`. -/
lemma mem_parent_iff_edgeTo {n : ℕ} {C : Circuit n} {g h : Fin n} :
    g ∈ parent C h ↔ C.edgeTo g h := by
  simp only [parent]
  cases hnode : C.node h with
  | var i =>
    simp [Circuit.edgeTo, hnode]
  | const b =>
    simp [Circuit.edgeTo, hnode]
  | gate _ l r =>
    simp [Circuit.edgeTo, hnode, List.mem_cons]

/-- First-input sensitivity, unpacked. -/
lemma sensitive_first {f : GateLabel} (h : inputSensitive f) (y : Bool) :
  ∃ x, f x y ≠ f (!x) y :=
  h.1 y

/-- Second-input sensitivity, unpacked. -/
lemma sensitive_second {f : GateLabel} (h : inputSensitive f) (x : Bool) :
  ∃ y, f x y ≠ f x (!y) :=
  h.2 x

/-- Two distinct Booleans are complements. -/
lemma bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp at h <;> simp

lemma bool_not_eq_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp at h <;> simp

/-- An input-sensitive gate changes its output when its left input is flipped. -/
lemma input_sensitive_contradicts_eq_output {f : GateLabel} (h : inputSensitive f) :
    ∀ x y : Bool, f x y = f (!x) y → False := by
  intro x y heq
  have h_sens := sensitive_first h y
  obtain ⟨x₀, h_diff⟩ := h_sens
  -- Direct 4-case analysis on x and x₀
  cases x₀ <;> cases x <;> simp at heq h_diff <;> (rw [heq] at h_diff; exact h_diff rfl)

lemma input_sensitive_contradicts_eq_output_right {f : GateLabel} (h : inputSensitive f) :
    ∀ x y : Bool, f x y = f x (!y) → False := by
  intro x y heq
  have h_sens := sensitive_second h x
  obtain ⟨y₀, h_diff⟩ := h_sens
  -- Direct 4-case analysis on y and y₀
  cases y₀ <;> cases y <;> simp at heq h_diff <;> (rw [heq] at h_diff; exact h_diff rfl)

/--
Turn a `TransGen` feed-path `g ↠ h` into an explicit list of vertices.
The list:
  • starts with `g`,
  • ends with `h`,
  • its length is *one more* than the number of edges (called `ℓ`).

We return both the edge–count `ℓ` and the concrete `List`.
-/
lemma exists_path_length
    {n : ℕ} {C : Circuit n} {g h : Fin n}
    (hpath : C.Ancestor g h) :
    ∃ ℓ : ℕ, ∃ L : List (Fin n),
      L.length = ℓ + 1 ∧
      L.head? = some g ∧
      L.getLast? = some h := by
  -- Induction on the `TransGen` path.
  induction' hpath with b hEdge b c hPath_gb hEdge_bc ih_gb
  · -- Base case: single edge g → b
    use 1, [g, b]
    simp only [List.length_cons]
    refine ⟨rfl, ?_, ?_⟩
    · rfl
    · simp only [List.getLast?]
      rfl
  · -- Inductive case: path g ↠ b, then edge b → c
    obtain ⟨ℓ, L, hlen, hhead, hlast⟩ := ih_gb
    use ℓ + 1, L ++ [c]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [hlen]
    · -- Head is still g
      have L_nonempty : L ≠ [] := by
        intro h_empty
        rw [h_empty] at hlen
        simp at hlen
      cases' L with x xs
      · exact (L_nonempty rfl).elim
      · simp only [List.head?_cons, List.cons_append]
        exact hhead
    · -- Last is c
      have aux : ∀ (K : List (Fin n)) (y : Fin n), (K ++ [y]).getLast? = some y := by
        intro K y
        induction' K with z zs ih
        · simp [List.getLast?]
        · simp only [List.cons_append, List.getLast?]
          cases' zs with w ws
          · simp
          · exact ih
      exact aux L c

/-- Among the feed paths from `g` to `h`, there is one of minimal length. -/
lemma exists_minimal_path_length {n : ℕ} {C : Circuit n} {g h : Fin n}
    (hpath : C.Ancestor g h) :
    ∃ ℓ : ℕ, (∃ path : List (Fin n), path.length = ℓ + 1 ∧ path.head? = some g ∧ path.getLast? = some h) ∧
      ∀ m : ℕ, (∃ path : List (Fin n), path.length = m + 1 ∧ path.head? = some g ∧ path.getLast? = some h) → ℓ ≤ m := by
  -- non-empty set of lengths
  have hex := exists_path_length hpath
  have h_ex : ∃ m, ∃ L : List (Fin n), L.length = m + 1 ∧ L.head? = some g ∧ L.getLast? = some h := by
    rcases hex with ⟨ℓ, L, hl, hh, hlast⟩
    exact ⟨ℓ, L, hl, hh, hlast⟩
  use Nat.find h_ex
  constructor
  · exact Nat.find_spec h_ex
  · intro m ⟨L, hL⟩
    apply Nat.find_le
    exact ⟨L, hL⟩
end Circuit
end PCP.BGHSV04.SingleIndex
