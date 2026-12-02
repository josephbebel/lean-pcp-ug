import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Basic

/-!
# The one-input-node-per-variable normal form

In the two-index model a variable label `i : Fin nVars` may be carried by several distinct
input-nodes.  It is a standard normal form (and a WLOG assumption in essentially every gate-counting
argument) that each label is carried by exactly *one* input-node; we package that as
`OneInputNodePerVar`.

Under that hypothesis every label `i` has a canonical node `varNode i`, which lets the graph-level
notions of `PCP.BGHSV04.Circuit.Basic` be transported to variable labels:

* `Circuit.OUT_var h i` — the gates fed directly by `x_i`;
* `inputDegree C h i` — the paper's `Degree(x_i)`;
* `Circuit.mem_IN_C_iff_Ancestor_varNode` / `..._IN_C0_...` — membership in `IN_C`/`IN_C0`
  reduces to reachability from `varNode i`.

Every circuit can be brought into this normal form: `normalizeCircuit C` adds one fresh input
node per label and turns each old input node into a projection gate reading the fresh node. It
computes the same function (`normalizeCircuit_preserves_function`) and satisfies
`OneInputNodePerVar` (`normalizeCircuit_oneInputNodePerVar`).
-/

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

/-- Paper WLOG: for every variable label `i`, there is exactly one input-node labeled `i`. -/
def OneInputNodePerVar (C : Circuit nNodes nVars) : Prop :=
  ∀ i : Fin nVars, ∃! x : Fin nNodes, C.node x = NodeKind.var i

namespace OneInputNodePerVar

variable {C : Circuit nNodes nVars} (h : OneInputNodePerVar C)

/-- The unique node labeled by variable `i`. -/
noncomputable def varNode (i : Fin nVars) : Fin nNodes :=
  Classical.choose (h i)

lemma varNode_spec (i : Fin nVars) :
    C.node (h.varNode i) = NodeKind.var i :=
  (Classical.choose_spec (h i)).1

lemma varNode_unique {i : Fin nVars} {x : Fin nNodes}
    (hx : C.node x = NodeKind.var i) :
    x = h.varNode i :=
  (Classical.choose_spec (h i)).2 x hx

lemma varNode_injective : Function.Injective h.varNode := by
  intro i j hij
  have hi : C.node (h.varNode i) = NodeKind.var i := h.varNode_spec i
  have hj : C.node (h.varNode j) = NodeKind.var j := h.varNode_spec j
  have hnodes : C.node (h.varNode i) = C.node (h.varNode j) := congrArg C.node hij
  have : NodeKind.var (nNodes := nNodes) i = NodeKind.var j := by
    calc
      NodeKind.var (nNodes := nNodes) i = C.node (h.varNode i) := hi.symm
      _ = C.node (h.varNode j) := hnodes
      _ = NodeKind.var j := hj
  cases this
  rfl

end OneInputNodePerVar

namespace Circuit

variable (C : Circuit nNodes nVars) (h : OneInputNodePerVar C)

/-- `OUT_C(x_i)` in the paper, defined via the unique var-node for label `i`. -/
noncomputable def OUT_var (i : Fin nVars) : Finset (Fin nNodes) :=
  C.OUT_C (OneInputNodePerVar.varNode (C := C) h i)

lemma mem_IN_C_iff_Ancestor_varNode {i : Fin nVars} {v : Fin nNodes} :
    i ∈ C.IN_C v ↔ C.Ancestor (OneInputNodePerVar.varNode (C := C) h i) v := by
  constructor
  · intro hi
    rcases (C.mem_IN_C_iff (i := i) (v := v)).1 hi with ⟨x, hx, hxv⟩
    have hx_eq : x = OneInputNodePerVar.varNode (C := C) h i :=
      OneInputNodePerVar.varNode_unique (C := C) h hx
    simpa [hx_eq] using hxv
  · intro hv
    refine (C.mem_IN_C_iff (i := i) (v := v)).2 ?_
    refine ⟨OneInputNodePerVar.varNode (C := C) h i, ?_, hv⟩
    exact OneInputNodePerVar.varNode_spec (C := C) h i

lemma mem_IN_C0_iff_reflAncestor_varNode {i : Fin nVars} {v : Fin nNodes} :
    i ∈ C.IN_C0 v ↔ Relation.ReflTransGen C.edgeTo (OneInputNodePerVar.varNode (C := C) h i) v := by
  constructor
  · intro hi
    rcases (C.mem_IN_C0_iff (i := i) (v := v)).1 hi with ⟨x, hx, hxv⟩
    have hx_eq : x = OneInputNodePerVar.varNode (C := C) h i :=
      OneInputNodePerVar.varNode_unique (C := C) h hx
    simpa [hx_eq] using hxv
  · intro hv
    refine (C.mem_IN_C0_iff (i := i) (v := v)).2 ?_
    refine ⟨OneInputNodePerVar.varNode (C := C) h i, ?_, hv⟩
    exact OneInputNodePerVar.varNode_spec (C := C) h i

end Circuit

/-- Degree of a variable label `i`: the number of gates fed directly by the (unique) input-node
carrying label `i`.  This is the paper's `Degree(x_i)`, and requires the `OneInputNodePerVar`
normal form to be well defined. -/
noncomputable def inputDegree (C : Circuit nNodes nVars) (h : OneInputNodePerVar C) (i : Fin nVars) : ℕ :=
  (Circuit.OUT_var (C := C) h i).card

lemma inputDegree_eq_outDegree_varNode (C : Circuit nNodes nVars) (h : OneInputNodePerVar C)
    (i : Fin nVars) :
    inputDegree (C := C) h i = C.outDegree (OneInputNodePerVar.varNode (C := C) h i) := by
  simp [inputDegree, Circuit.OUT_var, Circuit.outDegree]

namespace CircuitNormalization

variable {nNodes nVars : ℕ}

/-- The fresh canonical input node carrying a variable label. -/
def canonicalVarNode (i : Fin nVars) : Fin (nVars + nNodes) :=
  Fin.castAdd nNodes i

/-- The shifted copy of an old circuit node. -/
def shiftedOldNode (g : Fin nNodes) : Fin (nVars + nNodes) :=
  Fin.natAdd nVars g

/-- A unary projection used to replace an old occurrence of an input variable. -/
def projectionLabel : GateLabel := fun x _ => x

/-- Node map for the fresh-input normalization: the first `nVars` nodes are fresh input nodes, one
per label; an old input node labeled `i` becomes the projection gate on the fresh node for `i`,
and old constants and gates are copied with shifted indices. -/
def normalizeNode (C : Circuit nNodes nVars) :
    Fin (nVars + nNodes) → NodeKind (nVars + nNodes) nVars :=
  fun z => Fin.addCases
    (fun i => NodeKind.var i)
    (fun g =>
      match C.node g with
      | NodeKind.var i =>
          NodeKind.gate projectionLabel (canonicalVarNode i) (canonicalVarNode i)
      | NodeKind.const b => NodeKind.const b
      | NodeKind.gate label l r =>
          NodeKind.gate label (shiftedOldNode l) (shiftedOldNode r)) z

/-- The gate nodes of the normalized circuit: shifted copies of old gates and of old input nodes. -/
def normalizeGatePredicate (C : Circuit nNodes nVars)
    (z : Fin (nVars + nNodes)) : Prop :=
  ∃ g : Fin nNodes, z = shiftedOldNode g ∧
    (isGate C.node g ∨ isVarNode C g)

/-- The gate set of the normalized circuit, as a `Finset`. -/
noncomputable def normalizeGates (C : Circuit nNodes nVars) :
    Finset (Fin (nVars + nNodes)) :=
  Finset.univ.filter (normalizeGatePredicate C)

lemma normalizeNode_canonical (C : Circuit nNodes nVars) (i : Fin nVars) :
    normalizeNode C (canonicalVarNode i) = NodeKind.var i := by
  simp [normalizeNode, canonicalVarNode]

lemma normalizeNode_shifted_var (C : Circuit nNodes nVars) {g : Fin nNodes} {i : Fin nVars}
    (hnode : C.node g = NodeKind.var i) :
    normalizeNode C (shiftedOldNode g) =
      NodeKind.gate projectionLabel (canonicalVarNode i) (canonicalVarNode i) := by
  simp [normalizeNode, shiftedOldNode, hnode]

lemma normalizeNode_shifted_const (C : Circuit nNodes nVars) {g : Fin nNodes} {b : Bool}
    (hnode : C.node g = NodeKind.const b) :
    normalizeNode C (shiftedOldNode g) = NodeKind.const b := by
  simp [normalizeNode, shiftedOldNode, hnode]

lemma normalizeNode_shifted_gate (C : Circuit nNodes nVars) {g : Fin nNodes}
    {label : GateLabel} {l r : Fin nNodes}
    (hnode : C.node g = NodeKind.gate label l r) :
    normalizeNode C (shiftedOldNode g) =
      NodeKind.gate label (shiftedOldNode l) (shiftedOldNode r) := by
  simp [normalizeNode, shiftedOldNode, hnode]

lemma shiftedOldNode_injective :
    Function.Injective (shiftedOldNode (nVars := nVars) (nNodes := nNodes)) := by
  intro g h hEq
  apply Fin.ext
  simpa [shiftedOldNode] using congrArg Fin.val hEq

lemma canonicalVarNode_ne_shiftedOldNode (i : Fin nVars) (g : Fin nNodes) :
    canonicalVarNode (nVars := nVars) (nNodes := nNodes) i ≠ shiftedOldNode g := by
  intro h
  have hval := congrArg Fin.val h
  simp [canonicalVarNode, shiftedOldNode] at hval
  omega

lemma normalizeNode_isGate_iff (C : Circuit nNodes nVars)
    {z : Fin (nVars + nNodes)} :
    isGate (normalizeNode C) z ↔ normalizeGatePredicate C z := by
  refine Fin.addCases (fun i => ?_) (fun g => ?_) z
  · simp only [isGate]
    have hnorm : normalizeNode C (Fin.castAdd nNodes i) = NodeKind.var i := by
      exact normalizeNode_canonical C i
    rw [hnorm]
    simp only [normalizeGatePredicate]
    constructor
    · intro h
      exact h.elim
    · rintro ⟨x, hx, _⟩
      exact (canonicalVarNode_ne_shiftedOldNode i x hx).elim
  · cases hnode : C.node g with
    | var i =>
        simp only [isGate]
        have hnorm : normalizeNode C (Fin.natAdd nVars g) =
            NodeKind.gate projectionLabel (canonicalVarNode i) (canonicalVarNode i) := by
          simpa [shiftedOldNode] using normalizeNode_shifted_var C hnode
        rw [hnorm]
        simp [normalizeGatePredicate, shiftedOldNode, hnode, isVarNode]
    | const b =>
        simp only [isGate]
        have hnorm : normalizeNode C (Fin.natAdd nVars g) = NodeKind.const b := by
          simpa [shiftedOldNode] using normalizeNode_shifted_const C hnode
        rw [hnorm]
        simp [normalizeGatePredicate, shiftedOldNode, hnode, isVarNode]
        simp [hnode, isGate]
    | gate label l r =>
        simp only [isGate]
        have hnorm : normalizeNode C (Fin.natAdd nVars g) =
            NodeKind.gate label (shiftedOldNode l) (shiftedOldNode r) := by
          simpa [shiftedOldNode] using normalizeNode_shifted_gate C hnode
        rw [hnorm]
        simp [normalizeGatePredicate, shiftedOldNode, hnode, isVarNode]
        simp [hnode, isGate]

lemma mem_normalizeGates_iff (C : Circuit nNodes nVars)
    {z : Fin (nVars + nNodes)} :
    z ∈ normalizeGates C ↔ normalizeGatePredicate C z := by
  simp [normalizeGates]

lemma normalizeNoEdgeToCanonical (C : Circuit nNodes nVars)
    (u : Fin (nVars + nNodes)) (i : Fin nVars) :
    ¬nodeEdgeTo (normalizeNode C) u (canonicalVarNode i) := by
  have hnorm : normalizeNode C (canonicalVarNode i) = NodeKind.var i :=
    normalizeNode_canonical C i
  unfold nodeEdgeTo
  rw [hnorm]
  simp

lemma normalizeEdge_old_old_iff (C : Circuit nNodes nVars)
    (u v : Fin nNodes) :
    nodeEdgeTo (normalizeNode C) (shiftedOldNode u) (shiftedOldNode v) ↔
      nodeEdgeTo C.node u v := by
  cases hnode : C.node v with
  | var i =>
      have hnorm : normalizeNode C (shiftedOldNode v) =
          NodeKind.gate projectionLabel (canonicalVarNode i) (canonicalVarNode i) := by
        exact normalizeNode_shifted_var C hnode
      unfold nodeEdgeTo
      rw [hnorm]
      rw [hnode]
      simp only [or_self]
      constructor
      · intro hEq
        exact (canonicalVarNode_ne_shiftedOldNode i u) hEq.symm
      · intro h
        exact h.elim
  | const b =>
      have hnorm : normalizeNode C (shiftedOldNode v) = NodeKind.const b := by
        exact normalizeNode_shifted_const C hnode
      unfold nodeEdgeTo
      rw [hnorm]
      simp [hnode]
  | gate label l r =>
      have hnorm : normalizeNode C (shiftedOldNode v) =
          NodeKind.gate label (shiftedOldNode l) (shiftedOldNode r) := by
        exact normalizeNode_shifted_gate C hnode
      unfold nodeEdgeTo
      rw [hnorm]
      simp [hnode, shiftedOldNode]

lemma normalizeEdge_old_source (C : Circuit nNodes nVars) {u : Fin nNodes}
    {z : Fin (nVars + nNodes)}
    (h : nodeEdgeTo (normalizeNode C) (shiftedOldNode u) z) :
    ∃ v : Fin nNodes, z = shiftedOldNode v ∧ nodeEdgeTo C.node u v := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun v => ?_) z
  · intro h
    exact (normalizeNoEdgeToCanonical C (shiftedOldNode u) i h).elim
  · intro h
    refine ⟨v, rfl, ?_⟩
    exact (normalizeEdge_old_old_iff C u v).1 h

lemma normalizeNoPathToCanonical (C : Circuit nNodes nVars)
    {u : Fin (nVars + nNodes)} {i : Fin nVars}
    (h : Relation.TransGen (nodeEdgeTo (normalizeNode C)) u (canonicalVarNode i)) :
    False := by
  cases h with
  | single h_edge =>
      exact normalizeNoEdgeToCanonical C _ i h_edge
  | tail _ h_edge =>
      exact normalizeNoEdgeToCanonical C _ i h_edge

lemma normalizePath_old (C : Circuit nNodes nVars) {g : Fin nNodes}
    {z : Fin (nVars + nNodes)}
    (h : Relation.TransGen (nodeEdgeTo (normalizeNode C)) (shiftedOldNode g) z) :
    ∃ v : Fin nNodes, z = shiftedOldNode v ∧
      Relation.TransGen (nodeEdgeTo C.node) g v := by
  induction h with
  | single h_edge =>
      rcases normalizeEdge_old_source C h_edge with ⟨v, hz, hC⟩
      exact ⟨v, hz, Relation.TransGen.single hC⟩
  | tail h_path h_edge ih =>
      rcases ih with ⟨v, hv, hCv⟩
      have h_edge' := h_edge
      rw [hv] at h_edge'
      rcases normalizeEdge_old_source C h_edge' with ⟨w, hw, hC⟩
      exact ⟨w, hw, Relation.TransGen.tail hCv hC⟩

lemma normalizeAcyclic (C : Circuit nNodes nVars) :
    ∀ z, ¬Relation.TransGen (nodeEdgeTo (normalizeNode C)) z z := by
  intro z
  refine Fin.addCases (fun i => ?_) (fun g => ?_) z
  · intro h
    exact normalizeNoPathToCanonical C h
  · intro h
    rcases normalizePath_old C h with ⟨v, hz, hC⟩
    have hz' : shiftedOldNode (nVars := nVars) (nNodes := nNodes) g =
        shiftedOldNode (nVars := nVars) (nNodes := nNodes) v := by
      simpa [shiftedOldNode] using hz
    have hv : v = g := (shiftedOldNode_injective hz').symm
    subst v
    exact C.acyclic g hC

/-- The fresh-input normalization of `C`: a circuit on `nVars + nNodes` nodes with one input node
per variable label, computing the same function as `C`. -/
noncomputable def normalizeCircuit (C : Circuit nNodes nVars) :
    Circuit (nVars + nNodes) nVars where
  node := normalizeNode C
  output := shiftedOldNode C.output
  gates := normalizeGates C
  gates_are_gates := by
    intro z hz
    exact (normalizeNode_isGate_iff C).2 ((mem_normalizeGates_iff C).1 hz)
  gates_complete := by
    intro z hz
    apply (mem_normalizeGates_iff C).2
    exact (normalizeNode_isGate_iff C).1 hz
  output_in_gates := by
    apply (mem_normalizeGates_iff C).2
    refine ⟨C.output, rfl, Or.inl ?_⟩
    exact C.gates_are_gates C.output C.output_in_gates
  acyclic := normalizeAcyclic C

lemma normalizeCircuit_eval_shifted (C : Circuit nNodes nVars)
    (σ : Fin nVars → Bool) (g : Fin nNodes) :
    (normalizeCircuit C).eval σ (shiftedOldNode g) = C.eval σ g := by
  let P : Fin nNodes → Prop := fun v =>
    (normalizeCircuit C).eval σ (shiftedOldNode v) = C.eval σ v
  have hP : ∀ v, P v := by
    intro v
    refine (Circuit.circuit_well_founded (C := C)).induction (C := P) v ?_
    intro v ih
    change (normalizeCircuit C).eval σ (shiftedOldNode v) = C.eval σ v
    cases hnode : C.node v with
    | var i =>
        have hnorm : (normalizeCircuit C).node (shiftedOldNode v) =
            NodeKind.gate projectionLabel (canonicalVarNode i) (canonicalVarNode i) := by
          simpa [normalizeCircuit] using normalizeNode_shifted_var C hnode
        rw [Circuit.eval_gate (C := normalizeCircuit C) (σ := σ) hnorm]
        rw [Circuit.eval_var_general (C := normalizeCircuit C) (σ := σ)
          (normalizeNode_canonical C i)]
        rw [Circuit.eval_var_general (C := C) (σ := σ) hnode]
        rfl
    | const b =>
        have hnorm : (normalizeCircuit C).node (shiftedOldNode v) = NodeKind.const b := by
          simpa [normalizeCircuit] using normalizeNode_shifted_const C hnode
        rw [Circuit.eval_const (C := normalizeCircuit C) (σ := σ) hnorm]
        rw [Circuit.eval_const (C := C) (σ := σ) hnode]
    | gate label l r =>
        have hnorm : (normalizeCircuit C).node (shiftedOldNode v) =
            NodeKind.gate label (shiftedOldNode l) (shiftedOldNode r) := by
          simpa [normalizeCircuit] using normalizeNode_shifted_gate C hnode
        rw [Circuit.eval_gate (C := normalizeCircuit C) (σ := σ) hnorm]
        rw [Circuit.eval_gate (C := C) (σ := σ) hnode]
        congr 1
        · exact ih l (Relation.TransGen.single (by simp [Circuit.edgeTo, hnode]))
        · exact ih r (Relation.TransGen.single (by simp [Circuit.edgeTo, hnode]))
  exact hP g

/-- The normalized circuit computes the same function as `C`. -/
lemma normalizeCircuit_preserves_function (C : Circuit nNodes nVars)
    (σ : Fin nVars → Bool) :
    (normalizeCircuit C).eval σ (normalizeCircuit C).output = C.eval σ C.output := by
  simpa [normalizeCircuit] using normalizeCircuit_eval_shifted C σ C.output

/-- The normalized circuit carries each variable label on exactly one input node. -/
lemma normalizeCircuit_oneInputNodePerVar (C : Circuit nNodes nVars) :
    OneInputNodePerVar (normalizeCircuit C) := by
  intro i
  refine ⟨canonicalVarNode i, ?_, ?_⟩
  · exact normalizeNode_canonical C i
  · intro z hz
    revert hz
    refine Fin.addCases (fun j => ?_) (fun g => ?_) z
    · intro hEq
      have hji : j = i := by
        simpa [normalizeCircuit, normalizeNode, canonicalVarNode] using hEq
      exact hji ▸ rfl
    · intro hz
      cases hnode : C.node g with
      | var j =>
          have hnorm : normalizeNode C (shiftedOldNode g) =
              NodeKind.gate projectionLabel (canonicalVarNode j) (canonicalVarNode j) := by
            exact normalizeNode_shifted_var C hnode
          have : normalizeNode C (shiftedOldNode g) = NodeKind.var i := by
            change normalizeNode C (Fin.natAdd nVars g) = NodeKind.var i
            exact hz
          rw [hnorm] at this
          cases this
      | const b =>
          have hnorm : normalizeNode C (shiftedOldNode g) = NodeKind.const b := by
            exact normalizeNode_shifted_const C hnode
          have : normalizeNode C (shiftedOldNode g) = NodeKind.var i := by
            change normalizeNode C (Fin.natAdd nVars g) = NodeKind.var i
            exact hz
          rw [hnorm] at this
          cases this
      | gate label l r =>
          have hnorm : normalizeNode C (shiftedOldNode g) =
              NodeKind.gate label (shiftedOldNode l) (shiftedOldNode r) := by
            exact normalizeNode_shifted_gate C hnode
          have : normalizeNode C (shiftedOldNode g) = NodeKind.var i := by
            change normalizeNode C (Fin.natAdd nVars g) = NodeKind.var i
            exact hz
          rw [hnorm] at this
          cases this

end CircuitNormalization

end PCP.BGHSV04.TwoIndex
