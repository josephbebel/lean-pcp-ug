import Mathlib.Data.Bool.Basic
import Mathlib.Tactic
import Mathlib.Logic.Function.Basic

import PCP.BGHSV04.Circuit.Basic
import PCP.BGHSV04.Circuit.Substitution

/-!
# Circuit rewiring operations

General-purpose circuit surgery: each operation below rebuilds a circuit, and comes with the two
lemmas any such operation needs — that the function computed at the output is unchanged
(`*_eval_eq` / `*_preserves_function`) and how the size moves (`*_size`, `*_size_lt`).

- `rewireNode old new`: redirect every reference to gate-node `old` to a non-gate node `new`.
- `absorbNegation neg src`: absorb a negation gate into the gates it feeds by flipping the
  corresponding argument of their labels (`negateLeft` / `negateRight`) and rewiring the input.
- `bypassIdentityGate old src`: delete a gate that computes the identity of `src`
  (`computesIdentityOf`), splicing `src` directly into the gates it feeds.  Strictly
  size-decreasing.
- `bypassNegationGate ng src`: same for a gate that computes the negation of `src`
  (`computesNegationOf`).  Strictly size-decreasing.
-/

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

namespace Circuit

variable {C : Circuit nNodes nVars}

/-- Output is in filtered gates when `g ≠ output`. -/
lemma output_mem_gates_filter {g : Fin nNodes}
    (hg_ne_output : g ≠ C.output) : C.output ∈ C.gates.filter (· ≠ g) := by
  rw [Finset.mem_filter]
  exact ⟨C.output_in_gates, hg_ne_output.symm⟩

end Circuit

/-! ### Identity / Negation meta-properties -/

/-- A gate `g` computes the identity of node `x` if they always evaluate to the same value. -/
def computesIdentityOf (C : Circuit nNodes nVars) (g x : Fin nNodes) : Prop :=
  ∀ σ : Fin nVars → Bool, C.eval σ g = C.eval σ x

/-- A gate `g` computes the negation of node `x` if `g = ¬x` pointwise. -/
def computesNegationOf (C : Circuit nNodes nVars) (g x : Fin nNodes) : Prop :=
  ∀ σ : Fin nVars → Bool, C.eval σ g = !(C.eval σ x)

/-- Negate the left input of a gate label: `f (l,r)` becomes `f (!l, r)`. -/
def negateLeft (f : GateLabel) : GateLabel := fun l r => f (!l) r

/-- Negate the right input of a gate label: `f (l,r)` becomes `f (l, !r)`. -/
def negateRight (f : GateLabel) : GateLabel := fun l r => f l (!r)

namespace Circuit

variable (C : Circuit nNodes nVars)

/-- Rewire a circuit: replace all references to node `old` with references to node `new`.

This is used to eliminate identity/negation gates in the regime where `new` is not a gate,
so we can safely remove `old` from the `gates` finset by turning `old` into a copy of `new`.
-/
noncomputable def rewireNode (old new : Fin nNodes)
    (h_old_ne_output : old ≠ C.output)
    (h_new_not_gate : ¬isGate C.node new)
    (h_no_cycle : ¬C.Ancestor old new) : Circuit nNodes nVars :=
  let newNode := fun i =>
    match C.node i with
    | NodeKind.var j => NodeKind.var j
    | NodeKind.const b => NodeKind.const b
    | NodeKind.gate label l r =>
      if i = old then
        C.node new
      else
        let l' := if l = old then new else l
        let r' := if r = old then new else r
        NodeKind.gate label l' r'
  {
    node := newNode
    output := C.output
    gates := C.gates.filter (· ≠ old)
    gates_are_gates := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      have ⟨hg_in, hg_ne⟩ := hg
      have h_orig := C.gates_are_gates g hg_in
      unfold isGate at h_orig ⊢
      cases h_node : C.node g with
      | var _ => simp [h_node] at h_orig
      | const _ => simp [h_node] at h_orig
      | gate label l r =>
        simp [newNode, h_node, hg_ne]
    gates_complete := by
      intro g hg
      simp only [Finset.mem_filter]
      by_cases hg_eq : g = old
      · exfalso
        have hg0 : isGate newNode old := by
          simpa [hg_eq] using hg
        cases h_old_node : C.node old with
        | var _ =>
          -- newNode old is a variable
          simp [isGate, newNode, h_old_node] at hg0
        | const _ =>
          simp [isGate, newNode, h_old_node] at hg0
        | gate _ _ _ =>
          have hg_new : isGate C.node new := by
            simpa [isGate, newNode, h_old_node] using hg0
          exact h_new_not_gate hg_new
      · cases h_node : C.node g with
        | var _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | const _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | gate label l r =>
          unfold isGate at hg
          simp [newNode, h_node, hg_eq] at hg
          exact ⟨C.gates_complete g (by simp [isGate, h_node]), hg_eq⟩
    output_in_gates := by
      exact Circuit.output_mem_gates_filter (C := C) (g := old) h_old_ne_output
    acyclic := by
      -- `old` is not a gate in the new node-function.
      have h_target_not_gate : ¬isGate newNode old := by
        unfold newNode isGate
        cases h_old : C.node old with
        | var _ => simp [h_old]
        | const _ => simp [h_old]
        | gate _ _ _ =>
          simpa [h_old, isGate] using h_new_not_gate
      -- Apply the generic substitution acyclicity lemma.
      apply CircuitSubstitution.substitution_acyclic_impl
        (C := C) (target := old) (replacement := new) newNode h_new_not_gate ?_ ?_ h_target_not_gate
      · -- `newNode new = C.node new`.
        unfold newNode
        by_cases hno : new = old
        · -- If `new = old`, this is definitional.
          cases h_old_node : C.node old <;> simp [hno, h_old_node]
        · -- If `new ≠ old`, show the inputs of `new` are not `old` (else `old → new`).
          cases h_new_node : C.node new <;> simp [hno]
          rename_i label l r
          have h_l_ne : l ≠ old := by
            intro heq
            apply h_no_cycle
            subst heq
            apply Relation.TransGen.single
            simp [Circuit.edgeTo, h_new_node]
          have h_r_ne : r ≠ old := by
            intro heq
            apply h_no_cycle
            subst heq
            apply Relation.TransGen.single
            simp [Circuit.edgeTo, h_new_node]
          simp [h_l_ne, h_r_ne]
      · -- Edge transfer condition for the new node-function.
        intro u v h_v_ne_old h_edge
        unfold nodeEdgeTo at h_edge
        unfold newNode at h_edge
        cases h_v : C.node v <;> simp [h_v] at h_edge
        rename_i label l r
        simp [h_v_ne_old] at h_edge
        rcases h_edge with h | h
        · split_ifs at h with hl
          · subst h
            right
            exact ⟨rfl, by simp [Circuit.edgeTo, h_v, hl]⟩
          · subst h
            left
            simp [Circuit.edgeTo, h_v]
        · split_ifs at h with hr
          · subst h
            right
            exact ⟨rfl, by simp [Circuit.edgeTo, h_v, hr]⟩
          · subst h
            left
            simp [Circuit.edgeTo, h_v]
  }

/-- Rewiring leaves the output node alone. -/
@[simp] lemma rewireNode_output (old new : Fin nNodes)
    (h_old_ne_output : old ≠ C.output) (h_new_not_gate : ¬isGate C.node new)
    (h_no_cycle : ¬Circuit.Ancestor C old new) :
    (rewireNode C old new h_old_ne_output h_new_not_gate h_no_cycle).output = C.output := rfl

/-- Helper: if `v ≠ old` and `old` is not an ancestor of `v`, then rewiring `old → new` does not
affect `v`'s evaluation. -/
lemma rewireNode_eval_unchanged {old new : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_new_not_gate : ¬isGate C.node new)
    (h_no_cycle : ¬C.Ancestor old new)
    (σ : Fin nVars → Bool) :
    ∀ v, v ≠ old → ¬C.Ancestor old v →
      (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).eval σ v = C.eval σ v := by
  refine CircuitSubstitution.substitution_eval_consistent (C := C)
    (C' := rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle) (target := old) ?_ σ
  intro v h_ne h_not_edge
  cases h_node : C.node v with
  | var j =>
    simp [rewireNode, h_node]
  | const b =>
    simp [rewireNode, h_node]
  | gate label l r =>
    simp [rewireNode, h_node, h_ne]
    simp [Circuit.edgeTo, h_node] at h_not_edge
    have h_l_ne_old : l ≠ old := by
      intro h_eq; exact h_not_edge.1 h_eq.symm
    have h_r_ne_old : r ≠ old := by
      intro h_eq; exact h_not_edge.2 h_eq.symm
    simp [h_l_ne_old, h_r_ne_old]

/-- Rewiring preserves evaluation when `old` computes the identity of `new`. -/
lemma rewireNode_eval_eq {old new : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_new_not_gate : ¬isGate C.node new)
    (h_no_cycle : ¬C.Ancestor old new)
    (h_ident : computesIdentityOf (nNodes := nNodes) (nVars := nVars) C old new)
    (h_ne : old ≠ new) (σ : Fin nVars → Bool) :
    ∀ i, (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).eval σ i = C.eval σ i := by
  have h_old_eq_new : C.eval σ old = C.eval σ new := h_ident σ
  have h_wf := Circuit.circuit_well_founded (C := C)
  intro i
  apply WellFounded.induction h_wf i
  intro i ih
  cases h_node : C.node i with
  | var j =>
    have h_node' :
        (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).node i = NodeKind.var j := by
      simp [rewireNode, h_node]
    rw [Circuit.eval_var_general (C := C) (σ := σ) h_node]
    rw [Circuit.eval_var_general (C := rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle) (σ := σ) h_node']
  | const b =>
    have h_node' :
        (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).node i = NodeKind.const b := by
      simp [rewireNode, h_node]
    rw [Circuit.eval_const (C := C) (σ := σ) h_node]
    rw [Circuit.eval_const (C := rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle) (σ := σ) h_node']
  | gate label l r =>
    rw [Circuit.eval_gate (C := C) (σ := σ) h_node]
    by_cases hi : i = old
    · have h_node_old : C.node old = NodeKind.gate label l r := by simpa [hi] using h_node
      -- Rewrite the goal to talk about `old` explicitly (avoid `subst` eliminating `old`).
      rw [hi]
      have h_rhs : label.eval (C.eval σ l) (C.eval σ r) = C.eval σ old := by
        rw [Circuit.eval_gate (C := C) (σ := σ) h_node_old]
      rw [h_rhs]
      rw [h_old_eq_new]
      cases h_new_node : C.node new with
      | var j =>
        have h_node' :
            (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).node old = NodeKind.var j := by
          simp [rewireNode, h_node_old, h_new_node]
        rw [Circuit.eval_var_general (C := rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle) (σ := σ) h_node']
        rw [Circuit.eval_var_general (C := C) (σ := σ) h_new_node]
      | const b =>
        have h_node' :
            (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).node old = NodeKind.const b := by
          simp [rewireNode, h_node_old, h_new_node]
        rw [Circuit.eval_const (C := rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle) (σ := σ) h_node']
        rw [Circuit.eval_const (C := C) (σ := σ) h_new_node]
      | gate label' l' r' =>
        exfalso
        have : isGate C.node new := by simp [isGate, h_new_node]
        exact h_new_not_gate this
    · have h_node' :
          (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).node i =
            NodeKind.gate label (if l = old then new else l) (if r = old then new else r) := by
        simp [rewireNode, h_node, hi]
      rw [Circuit.eval_gate (C := rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle) (σ := σ) h_node']
      have h_l_edge : C.edgeTo l i := by simp [Circuit.edgeTo, h_node]
      have h_r_edge : C.edgeTo r i := by simp [Circuit.edgeTo, h_node]
      have h_l_anc : C.Ancestor l i := Relation.TransGen.single h_l_edge
      have h_r_anc : C.Ancestor r i := Relation.TransGen.single h_r_edge
      have ih_l := ih l h_l_anc
      have ih_r := ih r h_r_anc
      congr 1
      · by_cases hl : l = old
        · simp [hl]
          rw [rewireNode_eval_unchanged (C := C) (old := old) (new := new) h_old_ne_output h_new_not_gate h_no_cycle σ new h_ne.symm h_no_cycle]
          exact h_old_eq_new.symm
        · simp [hl]
          exact ih_l
      · by_cases hr : r = old
        · simp [hr]
          rw [rewireNode_eval_unchanged (C := C) (old := old) (new := new) h_old_ne_output h_new_not_gate h_no_cycle σ new h_ne.symm h_no_cycle]
          exact h_old_eq_new.symm
        · simp [hr]
          exact ih_r

/-- Rewiring preserves the circuit function when `old` computes the identity of `new`. -/
lemma rewireNode_preserves_function {old new : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_new_not_gate : ¬isGate C.node new)
    (h_ident : computesIdentityOf (nNodes := nNodes) (nVars := nVars) C old new)
    (h_no_cycle : ¬C.Ancestor old new)
    (h_ne : old ≠ new) :
    ∀ σ,
      (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).eval σ
          (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).output =
        C.eval σ C.output := by
  intro σ
  simpa using (rewireNode_eval_eq (C := C) (old := old) (new := new)
    h_old_ne_output h_new_not_gate h_no_cycle h_ident h_ne σ C.output)

/-- Rewiring removes exactly one gate (the `old` node). -/
lemma rewireNode_size {old new : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_new_not_gate : ¬isGate C.node new)
    (h_no_cycle : ¬C.Ancestor old new)
    (h_old_gate : old ∈ C.gates) :
    (rewireNode (C := C) old new h_old_ne_output h_new_not_gate h_no_cycle).size = C.size - 1 := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size rewireNode
  simp
  have h_filter : (C.gates.filter (· ≠ old)).card = C.gates.card - 1 := by
    rw [Finset.filter_ne']
    exact Finset.card_erase_of_mem h_old_gate
  simp [h_filter]

/-! ### Negation absorption -/

/-- Absorb a negation gate `neg` that computes the negation of `src`. -/
noncomputable def absorbNegation (neg src : Fin nNodes)
    (h_neg_ne_output : neg ≠ C.output)
    (h_src_not_gate : ¬isGate C.node src)
    (h_no_cycle : ¬C.Ancestor neg src) : Circuit nNodes nVars :=
  let newNode := fun i =>
    match C.node i with
    | NodeKind.var j => NodeKind.var j
    | NodeKind.const b => NodeKind.const b
    | NodeKind.gate label l r =>
      if i = neg then
        C.node src
      else
        let label' :=
          if l = neg ∧ r = neg then negateRight (negateLeft label)
          else if l = neg then negateLeft label
          else if r = neg then negateRight label
          else label
        let l' := if l = neg then src else l
        let r' := if r = neg then src else r
        NodeKind.gate label' l' r'
  {
    node := newNode
    output := C.output
    gates := C.gates.filter (· ≠ neg)
    gates_are_gates := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      have ⟨hg_in, hg_ne⟩ := hg
      have h_orig := C.gates_are_gates g hg_in
      unfold isGate at h_orig ⊢
      cases h_node : C.node g with
      | var _ => simp [h_node] at h_orig
      | const _ => simp [h_node] at h_orig
      | gate label l r =>
        simp [newNode, h_node, hg_ne]
    gates_complete := by
      intro g hg
      simp only [Finset.mem_filter]
      by_cases hg_eq : g = neg
      · exfalso
        have hg0 : isGate newNode neg := by
          simpa [hg_eq] using hg
        cases h_g_node : C.node neg with
        | var _ =>
          -- newNode neg is a variable, so `isGate` is false
          simp [isGate, newNode, h_g_node] at hg0
        | const _ =>
          simp [isGate, newNode, h_g_node] at hg0
        | gate _ _ _ =>
          have hg_src : isGate C.node src := by
            simpa [isGate, newNode, h_g_node] using hg0
          exact h_src_not_gate hg_src
      · cases h_node : C.node g with
        | var _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | const _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | gate label l r =>
          unfold isGate at hg
          simp [newNode, h_node, hg_eq] at hg
          exact ⟨C.gates_complete g (by simp [isGate, h_node]), hg_eq⟩
    output_in_gates := by
      exact (Circuit.output_mem_gates_filter (C := C) (g := neg) h_neg_ne_output)
    acyclic := by
      have h_target_not_gate : ¬isGate newNode neg := by
        unfold newNode isGate
        cases h_neg : C.node neg with
        | var _ => simp [h_neg]
        | const _ => simp [h_neg]
        | gate _ _ _ =>
          simpa [h_neg, isGate] using h_src_not_gate
      apply CircuitSubstitution.substitution_acyclic_impl
        (C := C) (target := neg) (replacement := src) newNode h_src_not_gate ?_ ?_ h_target_not_gate
      · -- `newNode src = C.node src`.
        unfold newNode
        by_cases hsn : src = neg
        · subst hsn
          cases hnode : C.node src <;> simp
        · cases hnode : C.node src <;> simp [hsn]
          rename_i label l r
          have h_l_ne : l ≠ neg := by
            intro heq
            apply h_no_cycle
            subst heq
            apply Relation.TransGen.single
            simp [Circuit.edgeTo, hnode]
          have h_r_ne : r ≠ neg := by
            intro heq
            apply h_no_cycle
            subst heq
            apply Relation.TransGen.single
            simp [Circuit.edgeTo, hnode]
          simp [h_l_ne, h_r_ne]
      · -- Edge transfer.
        intro u v h_v_ne_neg h_edge
        unfold nodeEdgeTo at h_edge
        unfold newNode at h_edge
        cases h_v : C.node v <;> simp [h_v] at h_edge
        rename_i label l r
        simp [h_v_ne_neg] at h_edge
        rcases h_edge with h | h
        · split_ifs at h with hl
          · subst h
            right
            exact ⟨rfl, by simp [Circuit.edgeTo, h_v, hl]⟩
          · subst h
            left
            simp [Circuit.edgeTo, h_v]
        · split_ifs at h with hr
          · subst h
            right
            exact ⟨rfl, by simp [Circuit.edgeTo, h_v, hr]⟩
          · subst h
            left
            simp [Circuit.edgeTo, h_v]
  }

/-- Absorbing a negation leaves the output node alone. -/
@[simp] lemma absorbNegation_output (neg src : Fin nNodes)
    (h_neg_ne_output : neg ≠ C.output) (h_src_not_gate : ¬isGate C.node src)
    (h_no_cycle : ¬Circuit.Ancestor C neg src) :
    (absorbNegation C neg src h_neg_ne_output h_src_not_gate h_no_cycle).output = C.output := rfl

lemma absorbNegation_eval_unchanged {neg src : Fin nNodes}
    (h_neg_ne_output : neg ≠ C.output)
    (h_src_not_gate : ¬isGate C.node src)
    (h_no_cycle : ¬C.Ancestor neg src)
    (σ : Fin nVars → Bool) :
    ∀ v, v ≠ neg → ¬C.Ancestor neg v →
      (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ v = C.eval σ v := by
  refine CircuitSubstitution.substitution_eval_consistent (C := C)
    (C' := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (target := neg) ?_ σ
  intro v h_ne h_not_edge
  cases h_node : C.node v with
  | var j =>
    simp [absorbNegation, h_node]
  | const b =>
    simp [absorbNegation, h_node]
  | gate label l r =>
    simp [absorbNegation, h_node, h_ne]
    simp [Circuit.edgeTo, h_node] at h_not_edge
    have h_l_ne : l ≠ neg := by
      intro h_eq; exact h_not_edge.1 h_eq.symm
    have h_r_ne : r ≠ neg := by
      intro h_eq; exact h_not_edge.2 h_eq.symm
    simp [h_l_ne, h_r_ne]

lemma absorbNegation_eval_eq {neg src : Fin nNodes}
    (h_neg_ne_output : neg ≠ C.output)
    (h_src_not_gate : ¬isGate C.node src)
    (h_no_cycle : ¬C.Ancestor neg src)
    (h_negation : computesNegationOf (nNodes := nNodes) (nVars := nVars) C neg src)
    (h_ne : neg ≠ src) (σ : Fin nVars → Bool) :
    ∀ i, i ≠ neg →
      (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ i = C.eval σ i := by
  have h_wf := Circuit.circuit_well_founded (C := C)
  have h_neg_eq_not_src : C.eval σ neg = !(C.eval σ src) := h_negation σ
  intro i h_i_ne_neg
  -- Well-founded induction with the extra side-condition `w ≠ neg`.
  refine WellFounded.induction h_wf i (C := fun w =>
      w ≠ neg →
        (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ w = C.eval σ w) ?_ h_i_ne_neg
  intro w ih h_w_ne_neg
  cases h_node : C.node w with
  | var j =>
    have h_node' :
        (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).node w = NodeKind.var j := by
      simp [absorbNegation, h_node]
    rw [Circuit.eval_var_general (C := C) (σ := σ) h_node]
    rw [Circuit.eval_var_general (C := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (σ := σ) h_node']
  | const b =>
    have h_node' :
        (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).node w = NodeKind.const b := by
      simp [absorbNegation, h_node]
    rw [Circuit.eval_const (C := C) (σ := σ) h_node]
    rw [Circuit.eval_const (C := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (σ := σ) h_node']
  | gate label l r =>
    rw [Circuit.eval_gate (C := C) (σ := σ) h_node]
    have h_l_edge : C.edgeTo l w := by simp [Circuit.edgeTo, h_node]
    have h_r_edge : C.edgeTo r w := by simp [Circuit.edgeTo, h_node]
    have h_l_anc : C.Ancestor l w := Relation.TransGen.single h_l_edge
    have h_r_anc : C.Ancestor r w := Relation.TransGen.single h_r_edge
    -- Case split on whether the inputs are `neg`.
    by_cases h_l_neg : l = neg
    · by_cases h_r_neg : r = neg
      · -- Both inputs are `neg`.
        have h_node' :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).node w =
              NodeKind.gate (negateRight (negateLeft label)) src src := by
          simp [absorbNegation, h_node, h_w_ne_neg, h_l_neg, h_r_neg]
        rw [Circuit.eval_gate (C := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (σ := σ) h_node']
        -- `src` evaluation is unchanged (by `h_no_cycle`).
        have h_src_ne_neg : src ≠ neg := h_ne.symm
        have h_src_eval :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ src = C.eval σ src :=
          absorbNegation_eval_unchanged (C := C) (neg := neg) (src := src)
            h_neg_ne_output h_src_not_gate h_no_cycle σ src h_src_ne_neg h_no_cycle
        simp [GateLabel.eval, negateRight, negateLeft, h_src_eval, h_l_neg, h_r_neg, h_neg_eq_not_src]
      · -- Only left input is `neg`.
        have h_node' :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).node w =
              NodeKind.gate (negateLeft label) src r := by
          simp [absorbNegation, h_node, h_w_ne_neg, h_l_neg, h_r_neg]
        rw [Circuit.eval_gate (C := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (σ := σ) h_node']
        have h_src_ne_neg : src ≠ neg := h_ne.symm
        have h_src_eval :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ src = C.eval σ src :=
          absorbNegation_eval_unchanged (C := C) (neg := neg) (src := src)
            h_neg_ne_output h_src_not_gate h_no_cycle σ src h_src_ne_neg h_no_cycle
        have ih_r := ih r h_r_anc h_r_neg
        simp [GateLabel.eval, negateLeft, h_src_eval, ih_r, h_l_neg, h_neg_eq_not_src]
    · by_cases h_r_neg : r = neg
      · -- Only right input is `neg`.
        have h_node' :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).node w =
              NodeKind.gate (negateRight label) l src := by
          simp [absorbNegation, h_node, h_w_ne_neg, h_l_neg, h_r_neg]
        rw [Circuit.eval_gate (C := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (σ := σ) h_node']
        have h_src_ne_neg : src ≠ neg := h_ne.symm
        have h_src_eval :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ src = C.eval σ src :=
          absorbNegation_eval_unchanged (C := C) (neg := neg) (src := src)
            h_neg_ne_output h_src_not_gate h_no_cycle σ src h_src_ne_neg h_no_cycle
        have ih_l := ih l h_l_anc h_l_neg
        simp [GateLabel.eval, negateRight, h_src_eval, ih_l, h_r_neg, h_neg_eq_not_src]
      · -- Neither input is `neg`.
        have h_node' :
            (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).node w =
              NodeKind.gate label l r := by
          simp [absorbNegation, h_node, h_w_ne_neg, h_l_neg, h_r_neg]
        rw [Circuit.eval_gate (C := absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle) (σ := σ) h_node']
        have ih_l := ih l h_l_anc h_l_neg
        have ih_r := ih r h_r_anc h_r_neg
        rw [ih_l, ih_r]

lemma absorbNegation_preserves_function {neg src : Fin nNodes}
    (h_neg_ne_output : neg ≠ C.output)
    (h_src_not_gate : ¬isGate C.node src)
    (h_negation : computesNegationOf (nNodes := nNodes) (nVars := nVars) C neg src)
    (h_no_cycle : ¬C.Ancestor neg src)
    (h_ne : neg ≠ src) :
    ∀ σ,
      (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).eval σ
          (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).output =
        C.eval σ C.output := by
  intro σ
  have h_out_ne : C.output ≠ neg := by
    exact Ne.symm h_neg_ne_output
  simpa using (absorbNegation_eval_eq (C := C) (neg := neg) (src := src)
    h_neg_ne_output h_src_not_gate h_no_cycle h_negation h_ne σ C.output h_out_ne)

lemma absorbNegation_size {neg src : Fin nNodes}
    (h_neg_ne_output : neg ≠ C.output)
    (h_src_not_gate : ¬isGate C.node src)
    (h_no_cycle : ¬C.Ancestor neg src)
    (h_neg_gate : neg ∈ C.gates) :
    (absorbNegation (C := C) neg src h_neg_ne_output h_src_not_gate h_no_cycle).size = C.size - 1 := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size absorbNegation
  simp
  have h_filter : (C.gates.filter (· ≠ neg)).card = C.gates.card - 1 := by
    rw [Finset.filter_ne']
    exact Finset.card_erase_of_mem h_neg_gate
  simp [h_filter]

/-! ### Bypass elimination (allowing gate `src`) -/

/-- Bypass an identity gate `old` by rewiring all references `old ↦ src` and removing `old` from
`gates` (turning `old` into a constant node so `gates_complete` remains valid).

This variant does **not** require `src` to be a non-gate; it only needs a *path* `src →* old`, so
that acyclicity is preserved when we add new direct edges `src → v` in place of `old → v`: each such
new edge lifts to the path `src →* old → v` already present in `C`.

A path, rather than a single edge `src → old`, is needed for cascades of gate eliminations: when a
cascade `x → g₁ → u₁ → g₂` is blocked, `g₂`'s simplification witness is not a direct input of
`g₂` but a node further up (`u₁` collapses, so `g₂` follows some `w'` with `w' →* g₂`).
-/
noncomputable def bypassIdentityGate (old src : Fin nNodes)
    (h_old_ne_output : old ≠ C.output)
    (h_src_anc_old : Circuit.Ancestor C src old) : Circuit nNodes nVars :=
  let newNode := fun i =>
    match C.node i with
    | NodeKind.var j => NodeKind.var j
    | NodeKind.const b => NodeKind.const b
    | NodeKind.gate label l r =>
      if i = old then
        NodeKind.const false
      else
        let l' := if l = old then src else l
        let r' := if r = old then src else r
        NodeKind.gate label l' r'
  {
    node := newNode
    output := C.output
    gates := C.gates.filter (· ≠ old)
    gates_are_gates := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨hg_in, hg_ne⟩ := hg
      have h_orig := C.gates_are_gates g hg_in
      unfold isGate at h_orig ⊢
      cases h_node : C.node g with
      | var _ => simp [h_node] at h_orig
      | const _ => simp [h_node] at h_orig
      | gate label l r =>
        simp [newNode, h_node, hg_ne]
    gates_complete := by
      intro g hg
      simp only [Finset.mem_filter]
      by_cases hg_eq : g = old
      · subst hg_eq
        exfalso
        -- `newNode old` is never a gate.
        cases hnode : C.node g <;> simp [newNode, isGate, hnode] at hg
      · -- If `newNode g` is a gate then `C.node g` was a gate as well, so `g ∈ C.gates`.
        cases h_node : C.node g with
        | var _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | const _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | gate label l r =>
          refine ⟨?_, hg_eq⟩
          · exact C.gates_complete g (by simp [isGate, h_node])
    output_in_gates := by
      exact Circuit.output_mem_gates_filter (C := C) (g := old) h_old_ne_output
    acyclic := by
      intro g h_cycle
      -- `C.edgeTo` and `nodeEdgeTo C.node` are definitionally equal, so `Ancestor` already is this.
      have h_src_old : Relation.TransGen (nodeEdgeTo C.node) src old := h_src_anc_old

      -- Any single edge in the bypassed circuit corresponds to a (possibly length-2) path in `C`.
      have h_edge_lift :
          ∀ {u v}, nodeEdgeTo newNode u v → Relation.TransGen (nodeEdgeTo C.node) u v := by
        intro u v h_uv
        -- `v` cannot be `old` since `newNode old` is a constant node.
        have hv_ne_old : v ≠ old := by
          intro h_eq
          have h_not : ¬nodeEdgeTo newNode u old := by
            cases hnode : C.node old <;> simp [nodeEdgeTo, newNode, hnode]
          exact h_not (by simpa [h_eq] using h_uv)
        unfold nodeEdgeTo at h_uv
        -- Expand `newNode v` (we use the original shape of `C.node v`).
        cases h_v : C.node v with
        | var j =>
          simp [newNode, h_v] at h_uv
        | const b =>
          simp [newNode, h_v] at h_uv
        | gate label l r =>
          -- Under `hv_ne_old`, `newNode v` is a gate with inputs where `old` is replaced by `src`.
          have h_uv' :
              u = (if l = old then src else l) ∨ u = (if r = old then src else r) := by
            simpa [newNode, h_v, hv_ne_old] using h_uv
          cases h_uv' with
          | inl hu =>
            by_cases hl : l = old
            · -- New edge is `src → v` coming from old edge `old → v`.
              have h_old_v : nodeEdgeTo C.node old v := by
                simp [nodeEdgeTo, h_v, hl]
              have h_src_v : Relation.TransGen (nodeEdgeTo C.node) src v :=
                Relation.TransGen.trans h_src_old (Relation.TransGen.single h_old_v)
              simpa [hu, hl] using h_src_v
            · -- Edge already existed in `C`: `u = l`.
              have : u = l := by simpa [hl] using hu
              subst this
              exact Relation.TransGen.single (by simp [nodeEdgeTo, h_v])
          | inr hu =>
            by_cases hr : r = old
            · have h_old_v : nodeEdgeTo C.node old v := by
                simp [nodeEdgeTo, h_v, hr]
              have h_src_v : Relation.TransGen (nodeEdgeTo C.node) src v :=
                Relation.TransGen.trans h_src_old (Relation.TransGen.single h_old_v)
              simpa [hu, hr] using h_src_v
            · have : u = r := by simpa [hr] using hu
              subst this
              exact Relation.TransGen.single (by simp [nodeEdgeTo, h_v])

      -- Lift any `newNode`-cycle to a `C.node`-cycle.
      have lift :
          ∀ {a b}, Relation.TransGen (nodeEdgeTo newNode) a b →
            Relation.TransGen (nodeEdgeTo C.node) a b := by
        intro a b hab
        induction hab with
        | single h => exact h_edge_lift h
        | tail hab hbc ih => exact Relation.TransGen.trans ih (h_edge_lift hbc)
      have h_cycle_C : Relation.TransGen (nodeEdgeTo C.node) g g :=
        lift h_cycle

      exact C.acyclic g h_cycle_C
  }

/-- Bypassing an identity gate leaves the output node alone. -/
@[simp] lemma bypassIdentityGate_output (old src : Fin nNodes)
    (h_old_ne_output : old ≠ C.output) (h_src_anc_old : Circuit.Ancestor C src old) :
    (bypassIdentityGate C old src h_old_ne_output h_src_anc_old).output = C.output := rfl

lemma bypassIdentityGate_size {old src : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_src_anc_old : Circuit.Ancestor C src old)
    (h_old_gate : old ∈ C.gates) :
    (bypassIdentityGate (C := C) old src h_old_ne_output h_src_anc_old).size = C.size - 1 := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size bypassIdentityGate
  simp
  have h_filter : (C.gates.filter (· ≠ old)).card = C.gates.card - 1 := by
    rw [Finset.filter_ne']
    exact Finset.card_erase_of_mem h_old_gate
  simp [h_filter]

/-- Bypassing an identity gate strictly decreases the circuit size. -/
lemma bypassIdentityGate_size_lt {old src : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_src_anc_old : Circuit.Ancestor C src old)
    (h_old_gate : old ∈ C.gates) :
    (bypassIdentityGate (C := C) old src h_old_ne_output h_src_anc_old).size < C.size := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size bypassIdentityGate
  simp only [Finset.filter_ne']
  exact Finset.card_erase_lt_of_mem h_old_gate


lemma bypassIdentityGate_eval_eq {old src : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_src_anc_old : Circuit.Ancestor C src old)
    (h_ident : computesIdentityOf (nNodes := nNodes) (nVars := nVars) C old src) :
    ∀ σ v, v ≠ old →
      (bypassIdentityGate (C := C) old src h_old_ne_output h_src_anc_old).eval σ v = C.eval σ v := by
  intro σ v hv_ne_old
  classical
  let C' : Circuit nNodes nVars := bypassIdentityGate (C := C) old src h_old_ne_output h_src_anc_old

  have h_src_ne_old : src ≠ old := by
    intro h
    exact (PCP.BGHSV04.TwoIndex.Circuit.circuit_acyclic (C := C) old) (by simpa [h] using h_src_anc_old)

  let P : Fin nNodes → Prop := fun x => x ≠ old → C'.eval σ x = C.eval σ x

  have hP : ∀ x, P x := by
    intro x
    refine (PCP.BGHSV04.TwoIndex.Circuit.circuit_well_founded (C := C)).induction x ?_
    intro x ih hx_ne_old

    rw [PCP.BGHSV04.TwoIndex.Circuit.eval_eq (C := C') σ x]
    rw [PCP.BGHSV04.TwoIndex.Circuit.eval_eq (C := C) σ x]
    cases hnode : C.node x with
    | var j =>
      simp [C', bypassIdentityGate, hnode]
    | const b =>
      simp [C', bypassIdentityGate, hnode]
    | gate label l r =>
      have hnode' :
          C'.node x = NodeKind.gate label (if l = old then src else l) (if r = old then src else r) := by
        simp [C', bypassIdentityGate, hnode, hx_ne_old]

      -- Reduce both sides to `label.eval … …`.
      simp [hnode']

      have h_edge_l : C.edgeTo l x := by simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hnode]
      have h_edge_r : C.edgeTo r x := by simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hnode]
      have h_l_anc : Relation.TransGen C.edgeTo l x := Relation.TransGen.single h_edge_l
      have h_r_anc : Relation.TransGen C.edgeTo r x := Relation.TransGen.single h_edge_r

      have h_eval_l : C'.eval σ (if l = old then src else l) = C.eval σ l := by
        by_cases hl : l = old
        · have h_old_x : Relation.TransGen C.edgeTo old x := by simpa [hl] using h_l_anc
          have h_src_x : Relation.TransGen C.edgeTo src x :=
            Relation.TransGen.trans h_src_anc_old h_old_x
          have h_src_eval : C'.eval σ src = C.eval σ src := (ih src h_src_x) h_src_ne_old
          calc
            C'.eval σ (if l = old then src else l) = C'.eval σ src := by simp [hl]
            _ = C.eval σ src := h_src_eval
            _ = C.eval σ old := by simpa using (h_ident σ).symm
            _ = C.eval σ l := by simp [hl]
        · have h_l_eval : C'.eval σ l = C.eval σ l := (ih l h_l_anc) hl
          simpa [hl] using h_l_eval

      have h_eval_r : C'.eval σ (if r = old then src else r) = C.eval σ r := by
        by_cases hr : r = old
        · have h_old_x : Relation.TransGen C.edgeTo old x := by simpa [hr] using h_r_anc
          have h_src_x : Relation.TransGen C.edgeTo src x :=
            Relation.TransGen.trans h_src_anc_old h_old_x
          have h_src_eval : C'.eval σ src = C.eval σ src := (ih src h_src_x) h_src_ne_old
          calc
            C'.eval σ (if r = old then src else r) = C'.eval σ src := by simp [hr]
            _ = C.eval σ src := h_src_eval
            _ = C.eval σ old := by simpa using (h_ident σ).symm
            _ = C.eval σ r := by simp [hr]
        · have h_r_eval : C'.eval σ r = C.eval σ r := (ih r h_r_anc) hr
          simpa [hr] using h_r_eval

      -- The gate-label is unchanged; rewrite the (possibly rewritten) input evaluations.
      rw [h_eval_l, h_eval_r]

  exact hP v hv_ne_old

lemma bypassIdentityGate_preserves_function {old src : Fin nNodes}
    (h_old_ne_output : old ≠ C.output)
    (h_src_anc_old : Circuit.Ancestor C src old)
    (h_ident : computesIdentityOf (nNodes := nNodes) (nVars := nVars) C old src) :
    ∀ σ,
      (bypassIdentityGate (C := C) old src h_old_ne_output h_src_anc_old).eval σ
          (bypassIdentityGate (C := C) old src h_old_ne_output h_src_anc_old).output =
        C.eval σ C.output := by
  intro σ
  have h_out_ne : C.output ≠ old := by exact Ne.symm h_old_ne_output
  simpa using
    (bypassIdentityGate_eval_eq (C := C) (old := old) (src := src)
      h_old_ne_output h_src_anc_old h_ident σ C.output h_out_ne)

/-- Bypass a negation gate `ng` that computes `¬src`, without requiring `src` to be a non-gate. -/
noncomputable def bypassNegationGate (ng src : Fin nNodes)
    (h_ng_ne_output : ng ≠ C.output)
    (h_src_anc_ng : C.Ancestor src ng) : Circuit nNodes nVars :=
  let newNode := fun i =>
    match C.node i with
    | NodeKind.var j => NodeKind.var j
    | NodeKind.const b => NodeKind.const b
    | NodeKind.gate label l r =>
      if i = ng then
        NodeKind.const false
      else
        let label' :=
          if l = ng ∧ r = ng then negateRight (negateLeft label)
          else if l = ng then negateLeft label
          else if r = ng then negateRight label
          else label
        let l' := if l = ng then src else l
        let r' := if r = ng then src else r
        NodeKind.gate label' l' r'
  {
    node := newNode
    output := C.output
    gates := C.gates.filter (· ≠ ng)
    gates_are_gates := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨hg_in, hg_ne⟩ := hg
      have h_orig := C.gates_are_gates g hg_in
      unfold isGate at h_orig ⊢
      cases h_node : C.node g with
      | var _ => simp [h_node] at h_orig
      | const _ => simp [h_node] at h_orig
      | gate label l r =>
        simp [newNode, h_node, hg_ne]
    gates_complete := by
      intro g hg
      simp only [Finset.mem_filter]
      by_cases hg_eq : g = ng
      · subst hg_eq
        exfalso
        -- `newNode ng` is a constant node.
        cases hnode : C.node g <;> simp [newNode, isGate, hnode] at hg
      · cases h_node : C.node g with
        | var _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | const _ =>
          unfold isGate at hg
          simp [newNode, h_node] at hg
        | gate label l r =>
          refine ⟨?_, hg_eq⟩
          exact C.gates_complete g (by simp [isGate, h_node])
    output_in_gates := by
      exact Circuit.output_mem_gates_filter (C := C) (g := ng) h_ng_ne_output
    acyclic := by
      intro g h_cycle
      -- `C.edgeTo` and `nodeEdgeTo C.node` are definitionally equal, so `Ancestor` already is this.
      have h_src_ng : Relation.TransGen (nodeEdgeTo C.node) src ng := h_src_anc_ng

      have h_edge_lift :
          ∀ {u v}, nodeEdgeTo newNode u v → Relation.TransGen (nodeEdgeTo C.node) u v := by
        intro u v h_uv
        have hv_ne_ng : v ≠ ng := by
          intro h_eq
          have h_not : ¬nodeEdgeTo newNode u ng := by
            cases hnode : C.node ng <;> simp [nodeEdgeTo, newNode, hnode]
          exact h_not (by simpa [h_eq] using h_uv)
        unfold nodeEdgeTo at h_uv
        cases h_v : C.node v with
        | var _ => simp [newNode, h_v] at h_uv
        | const _ => simp [newNode, h_v] at h_uv
        | gate label l r =>
          have h_uv' :
              u = (if l = ng then src else l) ∨ u = (if r = ng then src else r) := by
            simpa [newNode, h_v, hv_ne_ng] using h_uv
          cases h_uv' with
          | inl hu =>
            by_cases hl : l = ng
            · have h_ng_v : nodeEdgeTo C.node ng v := by simp [nodeEdgeTo, h_v, hl]
              have h_src_v : Relation.TransGen (nodeEdgeTo C.node) src v :=
                Relation.TransGen.trans h_src_ng (Relation.TransGen.single h_ng_v)
              simpa [hu, hl] using h_src_v
            · have : u = l := by simpa [hl] using hu
              subst this
              exact Relation.TransGen.single (by simp [nodeEdgeTo, h_v])
          | inr hu =>
            by_cases hr : r = ng
            · have h_ng_v : nodeEdgeTo C.node ng v := by simp [nodeEdgeTo, h_v, hr]
              have h_src_v : Relation.TransGen (nodeEdgeTo C.node) src v :=
                Relation.TransGen.trans h_src_ng (Relation.TransGen.single h_ng_v)
              simpa [hu, hr] using h_src_v
            · have : u = r := by simpa [hr] using hu
              subst this
              exact Relation.TransGen.single (by simp [nodeEdgeTo, h_v])

      have lift :
          ∀ {a b}, Relation.TransGen (nodeEdgeTo newNode) a b →
            Relation.TransGen (nodeEdgeTo C.node) a b := by
        intro a b hab
        induction hab with
        | single h => exact h_edge_lift h
        | tail hab hbc ih => exact Relation.TransGen.trans ih (h_edge_lift hbc)
      have h_cycle_C : Relation.TransGen (nodeEdgeTo C.node) g g :=
        lift h_cycle

      exact C.acyclic g h_cycle_C
  }

/-- Bypassing a negation gate leaves the output node alone. -/
@[simp] lemma bypassNegationGate_output (ng src : Fin nNodes)
    (h_ng_ne_output : ng ≠ C.output) (h_src_anc_ng : Circuit.Ancestor C src ng) :
    (bypassNegationGate C ng src h_ng_ne_output h_src_anc_ng).output = C.output := rfl

lemma bypassNegationGate_size {ng src : Fin nNodes}
    (h_ng_ne_output : ng ≠ C.output)
    (h_src_anc_ng : C.Ancestor src ng)
    (h_ng_gate : ng ∈ C.gates) :
    (bypassNegationGate (C := C) ng src h_ng_ne_output h_src_anc_ng).size = C.size - 1 := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size bypassNegationGate
  simp
  have h_filter : (C.gates.filter (· ≠ ng)).card = C.gates.card - 1 := by
    rw [Finset.filter_ne']
    exact Finset.card_erase_of_mem h_ng_gate
  simp [h_filter]

/-- Bypassing a negation gate strictly decreases the circuit size. -/
lemma bypassNegationGate_size_lt {ng src : Fin nNodes}
    (h_ng_ne_output : ng ≠ C.output)
    (h_src_anc_ng : C.Ancestor src ng)
    (h_ng_gate : ng ∈ C.gates) :
    (bypassNegationGate (C := C) ng src h_ng_ne_output h_src_anc_ng).size < C.size := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size bypassNegationGate
  simp only [Finset.filter_ne']
  exact Finset.card_erase_lt_of_mem h_ng_gate


/-- Evaluation is preserved by `bypassNegationGate` away from the removed node. -/
lemma bypassNegationGate_eval_eq {ng src : Fin nNodes}
    (h_ng_ne_output : ng ≠ C.output)
    (h_src_anc_ng : C.Ancestor src ng)
    (h_neg : computesNegationOf (nNodes := nNodes) (nVars := nVars) C ng src) :
    ∀ σ v, v ≠ ng →
      (bypassNegationGate (C := C) ng src h_ng_ne_output h_src_anc_ng).eval σ v = C.eval σ v := by
  intro σ v hv_ne_ng
  classical
  let C' : Circuit nNodes nVars := bypassNegationGate (C := C) ng src h_ng_ne_output h_src_anc_ng

  have h_src_ne_ng : src ≠ ng := by
    intro h
    exact (PCP.BGHSV04.TwoIndex.Circuit.circuit_acyclic (C := C) ng) (by simpa [h] using h_src_anc_ng)

  let P : Fin nNodes → Prop := fun x => x ≠ ng → C'.eval σ x = C.eval σ x

  have hP : ∀ x, P x := by
    intro x
    refine (PCP.BGHSV04.TwoIndex.Circuit.circuit_well_founded (C := C)).induction x ?_
    intro x ih hx_ne_ng

    rw [PCP.BGHSV04.TwoIndex.Circuit.eval_eq (C := C') σ x]
    rw [PCP.BGHSV04.TwoIndex.Circuit.eval_eq (C := C) σ x]
    cases hnode : C.node x with
    | var j =>
      simp [C', bypassNegationGate, hnode]
    | const b =>
      simp [C', bypassNegationGate, hnode]
    | gate label l r =>
      -- Reduce both sides to `label.eval … …`.
      have h_edge_l : C.edgeTo l x := by simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hnode]
      have h_edge_r : C.edgeTo r x := by simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hnode]
      have h_l_anc : Relation.TransGen C.edgeTo l x := Relation.TransGen.single h_edge_l
      have h_r_anc : Relation.TransGen C.edgeTo r x := Relation.TransGen.single h_edge_r
      have hnode' :
          C'.node x =
            NodeKind.gate
              (if l = ng ∧ r = ng then negateRight (negateLeft label)
              else if l = ng then negateLeft label
              else if r = ng then negateRight label
              else label)
              (if l = ng then src else l)
              (if r = ng then src else r) := by
        simp [C', bypassNegationGate, hnode, hx_ne_ng]

      by_cases hl : l = ng
      · by_cases hr : r = ng
        · -- both inputs are `ng`
          have h_src_x : Relation.TransGen C.edgeTo src x := by
            have h_ng_x : Relation.TransGen C.edgeTo ng x := by
              simpa [hl, hr] using h_l_anc
            exact Relation.TransGen.trans h_src_anc_ng h_ng_x
          have h_src_eval : C'.eval σ src = C.eval σ src := (ih src h_src_x) h_src_ne_ng
          have h_ng_eval : C.eval σ ng = !(C.eval σ src) := h_neg σ
          -- `C'` uses `negateLeft/Right` and `src` in both slots.
          simp [hnode', hl, hr, GateLabel.eval, negateLeft, negateRight, h_src_eval, h_ng_eval]
        · -- left is `ng`, right is not
          have hr_ne : r ≠ ng := hr
          have h_src_x : Relation.TransGen C.edgeTo src x := by
            have h_ng_x : Relation.TransGen C.edgeTo ng x := by simpa [hl] using h_l_anc
            exact Relation.TransGen.trans h_src_anc_ng h_ng_x
          have h_src_eval : C'.eval σ src = C.eval σ src := (ih src h_src_x) h_src_ne_ng
          have h_r_eval : C'.eval σ r = C.eval σ r := (ih r h_r_anc) hr_ne
          have h_ng_eval : C.eval σ ng = !(C.eval σ src) := h_neg σ
          simp [hnode', hl, hr, GateLabel.eval, negateLeft, h_src_eval, h_r_eval, h_ng_eval]
      · by_cases hr : r = ng
        · -- right is `ng`, left is not
          have hl_ne : l ≠ ng := hl
          have h_src_x : Relation.TransGen C.edgeTo src x := by
            have h_ng_x : Relation.TransGen C.edgeTo ng x := by simpa [hr] using h_r_anc
            exact Relation.TransGen.trans h_src_anc_ng h_ng_x
          have h_src_eval : C'.eval σ src = C.eval σ src := (ih src h_src_x) h_src_ne_ng
          have h_l_eval : C'.eval σ l = C.eval σ l := (ih l h_l_anc) hl_ne
          have h_ng_eval : C.eval σ ng = !(C.eval σ src) := h_neg σ
          simp [hnode', hl, hr, GateLabel.eval, negateRight, h_src_eval, h_l_eval, h_ng_eval]
        · -- neither input is `ng`
          have hl_ne : l ≠ ng := hl
          have hr_ne : r ≠ ng := hr
          have h_l_eval : C'.eval σ l = C.eval σ l := (ih l h_l_anc) hl_ne
          have h_r_eval : C'.eval σ r = C.eval σ r := (ih r h_r_anc) hr_ne
          simp [hnode', hl, hr, GateLabel.eval, h_l_eval, h_r_eval]

  exact hP v hv_ne_ng

lemma bypassNegationGate_preserves_function {ng src : Fin nNodes}
    (h_ng_ne_output : ng ≠ C.output)
    (h_src_anc_ng : C.Ancestor src ng)
    (h_neg : computesNegationOf (nNodes := nNodes) (nVars := nVars) C ng src) :
    ∀ σ,
      (bypassNegationGate (C := C) ng src h_ng_ne_output h_src_anc_ng).eval σ
          (bypassNegationGate (C := C) ng src h_ng_ne_output h_src_anc_ng).output =
        C.eval σ C.output := by
  intro σ
  have h_out_ne : C.output ≠ ng := by exact Ne.symm h_ng_ne_output
  simpa using
    (bypassNegationGate_eval_eq (C := C) (ng := ng) (src := src)
      h_ng_ne_output h_src_anc_ng h_neg σ C.output h_out_ne)

/-- Non-gates (variables and constants) have no incoming edges, so they cannot be targets of an
ancestor path. -/
lemma non_gate_no_ancestor {v w : Fin nNodes}
    (h_not_gate : ¬isGate C.node v) (h_anc : C.Ancestor w v) : False := by
  -- Any path ending at `v` requires an incoming edge to `v`, hence `v` must be a gate.
  have h_desc : C.Descendant w v := h_anc
  clear h_anc
  cases h_node : C.node v with
  | var j =>
    induction h_desc with
    | single hedge =>
      simp [Circuit.edgeTo, h_node] at hedge
    | tail _ hedge_u_v _ =>
      simp [Circuit.edgeTo, h_node] at hedge_u_v
  | const b =>
    induction h_desc with
    | single hedge =>
      simp [Circuit.edgeTo, h_node] at hedge
    | tail _ hedge_u_v _ =>
      simp [Circuit.edgeTo, h_node] at hedge_u_v
  | gate _ _ _ =>
    simp [h_node, isGate] at h_not_gate


end Circuit

end PCP.BGHSV04.TwoIndex
