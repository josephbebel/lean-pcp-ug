import PCP.BGHSV04.Circuit.Basic
import Mathlib.Logic.Relation

/-!
# Node substitution in two-index circuits

Two lemmas about replacing a target node by a non-gate replacement node in the inputs of gates:
the new node function is acyclic (`substitution_acyclic_impl`), and evaluation is preserved at
every node that the target does not feed (`substitution_eval_consistent`).
-/


namespace PCP.BGHSV04.TwoIndex.CircuitSubstitution

open PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

/-- Replacing `target` by the non-gate node `replacement` in gate inputs keeps the circuit acyclic:
if every edge of `newNode` into a node other than `target` is an edge of `C` or goes from
`replacement` to a node that `target` feeds, `replacement` keeps its node kind, and `target` is not
a gate of `newNode`, then `newNode` has no cycles. -/
lemma substitution_acyclic_impl {C : Circuit nNodes nVars} {target replacement : Fin nNodes}
    (newNode : Fin nNodes → NodeKind nNodes nVars)
    (h_replacement_not_gate : ¬isGate C.node replacement)
    (h_replacement_node_eq : newNode replacement = C.node replacement)
    (h_edges : ∀ u v, v ≠ target → nodeEdgeTo newNode u v →
        (C.edgeTo u v ∨ (u = replacement ∧ C.edgeTo target v)))
    (h_target_not_gate : ¬isGate newNode target) :
    ∀ g, ¬Relation.TransGen (nodeEdgeTo newNode) g g := by
  intro g h_cycle

  have h_replacement_sink : ∀ x, ¬nodeEdgeTo newNode x replacement := by
    intro x h_edge
    unfold nodeEdgeTo at h_edge
    rw [h_replacement_node_eq] at h_edge
    simp [isGate] at h_replacement_not_gate
    cases h_node : C.node replacement <;> simp_all

  have h_target_sink : ∀ x, ¬nodeEdgeTo newNode x target := by
    intro x h_edge
    unfold nodeEdgeTo at h_edge
    simp [isGate] at h_target_not_gate
    cases h_node : newNode target <;> simp_all

  have h_u_ne_replacement :
      ∀ u v, Relation.TransGen (nodeEdgeTo newNode) u v → v = replacement → False := by
    intro u v h_path h_eq
    rw [h_eq] at h_path
    cases h_path with
    | single h => exact h_replacement_sink u h
    | tail _ h => exact h_replacement_sink _ h

  have h_u_ne_target :
      ∀ u v, Relation.TransGen (nodeEdgeTo newNode) u v → v = target → False := by
    intro u v h_path h_eq
    rw [h_eq] at h_path
    cases h_path with
    | single h => exact h_target_sink u h
    | tail _ h => exact h_target_sink _ h

  have h_g_safe : g ≠ target ∧ g ≠ replacement := by
    constructor
    · intro h_eq; rw [h_eq] at h_cycle; exact h_u_ne_target target target h_cycle rfl
    · intro h_eq; rw [h_eq] at h_cycle; exact h_u_ne_replacement replacement replacement h_cycle rfl

  have h_cycle_in_C : Relation.TransGen C.edgeTo g g := by
    have lift_path :
        ∀ x, Relation.TransGen (nodeEdgeTo newNode) g x → Relation.TransGen C.edgeTo g x := by
      intro x h_path
      induction h_path with
      | single h_edge =>
        rename_i z
        apply Relation.TransGen.single
        have h_z_ne_t : z ≠ target := by
          intro h_eq
          exact h_u_ne_target g z (Relation.TransGen.single h_edge) h_eq
        have h_or := h_edges g z h_z_ne_t h_edge
        cases h_or with
        | inl hC => exact hC
        | inr h_repl =>
          exfalso
          exact h_g_safe.2 h_repl.1
      | tail h_path h_edge ih =>
        rename_i y z
        apply Relation.TransGen.tail ih
        have h_z_ne_t : z ≠ target := by
          intro h_eq
          exact h_u_ne_target g z (Relation.TransGen.tail h_path h_edge) h_eq
        have h_y_safe : y ≠ target ∧ y ≠ replacement := by
          constructor
          · intro h_eq; exact h_u_ne_target g y h_path h_eq
          · intro h_eq; exact h_u_ne_replacement g y h_path h_eq
        have h_or := h_edges y z h_z_ne_t h_edge
        cases h_or with
        | inl hC => exact hC
        | inr h_repl =>
          exact absurd h_repl.1 h_y_safe.2
    exact lift_path g h_cycle

  exact C.acyclic g h_cycle_in_C

/-- If `C'` has the same node as `C` at every `v ≠ target` that `target` does not feed directly,
then `C'` and `C` have the same value at every node `v ≠ target` that is not reachable from
`target`.
-/
lemma substitution_eval_consistent (C C' : Circuit nNodes nVars) {target : Fin nNodes}
    (h_node_eq : ∀ v, v ≠ target → ¬C.edgeTo target v → C'.node v = C.node v)
    (σ : Fin nVars → Bool) :
    ∀ v, v ≠ target → ¬C.Ancestor target v →
    C'.eval σ v = C.eval σ v := by
  intro v
  apply WellFounded.induction (Circuit.circuit_well_founded (C := C)) v
  intro x ih h_x_ne h_x_not_anc

  have h_not_edge : ¬C.edgeTo target x := by
    intro h_edge
    apply h_x_not_anc
    exact Relation.TransGen.single h_edge

  have h_nodes_eq : C'.node x = C.node x := h_node_eq x h_x_ne h_not_edge

  rw [Circuit.eval_eq (C := C') σ x, Circuit.eval_eq (C := C) σ x]
  rw [h_nodes_eq]

  cases h_node : C.node x with
  | var j => rfl
  | const b => rfl
  | gate label l r =>
    have h_edge_l : C.edgeTo l x := by simp [Circuit.edgeTo, h_node]
    have h_edge_r : C.edgeTo r x := by simp [Circuit.edgeTo, h_node]

    have h_l_ne : l ≠ target := by
      intro h_eq
      apply h_x_not_anc
      rw [← h_eq]
      exact Relation.TransGen.single h_edge_l

    have h_r_ne : r ≠ target := by
      intro h_eq
      apply h_x_not_anc
      rw [← h_eq]
      exact Relation.TransGen.single h_edge_r

    have h_l_not_anc : ¬C.Ancestor target l := by
      intro h_anc
      apply h_x_not_anc
      exact Relation.TransGen.trans h_anc (Relation.TransGen.single h_edge_l)

    have h_r_not_anc : ¬C.Ancestor target r := by
      intro h_anc
      apply h_x_not_anc
      exact Relation.TransGen.trans h_anc (Relation.TransGen.single h_edge_r)

    have h_l_small : C.Ancestor l x := Relation.TransGen.single h_edge_l
    have h_r_small : C.Ancestor r x := Relation.TransGen.single h_edge_r

    simp only [GateLabel.eval]
    congr 1
    · exact ih l h_l_small h_l_ne h_l_not_anc
    · exact ih r h_r_small h_r_ne h_r_not_anc

end PCP.BGHSV04.TwoIndex.CircuitSubstitution

