import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Basic

/-!
# Replacing a gate by a constant

The basic size-reducing operation on a circuit: overwrite a gate-node `g` with `NodeKind.const b`
and drop it from the gate set (`removeGateWithConst`). The resulting circuit has size exactly one
less (`removeGateWithConst_size`, `removeGateWithConst_size_lt`), and when `g` computes the
constant `b` it computes the same function (`removeGateWithConst_preserves_function`). This is the
"eliminate a gate" step of a gate-elimination argument.

The last section shows that propagating all constant gates at once preserves the value of every
node (`propagateConstants_eval_eq`) and the function computed at the output
(`propagateConstants_preserves_function`).
-/

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

namespace CircuitMod

/-- Replace a single node in a circuit with a constant. -/
def replaceWithConst (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool) :
    Fin nNodes → NodeKind nNodes nVars :=
  fun x => if x = g then NodeKind.const b else C.node x

/-- The gates set after replacing `g` with a constant: erase `g`. -/
def gatesAfterRemove (C : Circuit nNodes nVars) (g : Fin nNodes) : Finset (Fin nNodes) :=
  C.gates.erase g

lemma replaceWithConst_not_gate (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool) :
    ¬isGate (replaceWithConst (C := C) g b) g := by
  unfold replaceWithConst isGate
  simp

lemma replaceWithConst_other (C : Circuit nNodes nVars) (g x : Fin nNodes) (b : Bool) (hne : x ≠ g) :
    replaceWithConst (C := C) g b x = C.node x := by
  unfold replaceWithConst
  simp [ite_eq_right hne]

lemma replaceWithConst_preserves_gate (C : Circuit nNodes nVars) (g x : Fin nNodes) (b : Bool)
    (hne : x ≠ g) (hgate : isGate C.node x) : isGate (replaceWithConst (C := C) g b) x := by
  unfold replaceWithConst isGate
  simp [ite_eq_right hne]
  exact hgate

/-- Remove a non-output gate `g` by turning it into a constant and erasing it from `gates`. -/
noncomputable def removeGateWithConst (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool)
    (hne : g ≠ C.output) : Circuit nNodes nVars :=
  { node := replaceWithConst (C := C) g b
    output := C.output
    gates := gatesAfterRemove (C := C) g
    gates_are_gates := by
      intro x hx
      simp [gatesAfterRemove] at hx
      rcases hx with ⟨hx_ne, hx_in⟩
      exact replaceWithConst_preserves_gate (C := C) (g := g) (x := x) (b := b) hx_ne
        (C.gates_are_gates x hx_in)
    gates_complete := by
      intro x hx_gate
      simp [gatesAfterRemove]
      have hx_ne : x ≠ g := by
        intro h_eq
        have hx_gate' : isGate (replaceWithConst (C := C) g b) g := by
          simpa [h_eq] using hx_gate
        exact (replaceWithConst_not_gate (C := C) (g := g) (b := b)) hx_gate'
      refine ⟨hx_ne, ?_⟩
      have hnode_eq : (replaceWithConst (C := C) g b) x = C.node x :=
        replaceWithConst_other (C := C) (g := g) (x := x) (b := b) hx_ne
      have hx_gate_C : isGate C.node x := by
        unfold isGate at hx_gate ⊢
        simpa [hnode_eq] using hx_gate
      exact C.gates_complete x hx_gate_C
    output_in_gates := by
      simp [gatesAfterRemove]
      exact ⟨hne.symm, C.output_in_gates⟩
    acyclic := by
      -- Any edge in the modified circuit is also an edge in `C` (targets must be gates, hence ≠ g).
      intro x h_cycle
      have h_edge_transfer :
          ∀ u v, nodeEdgeTo (replaceWithConst (C := C) g b) u v → nodeEdgeTo C.node u v := by
        intro u v h_edge
        have hv_ne_g : v ≠ g := by
          intro h_eq
          subst h_eq
          unfold nodeEdgeTo at h_edge
          -- `v` is now a const, so `nodeEdgeTo _ _ v` is false.
          simp [replaceWithConst] at h_edge
        have hnode_eq : replaceWithConst (C := C) g b v = C.node v :=
          replaceWithConst_other (C := C) (g := g) (x := v) (b := b) hv_ne_g
        unfold nodeEdgeTo at h_edge ⊢
        simpa [hnode_eq] using h_edge
      -- Lift the cycle through `h_edge_transfer`.
      have h_cycle_C : nodeAncestor C.node x x :=
        Relation.TransGen.mono (fun u v huv => h_edge_transfer u v huv) _ _ h_cycle
      exact C.acyclic x h_cycle_C
  }

/-- Removing a gate leaves the output node alone. -/
@[simp] lemma removeGateWithConst_output (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool)
    (hne : g ≠ C.output) :
    (removeGateWithConst C g b hne).output = C.output := rfl

lemma removeGateWithConst_size (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool)
    (hne : g ≠ C.output) (hg : g ∈ C.gates) :
    (removeGateWithConst (C := C) g b hne).size = C.size - 1 := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size removeGateWithConst gatesAfterRemove
  simp [Finset.card_erase_of_mem hg]

/-- Removing a gate strictly decreases the size of the circuit. -/
lemma removeGateWithConst_size_lt (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool)
    (hne : g ≠ C.output) (hg : g ∈ C.gates) :
    (removeGateWithConst (C := C) g b hne).size < C.size := by
  unfold PCP.BGHSV04.TwoIndex.Circuit.size removeGateWithConst gatesAfterRemove
  exact Finset.card_erase_lt_of_mem hg

/-- Replacing a node `g` by the constant `b` it computes preserves the value of every node.

The hypotheses `h_const` and `h_value` are what make this hold: replacing a gate by an arbitrary
constant changes the circuit function in general. -/
lemma removeGateWithConst_eval_eq (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool)
    (hne : g ≠ C.output) (h_const : C.computesConstant g)
    (h_value : C.getConstantValue g h_const = b) :
    ∀ σ : Fin nVars → Bool, ∀ v : Fin nNodes,
      (removeGateWithConst (C := C) g b hne).eval σ v = C.eval σ v := by
  intro σ
  let C' : Circuit nNodes nVars := removeGateWithConst (C := C) g b hne
  let P : Fin nNodes → Prop := fun v => C'.eval σ v = C.eval σ v
  have hP : ∀ v, P v := by
    intro v
    refine (Circuit.circuit_well_founded (C := C)).induction (C := P) v ?_
    intro v ih
    change C'.eval σ v = C.eval σ v
    by_cases hv : v = g
    · subst v
      have hnew : C'.node g = NodeKind.const b := by
        simp [C', removeGateWithConst, replaceWithConst]
      have hold : C.eval σ g = b := by
        calc
          C.eval σ g = C.getConstantValue g h_const :=
            (Classical.choose_spec h_const σ)
          _ = b := h_value
      rw [Circuit.eval_const (C := C') (σ := σ) hnew, hold]
    · have hnode_eq : C'.node v = C.node v := by
        simp [C', removeGateWithConst, replaceWithConst, hv]
      rw [Circuit.eval_eq (C := C') σ v, Circuit.eval_eq (C := C) σ v, hnode_eq]
      cases hnode : C.node v with
      | var j => simp
      | const c => simp
      | gate label l r =>
        simp only [GateLabel.eval]
        have h_edge_l : C.edgeTo l v := by
          simp [Circuit.edgeTo, hnode]
        have h_edge_r : C.edgeTo r v := by
          simp [Circuit.edgeTo, hnode]
        have hl : C'.eval σ l = C.eval σ l :=
          ih l (Relation.TransGen.single h_edge_l)
        have hr : C'.eval σ r = C.eval σ r :=
          ih r (Relation.TransGen.single h_edge_r)
        rw [hl, hr]
  exact hP

/-- A constant-gate removal preserves the Boolean function computed at the output. -/
lemma removeGateWithConst_preserves_function (C : Circuit nNodes nVars) (g : Fin nNodes) (b : Bool)
    (hne : g ≠ C.output) (h_const : C.computesConstant g)
    (h_value : C.getConstantValue g h_const = b) :
    ∀ σ : Fin nVars → Bool,
      (removeGateWithConst (C := C) g b hne).eval σ
          (removeGateWithConst (C := C) g b hne).output = C.eval σ C.output := by
  intro σ
  simpa using
    (removeGateWithConst_eval_eq (C := C) (g := g) (b := b) hne h_const h_value σ C.output)

/-! ### Simultaneous constant propagation -/

/-- Propagating all constant gates preserves the evaluation of every original node. -/
lemma propagateConstants_eval_eq (C : Circuit nNodes nVars)
    (h_non_const : C.computesNonConstantFunction) :
    ∀ σ : Fin nVars → Bool, ∀ v : Fin nNodes,
      (C.propagateConstants h_non_const).eval σ v = C.eval σ v := by
  intro σ
  let C' : Circuit nNodes nVars := C.propagateConstants h_non_const
  let P : Fin nNodes → Prop := fun v => C'.eval σ v = C.eval σ v
  have hP : ∀ v, P v := by
    intro v
    refine (Circuit.circuit_well_founded (C := C)).induction (C := P) v ?_
    intro v ih
    change C'.eval σ v = C.eval σ v
    cases hnode : C.node v with
    | var j =>
        have hcond : ¬(C.computesConstant v ∧ isGate C.node v) := by
          intro h
          simpa [isGate, hnode] using h.2
        have hnew : C'.node v = NodeKind.var j := by
          simp [C', hnode, hcond]
        rw [Circuit.eval_var_general (C := C') (σ := σ) hnew,
          Circuit.eval_var_general (C := C) (σ := σ) hnode]
    | const b =>
        have hcond : ¬(C.computesConstant v ∧ isGate C.node v) := by
          intro h
          simpa [isGate, hnode] using h.2
        have hnew : C'.node v = NodeKind.const b := by
          simp [C', hnode, hcond]
        rw [Circuit.eval_const (C := C') (σ := σ) hnew,
          Circuit.eval_const (C := C) (σ := σ) hnode]
    | gate label l r =>
        by_cases hconst : C.computesConstant v
        · have hnew : C'.node v = NodeKind.const (C.getConstantValue v hconst) := by
            have hgate : isGate C.node v := by simp [isGate, hnode]
            have hcond : C.computesConstant v ∧ isGate C.node v := ⟨hconst, hgate⟩
            simp [C', hcond]
          have hold : C.eval σ v = C.getConstantValue v hconst :=
            Classical.choose_spec hconst σ
          rw [Circuit.eval_const (C := C') (σ := σ) hnew, hold]
        · have hnew : C'.node v = NodeKind.gate label l r := by
            have hcond : ¬(C.computesConstant v ∧ isGate C.node v) := by
              intro h
              exact hconst h.1
            simp [C', hnode, hcond]
          rw [Circuit.eval_gate (C := C') (σ := σ) hnew,
            Circuit.eval_gate (C := C) (σ := σ) hnode]
          have h_edge_l : C.edgeTo l v := by
            simp [Circuit.edgeTo, hnode]
          have h_edge_r : C.edgeTo r v := by
            simp [Circuit.edgeTo, hnode]
          have hl : C'.eval σ l = C.eval σ l :=
            ih l (Relation.TransGen.single h_edge_l)
          have hr : C'.eval σ r = C.eval σ r :=
            ih r (Relation.TransGen.single h_edge_r)
          rw [hl, hr]
  exact hP

/-- Simultaneous constant propagation preserves the Boolean function at the output. -/
lemma propagateConstants_preserves_function (C : Circuit nNodes nVars)
    (h_non_const : C.computesNonConstantFunction) :
    ∀ σ : Fin nVars → Bool,
      (C.propagateConstants h_non_const).eval σ
          (C.propagateConstants h_non_const).output = C.eval σ C.output := by
  intro σ
  simpa using propagateConstants_eval_eq (C := C) h_non_const σ C.output

end CircuitMod

end PCP.BGHSV04.TwoIndex
