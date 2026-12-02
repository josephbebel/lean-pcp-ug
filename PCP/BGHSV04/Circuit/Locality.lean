import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Basic

/-!
# Locality of evaluation

The value a circuit takes at a node depends only on the variables that reach that node. This file
proves this for both input-cone conventions of `PCP.BGHSV04.Circuit.Basic`:

* `IN_C v` (non-empty feed-paths): `Circuit.eval_eq_of_agree_on_IN_C_of_isGate`, stated for gate
  nodes, since `IN_C` of a variable-node is empty;
* `IN_C0 v` (possibly empty feed-paths): `Circuit.eval_eq_of_agree_on_IN_C0`, with no side
  condition.

Both rest on monotonicity of the cone along an edge (`Circuit.IN_C_mono_of_edgeTo`,
`Circuit.IN_C0_mono_of_edgeTo`).

The file also defines `CircuitComputes`, the relation "the output of this circuit computes this
Boolean function", in terms of which statements about circuit size are phrased.
-/

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

/-- The circuit `C` computes `f`: its output value equals `f σ` on every assignment `σ`. -/
def CircuitComputes (C : Circuit nNodes nVars) (f : (Fin nVars → Bool) → Bool) : Prop :=
  ∀ σ : Fin nVars → Bool, C.eval σ C.output = f σ

namespace Circuit

variable {C : Circuit nNodes nVars}

lemma IN_C_mono_of_edgeTo {u v : Fin nNodes} (huv : C.edgeTo u v) :
    C.IN_C u ⊆ C.IN_C v := by
  intro i hi
  rcases (C.mem_IN_C_iff (i := i) (v := u)).1 hi with ⟨x, hx_var, hx_u⟩
  have hx_v : C.Ancestor x v := Relation.TransGen.tail hx_u huv
  exact (C.mem_IN_C_iff (i := i) (v := v)).2 ⟨x, hx_var, hx_v⟩

lemma mem_IN_C_of_edgeTo_var {u v : Fin nNodes} {i : Fin nVars}
    (hu : C.node u = NodeKind.var i) (huv : C.edgeTo u v) :
    i ∈ C.IN_C v := by
  refine (C.mem_IN_C_iff (i := i) (v := v)).2 ?_
  refine ⟨u, hu, Relation.TransGen.single huv⟩

/-- If two assignments agree on all variables in `IN_C(v)`, then the gate node `v` has the same
value under both.

The statement is restricted to gate nodes because `IN_C`, defined via non-empty paths, is empty
for variable-nodes. -/
lemma eval_eq_of_agree_on_IN_C_of_isGate {v : Fin nNodes}
    (hv_gate : isGate C.node v) {σ₁ σ₂ : Fin nVars → Bool}
    (h_agree : ∀ i ∈ C.IN_C v, σ₁ i = σ₂ i) :
    C.eval σ₁ v = C.eval σ₂ v := by
  classical
  -- Well-founded induction on the circuit DAG, with a predicate that only talks about gates.
  refine
    (WellFounded.induction (Circuit.circuit_well_founded (C := C))
      (C := fun x =>
        isGate C.node x →
          ∀ (σ₁ σ₂ : Fin nVars → Bool),
            (∀ i ∈ C.IN_C x, σ₁ i = σ₂ i) →
            C.eval σ₁ x = C.eval σ₂ x)
      v ?_) hv_gate σ₁ σ₂ h_agree
  intro x ih hx_gate σ₁ σ₂ h_agree

  obtain ⟨label, l, r, hx_node⟩ :=
    PCP.BGHSV04.TwoIndex.gate_has_inputs (nNodes := nNodes) (nVars := nVars) C hx_gate

  have hx_eval₁ : C.eval σ₁ x = label.eval (C.eval σ₁ l) (C.eval σ₁ r) :=
    C.eval_gate (σ := σ₁) (g := x) (l := l) (r := r) (label := label) hx_node
  have hx_eval₂ : C.eval σ₂ x = label.eval (C.eval σ₂ l) (C.eval σ₂ r) :=
    C.eval_gate (σ := σ₂) (g := x) (l := l) (r := r) (label := label) hx_node

  have h_edge_l : C.edgeTo l x := by simp [Circuit.edgeTo, hx_node]
  have h_edge_r : C.edgeTo r x := by simp [Circuit.edgeTo, hx_node]

  have h_agree_l : ∀ i ∈ C.IN_C l, σ₁ i = σ₂ i := by
    intro i hi
    exact h_agree i ((IN_C_mono_of_edgeTo (C := C) h_edge_l) hi)
  have h_agree_r : ∀ i ∈ C.IN_C r, σ₁ i = σ₂ i := by
    intro i hi
    exact h_agree i ((IN_C_mono_of_edgeTo (C := C) h_edge_r) hi)

  have hl : C.eval σ₁ l = C.eval σ₂ l := by
    cases hl_node : C.node l with
    | var i =>
      have hi_mem : i ∈ C.IN_C x :=
        mem_IN_C_of_edgeTo_var (C := C) (u := l) (v := x) (i := i) hl_node h_edge_l
      have hi_eq : σ₁ i = σ₂ i := h_agree i hi_mem
      simp [C.eval_var_general (σ := σ₁) (i := l) (j := i) hl_node,
             C.eval_var_general (σ := σ₂) (i := l) (j := i) hl_node,
             hi_eq]
    | const b =>
      simp [C.eval_const (σ := σ₁) (i := l) (b := b) hl_node,
            C.eval_const (σ := σ₂) (i := l) (b := b) hl_node]
    | gate lab ll rr =>
      have hl_isGate : isGate C.node l := by simp [isGate, hl_node]
      have h_small : Relation.TransGen C.edgeTo l x := Relation.TransGen.single h_edge_l
      exact ih l h_small hl_isGate σ₁ σ₂ h_agree_l

  have hr : C.eval σ₁ r = C.eval σ₂ r := by
    cases hr_node : C.node r with
    | var i =>
      have hi_mem : i ∈ C.IN_C x :=
        mem_IN_C_of_edgeTo_var (C := C) (u := r) (v := x) (i := i) hr_node h_edge_r
      have hi_eq : σ₁ i = σ₂ i := h_agree i hi_mem
      simp [C.eval_var_general (σ := σ₁) (i := r) (j := i) hr_node,
             C.eval_var_general (σ := σ₂) (i := r) (j := i) hr_node,
             hi_eq]
    | const b =>
      simp [C.eval_const (σ := σ₁) (i := r) (b := b) hr_node,
            C.eval_const (σ := σ₂) (i := r) (b := b) hr_node]
    | gate lab ll rr =>
      have hr_isGate : isGate C.node r := by simp [isGate, hr_node]
      have h_small : Relation.TransGen C.edgeTo r x := Relation.TransGen.single h_edge_r
      exact ih r h_small hr_isGate σ₁ σ₂ h_agree_r

  simp [hx_eval₁, hx_eval₂, hl, hr]

/-- A node computes a constant function iff all evaluations agree. -/
lemma computesConstant_iff_forall_eq (g : Fin nNodes) :
    C.computesConstant g ↔ ∀ σ₁ σ₂ : Fin nVars → Bool, C.eval σ₁ g = C.eval σ₂ g := by
  constructor
  · rintro ⟨b, hb⟩ σ₁ σ₂
    rw [hb σ₁, hb σ₂]
  · intro h
    let σ0 : Fin nVars → Bool := fun _ => false
    refine ⟨C.eval σ0 g, ?_⟩
    intro σ
    simpa [σ0] using (h σ σ0)

/-- Monotonicity of `IN_C0` along an edge. -/
lemma IN_C0_mono_of_edgeTo {u v : Fin nNodes} (huv : C.edgeTo u v) :
    C.IN_C0 u ⊆ C.IN_C0 v := by
  intro i hi
  rcases (C.mem_IN_C0_iff (i := i) (v := u)).1 hi with ⟨x, hx, hxu⟩
  refine (C.mem_IN_C0_iff (i := i) (v := v)).2 ?_
  refine ⟨x, hx, Relation.ReflTransGen.tail hxu huv⟩

/-- If two assignments agree on `IN_C0(g)`, then `g` evaluates the same under both. -/
lemma eval_eq_of_agree_on_IN_C0 {g : Fin nNodes} {σ₁ σ₂ : Fin nVars → Bool}
    (h_agree : ∀ i ∈ C.IN_C0 g, σ₁ i = σ₂ i) :
    C.eval σ₁ g = C.eval σ₂ g := by
  classical
  refine (Circuit.circuit_well_founded (C := C)).induction
    (C := fun g : Fin nNodes => (∀ i ∈ C.IN_C0 g, σ₁ i = σ₂ i) → C.eval σ₁ g = C.eval σ₂ g)
    g ?_ h_agree
  intro g ih h_agree
  cases hnode : C.node g with
  | var j =>
    have hj_mem : j ∈ C.IN_C0 g := by
      refine (C.mem_IN_C0_iff (i := j) (v := g)).2 ?_
      refine ⟨g, hnode, ?_⟩
      exact Relation.ReflTransGen.refl
    have hj : σ₁ j = σ₂ j := h_agree j hj_mem
    simp [Circuit.eval_var_general (C := C) (σ := σ₁) hnode, Circuit.eval_var_general (C := C) (σ := σ₂) hnode, hj]
  | const b =>
    simp [Circuit.eval_const (C := C) (σ := σ₁) hnode, Circuit.eval_const (C := C) (σ := σ₂) hnode]
  | gate label l r =>
    have hl : C.eval σ₁ l = C.eval σ₂ l := by
      apply ih l (Relation.TransGen.single (by simp [Circuit.edgeTo, hnode]))
      intro i hi
      apply h_agree i
      exact IN_C0_mono_of_edgeTo (C := C) (u := l) (v := g)
        (by simp [Circuit.edgeTo, hnode]) hi
    have hr : C.eval σ₁ r = C.eval σ₂ r := by
      apply ih r (Relation.TransGen.single (by simp [Circuit.edgeTo, hnode]))
      intro i hi
      apply h_agree i
      exact IN_C0_mono_of_edgeTo (C := C) (u := r) (v := g)
        (by simp [Circuit.edgeTo, hnode]) hi
    rw [Circuit.eval_gate (C := C) (σ := σ₁) hnode, Circuit.eval_gate (C := C) (σ := σ₂) hnode]
    simp [hl, hr]

end Circuit

end PCP.BGHSV04.TwoIndex
