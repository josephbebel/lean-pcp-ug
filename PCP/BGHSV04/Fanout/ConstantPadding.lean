import PCP.BGHSV04.Fanout.RouteDimension
import PCP.BGHSV04.Circuit.NormalForm

/-!
# Constant-size padding for the two-index circuit reduction

The wrapped de Bruijn routing of the fan-out circuit needs route dimension at least five.  Instead
of treating small circuits as a separate case, this file appends `pad` unreachable `false`
constant nodes to a circuit (`appendCircuit`).  The padding preserves the computed function and
satisfiability, adds exactly `pad` expanded nodes (`appendCircuit_expandedNode_card`), and for
`17 ≤ pad` gives route dimension at least five (`appendCircuit_routeDimension_ge_five`).
-/

namespace PCP.BGHSV04.TwoIndex
namespace CircuitPadding

noncomputable section

open Classical

open FanoutCircuit
open FanoutPadding
open FanoutRoute

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)
variable (pad : ℕ)

lemma copy_card_eq_source_card {I α : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [DecidableEq α] (source : I → α) :
    Fintype.card (FanoutChain.Copy source) = Fintype.card I := by
  change Fintype.card
      (Σ a : α, Fin (Fintype.card (FanoutChain.sourceFiber source a))) = Fintype.card I
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hcard :
      (Finset.univ : Finset I).card =
        ∑ a ∈ (Finset.univ : Finset α),
          ((Finset.univ : Finset I).filter (fun e => source e = a)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro e he
    exact Finset.mem_univ _
  calc
    (∑ a : α, Fintype.card (FanoutChain.sourceFiber source a)) =
        ∑ a : α, ((Finset.univ : Finset I).filter
          (fun e => source e = a)).card := by
      apply Finset.sum_congr rfl
      intro a ha
      change Fintype.card {e : I // source e = a} = _
      rw [Fintype.card_subtype]
    _ = Fintype.card I := by
      simpa using hcard.symm

lemma expandedNode_card_eq (C : Circuit nNodes nVars) :
    Fintype.card (ExpandedNode C) = nNodes + 4 * C.gates.card := by
  calc
    Fintype.card (ExpandedNode C) =
        Fintype.card (Fin nNodes) +
          (Fintype.card (Copy C) + Fintype.card (Copy C)) := by
      simp only [ExpandedNode, Fintype.card_sum]
    _ = nNodes + (Fintype.card (Copy C) + Fintype.card (Copy C)) := by
      simp only [Fintype.card_fin]
    _ = nNodes + (Fintype.card (CircuitInputIncidence C) +
          Fintype.card (CircuitInputIncidence C)) := by
      have hcopy : Fintype.card (Copy C) =
          Fintype.card (CircuitInputIncidence C) := by
        exact copy_card_eq_source_card (incidenceSource C)
      rw [hcopy]
    _ = nNodes + 4 * C.gates.card := by
      simp [CircuitInputIncidence, Nat.mul_comm]
      ring

lemma expandedNode_card_le_five_mul_nodes (C : Circuit nNodes nVars) :
    Fintype.card (ExpandedNode C) ≤ 5 * nNodes := by
  rw [expandedNode_card_eq C]
  have hg : C.gates.card ≤ nNodes := by
    simpa using (Finset.card_le_univ C.gates)
  omega

lemma routeDimension_le_clog_five_mul_nodes (C : Circuit nNodes nVars) :
    RouteDimension C ≤ Nat.clog 2 (5 * nNodes) := by
  unfold RouteDimension
  exact Nat.clog_mono_right 2 (expandedNode_card_le_five_mul_nodes C)

lemma pow_two_clog_le_two_mul {x : ℕ} (hx : 1 < x) :
    2 ^ Nat.clog 2 x ≤ 2 * x := by
  have hp : 2 ^ (Nat.clog 2 x).pred < x :=
    Nat.pow_pred_clog_lt_self 2 hx
  have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by omega) hx
  have hmul : 2 * 2 ^ (Nat.clog 2 x).pred < 2 * x :=
    Nat.mul_lt_mul_of_pos_left hp (by omega)
  have hpow : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
    calc
      2 ^ Nat.clog 2 x = 2 ^ ((Nat.clog 2 x).pred.succ) := by
        congr 1
        exact (Nat.succ_pred_eq_of_pos hpos).symm
      _ = 2 ^ (Nat.clog 2 x).pred * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (Nat.clog 2 x).pred := by rw [Nat.mul_comm]
  rw [hpow]
  exact hmul.le

lemma clog_two_le_self (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply Nat.clog_le_of_le_pow
  have hp := Nat.mul_le_pow (a := 2) (by decide) x
  omega

/-- The node function of `C` extended by `pad` new nodes: old nodes keep their kind (with inputs
re-indexed) and every new node is the constant `false`. -/
def appendNode : Fin (nNodes + pad) → NodeKind (nNodes + pad) nVars :=
  fun z => Fin.addCases
    (fun g =>
      match C.node g with
      | NodeKind.var i => NodeKind.var i
      | NodeKind.const b => NodeKind.const b
      | NodeKind.gate label l r =>
          NodeKind.gate label (Fin.castAdd pad l) (Fin.castAdd pad r))
    (fun _ => NodeKind.const false) z

lemma appendNode_old_var {g : Fin nNodes} {i : Fin nVars}
    (hnode : C.node g = NodeKind.var i) :
    appendNode C pad (Fin.castAdd pad g) = NodeKind.var i := by
  simp [appendNode, hnode]

lemma appendNode_old_const {g : Fin nNodes} {b : Bool}
    (hnode : C.node g = NodeKind.const b) :
    appendNode C pad (Fin.castAdd pad g) = NodeKind.const b := by
  simp [appendNode, hnode]

lemma appendNode_old_gate {g : Fin nNodes} {label : GateLabel}
    {l r : Fin nNodes}
    (hnode : C.node g = NodeKind.gate label l r) :
    appendNode C pad (Fin.castAdd pad g) =
      NodeKind.gate label (Fin.castAdd pad l) (Fin.castAdd pad r) := by
  simp [appendNode, hnode]

lemma appendNode_new_const (j : Fin pad) :
    appendNode C pad (Fin.natAdd nNodes j) = NodeKind.const false := by
  simp [appendNode]

lemma appendNode_edge_old_source {u : Fin nNodes}
    {z : Fin (nNodes + pad)}
    (h : nodeEdgeTo (appendNode C pad) (Fin.castAdd pad u) z) :
    ∃ v : Fin nNodes, z = Fin.castAdd pad v ∧ nodeEdgeTo C.node u v := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun k => ?_) z
  · intro h
    cases hnode : C.node i with
    | var j =>
        simp [appendNode, nodeEdgeTo, hnode] at h
    | const b =>
        simp [appendNode, nodeEdgeTo, hnode] at h
    | gate label l r =>
        refine ⟨i, rfl, ?_⟩
        simp [appendNode, nodeEdgeTo, hnode] at h
        simp only [nodeEdgeTo, hnode]
        exact h
  · intro h
    simp [appendNode, nodeEdgeTo] at h

lemma appendNode_edge_old_old_iff (u v : Fin nNodes) :
    nodeEdgeTo (appendNode C pad) (Fin.castAdd pad u) (Fin.castAdd pad v) ↔
      nodeEdgeTo C.node u v := by
  cases hnode : C.node v with
  | var i =>
      simp [appendNode, nodeEdgeTo, hnode]
  | const b =>
      simp [appendNode, nodeEdgeTo, hnode]
  | gate label l r =>
      simp [appendNode, nodeEdgeTo, hnode]

lemma appendNode_no_edge_to_new (u : Fin (nNodes + pad)) (j : Fin pad) :
    ¬nodeEdgeTo (appendNode C pad) u (Fin.natAdd nNodes j) := by
  simp [appendNode, nodeEdgeTo]

lemma appendNode_old_var_iff {g : Fin nNodes} {i : Fin nVars} :
    appendNode C pad (Fin.castAdd pad g) = NodeKind.var i ↔
      C.node g = NodeKind.var i := by
  cases hnode : C.node g <;> simp [appendNode, hnode]

lemma appendNode_no_path_to_new {u : Fin (nNodes + pad)} (j : Fin pad) :
    ¬Relation.TransGen (nodeEdgeTo (appendNode C pad)) u (Fin.natAdd nNodes j) := by
  intro h
  cases h with
  | single h_edge => exact appendNode_no_edge_to_new C pad _ j h_edge
  | tail _ h_edge => exact appendNode_no_edge_to_new C pad _ j h_edge

lemma appendNode_old_isGate_iff {g : Fin nNodes} :
    isGate (appendNode C pad) (Fin.castAdd pad g) ↔ isGate C.node g := by
  cases hnode : C.node g <;> simp [appendNode, isGate, hnode]

lemma appendNode_new_not_isGate (j : Fin pad) :
    ¬isGate (appendNode C pad) (Fin.natAdd nNodes j) := by
  simp [appendNode, isGate]

lemma appendPath_old {g : Fin nNodes} {z : Fin (nNodes + pad)}
    (h : Relation.TransGen (nodeEdgeTo (appendNode C pad)) (Fin.castAdd pad g) z) :
    ∃ v : Fin nNodes, z = Fin.castAdd pad v ∧
      Relation.TransGen (nodeEdgeTo C.node) g v := by
  induction h with
  | single h_edge =>
      rcases appendNode_edge_old_source C pad h_edge with ⟨v, hz, hC⟩
      exact ⟨v, hz, Relation.TransGen.single hC⟩
  | tail h_path h_edge ih =>
      rcases ih with ⟨v, hv, hCv⟩
      have h_edge' := h_edge
      rw [hv] at h_edge'
      rcases appendNode_edge_old_source C pad h_edge' with ⟨w, hw, hC⟩
      exact ⟨w, hw, Relation.TransGen.tail hCv hC⟩

lemma appendAcyclic :
    ∀ z, ¬Relation.TransGen (nodeEdgeTo (appendNode C pad)) z z := by
  intro z
  refine Fin.addCases (fun g => ?_) (fun k => ?_) z
  · intro h
    rcases appendPath_old C pad h with ⟨v, hz, hC⟩
    have hv : v = g := by
      apply Fin.ext
      have hval := congrArg Fin.val hz.symm
      simpa using hval
    subst v
    exact C.acyclic g hC
  · intro h
    exact appendNode_no_path_to_new C pad k h

/-- The circuit `C` with `pad` unreachable `false` constant nodes appended after its nodes. -/
noncomputable def appendCircuit : Circuit (nNodes + pad) nVars where
  node := appendNode C pad
  output := Fin.castAdd pad C.output
  gates := C.gates.map ⟨Fin.castAdd pad, by
    intro a b h
    apply Fin.ext
    simpa using congrArg Fin.val h⟩
  gates_are_gates := by
    intro z hz
    rcases Finset.mem_map.1 hz with ⟨g, hg, rfl⟩
    exact (appendNode_old_isGate_iff C pad).2 (C.gates_are_gates g hg)
  gates_complete := by
    intro z hz
    revert hz
    refine Fin.addCases (fun g => ?_) (fun k => ?_) z
    · intro hz
      apply Finset.mem_map.2
      refine ⟨g, ?_, rfl⟩
      exact C.gates_complete g ((appendNode_old_isGate_iff C pad).1 hz)
    · intro hz
      exact (appendNode_new_not_isGate C pad k hz).elim
  output_in_gates := by
    apply Finset.mem_map.2
    exact ⟨C.output, C.output_in_gates, rfl⟩
  acyclic := appendAcyclic C pad

lemma appendCircuit_eval_old (σ : Fin nVars → Bool) (g : Fin nNodes) :
    (appendCircuit C pad).eval σ (Fin.castAdd pad g) = C.eval σ g := by
  let P : Fin nNodes → Prop := fun v =>
    (appendCircuit C pad).eval σ (Fin.castAdd pad v) = C.eval σ v
  have hP : ∀ v, P v := by
    intro v
    refine (Circuit.circuit_well_founded (C := C)).induction (C := P) v ?_
    intro v ih
    change (appendCircuit C pad).eval σ (Fin.castAdd pad v) = C.eval σ v
    cases hnode : C.node v with
    | var i =>
        rw [Circuit.eval_var_general (C := appendCircuit C pad) (σ := σ)
          (appendNode_old_var C pad hnode)]
        rw [Circuit.eval_var_general (C := C) (σ := σ) hnode]
    | const b =>
        rw [Circuit.eval_const (C := appendCircuit C pad) (σ := σ)
          (appendNode_old_const C pad hnode)]
        rw [Circuit.eval_const (C := C) (σ := σ) hnode]
    | gate label l r =>
        rw [Circuit.eval_gate (C := appendCircuit C pad) (σ := σ)
          (appendNode_old_gate C pad hnode)]
        rw [Circuit.eval_gate (C := C) (σ := σ) hnode]
        congr 1
        · exact ih l (Relation.TransGen.single (by simp [Circuit.edgeTo, hnode]))
        · exact ih r (Relation.TransGen.single (by simp [Circuit.edgeTo, hnode]))
  exact hP g

lemma appendCircuit_preserves_function (σ : Fin nVars → Bool) :
    (appendCircuit C pad).eval σ (appendCircuit C pad).output = C.eval σ C.output := by
  simpa [appendCircuit] using appendCircuit_eval_old C pad σ C.output

lemma appendCircuit_satisfiable_iff :
    (appendCircuit C pad).Satisfiable ↔ C.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (appendCircuit_preserves_function C pad σ).symm ▸ hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, appendCircuit_preserves_function C pad σ ▸ hσ⟩

lemma appendCircuit_oneInputNodePerVar
    (h : OneInputNodePerVar C) :
    OneInputNodePerVar (appendCircuit C pad) := by
  intro i
  refine ⟨Fin.castAdd pad (OneInputNodePerVar.varNode h i), ?_, ?_⟩
  · exact appendNode_old_var C pad (OneInputNodePerVar.varNode_spec h i)
  · intro z hz
    revert hz
    refine Fin.addCases (fun g => ?_) (fun k => ?_) z
    · intro hz
      have hnode : C.node g = NodeKind.var i := by
        have hz' : appendNode C pad (Fin.castAdd pad g) = NodeKind.var i := by
          simpa [appendCircuit] using hz
        exact (appendNode_old_var_iff C pad).1 hz'
      exact congrArg (Fin.castAdd pad)
        (OneInputNodePerVar.varNode_unique h hnode)
    · intro hz
      have hz' : appendNode C pad (Fin.natAdd nNodes k) = NodeKind.var i := by
        simpa [appendCircuit] using hz
      rw [appendNode_new_const C pad k] at hz'
      cases hz'

/-- Appending constant nodes leaves the gate set unchanged. -/
lemma appendCircuit_gates_card :
    (appendCircuit C pad).gates.card = C.gates.card := by
  simp [appendCircuit]

/-- **Exact node accounting for the padding.**  Each appended constant node is a non-gate, so it
contributes exactly one new expanded node and no new fan-out copies.  This lets the padding hit a
prescribed route dimension. -/
lemma appendCircuit_expandedNode_card :
    Fintype.card (ExpandedNode (appendCircuit C pad)) =
      Fintype.card (ExpandedNode C) + pad := by
  rw [expandedNode_card_eq, expandedNode_card_eq, appendCircuit_gates_card]
  omega

/-- Padding to a prescribed power of two fixes the route dimension exactly. -/
lemma appendCircuit_routeDimension_eq_of_card {B : ℕ}
    (h : Fintype.card (ExpandedNode C) + pad = 2 ^ B) :
    RouteDimension (appendCircuit C pad) = B := by
  show Nat.clog 2 (Fintype.card (ExpandedNode (appendCircuit C pad))) = B
  rw [appendCircuit_expandedNode_card, h]
  exact Nat.clog_pow 2 B (by norm_num)

lemma appendCircuit_expandedNode_card_ge (hpad : 17 ≤ pad) :
    17 ≤ Fintype.card (ExpandedNode (appendCircuit C pad)) := by
  rw [appendCircuit_expandedNode_card]
  omega

lemma appendCircuit_routeDimension_ge_five (hpad : 17 ≤ pad) :
    5 ≤ RouteDimension (appendCircuit C pad) := by
  unfold RouteDimension
  have hcard := appendCircuit_expandedNode_card_ge C pad hpad
  have hbase : 5 ≤ Nat.clog 2 17 := by norm_num
  exact hbase.trans (Nat.clog_mono_right 2 hcard)

lemma appendCircuit_routeDimension_pos (hpad : 17 ≤ pad) :
    0 < RouteDimension (appendCircuit C pad) := by
  exact lt_of_lt_of_le (by decide) (appendCircuit_routeDimension_ge_five C pad hpad)

lemma appendCircuit_routeDimension_le_clog_five_mul_nodes :
    RouteDimension (appendCircuit C pad) ≤ Nat.clog 2 (5 * (nNodes + pad)) := by
  exact routeDimension_le_clog_five_mul_nodes (appendCircuit C pad)

lemma appendCircuit_powerWord_card_le_ten_mul_nodes (hpad : 17 ≤ pad) :
    Fintype.card (PowerWord (appendCircuit C pad)) ≤ 10 * (nNodes + pad) := by
  change Fintype.card (Fin (RouteDimension (appendCircuit C pad)) → Bool) ≤
    10 * (nNodes + pad)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hcard : 1 < Fintype.card (ExpandedNode (appendCircuit C pad)) := by
    have h := appendCircuit_expandedNode_card_ge C pad hpad
    omega
  calc
    2 ^ RouteDimension (appendCircuit C pad) ≤
        2 * Fintype.card (ExpandedNode (appendCircuit C pad)) := by
      exact pow_two_clog_le_two_mul hcard
    _ ≤ 2 * (5 * (nNodes + pad)) := by
      exact Nat.mul_le_mul_left 2
        (expandedNode_card_le_five_mul_nodes (appendCircuit C pad))
    _ = 10 * (nNodes + pad) := by ring

lemma appendCircuit_structured_table_domain_card_le (hpad : 17 ≤ pad) :
    Fintype.card
        (Fin (5 * RouteDimension (appendCircuit C pad)) ×
          (Fin (1 * RouteDimension (appendCircuit C pad)) → ZMod 2)) ≤
      250 * (nNodes + pad) ^ 2 := by
  have hclog : Nat.clog 2 (5 * (nNodes + pad)) ≤ 5 * (nNodes + pad) := by
    exact clog_two_le_self _
  have hdim : RouteDimension (appendCircuit C pad) ≤ 5 * (nNodes + pad) := by
    exact (appendCircuit_routeDimension_le_clog_five_mul_nodes C pad).trans hclog
  have hfactor :
      5 * RouteDimension (appendCircuit C pad) ≤ 5 * (5 * (nNodes + pad)) :=
    Nat.mul_le_mul_left 5 hdim
  have hword : 2 ^ RouteDimension (appendCircuit C pad) ≤ 10 * (nNodes + pad) := by
    have hword' := appendCircuit_powerWord_card_le_ten_mul_nodes C pad hpad
    simpa only [PowerWord, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      RouteDimension] using hword'
  calc
    Fintype.card
        (Fin (5 * RouteDimension (appendCircuit C pad)) ×
          (Fin (1 * RouteDimension (appendCircuit C pad)) → ZMod 2)) =
        (5 * RouteDimension (appendCircuit C pad)) *
          2 ^ RouteDimension (appendCircuit C pad) := by
      simp [Fintype.card_prod]
    _ ≤ (5 * (5 * (nNodes + pad))) * (10 * (nNodes + pad)) :=
      Nat.mul_le_mul hfactor hword
    _ = 250 * (nNodes + pad) ^ 2 := by ring

lemma padded_normalized_routeDimension_le_clog_five_mul_nodes
    (C : Circuit nNodes nVars) (pad : ℕ) :
    RouteDimension (appendCircuit (CircuitNormalization.normalizeCircuit C) pad) ≤
      Nat.clog 2 (5 * (nVars + nNodes + pad)) := by
  simpa [Nat.add_assoc] using
    (appendCircuit_routeDimension_le_clog_five_mul_nodes
      (CircuitNormalization.normalizeCircuit C) pad)

lemma padded_normalized_powerWord_card_le_ten_mul_nodes
    (C : Circuit nNodes nVars) (pad : ℕ) (hpad : 17 ≤ pad) :
    Fintype.card (PowerWord
      (appendCircuit (CircuitNormalization.normalizeCircuit C) pad)) ≤
      10 * (nVars + nNodes + pad) := by
  simpa [Nat.add_assoc] using
    (appendCircuit_powerWord_card_le_ten_mul_nodes
      (CircuitNormalization.normalizeCircuit C) pad hpad)

lemma padded_normalized_structured_table_domain_card_le
    (C : Circuit nNodes nVars) (pad : ℕ) (hpad : 17 ≤ pad) :
    Fintype.card
        (Fin (5 * RouteDimension
          (appendCircuit (CircuitNormalization.normalizeCircuit C) pad)) ×
          (Fin (1 * RouteDimension
            (appendCircuit (CircuitNormalization.normalizeCircuit C) pad)) → ZMod 2)) ≤
      250 * (nVars + nNodes + pad) ^ 2 := by
  simpa [Nat.add_assoc] using
    (appendCircuit_structured_table_domain_card_le
      (CircuitNormalization.normalizeCircuit C) pad hpad)

end
end CircuitPadding
end PCP.BGHSV04.TwoIndex
