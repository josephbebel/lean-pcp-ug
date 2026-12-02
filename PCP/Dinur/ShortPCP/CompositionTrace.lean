import PCP.Dinur.ShortPCP.CircuitTraceGraph
import PCP.Dinur.ShortPCP.TwoVariable

/-!
# The global circuit-trace graph for short-PCP composition

For every constraint occurrence of a high-arity Boolean CSP `Psi`, this graph installs the
local constant-alphabet trace gadget from `PCP.Dinur.ShortPCP.CircuitTraceGraph`.  The source
variables are shared vertices, while the input wires of each local circuit carry the
occurrence's claimed local word.  One consistency edge connects every queried source bit to
its corresponding input wire.

The central counting argument charges each rejected edge of the two-variable source
graph either to its own failed consistency edge or, when the local predicate is
false, to one failed edge of that predicate's circuit trace.  At most `q`
source edges charge to one trace edge, giving

`source.unsatCount ≤ q * trace.unsatCount` (`source_unsatCount_le_mul_graph_unsatCount`).

## Main results

* `graph_satisfiable_iff`: for `0 < q`, the trace graph is satisfiable iff the two-variable
  graph of `Psi` is.
* `graph_numEdges_le_five_mul`, `graph_size_le_eight_mul`: when the arity and every predicate
  circuit's variable count are at most `localScale`, the trace graph has at most
  `5 · #constraints · localScale` edges and size at most `8 · localScale` times the size of
  the two-variable graph.
* `source_UNSAT_le_five_mul_graph_UNSAT`, `graph_UNSAT_ge`: the trace graph loses at most a
  factor `5 * localScale` of UNSAT.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace ShortPCPTrace

open ShortPCPSeed

noncomputable section

variable {X : Type*} {q : ℕ}

/-- Constraint-occurrence indices. -/
abbrev ConstraintIndex (Psi : BoolCSP X q) := Fin Psi.constraints.length

/-- All circuit-wire vertices, with a separate fiber for each constraint. -/
abbrev WireVertex (Psi : BoolCSP X q) :=
  Σ j : ConstraintIndex Psi, Fin (Psi.constraintAt j).predicate.numVars

/-- All packed gate-trace vertices, with a separate fiber for each constraint. -/
abbrev GateVertex (Psi : BoolCSP X q) :=
  Σ j : ConstraintIndex Psi,
    Fin ((Psi.constraintAt j).predicate.numVars - q)

/-- Shared source vertices, local circuit wires, and local packed gate traces. -/
abbrev Vertex (Psi : BoolCSP X q) :=
  X ⊕ (WireVertex Psi ⊕ GateVertex Psi)

/-- Indices of consistency edges, gate-coordinate edges, and output edges. -/
abbrev EdgeIndex (Psi : BoolCSP X q) :=
  (ConstraintIndex Psi × Fin q) ⊕
    ((GateVertex Psi × Fin 3) ⊕ ConstraintIndex Psi)

/-- Embed a circuit input index into its full program-wire block. -/
def inputWire (Psi : BoolCSP X q) (j : ConstraintIndex Psi) (i : Fin q) :
    Fin (Psi.constraintAt j).predicate.numVars :=
  ⟨i, lt_of_lt_of_le i.2 (Psi.constraintAt j).predicate.inputs_le⟩

/-- Both endpoints are valid bit symbols and decode to the same Boolean. -/
noncomputable def consistencyRel : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p =>
    CircuitTrace.validBit p.1 = true ∧ CircuitTrace.validBit p.2 = true ∧
      CircuitTrace.decodeBit p.1 = CircuitTrace.decodeBit p.2

@[simp]
theorem mem_consistencyRel {y z : Fin 8} :
    (y, z) ∈ consistencyRel ↔
      CircuitTrace.validBit y = true ∧ CircuitTrace.validBit z = true ∧
        CircuitTrace.decodeBit y = CircuitTrace.decodeBit z := by
  simp [consistencyRel]

/-- The source/local-input consistency edge for occurrence `j`, position `i`. -/
noncomputable def consistencyEdge (Psi : BoolCSP X q)
    (j : ConstraintIndex Psi) (i : Fin q) : ConstraintEdge (Vertex Psi) (Fin 8) where
  fst := Sum.inl ((Psi.constraintAt j).vars i)
  snd := Sum.inr (Sum.inl ⟨j, inputWire Psi j i⟩)
  rel := consistencyRel

/-- A local circuit gate edge placed in its global occurrence fiber. -/
noncomputable def gateEdge (Psi : BoolCSP X q) (t : GateVertex Psi) (r : Fin 3) :
    ConstraintEdge (Vertex Psi) (Fin 8) where
  fst := Sum.inr (Sum.inl ⟨t.1, CircuitTrace.gateWire
    (Psi.constraintAt t.1).predicate t.2 r⟩)
  snd := Sum.inr (Sum.inr t)
  rel := CircuitTrace.gateRel (Psi.constraintAt t.1).predicate t.2 r

/-- A local circuit output edge placed in its global occurrence fiber. -/
noncomputable def outputEdge (Psi : BoolCSP X q) (j : ConstraintIndex Psi) :
    ConstraintEdge (Vertex Psi) (Fin 8) where
  fst := Sum.inr (Sum.inl ⟨j, (Psi.constraintAt j).predicate.output⟩)
  snd := Sum.inr (Sum.inl ⟨j, (Psi.constraintAt j).predicate.output⟩)
  rel := CircuitTrace.outputRel

/-- The edge selected by a global trace-edge index. -/
noncomputable def edge (Psi : BoolCSP X q) :
    EdgeIndex Psi → ConstraintEdge (Vertex Psi) (Fin 8)
  | Sum.inl ji => consistencyEdge Psi ji.1 ji.2
  | Sum.inr (Sum.inl tr) => gateEdge Psi tr.1 tr.2
  | Sum.inr (Sum.inr j) => outputEdge Psi j

/-- The global `Fin 8` circuit-trace graph. -/
noncomputable def graph (Psi : BoolCSP X q) : ConstraintGraph (Vertex Psi) (Fin 8) where
  edges := (Finset.univ : Finset (EdgeIndex Psi)).val.map (edge Psi)

@[simp]
theorem graph_numEdges (Psi : BoolCSP X q) :
    (graph Psi).numEdges = Fintype.card (EdgeIndex Psi) := by
  simp [graph, ConstraintGraph.numEdges]

theorem graph_numEdges_pos (Psi : BoolCSP X q)
    (hconstraints : 0 < Psi.constraints.length) (hq : 0 < q) :
    0 < (graph Psi).numEdges := by
  rw [graph_numEdges]
  apply Fintype.card_pos_iff.mpr
  exact ⟨Sum.inl (⟨⟨0, hconstraints⟩, ⟨0, hq⟩⟩)⟩

/-- The global assignment induced by a source assignment `sigma`: run every predicate circuit
on its queried local word and pack each gate trace. -/
def lift (Psi : BoolCSP X q) (sigma : X → Bool) : Assignment (Vertex Psi) (Fin 8)
  | Sum.inl x => CircuitTrace.encodeBit (sigma x)
  | Sum.inr (Sum.inl w) => CircuitTrace.encodeBit
      ((Psi.constraintAt w.1).predicate.value
        (fun i => sigma ((Psi.constraintAt w.1).vars i)) w.2)
  | Sum.inr (Sum.inr t) => CircuitTrace.packBits fun r =>
      (Psi.constraintAt t.1).predicate.value
        (fun i => sigma ((Psi.constraintAt t.1).vars i))
        (CircuitTrace.gateWire (Psi.constraintAt t.1).predicate t.2 r)

theorem consistencyEdge_satisfies_lift (Psi : BoolCSP X q) (sigma : X → Bool)
    (j : ConstraintIndex Psi) (i : Fin q) :
    SatisfiesEdge (lift Psi sigma) (consistencyEdge Psi j i) := by
  unfold SatisfiesEdge consistencyEdge
  rw [mem_consistencyRel]
  refine ⟨CircuitTrace.validBit_encodeBit _, CircuitTrace.validBit_encodeBit _, ?_⟩
  simp only [lift, CircuitTrace.decodeBit_encodeBit]
  rw [(Psi.constraintAt j).predicate.value_input]
  rfl

theorem gateEdge_satisfies_lift (Psi : BoolCSP X q) (sigma : X → Bool)
    (t : GateVertex Psi) (r : Fin 3) :
    SatisfiesEdge (lift Psi sigma) (gateEdge Psi t r) := by
  unfold SatisfiesEdge gateEdge
  rw [CircuitTrace.mem_gateRel]
  refine ⟨CircuitTrace.validBit_encodeBit _, ?_, ?_⟩
  · simp [lift]
  · exact CircuitTrace.gateAccept_lift (Psi.constraintAt t.1).predicate
      (fun i => sigma ((Psi.constraintAt t.1).vars i)) t.2

theorem outputEdge_satisfies_lift (Psi : BoolCSP X q) (sigma : X → Bool)
    (j : ConstraintIndex Psi) (h : (Psi.constraintAt j).Satisfies sigma) :
    SatisfiesEdge (lift Psi sigma) (outputEdge Psi j) := by
  unfold SatisfiesEdge outputEdge
  rw [CircuitTrace.mem_outputRel]
  refine ⟨CircuitTrace.validBit_encodeBit _, ?_⟩
  simpa [lift, BoolConstraint.Satisfies, PCP.Circuit.satByInput]
    using h

theorem graph_satisfies_lift (Psi : BoolCSP X q) (sigma : X → Bool)
    (h : Psi.Satisfies sigma) : (graph Psi).Satisfies (lift Psi sigma) := by
  intro e he
  rw [graph, Multiset.mem_map] at he
  obtain ⟨idx, _hidx, rfl⟩ := he
  rcases idx with ji | tr
  · exact consistencyEdge_satisfies_lift Psi sigma ji.1 ji.2
  · rcases tr with tr | j
    · exact gateEdge_satisfies_lift Psi sigma tr.1 tr.2
    · exact outputEdge_satisfies_lift Psi sigma j (h j)

theorem graph_satisfiable_of_csp (Psi : BoolCSP X q) (h : Psi.Satisfiable) :
    (graph Psi).Satisfiable := by
  obtain ⟨sigma, hsigma⟩ := h
  exact ⟨lift Psi sigma, graph_satisfies_lift Psi sigma hsigma⟩

/-- Restrict a global trace assignment to one local circuit gadget. -/
def localAssignment (Psi : BoolCSP X q) (tau : Assignment (Vertex Psi) (Fin 8))
    (j : ConstraintIndex Psi) :
    Assignment (CircuitTrace.Vertex (Psi.constraintAt j).predicate) (Fin 8)
  | Sum.inl w => tau (Sum.inr (Sum.inl ⟨j, w⟩))
  | Sum.inr t => tau (Sum.inr (Sum.inr ⟨j, t⟩))

/-- The local word claimed by occurrence `j`. -/
def decodedWord (Psi : BoolCSP X q) (tau : Assignment (Vertex Psi) (Fin 8))
    (j : ConstraintIndex Psi) : Fin q → Bool :=
  fun i => CircuitTrace.decodeBit (tau (Sum.inr (Sum.inl ⟨j, inputWire Psi j i⟩)))

/-- Decode a global trace assignment to the source two-variable graph. -/
def decodeTwoVariable (Psi : BoolCSP X q) (tau : Assignment (Vertex Psi) (Fin 8)) :
    Assignment (TwoVariableVertex Psi) (TwoVariableSymbol q)
  | Sum.inl x => Sum.inl (CircuitTrace.decodeBit (tau (Sum.inl x)))
  | Sum.inr j => Sum.inr (decodedWord Psi tau j)

theorem inputOfAssignment_localAssignment (Psi : BoolCSP X q)
    (tau : Assignment (Vertex Psi) (Fin 8)) (j : ConstraintIndex Psi) :
    CircuitTrace.inputOfAssignment (Psi.constraintAt j).predicate
        (localAssignment Psi tau j) = decodedWord Psi tau j := by
  funext i
  rfl

theorem local_gateEdge_satisfies_iff (Psi : BoolCSP X q)
    (tau : Assignment (Vertex Psi) (Fin 8)) (t : GateVertex Psi) (r : Fin 3) :
    SatisfiesEdge (localAssignment Psi tau t.1)
        (CircuitTrace.gateEdge (Psi.constraintAt t.1).predicate t.2 r) ↔
      SatisfiesEdge tau (gateEdge Psi t r) := by
  rfl

theorem local_outputEdge_satisfies_iff (Psi : BoolCSP X q)
    (tau : Assignment (Vertex Psi) (Fin 8)) (j : ConstraintIndex Psi) :
    SatisfiesEdge (localAssignment Psi tau j)
        (CircuitTrace.outputEdge (Psi.constraintAt j).predicate) ↔
      SatisfiesEdge tau (outputEdge Psi j) := by
  rfl

theorem local_circuit_satisfies_of_edges (Psi : BoolCSP X q)
    (tau : Assignment (Vertex Psi) (Fin 8)) (j : ConstraintIndex Psi)
    (hgate : ∀ t : Fin ((Psi.constraintAt j).predicate.numVars - q), ∀ r : Fin 3,
      SatisfiesEdge tau (gateEdge Psi ⟨j, t⟩ r))
    (hout : SatisfiesEdge tau (outputEdge Psi j)) :
    (Psi.constraintAt j).predicate.satByInput (decodedWord Psi tau j) := by
  have hlocal : (CircuitTrace.graph (Psi.constraintAt j).predicate).Satisfies
      (localAssignment Psi tau j) := by
    intro e he
    simp only [CircuitTrace.graph, Multiset.mem_add, Multiset.mem_map,
      Multiset.mem_singleton] at he
    rcases he with ⟨tr, _htr, rfl⟩ | rfl
    · exact (local_gateEdge_satisfies_iff Psi tau ⟨j, tr.1⟩ tr.2).mpr
        (hgate tr.1 tr.2)
    · exact (local_outputEdge_satisfies_iff Psi tau j).mpr hout
  have hsat := CircuitTrace.circuit_satisfies_of_graph_satisfies
    (Psi.constraintAt j).predicate (localAssignment Psi tau j) hlocal
  simpa [inputOfAssignment_localAssignment] using hsat

/-- If occurrence `j`'s claimed word rejects its circuit, some gate or output
edge in that same occurrence fiber is rejected. -/
theorem exists_rejected_local_edge_of_predicate_reject (Psi : BoolCSP X q)
    (tau : Assignment (Vertex Psi) (Fin 8)) (j : ConstraintIndex Psi)
    (hpred : ¬ (Psi.constraintAt j).predicate.satByInput (decodedWord Psi tau j)) :
    ∃ idx : (Fin ((Psi.constraintAt j).predicate.numVars - q) × Fin 3) ⊕ Unit,
      match idx with
      | Sum.inl tr => ¬ SatisfiesEdge tau (gateEdge Psi ⟨j, tr.1⟩ tr.2)
      | Sum.inr _ => ¬ SatisfiesEdge tau (outputEdge Psi j) := by
  by_contra hnone
  apply hpred
  exact local_circuit_satisfies_of_edges Psi tau j
    (fun t r => by
      by_contra hbad
      exact hnone ⟨Sum.inl (t, r), hbad⟩)
    (by
      by_contra hbad
      exact hnone ⟨Sum.inr (), hbad⟩)

/-- The occurrence owning a global trace edge. -/
def edgeOwner (Psi : BoolCSP X q) : EdgeIndex Psi → ConstraintIndex Psi
  | Sum.inl ji => ji.1
  | Sum.inr (Sum.inl tr) => tr.1.1
  | Sum.inr (Sum.inr j) => j

/-- Every rejected source edge charges to a rejected global trace edge owned by
the same constraint occurrence. -/
theorem exists_rejected_trace_edge_of_source_edge (Psi : BoolCSP X q)
    (tau : Assignment (Vertex Psi) (Fin 8)) (j : ConstraintIndex Psi) (i : Fin q)
    (hsource : ¬ SatisfiesEdge (decodeTwoVariable Psi tau)
      (twoVariableEdge Psi j i)) :
    ∃ idx : EdgeIndex Psi, edgeOwner Psi idx = j ∧
      ¬ SatisfiesEdge tau (edge Psi idx) := by
  by_cases hcons : SatisfiesEdge tau (consistencyEdge Psi j i)
  · have hcons' :
        CircuitTrace.decodeBit (tau (Sum.inl ((Psi.constraintAt j).vars i))) =
          decodedWord Psi tau j i := by
      unfold SatisfiesEdge consistencyEdge at hcons
      rw [mem_consistencyRel] at hcons
      exact hcons.2.2
    have hpred :
        ¬ (Psi.constraintAt j).predicate.satByInput (decodedWord Psi tau j) := by
      intro hsat
      apply hsource
      change
        (Sum.inl (CircuitTrace.decodeBit (tau (Sum.inl ((Psi.constraintAt j).vars i)))),
          Sum.inr (decodedWord Psi tau j)) ∈ twoVariableRel (Psi.constraintAt j) i
      rw [mem_twoVariableRel]
      exact ⟨hsat, hcons'.symm⟩
    obtain ⟨idx, hidx⟩ := exists_rejected_local_edge_of_predicate_reject Psi tau j hpred
    rcases idx with tr | u
    · exact ⟨Sum.inr (Sum.inl (⟨j, tr.1⟩, tr.2)), rfl, hidx⟩
    · exact ⟨Sum.inr (Sum.inr j), rfl, hidx⟩
  · exact ⟨Sum.inl (j, i), rfl, hcons⟩

/-- Assignment-level charging bound: at most the `q` source positions of one
occurrence can charge to the same rejected trace edge. -/
theorem source_unsatCount_le_mul_graph_unsatCount [Fintype X] [DecidableEq X]
    (Psi : BoolCSP X q) (tau : Assignment (Vertex Psi) (Fin 8)) :
    (twoVariableGraph Psi).unsatCount (decodeTwoVariable Psi tau) ≤
      q * (graph Psi).unsatCount tau := by
  classical
  let badSource : Finset (ConstraintIndex Psi × Fin q) :=
    Finset.univ.filter fun ji =>
      ¬ SatisfiesEdge (decodeTwoVariable Psi tau) (twoVariableEdge Psi ji.1 ji.2)
  let badTrace : Finset (EdgeIndex Psi) :=
    Finset.univ.filter fun idx => ¬ SatisfiesEdge tau (edge Psi idx)
  have hexists : ∀ ji ∈ badSource, ∃ idx ∈ badTrace, edgeOwner Psi idx = ji.1 := by
    intro ji hji
    have hreject : ¬ SatisfiesEdge (decodeTwoVariable Psi tau)
        (twoVariableEdge Psi ji.1 ji.2) := by
      simpa [badSource] using hji
    obtain ⟨idx, howner, hidx⟩ :=
      exists_rejected_trace_edge_of_source_edge Psi tau ji.1 ji.2 hreject
    exact ⟨idx, by simp [badTrace, hidx], howner⟩
  let charge : {ji // ji ∈ badSource} → {idx // idx ∈ badTrace} × Fin q :=
    fun ji =>
      (⟨Classical.choose (hexists ji.1 ji.2),
        (Classical.choose_spec (hexists ji.1 ji.2)).1⟩, ji.1.2)
  have hcharge_owner (ji : {ji // ji ∈ badSource}) :
      edgeOwner Psi (charge ji).1.1 = ji.1.1 :=
    (Classical.choose_spec (hexists ji.1 ji.2)).2
  have hinj : Function.Injective charge := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · calc
        a.1.1 = edgeOwner Psi (charge a).1.1 := (hcharge_owner a).symm
        _ = edgeOwner Psi (charge b).1.1 := by rw [congrArg Prod.fst hab]
        _ = b.1.1 := hcharge_owner b
    · simpa [charge] using congrArg Prod.snd hab
  have hcard := Fintype.card_le_of_injective charge hinj
  have hbadSource :
      (twoVariableGraph Psi).unsatCount (decodeTwoVariable Psi tau) = badSource.card := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges twoVariableGraph badSource
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  have hbadTrace : (graph Psi).unsatCount tau = badTrace.card := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges graph badTrace
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hbadSource, hbadTrace]
  simpa [Nat.mul_comm] using hcard

theorem source_satisfiable_of_graph_satisfiable [Fintype X] [DecidableEq X]
    (Psi : BoolCSP X q) (h : (graph Psi).Satisfiable) :
    (twoVariableGraph Psi).Satisfiable := by
  obtain ⟨tau, htau⟩ := h
  refine ⟨decodeTwoVariable Psi tau,
    ((twoVariableGraph Psi).satisfies_iff_unsatCount_eq_zero _).mpr ?_⟩
  have hzero : (graph Psi).unsatCount tau = 0 :=
    ((graph Psi).satisfies_iff_unsatCount_eq_zero tau).mp htau
  have hle := source_unsatCount_le_mul_graph_unsatCount Psi tau
  rw [hzero, Nat.mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The global trace graph is satisfiable exactly when the source two-variable
graph is, for positive arity. -/
theorem graph_satisfiable_iff [Fintype X] [DecidableEq X]
    (Psi : BoolCSP X q) (hq : 0 < q) :
    (graph Psi).Satisfiable ↔ (twoVariableGraph Psi).Satisfiable := by
  rw [twoVariableGraph_satisfiable_iff Psi hq]
  exact ⟨fun h => source_satisfiable_of_graph_satisfiable Psi h |>
      (twoVariableGraph_satisfiable_iff Psi hq).mp,
    graph_satisfiable_of_csp Psi⟩

/-! ## Cardinality and gap bounds -/

theorem wireVertex_card_le (Psi : BoolCSP X q) (localScale : ℕ)
    (hpredicateScale : ∀ c ∈ Psi.constraints, c.predicate.numVars ≤ localScale) :
    Fintype.card (WireVertex Psi) ≤ Psi.constraints.length * localScale := by
  rw [show Fintype.card (WireVertex Psi) =
      ∑ j : ConstraintIndex Psi, (Psi.constraintAt j).predicate.numVars by
    simp [WireVertex]]
  calc
    (∑ j : ConstraintIndex Psi, (Psi.constraintAt j).predicate.numVars)
        ≤ ∑ _j : ConstraintIndex Psi, localScale := by
          apply Finset.sum_le_sum
          intro j _hj
          exact hpredicateScale (Psi.constraintAt j) (List.get_mem _ _)
    _ = Psi.constraints.length * localScale := by simp

theorem gateVertex_card_le (Psi : BoolCSP X q) (localScale : ℕ)
    (hpredicateScale : ∀ c ∈ Psi.constraints, c.predicate.numVars ≤ localScale) :
    Fintype.card (GateVertex Psi) ≤ Psi.constraints.length * localScale := by
  rw [show Fintype.card (GateVertex Psi) =
      ∑ j : ConstraintIndex Psi, ((Psi.constraintAt j).predicate.numVars - q) by
    simp [GateVertex]]
  calc
    (∑ j : ConstraintIndex Psi, ((Psi.constraintAt j).predicate.numVars - q))
        ≤ ∑ _j : ConstraintIndex Psi, localScale := by
          apply Finset.sum_le_sum
          intro j _hj
          exact (Nat.sub_le _ _).trans
            (hpredicateScale (Psi.constraintAt j) (List.get_mem _ _))
    _ = Psi.constraints.length * localScale := by simp

theorem graph_numEdges_le_five_mul (Psi : BoolCSP X q) (localScale : ℕ)
    (hscale : 1 ≤ localScale) (hqScale : q ≤ localScale)
    (hpredicateScale : ∀ c ∈ Psi.constraints, c.predicate.numVars ≤ localScale) :
    (graph Psi).numEdges ≤ 5 * Psi.constraints.length * localScale := by
  rw [graph_numEdges]
  have hgate := gateVertex_card_le Psi localScale hpredicateScale
  simp only [EdgeIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hqmul : Psi.constraints.length * q ≤
      Psi.constraints.length * localScale := Nat.mul_le_mul_left _ hqScale
  have hm : Psi.constraints.length ≤ Psi.constraints.length * localScale := by
    simpa using Nat.mul_le_mul_left Psi.constraints.length hscale
  calc
    Psi.constraints.length * q +
        (Fintype.card (GateVertex Psi) * 3 + Psi.constraints.length)
        ≤ Psi.constraints.length * localScale +
            (Psi.constraints.length * localScale * 3 +
              Psi.constraints.length * localScale) := by
          exact Nat.add_le_add hqmul
            (Nat.add_le_add (Nat.mul_le_mul_right 3 hgate) hm)
    _ = 5 * Psi.constraints.length * localScale := by ring

theorem graph_size_le_eight_mul [Fintype X] (Psi : BoolCSP X q) (localScale : ℕ)
    (hscale : 1 ≤ localScale) (hqScale : q ≤ localScale)
    (hpredicateScale : ∀ c ∈ Psi.constraints, c.predicate.numVars ≤ localScale) :
    (graph Psi).size ≤
      8 * localScale * (twoVariableGraph Psi).size := by
  have hwire := wireVertex_card_le Psi localScale hpredicateScale
  have hgate := gateVertex_card_le Psi localScale hpredicateScale
  have hedge := graph_numEdges_le_five_mul Psi localScale hscale hqScale hpredicateScale
  rw [twoVariableGraph_size]
  unfold ConstraintGraph.size
  simp only [Vertex, Fintype.card_sum]
  change Fintype.card X +
      (Fintype.card (WireVertex Psi) + Fintype.card (GateVertex Psi)) +
      (graph Psi).edges.card ≤
    8 * localScale *
      (Fintype.card X + Psi.constraints.length + Psi.constraints.length * q)
  change (graph Psi).edges.card ≤ 5 * Psi.constraints.length * localScale at hedge
  let sourceSize := Fintype.card X + Psi.constraints.length + Psi.constraints.length * q
  have hmSource : Psi.constraints.length ≤ sourceSize := by
    dsimp [sourceSize]
    omega
  have hxSource : Fintype.card X ≤ sourceSize := by
    dsimp [sourceSize]
    omega
  have hsourceL : sourceSize ≤ localScale * sourceSize := by
    simpa [Nat.mul_comm] using
      Nat.mul_le_mul_left sourceSize hscale
  have hxLSource : Fintype.card X ≤ localScale * sourceSize :=
    hxSource.trans hsourceL
  have hmLSource' : Psi.constraints.length * localScale ≤
      localScale * sourceSize := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left localScale hmSource
  calc
    Fintype.card X +
        (Fintype.card (WireVertex Psi) + Fintype.card (GateVertex Psi)) +
        (graph Psi).edges.card
        ≤ Fintype.card X +
            (Psi.constraints.length * localScale + Psi.constraints.length * localScale) +
            5 * Psi.constraints.length * localScale := by
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add hwire hgate) _)
            hedge
    _ ≤ localScale * sourceSize +
          (localScale * sourceSize + localScale * sourceSize) +
          5 * (localScale * sourceSize) := by
        exact Nat.add_le_add
          (Nat.add_le_add hxLSource (Nat.add_le_add hmLSource' hmLSource'))
          (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 5 hmLSource')
    _ = 8 * localScale * sourceSize := by ring
    _ = 8 * localScale *
        (Fintype.card X + Psi.constraints.length + Psi.constraints.length * q) := by rfl

/-- The global trace graph loses at most a factor `5 * localScale` of UNSAT:
`UNSAT (twoVariableGraph Psi) ≤ 5 · localScale · UNSAT (graph Psi)`.
The factor `q` in the assignment-level charge cancels against the `q` source
edges per constraint occurrence. -/
theorem source_UNSAT_le_five_mul_graph_UNSAT [Fintype X] [DecidableEq X]
    (Psi : BoolCSP X q) (hconstraints : 0 < Psi.constraints.length) (hq : 0 < q)
    (localScale : ℕ) (hscale : 1 ≤ localScale) (hqScale : q ≤ localScale)
    (hpredicateScale : ∀ c ∈ Psi.constraints, c.predicate.numVars ≤ localScale) :
    (twoVariableGraph Psi).UNSAT ≤
      (5 * localScale : ℕ) * (graph Psi).UNSAT := by
  let Gs := twoVariableGraph Psi
  let Gt := graph Psi
  obtain ⟨tau, htau⟩ := Gt.exists_unsatFracOn_eq_UNSAT
  have hcount := source_unsatCount_le_mul_graph_unsatCount Psi tau
  have hsource := Gs.UNSAT_le (decodeTwoVariable Psi tau)
  have hEtNat : Gt.numEdges ≤ 5 * Psi.constraints.length * localScale :=
    graph_numEdges_le_five_mul Psi localScale hscale hqScale hpredicateScale
  have hEsNat : Gs.numEdges = Psi.constraints.length * q :=
    twoVariableGraph_numEdges Psi
  have hEtPosNat : 0 < Gt.numEdges := graph_numEdges_pos Psi hconstraints hq
  have hm : (0 : ℝ) < Psi.constraints.length := by exact_mod_cast hconstraints
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hEt : (0 : ℝ) < Gt.numEdges := by exact_mod_cast hEtPosNat
  have hEtBound : (Gt.numEdges : ℝ) ≤
      5 * (Psi.constraints.length : ℝ) * localScale := by
    exact_mod_cast hEtNat
  have hcountR : ((Gs.unsatCount (decodeTwoVariable Psi tau) : ℕ) : ℝ) ≤
      q * ((Gt.unsatCount tau : ℕ) : ℝ) := by
    exact_mod_cast hcount
  calc
    Gs.UNSAT ≤ Gs.unsatFracOn (decodeTwoVariable Psi tau) := hsource
    _ ≤ (q : ℝ) * (Gt.unsatCount tau : ℝ) /
        ((Psi.constraints.length : ℝ) * q) := by
      rw [ConstraintGraph.unsatFracOn, hEsNat, Nat.cast_mul]
      exact div_le_div_of_nonneg_right hcountR (mul_pos hm hqR).le
    _ = (Gt.unsatCount tau : ℝ) / (Psi.constraints.length : ℝ) := by
      field_simp [hm.ne', hqR.ne']
    _ ≤ (5 * localScale : ℕ) * Gt.unsatFracOn tau := by
      unfold ConstraintGraph.unsatFracOn
      have hcountNonneg : (0 : ℝ) ≤ Gt.unsatCount tau := by positivity
      rw [show ((5 * localScale : ℕ) : ℝ) *
          ((Gt.unsatCount tau : ℝ) / (Gt.numEdges : ℝ)) =
          (((5 * localScale : ℕ) : ℝ) * (Gt.unsatCount tau : ℝ)) /
            (Gt.numEdges : ℝ) by ring]
      rw [div_le_div_iff₀ hm hEt]
      calc
        (Gt.unsatCount tau : ℝ) * (Gt.numEdges : ℝ)
            ≤ (Gt.unsatCount tau : ℝ) *
                (5 * (Psi.constraints.length : ℝ) * localScale) :=
          mul_le_mul_of_nonneg_left hEtBound hcountNonneg
        _ = (((5 * localScale : ℕ) : ℝ) * (Gt.unsatCount tau : ℝ)) *
            (Psi.constraints.length : ℝ) := by push_cast; ring
    _ = (5 * localScale : ℕ) * Gt.UNSAT := by rw [htau]

/-- The UNSAT lower bound used by the composition step:
`UNSAT (twoVariableGraph Psi) / (5 · localScale) ≤ UNSAT (graph Psi)`. -/
theorem graph_UNSAT_ge [Fintype X] [DecidableEq X]
    (Psi : BoolCSP X q) (hconstraints : 0 < Psi.constraints.length) (hq : 0 < q)
    (localScale : ℕ) (hscale : 1 ≤ localScale) (hqScale : q ≤ localScale)
    (hpredicateScale : ∀ c ∈ Psi.constraints, c.predicate.numVars ≤ localScale) :
    (1 : ℝ) / (5 * localScale) * (twoVariableGraph Psi).UNSAT ≤
      (graph Psi).UNSAT := by
  have hrel := source_UNSAT_le_five_mul_graph_UNSAT Psi hconstraints hq
    localScale hscale hqScale hpredicateScale
  have hden : (0 : ℝ) < 5 * localScale := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hden]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hrel

end
end ShortPCPTrace
end ConstraintGraph
end
end PCP.Dinur
