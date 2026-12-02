import PCP.BGHSV04.Circuit.Depth
import PCP.BGHSV04.Routing.Carriers
import PCP.BGHSV04.Fanout.Chain

/-!
# Fan-out-two circuit from copy chains

This file realizes the copy-chain expansion of `TwoIndex.FanoutChain` as a two-index circuit.
Original nodes are retained; every gate input incidence gets a projection node that copies its
source node, the copies of one source forming a chain; and every projection node receives a
private `true` constant as its second input.  A rank function (`expandedRank`) that strictly increases
from each node to the nodes reading it gives acyclicity.  The file builds the circuit `fanoutCircuit` and proves that it computes
the same function (`fanoutCircuit_preserves_function`) with wire out-degree at most two
(`fanoutCircuit_wireOutDegree_le_two`).
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

noncomputable section

open Classical

open FanoutChain

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The gate input incidences of `C`: pairs of a gate and an input position. -/
abbrev Incidence := CircuitInputIncidence C
/-- The copy nodes: one per gate input incidence, grouped into chains by source node. -/
abbrev Copy := FanoutChain.Copy (incidenceSource C)
/-- The nodes of the expanded circuit: original nodes, copy (projection) nodes, and one `true`
constant node per copy. -/
abbrev ExpandedNode := Fin nNodes ⊕ Copy C ⊕ Copy C

/-- A numbering of the expanded nodes by `Fin`. -/
noncomputable def expandedEquiv : ExpandedNode C ≃ Fin (Fintype.card (ExpandedNode C)) :=
  Fintype.equivFin _

/-- The index of an original node in the expanded circuit. -/
def originalIndex (v : Fin nNodes) : Fin (Fintype.card (ExpandedNode C)) :=
  expandedEquiv C (Sum.inl v)

/-- The index of the projection node of a copy. -/
def copyNodeIndex (z : Copy C) : Fin (Fintype.card (ExpandedNode C)) :=
  expandedEquiv C (Sum.inr (Sum.inl z))

/-- The index of the `true` constant node attached to a copy. -/
def unitNodeIndex (z : Copy C) : Fin (Fintype.card (ExpandedNode C)) :=
  expandedEquiv C (Sum.inr (Sum.inr z))

/-- The input incidence `(g, j)` of a gate `g`. -/
def gateIncidence (g : Fin nNodes) (hg : g ∈ C.gates) (j : Fin 2) : Incidence C :=
  (⟨g, hg⟩, j)

/-- The preceding copy in the chain of the same source node. -/
def previousCopy (z : Copy C) (hz : z.2.1 ≠ 0) : Copy C :=
  ⟨z.1, ⟨z.2.1 - 1, by
    have hzpos : 0 < z.2.1 := Nat.pos_of_ne_zero hz
    omega⟩⟩

/-- The node read by a copy: the source node itself for the first copy, and the preceding copy
otherwise. -/
def copyParent (z : Copy C) : ExpandedNode C :=
  if hz : z.2.1 = 0 then
    Sum.inl z.1
  else
    Sum.inr (Sum.inl (previousCopy C z hz))

/-- The binary gate label returning its first input. -/
def projectionLabel : GateLabel := fun x _ => x

/-- The expanded node kind of an original node: variables and constants are unchanged, and a
gate reads the copies assigned to its two input incidences instead of its original inputs. -/
def originalNodeKind (g : Fin nNodes) : NodeKind (Fintype.card (ExpandedNode C)) nVars :=
  match hnode : C.node g with
  | NodeKind.var i => NodeKind.var i
  | NodeKind.const b => NodeKind.const b
  | NodeKind.gate l _ _ =>
      let hg : g ∈ C.gates := C.gates_complete g (by
        simp [isGate, hnode])
      let e₀ := gateIncidence C g hg 0
      let e₁ := gateIncidence C g hg 1
      NodeKind.gate l (copyNodeIndex C (copyIndex (incidenceSource C) e₀))
        (copyNodeIndex C (copyIndex (incidenceSource C) e₁))

lemma originalNodeKind_var {g : Fin nNodes} {i : Fin nVars}
    (hnode : C.node g = NodeKind.var i) :
    originalNodeKind C g = NodeKind.var i := by
  unfold originalNodeKind
  split
  · rename_i i' heq
    have hEq := hnode.symm.trans heq
    cases hEq
    rfl
  · rename_i b' heq
    have hEq := hnode.symm.trans heq
    cases hEq
  · rename_i l' left' right' heq
    have hEq := hnode.symm.trans heq
    cases hEq

lemma originalNodeKind_const {g : Fin nNodes} {b : Bool}
    (hnode : C.node g = NodeKind.const b) :
    originalNodeKind C g = NodeKind.const b := by
  unfold originalNodeKind
  split
  · rename_i i' heq
    have hEq := hnode.symm.trans heq
    cases hEq
  · rename_i b' heq
    have hEq := hnode.symm.trans heq
    cases hEq
    rfl
  · rename_i l' left' right' heq
    have hEq := hnode.symm.trans heq
    cases hEq

lemma originalNodeKind_gate {g : Fin nNodes} {l : GateLabel} {u v : Fin nNodes}
    (hnode : C.node g = NodeKind.gate l u v) :
    originalNodeKind C g =
      let hg : g ∈ C.gates := C.gates_complete g (by
        simp [isGate, hnode])
      NodeKind.gate l
        (copyNodeIndex C
          (copyIndex (incidenceSource C) (gateIncidence C g hg 0)))
        (copyNodeIndex C
        (copyIndex (incidenceSource C) (gateIncidence C g hg 1))) := by
  unfold originalNodeKind
  split
  · rename_i i' heq
    have hEq := hnode.symm.trans heq
    cases hEq
  · rename_i b' heq
    have hEq := hnode.symm.trans heq
    cases hEq
  · rename_i l' left' right' heq
    have hEq := hnode.symm.trans heq
    cases hEq
    rfl

/-- The node kind of an expanded node: original nodes as in `originalNodeKind`, a copy is the
projection gate of its parent and its `true` constant, and the unit nodes are the constant
`true`. -/
def expandedNodeKind : ExpandedNode C → NodeKind (Fintype.card (ExpandedNode C)) nVars
  | Sum.inl g => originalNodeKind C g
  | Sum.inr (Sum.inl z) =>
      NodeKind.gate projectionLabel (expandedEquiv C (copyParent C z)) (unitNodeIndex C z)
  | Sum.inr (Sum.inr _) => NodeKind.const true

/-- The node function of the expanded circuit, read through `expandedEquiv`. -/
def expandedNode (i : Fin (Fintype.card (ExpandedNode C))) :
    NodeKind (Fintype.card (ExpandedNode C)) nVars :=
  expandedNodeKind C ((expandedEquiv C).symm i)

/-- The rank multiplier: one more than the number of input incidences of `C`. -/
def rankBase : ℕ := Fintype.card (Incidence C) + 1

/-- A rank on expanded nodes that increases along every edge: `rankBase * inDepth v` for an
original node, plus the chain position plus one for a copy, and `0` for a unit node. -/
def expandedRank : ExpandedNode C → ℕ
  | Sum.inl v => rankBase C * inDepth (C := C) v
  | Sum.inr (Sum.inl z) =>
      rankBase C * inDepth (C := C) z.1 + z.2.1 + 1
  | Sum.inr (Sum.inr _) => 0

lemma copyIndex_lt_rankBase (z : Copy C) : z.2.1 < rankBase C := by
  have hfiber :
      Fintype.card (sourceFiber (incidenceSource C) z.1) ≤ Fintype.card (Incidence C) :=
    Fintype.card_le_of_injective (fun e => e.1) Subtype.val_injective
  have hz := z.2.isLt
  dsimp [rankBase]
  omega

/-- `u` is an input of `v` in the expanded circuit. -/
def expandedNodeEdge (u v : ExpandedNode C) : Prop :=
  nodeEdgeTo (expandedNode C)
    (expandedEquiv C u) (expandedEquiv C v)

lemma expandedNodeEdge_rank_lt {u v : ExpandedNode C}
    (h : expandedNodeEdge C u v) :
    expandedRank C u < expandedRank C v := by
  cases v with
  | inl g =>
    cases hnode : C.node g with
    | var i =>
      simp [expandedNodeEdge, expandedNode, expandedNodeKind,
        originalNodeKind_var (C := C) hnode, nodeEdgeTo] at h
    | const b =>
      simp [expandedNodeEdge, expandedNode, expandedNodeKind,
        originalNodeKind_const (C := C) hnode, nodeEdgeTo] at h
    | gate l left right =>
      let hg : g ∈ C.gates := C.gates_complete g (by
        simp [isGate, hnode])
      have hcopy_rank : ∀ (j : Fin 2),
          expandedRank C
              (Sum.inr (Sum.inl (copyIndex (incidenceSource C)
                (gateIncidence C g hg j)))) <
            expandedRank C (Sum.inl g) := by
        intro j
        let e := gateIncidence C g hg j
        have hEdge : C.edgeTo (incidenceSource C e) (incidenceTarget C e) :=
          incidenceSource_edgeTo C e
        have hDepth : inDepth (C := C) (incidenceSource C e) <
            inDepth (C := C) (incidenceTarget C e) :=
          inDepth_lt_of_edgeTo hEdge
        have hTarget : incidenceTarget C e = g := by
          simp [incidenceTarget, e, gateIncidence]
        have hcopy_source :
            (copyIndex (incidenceSource C) e).1 = incidenceSource C e := by
          rfl
        have hDepth' : inDepth (C := C) (copyIndex (incidenceSource C) e).1 <
            inDepth (C := C) g := by
          calc
            inDepth (C := C) (copyIndex (incidenceSource C) e).1 =
                inDepth (C := C) (incidenceSource C e) := by rw [hcopy_source]
            _ < inDepth (C := C) (incidenceTarget C e) := hDepth
            _ = inDepth (C := C) g := by rw [hTarget]
        have hFiber :
            Fintype.card (sourceFiber (incidenceSource C)
              (copyIndex (incidenceSource C) e).1) ≤ Fintype.card (Incidence C) :=
          Fintype.card_le_of_injective (fun e => e.1) Subtype.val_injective
        have hSlot : (copyIndex (incidenceSource C) e).2.1 + 1 < rankBase C := by
          have hz := (copyIndex (incidenceSource C) e).2.isLt
          dsimp [rankBase]
          omega
        change rankBase C * inDepth (C := C) (copyIndex (incidenceSource C) e).1 +
            (copyIndex (incidenceSource C) e).2.1 + 1 <
            rankBase C * inDepth (C := C) g
        calc
          rankBase C * inDepth (C := C) (copyIndex (incidenceSource C) e).1 +
                (copyIndex (incidenceSource C) e).2.1 + 1 <
              rankBase C * inDepth (C := C) (copyIndex (incidenceSource C) e).1 +
                rankBase C := by omega
          _ = rankBase C *
              (inDepth (C := C) (copyIndex (incidenceSource C) e).1 + 1) := by
            simp [Nat.mul_succ]
          _ ≤ rankBase C * inDepth (C := C) g := by
            exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hDepth')
      have h' : (expandedEquiv C) u =
          copyNodeIndex C (copyIndex (incidenceSource C)
            (gateIncidence C g hg 0)) ∨
          (expandedEquiv C) u =
            copyNodeIndex C (copyIndex (incidenceSource C)
              (gateIncidence C g hg 1)) := by
        simpa [expandedNodeEdge, expandedNode, expandedNodeKind,
          originalNodeKind_gate (C := C) hnode, nodeEdgeTo] using h
      rcases h' with h' | h'
      · have hu : u = Sum.inr (Sum.inl (copyIndex (incidenceSource C)
            (gateIncidence C g hg 0))) := by
          apply (expandedEquiv C).injective
          simpa [copyNodeIndex] using h'
        subst u
        exact hcopy_rank 0
      · have hu : u = Sum.inr (Sum.inl (copyIndex (incidenceSource C)
            (gateIncidence C g hg 1))) := by
          apply (expandedEquiv C).injective
          simpa [copyNodeIndex] using h'
        subst u
        exact hcopy_rank 1
  | inr w =>
    cases w with
    | inl z =>
      simp [expandedNodeEdge, expandedNode, expandedNodeKind, nodeEdgeTo] at h
      rcases h with hparent | hunit
      · subst u
        by_cases hz : z.2.1 = 0
        · simp [expandedRank, copyParent, hz]
        · simp [expandedRank, copyParent, previousCopy, hz]
          omega
      · have hu : u = Sum.inr (Sum.inr z) := by
          apply (expandedEquiv C).injective
          simpa [unitNodeIndex] using hunit
        subst u
        simp [expandedRank]
    | inr z =>
      simp [expandedNodeEdge, expandedNode, expandedNodeKind, nodeEdgeTo] at h

/-- The gate nodes of the expanded circuit. -/
noncomputable def expandedGates : Finset (Fin (Fintype.card (ExpandedNode C))) :=
  Finset.univ.filter (fun i => isGate (expandedNode C) i)

lemma original_mem_expandedGates {v : Fin nNodes} (hv : v ∈ C.gates) :
    originalIndex C v ∈ expandedGates C := by
  have hgate : isGate C.node v := C.gates_are_gates _ hv
  cases hnode : C.node v with
  | var i => simp [isGate, hnode] at hgate
  | const b => simp [isGate, hnode] at hgate
  | gate l u w =>
      simp only [expandedGates, Finset.mem_filter, Finset.mem_univ, true_and]
      change isGate (expandedNode C) (originalIndex C v)
      simp [originalIndex, expandedNode, expandedNodeKind,
        originalNodeKind_gate (C := C) hnode, isGate]

lemma copy_mem_expandedGates (z : Copy C) :
    copyNodeIndex C z ∈ expandedGates C := by
  simp only [expandedGates, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [copyNodeIndex, expandedNode, expandedNodeKind, isGate]

lemma originalOutput_mem_expandedGates :
    originalIndex C C.output ∈ expandedGates C := by
  exact original_mem_expandedGates C C.output_in_gates

lemma expanded_acyclic : ∀ g, ¬ Relation.TransGen (nodeEdgeTo (expandedNode C)) g g := by
  intro g hcycle
  have hlt : ∀ a, Relation.TransGen (nodeEdgeTo (expandedNode C)) g a →
      expandedRank C ((expandedEquiv C).symm g) <
        expandedRank C ((expandedEquiv C).symm a) := by
    intro a hpath
    induction hpath with
    | single h =>
        apply expandedNodeEdge_rank_lt C
        simpa [expandedNodeEdge, expandedNode] using h
    | tail hpath hedge ih =>
        exact lt_trans ih (by
          apply expandedNodeEdge_rank_lt C
          simpa [expandedNodeEdge, expandedNode] using hedge)
  exact (Nat.lt_irrefl _ (hlt g hcycle))

/-- The fan-out-two circuit obtained from `C` by the copy-chain expansion, with the same output
node. -/
noncomputable def fanoutCircuit : Circuit (Fintype.card (ExpandedNode C)) nVars where
  node := expandedNode C
  output := originalIndex C C.output
  gates := expandedGates C
  gates_are_gates := by
    intro g hg
    exact (Finset.mem_filter.1 hg).2
  gates_complete := by
    intro g hg
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩
  output_in_gates := originalOutput_mem_expandedGates C
  acyclic := expanded_acyclic C

/-- The input incidence of `fanoutCircuit C` at an original gate. -/
noncomputable def originalIncidence (v : {v : Fin nNodes // v ∈ C.gates})
    (j : Fin 2) : CircuitInputIncidence (fanoutCircuit C) :=
  (⟨originalIndex C v.1, original_mem_expandedGates C v.2⟩, j)

/-- The input incidence of `fanoutCircuit C` at a copy node. -/
noncomputable def copyIncidence (z : Copy C) (j : Fin 2) :
    CircuitInputIncidence (fanoutCircuit C) :=
  (⟨copyNodeIndex C z, copy_mem_expandedGates C z⟩, j)

lemma fanoutCircuit_incidence_cases (e : CircuitInputIncidence (fanoutCircuit C)) :
    (∃ v : {v : Fin nNodes // v ∈ C.gates}, ∃ j : Fin 2,
      e = originalIncidence C v j) ∨
    (∃ z : Copy C, ∃ j : Fin 2, e = copyIncidence C z j) := by
  rcases e with ⟨⟨i, hi⟩, j⟩
  have hgate : isGate (fanoutCircuit C).node i :=
    (fanoutCircuit C).gates_are_gates i hi
  cases hz : (expandedEquiv C).symm i with
  | inl v =>
      have hi' : i = expandedEquiv C (Sum.inl v) := by
        rw [← (expandedEquiv C).apply_symm_apply i, hz]
      cases hnode : C.node v with
      | var j' =>
          have hnot : ¬ isGate (expandedNode C) (originalIndex C v) := by
            simp [expandedNode, expandedNodeKind,
              originalNodeKind_var (C := C) hnode, originalIndex, isGate]
          have hgate' : isGate (expandedNode C) (originalIndex C v) := by
            simpa [fanoutCircuit, hi', originalIndex] using hgate
          exact (hnot hgate').elim
      | const b =>
          have hnot : ¬ isGate (expandedNode C) (originalIndex C v) := by
            simp [expandedNode, expandedNodeKind,
              originalNodeKind_const (C := C) hnode, originalIndex, isGate]
          have hgate' : isGate (expandedNode C) (originalIndex C v) := by
            simpa [fanoutCircuit, hi', originalIndex] using hgate
          exact (hnot hgate').elim
      | gate l u w =>
          have hv : v ∈ C.gates := C.gates_complete v (by
            simp [isGate, hnode])
          left
          refine ⟨⟨v, hv⟩, j, ?_⟩
          apply Prod.ext
          · apply Subtype.ext
            change i = originalIndex C v
            simpa [originalIndex] using hi'
          · rfl
  | inr w =>
      cases w with
      | inl z =>
          have hi' : i = expandedEquiv C (Sum.inr (Sum.inl z)) := by
            rw [← (expandedEquiv C).apply_symm_apply i, hz]
          right
          refine ⟨z, j, ?_⟩
          apply Prod.ext
          · apply Subtype.ext
            simp [copyIncidence, copyNodeIndex, hi']
          · rfl
      | inr z =>
          simp [fanoutCircuit, expandedNode, expandedNodeKind,
            isGate, hz] at hgate

lemma originalIncidence_source
    (v : {v : Fin nNodes // v ∈ C.gates}) (j : Fin 2) :
    incidenceSource (fanoutCircuit C) (originalIncidence C v j) =
      copyNodeIndex C (copyIndex (incidenceSource C)
        (gateIncidence C v.1 v.2 j)) := by
  have hgate : isGate C.node v.1 := C.gates_are_gates _ v.2
  cases hnode : C.node v.1 with
  | var i => simp [isGate, hnode] at hgate
  | const b => simp [isGate, hnode] at hgate
  | gate l u w =>
      simp [incidenceSource, originalIncidence, fanoutCircuit, expandedNode,
        expandedNodeKind, originalNodeKind_gate (C := C) hnode,
        originalIndex, copyNodeIndex, gateIncidence]
      fin_cases j <;> rfl

lemma copyIncidence_source_zero (z : Copy C) :
    incidenceSource (fanoutCircuit C) (copyIncidence C z 0) =
      expandedEquiv C (copyParent C z) := by
  simp [incidenceSource, copyIncidence, fanoutCircuit, expandedNode,
    expandedNodeKind, copyNodeIndex, unitNodeIndex]

lemma copyIncidence_source_one (z : Copy C) :
    incidenceSource (fanoutCircuit C) (copyIncidence C z 1) =
      unitNodeIndex C z := by
  simp [incidenceSource, copyIncidence, fanoutCircuit, expandedNode,
    expandedNodeKind, copyNodeIndex, unitNodeIndex]

lemma copyNodeIndex_injective {z₁ z₂ : Copy C}
    (h : copyNodeIndex C z₁ = copyNodeIndex C z₂) : z₁ = z₂ := by
  apply (expandedEquiv C).injective at h
  exact Sum.inl.inj (Sum.inr.inj h)

lemma unitNodeIndex_injective {z₁ z₂ : Copy C}
    (h : unitNodeIndex C z₁ = unitNodeIndex C z₂) : z₁ = z₂ := by
  apply (expandedEquiv C).injective at h
  exact Sum.inr.inj (Sum.inr.inj h)

lemma copyParent_injective {z₁ z₂ : Copy C}
    (h : copyParent C z₁ = copyParent C z₂) : z₁ = z₂ := by
  rcases z₁ with ⟨a₁, k₁⟩
  rcases z₂ with ⟨a₂, k₂⟩
  by_cases h₁ : k₁.1 = 0
  · by_cases h₂ : k₂.1 = 0
    · simp [copyParent, h₁, h₂] at h
      cases h
      apply Sigma.ext
      · rfl
      · have hk : k₁.1 = k₂.1 := h₁.trans h₂.symm
        exact heq_of_eq (Fin.ext hk)
    · simp [copyParent, h₁, h₂] at h
  · by_cases h₂ : k₂.1 = 0
    · simp [copyParent, h₁, h₂] at h
    · simp [copyParent, h₁, h₂] at h
      have ha : a₁ = a₂ := by
        have ha' := congrArg (fun z : Copy C => z.1) h
        simpa [previousCopy] using ha'
      have hk : k₁.1 - 1 = k₂.1 - 1 := by
        have hk' := congrArg (fun z : Copy C => z.2.1) h
        simpa [previousCopy] using hk'
      cases ha
      apply Sigma.ext
      · rfl
      · have hkval : k₁.1 = k₂.1 := by omega
        exact heq_of_eq (Fin.ext hkval)

/-- Every node of `fanoutCircuit C` feeds at most two gate inputs. -/
theorem fanoutCircuit_wireOutDegree_le_two (v : Fin (Fintype.card (ExpandedNode C))) :
    wireOutDegree (fanoutCircuit C) v ≤ 2 := by
  classical
  let s : Finset (CircuitInputIncidence (fanoutCircuit C)) :=
    Finset.univ.filter (fun e => incidenceSource (fanoutCircuit C) e = v)
  let f : CircuitInputIncidence (fanoutCircuit C) → Bool := fun e =>
    match (expandedEquiv C).symm (incidenceTarget (fanoutCircuit C) e) with
    | Sum.inl _ => false
    | Sum.inr (Sum.inl _) => true
    | Sum.inr (Sum.inr _) => false
  suffices hs : s.card ≤ (Finset.univ : Finset Bool).card by
    simpa [s, wireOutDegree] using hs
  apply Finset.card_le_card_of_injOn
    (s := s) (t := (Finset.univ : Finset Bool)) f
  · intro e he
    exact Finset.mem_univ _
  · intro e₁ he₁ e₂ he₂ hfe
    have hsource : incidenceSource (fanoutCircuit C) e₁ =
        incidenceSource (fanoutCircuit C) e₂ := by
      exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
    rcases fanoutCircuit_incidence_cases C e₁ with ⟨v₁, j₁, h₁⟩ | ⟨z₁, j₁, h₁⟩
    · rcases fanoutCircuit_incidence_cases C e₂ with ⟨v₂, j₂, h₂⟩ | ⟨z₂, j₂, h₂⟩
      · have hsource' := hsource
        rw [h₁, h₂, originalIncidence_source, originalIncidence_source] at hsource'
        have hcopy : copyIndex (incidenceSource C)
              (gateIncidence C v₁.1 v₁.2 j₁) =
            copyIndex (incidenceSource C)
              (gateIncidence C v₂.1 v₂.2 j₂) := by
          exact copyNodeIndex_injective C hsource'
        have hinc : gateIncidence C v₁.1 v₁.2 j₁ =
            gateIncidence C v₂.1 v₂.2 j₂ :=
          copyIndex_injective_on_fiber (source := incidenceSource C) hcopy
        have hcan : originalIncidence C v₁ j₁ = originalIncidence C v₂ j₂ := by
          have hv : v₁ = v₂ := by
            apply Subtype.ext
            have hval := congrArg (fun e : Incidence C => e.1.1) hinc
            simpa [gateIncidence] using hval
          have hj : j₁ = j₂ := by
            have hbit := congrArg (fun e : Incidence C => e.2) hinc
            simpa [gateIncidence] using hbit
          cases hv
          cases hj
          rfl
        exact h₁.trans (hcan.trans h₂.symm)
      · have hbad : False := by
          simp [f, h₁, h₂, originalIncidence, copyIncidence,
            incidenceTarget, originalIndex, copyNodeIndex] at hfe
        exact hbad.elim
    · rcases fanoutCircuit_incidence_cases C e₂ with ⟨v₂, j₂, h₂⟩ | ⟨z₂, j₂, h₂⟩
      · have hbad : False := by
          simp [f, h₁, h₂, originalIncidence, copyIncidence,
            incidenceTarget, originalIndex, copyNodeIndex] at hfe
        exact hbad.elim
      · have hsource' := hsource
        rw [h₁, h₂] at hsource'
        fin_cases j₁ <;> fin_cases j₂
        · have hparent : copyParent C z₁ = copyParent C z₂ := by
            have hsum : expandedEquiv C (copyParent C z₁) =
                expandedEquiv C (copyParent C z₂) := by
              simpa [copyIncidence_source_zero] using hsource'
            exact (expandedEquiv C).injective hsum
          have hz : z₁ = z₂ := copyParent_injective C hparent
          cases hz
          exact h₁.trans h₂.symm
        · have hbad : False := by
            have hsum : (copyParent C z₁ : ExpandedNode C) =
                Sum.inr (Sum.inr z₂) :=
              (expandedEquiv C).injective (show
                expandedEquiv C (copyParent C z₁) =
                  expandedEquiv C (Sum.inr (Sum.inr z₂)) by
              simpa [copyIncidence_source_zero, copyIncidence_source_one,
                unitNodeIndex] using hsource')
            by_cases hz₁ : z₁.2.1 = 0
            · simp [copyParent, hz₁] at hsum
            · simp [copyParent, hz₁] at hsum
          exact hbad.elim
        · have hbad : False := by
            have hsum : (Sum.inr (Sum.inr z₁) : ExpandedNode C) =
                copyParent C z₂ :=
              (expandedEquiv C).injective (show
                expandedEquiv C (Sum.inr (Sum.inr z₁)) =
                  expandedEquiv C (copyParent C z₂) by
              simpa [copyIncidence_source_zero, copyIncidence_source_one,
                unitNodeIndex] using hsource')
            by_cases hz₂ : z₂.2.1 = 0
            · simp [copyParent, hz₂] at hsum
            · simp [copyParent, hz₂] at hsum
          exact hbad.elim
        · have hunit : z₁ = z₂ := by
            exact unitNodeIndex_injective C (by
              simpa [copyIncidence_source_one] using hsource')
          cases hunit
          exact h₁.trans h₂.symm

/-- Each node of `fanoutCircuit C` evaluates like the node it copies: an original node or a copy
of `v` has the value of `v` in `C`, and a unit node is `true`. -/
theorem fanoutCircuit_eval_node (σ : Fin nVars → Bool) :
    ∀ i : Fin (Fintype.card (ExpandedNode C)),
      (fanoutCircuit C).eval σ i =
        match (expandedEquiv C).symm i with
        | Sum.inl v => C.eval σ v
        | Sum.inr (Sum.inl z) => C.eval σ z.1
        | Sum.inr (Sum.inr _) => true := by
  intro i
  induction i using (Circuit.circuit_well_founded (C := fanoutCircuit C)).induction with
  | _ i ih =>
    cases hz : (expandedEquiv C).symm i with
    | inl v =>
      cases hnode : C.node v with
      | var j =>
          have hi : i = expandedEquiv C (Sum.inl v) := by
            rw [← (expandedEquiv C).apply_symm_apply i, hz]
          have hnode' : (fanoutCircuit C).node i = NodeKind.var j := by
            rw [hi]
            simp [fanoutCircuit, expandedNode, expandedNodeKind,
              originalNodeKind_var (C := C) hnode]
          rw [Circuit.eval_var_general (C := fanoutCircuit C) hnode']
          simp [ hnode, Circuit.eval_var_general]
      | const b =>
          have hi : i = expandedEquiv C (Sum.inl v) := by
            rw [← (expandedEquiv C).apply_symm_apply i, hz]
          have hnode' : (fanoutCircuit C).node i = NodeKind.const b := by
            rw [hi]
            simp [fanoutCircuit, expandedNode, expandedNodeKind,
              originalNodeKind_const (C := C) hnode]
          rw [Circuit.eval_const (C := fanoutCircuit C) hnode']
          simp [ hnode]
      | gate l left right =>
          let hg : v ∈ C.gates := C.gates_complete v (by
            simp [isGate, hnode])
          let e₀ := gateIncidence C v hg 0
          let e₁ := gateIncidence C v hg 1
          have hi : i = expandedEquiv C (Sum.inl v) := by
            rw [← (expandedEquiv C).apply_symm_apply i, hz]
          have hnode' : (fanoutCircuit C).node i =
              NodeKind.gate l
                (copyNodeIndex C (copyIndex (incidenceSource C) e₀))
                (copyNodeIndex C (copyIndex (incidenceSource C) e₁)) := by
            rw [hi]
            simp [fanoutCircuit, expandedNode, expandedNodeKind,
              originalNodeKind_gate (C := C) hnode, e₀, e₁]
          have hleft : (fanoutCircuit C).edgeTo
              (copyNodeIndex C (copyIndex (incidenceSource C) e₀)) i := by
            rw [hi]
            simp [Circuit.edgeTo, fanoutCircuit, expandedNode, expandedNodeKind,
              originalNodeKind_gate (C := C) hnode, e₀]
          have hright : (fanoutCircuit C).edgeTo
              (copyNodeIndex C (copyIndex (incidenceSource C) e₁)) i := by
            rw [hi]
            simp [Circuit.edgeTo, fanoutCircuit, expandedNode, expandedNodeKind,
              originalNodeKind_gate (C := C) hnode,  e₁]
          rw [Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode']
          have hleft_eval := ih _ (Relation.TransGen.single hleft)
          have hright_eval := ih _ (Relation.TransGen.single hright)
          have hleft_eval' :
              (fanoutCircuit C).eval σ
                  (copyNodeIndex C (copyIndex (incidenceSource C) e₀)) =
                C.eval σ (copyIndex (incidenceSource C) e₀).1 := by
            simpa [copyNodeIndex, expandedEquiv] using hleft_eval
          have hright_eval' :
              (fanoutCircuit C).eval σ
                  (copyNodeIndex C (copyIndex (incidenceSource C) e₁)) =
                C.eval σ (copyIndex (incidenceSource C) e₁).1 := by
            simpa [copyNodeIndex, expandedEquiv] using hright_eval
          have hsource₀ : (copyIndex (incidenceSource C) e₀).1 = left := by
            calc
              (copyIndex (incidenceSource C) e₀).1 = incidenceSource C e₀ := by
                rfl
              _ = left := by
                simp [incidenceSource, e₀, gateIncidence, hnode]
          have hsource₁ : (copyIndex (incidenceSource C) e₁).1 = right := by
            calc
              (copyIndex (incidenceSource C) e₁).1 = incidenceSource C e₁ := by
                rfl
              _ = right := by
                simp [incidenceSource, e₁, gateIncidence, hnode]
          rw [hleft_eval', hright_eval', hsource₀, hsource₁]
          simpa [hnode] using (Circuit.eval_gate (C := C) (σ := σ) hnode).symm
    | inr w =>
      cases w with
      | inl z =>
          have hi : i = expandedEquiv C (Sum.inr (Sum.inl z)) := by
            rw [← (expandedEquiv C).apply_symm_apply i, hz]
          have hnode' : (fanoutCircuit C).node i =
              NodeKind.gate projectionLabel
                (expandedEquiv C (copyParent C z)) (unitNodeIndex C z) := by
            rw [hi]
            simp [fanoutCircuit, expandedNode, expandedNodeKind]
          have hparent : (fanoutCircuit C).edgeTo
              (expandedEquiv C (copyParent C z)) i := by
            rw [hi]
            simp [Circuit.edgeTo, fanoutCircuit, expandedNode, expandedNodeKind]
          have hunit : (fanoutCircuit C).edgeTo (unitNodeIndex C z) i := by
            rw [hi]
            simp [Circuit.edgeTo, fanoutCircuit, expandedNode, expandedNodeKind]
          rw [Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode']
          have hparent_eval := ih _ (Relation.TransGen.single hparent)
          have hunit_eval := ih _ (Relation.TransGen.single hunit)
          have hparent_eval' :
              (fanoutCircuit C).eval σ (expandedEquiv C (copyParent C z)) =
                C.eval σ z.1 := by
            by_cases hz0 : z.2.1 = 0
            · simpa [copyParent, hz0, expandedEquiv] using hparent_eval
            · simpa [copyParent, previousCopy, hz0, expandedEquiv] using hparent_eval
          have hunit_eval' :
              (fanoutCircuit C).eval σ (unitNodeIndex C z) = true := by
            simpa [unitNodeIndex, expandedEquiv] using hunit_eval
          rw [hparent_eval', hunit_eval']
          rfl
      | inr z =>
          have hi : i = expandedEquiv C (Sum.inr (Sum.inr z)) := by
            rw [← (expandedEquiv C).apply_symm_apply i, hz]
          have hnode' : (fanoutCircuit C).node i = NodeKind.const true := by
            rw [hi]
            simp [fanoutCircuit, expandedNode, expandedNodeKind]
          rw [Circuit.eval_const (C := fanoutCircuit C) hnode']

/-- `fanoutCircuit C` computes the same Boolean function as `C`. -/
theorem fanoutCircuit_preserves_function (σ : Fin nVars → Bool) :
    (fanoutCircuit C).eval σ (fanoutCircuit C).output = C.eval σ C.output := by
  simpa [fanoutCircuit, originalIndex] using
    fanoutCircuit_eval_node C σ (expandedEquiv C (Sum.inl C.output))

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
