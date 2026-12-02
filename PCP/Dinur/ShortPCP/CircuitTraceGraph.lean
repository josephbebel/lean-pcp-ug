import PCP.Dinur.ConstraintGraph
import PCP.HPS.SatReduction
import Mathlib.Tactic

/-!
# A constant-alphabet constraint graph for a Boolean circuit trace

This is the local circuit-trace gadget used in the composition paragraph of the proof of
Dinur's Lemma 8.3.  Every Boolean program wire is represented by a `Fin 8`
vertex constrained to be either `0` or `7`.  Every AND/NOT instruction has one
additional `Fin 8` vertex whose three coordinates store its two input values
and output value.  Three binary edges check coordinate consistency and the
gate equation; one final self-loop requires the designated output wire to be
true.

The graph has `3 * (C.numVars - n) + 1` edges and is satisfiable exactly when
the original straight-line circuit is satisfiable (`graph_satisfiable_iff`).  In
`PCP.Dinur.ShortPCP.CompositionTrace` the input-wire vertices of these local gadgets are
identified with the queried bits of a high-arity CSP.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace CircuitTrace

noncomputable section

variable {n : ℕ}

/-- Circuit wires together with one three-bit trace vertex per gate. -/
abbrev Vertex (C : PCP.Circuit n) :=
  Fin C.numVars ⊕ Fin (C.numVars - n)

/-- Encode a Boolean wire value as a valid `Fin 8` bit symbol. -/
def encodeBit (b : Bool) : Fin 8 :=
  if b then 7 else 0

/-- Decode the distinguished `Fin 8` symbol `7` as true. -/
def decodeBit (y : Fin 8) : Bool :=
  decide (y = 7)

/-- A wire symbol is valid when it is either `0` or `7`. -/
def validBit (y : Fin 8) : Bool :=
  decide (y = 0 ∨ y = 7)

/-- Read one Boolean coordinate of a packed three-bit symbol. -/
def traceCoord (z : Fin 8) (r : Fin 3) : Bool :=
  z.val.testBit r.val

@[simp]
theorem decodeBit_encodeBit (b : Bool) : decodeBit (encodeBit b) = b := by
  cases b <;> decide

@[simp]
theorem validBit_encodeBit (b : Bool) : validBit (encodeBit b) = true := by
  cases b <;> decide

/-- Pack the three Boolean coordinates of a gate trace into `Fin 8`. -/
def packBits (b : Fin 3 → Bool) : Fin 8 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0), by
    split <;> split <;> split <;> omega⟩

@[simp]
theorem traceCoord_packBits (b : Fin 3 → Bool) (r : Fin 3) :
    traceCoord (packBits b) r = b r := by
  have hb : b = fun i => if i = 0 then b 0 else if i = 1 then b 1 else b 2 := by
    funext i
    fin_cases i <;> rfl
  rw [hb]
  fin_cases r <;> (cases b 0 <;> cases b 1 <;> cases b 2 <;> decide)

/-- First input wire of a gate. -/
def gateInput0 {m : ℕ} : PCP.Gate m → Fin m
  | .andGate j _ => j
  | .notGate j => j

/-- Second input wire of a gate; for NOT it repeats the only input. -/
def gateInput1 {m : ℕ} : PCP.Gate m → Fin m
  | .andGate _ k => k
  | .notGate j => j

/-- The circuit wire checked by coordinate `r` of gate trace `t`. -/
def gateWire (C : PCP.Circuit n) (t : Fin (C.numVars - n)) (r : Fin 3) :
    Fin C.numVars :=
  if r = 0 then gateInput0 (C.gate t)
  else if r = 1 then gateInput1 (C.gate t)
  else C.gateOut t

@[simp]
theorem gateWire_zero (C : PCP.Circuit n) (t : Fin (C.numVars - n)) :
    gateWire C t 0 = gateInput0 (C.gate t) := by
  simp [gateWire]

@[simp]
theorem gateWire_one (C : PCP.Circuit n) (t : Fin (C.numVars - n)) :
    gateWire C t 1 = gateInput1 (C.gate t) := by
  simp [gateWire]

@[simp]
theorem gateWire_two (C : PCP.Circuit n) (t : Fin (C.numVars - n)) :
    gateWire C t 2 = C.gateOut t := by
  simp [gateWire, Fin.ext_iff]

/-- The three stored bits obey the Boolean instruction of gate `t`. -/
def gateAccept (C : PCP.Circuit n) (t : Fin (C.numVars - n)) (z : Fin 8) : Prop :=
  match C.gate t with
  | .andGate _ _ => traceCoord z 2 = (traceCoord z 0 && traceCoord z 1)
  | .notGate _ => traceCoord z 2 = !(traceCoord z 0)

instance (C : PCP.Circuit n) (t : Fin (C.numVars - n)) (z : Fin 8) :
    Decidable (gateAccept C t z) := by
  unfold gateAccept
  split <;> infer_instance

/-- A gate-coordinate edge checks a bit-valued wire, its stored coordinate,
and the gate equation. -/
noncomputable def gateRel (C : PCP.Circuit n) (t : Fin (C.numVars - n))
    (r : Fin 3) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p =>
    validBit p.1 = true ∧ traceCoord p.2 r = decodeBit p.1 ∧ gateAccept C t p.2

@[simp]
theorem mem_gateRel {C : PCP.Circuit n} {t : Fin (C.numVars - n)} {r : Fin 3}
    {y z : Fin 8} :
    (y, z) ∈ gateRel C t r ↔
      validBit y = true ∧ traceCoord z r = decodeBit y ∧ gateAccept C t z := by
  simp [gateRel]

/-- The edge connecting one program wire to one coordinate of a gate trace. -/
noncomputable def gateEdge (C : PCP.Circuit n) (t : Fin (C.numVars - n))
    (r : Fin 3) : ConstraintEdge (Vertex C) (Fin 8) where
  fst := Sum.inl (gateWire C t r)
  snd := Sum.inr t
  rel := gateRel C t r

/-- The output relation requires the (self-loop) wire value to encode `true`. -/
noncomputable def outputRel : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => validBit p.1 = true ∧ decodeBit p.1 = true

@[simp]
theorem mem_outputRel {y z : Fin 8} :
    (y, z) ∈ outputRel ↔ validBit y = true ∧ decodeBit y = true := by
  simp [outputRel]

/-- The self-loop requiring the designated circuit output to be true. -/
noncomputable def outputEdge (C : PCP.Circuit n) :
    ConstraintEdge (Vertex C) (Fin 8) where
  fst := Sum.inl C.output
  snd := Sum.inl C.output
  rel := outputRel

/-- The local constant-alphabet trace graph of a straight-line circuit. -/
noncomputable def graph (C : PCP.Circuit n) : ConstraintGraph (Vertex C) (Fin 8) where
  edges :=
    (Finset.univ : Finset (Fin (C.numVars - n) × Fin 3)).val.map
        (fun tr => gateEdge C tr.1 tr.2) +
      {outputEdge C}

@[simp]
theorem graph_numEdges (C : PCP.Circuit n) :
    (graph C).numEdges = 3 * (C.numVars - n) + 1 := by
  simp [graph, ConstraintGraph.numEdges]
  omega

theorem graph_numEdges_pos (C : PCP.Circuit n) : 0 < (graph C).numEdges := by
  rw [graph_numEdges]
  omega

@[simp]
theorem graph_size (C : PCP.Circuit n) :
    (graph C).size = C.numVars + (C.numVars - n) + (3 * (C.numVars - n) + 1) := by
  unfold ConstraintGraph.size
  change Fintype.card (Vertex C) + (graph C).numEdges = _
  rw [graph_numEdges]
  simp [Vertex]

/-- The assignment induced by evaluating the circuit on `inp`: each wire vertex gets the
encoded wire value and each gate vertex the packed values of its three wires. -/
def lift (C : PCP.Circuit n) (inp : Fin n → Bool) : Assignment (Vertex C) (Fin 8)
  | Sum.inl i => encodeBit (C.value inp i)
  | Sum.inr t => packBits (fun r => C.value inp (gateWire C t r))

theorem gateAccept_lift (C : PCP.Circuit n) (inp : Fin n → Bool)
    (t : Fin (C.numVars - n)) : gateAccept C t (lift C inp (Sum.inr t)) := by
  have hout := C.value_gateOut inp t
  cases hgate : C.gate t with
  | andGate j k =>
      rw [hgate, PCP.Gate.eval] at hout
      simpa [gateAccept, lift, hgate, gateInput0, gateInput1] using hout
  | notGate j =>
      rw [hgate, PCP.Gate.eval] at hout
      simpa [gateAccept, lift, hgate, gateInput0] using hout

theorem gateEdge_satisfies_lift (C : PCP.Circuit n) (inp : Fin n → Bool)
    (t : Fin (C.numVars - n)) (r : Fin 3) :
    SatisfiesEdge (lift C inp) (gateEdge C t r) := by
  unfold SatisfiesEdge gateEdge
  rw [mem_gateRel]
  exact ⟨validBit_encodeBit _, by simp [lift], gateAccept_lift C inp t⟩

theorem outputEdge_satisfies_lift (C : PCP.Circuit n) (inp : Fin n → Bool)
    (h : C.satByInput inp) : SatisfiesEdge (lift C inp) (outputEdge C) := by
  simpa [SatisfiesEdge, outputEdge, lift, PCP.Circuit.satByInput] using h

theorem graph_satisfies_lift (C : PCP.Circuit n) (inp : Fin n → Bool)
    (h : C.satByInput inp) : (graph C).Satisfies (lift C inp) := by
  intro e he
  simp only [graph, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at he
  rcases he with ⟨tr, _htr, rfl⟩ | rfl
  · exact gateEdge_satisfies_lift C inp tr.1 tr.2
  · exact outputEdge_satisfies_lift C inp h

theorem graph_satisfiable_of_circuit (C : PCP.Circuit n) (h : C.Satisfiable) :
    (graph C).Satisfiable := by
  obtain ⟨inp, hinp⟩ := h
  exact ⟨lift C inp, graph_satisfies_lift C inp hinp⟩

/-- Boolean value decoded from a wire vertex. -/
def wireValue (C : PCP.Circuit n) (τ : Assignment (Vertex C) (Fin 8))
    (i : Fin C.numVars) : Bool :=
  decodeBit (τ (Sum.inl i))

/-- Input block decoded from the first `n` wire vertices. -/
def inputOfAssignment (C : PCP.Circuit n) (τ : Assignment (Vertex C) (Fin 8)) :
    Fin n → Bool :=
  fun i => wireValue C τ ⟨i, lt_of_lt_of_le i.2 C.inputs_le⟩

theorem gate_equation_of_edges (C : PCP.Circuit n)
    (τ : Assignment (Vertex C) (Fin 8)) (t : Fin (C.numVars - n))
    (h : ∀ r : Fin 3, SatisfiesEdge τ (gateEdge C t r)) :
    wireValue C τ (C.gateOut t) = (C.gate t).eval (wireValue C τ) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [SatisfiesEdge, gateEdge, mem_gateRel] at h0 h1 h2
  cases hgate : C.gate t with
  | andGate j k =>
      simp only [gateAccept, hgate, gateWire_zero, gateWire_one, gateWire_two,
        gateInput0, gateInput1, wireValue, PCP.Gate.eval] at h0 h1 h2 ⊢
      rw [← h0.2.1, ← h1.2.1, ← h2.2.1]
      exact h2.2.2
  | notGate j =>
      simp only [gateAccept, hgate, gateWire_zero, gateWire_two, gateInput0,
        wireValue, PCP.Gate.eval] at h0 h2 ⊢
      rw [← h0.2.1, ← h2.2.1]
      exact h2.2.2

/-- Soundness induction: consistent trace edges force every decoded wire to
equal the straight-line evaluation on the decoded input block. -/
theorem value_eq_wireValue_of_gateEdges (C : PCP.Circuit n)
    (τ : Assignment (Vertex C) (Fin 8))
    (h : ∀ t : Fin (C.numVars - n), ∀ r : Fin 3,
      SatisfiesEdge τ (gateEdge C t r)) :
    ∀ i : Fin C.numVars, C.value (inputOfAssignment C τ) i = wireValue C τ i := by
  intro i
  induction hi : (i : ℕ) using Nat.strong_induction_on generalizing i with
  | _ v ih =>
      subst hi
      by_cases hlt : (i : ℕ) < n
      · rw [C.value_input (inputOfAssignment C τ) i hlt]
        unfold inputOfAssignment
        congr 2
      · rw [not_lt] at hlt
        have ht : (i : ℕ) - n < C.numVars - n := by
          have := i.2
          omega
        let t : Fin (C.numVars - n) := ⟨(i : ℕ) - n, ht⟩
        have hgo : C.gateOut t = i := Fin.ext (by
          show n + ((i : ℕ) - n) = (i : ℕ)
          omega)
        have hval := C.value_gateOut (inputOfAssignment C τ) t
        have heq := gate_equation_of_edges C τ t (h t)
        rw [hgo] at hval heq
        cases hgate : C.gate t with
        | andGate j k =>
            rw [hgate, PCP.Gate.eval] at heq
            have href := C.gate_ref_lt_out t
            rw [hgo, hgate] at href
            have hjlt : (j : ℕ) < (i : ℕ) := by
              simp only [PCP.Gate.maxRef] at href
              omega
            have hklt : (k : ℕ) < (i : ℕ) := by
              simp only [PCP.Gate.maxRef] at href
              omega
            have hj := ih (j : ℕ) hjlt j rfl
            have hk := ih (k : ℕ) hklt k rfl
            rw [hval, hgate, PCP.Gate.eval, hj, hk]
            exact heq.symm
        | notGate j =>
            rw [hgate, PCP.Gate.eval] at heq
            have href := C.gate_ref_lt_out t
            rw [hgo, hgate] at href
            have hjlt : (j : ℕ) < (i : ℕ) := by
              simpa [PCP.Gate.maxRef] using href
            have hj := ih (j : ℕ) hjlt j rfl
            rw [hval, hgate, PCP.Gate.eval, hj]
            exact heq.symm

theorem circuit_satisfies_of_graph_satisfies (C : PCP.Circuit n)
    (τ : Assignment (Vertex C) (Fin 8)) (h : (graph C).Satisfies τ) :
    C.satByInput (inputOfAssignment C τ) := by
  have hgate : ∀ t : Fin (C.numVars - n), ∀ r : Fin 3,
      SatisfiesEdge τ (gateEdge C t r) := by
    intro t r
    exact h _ (by simp [graph])
  have houtput : SatisfiesEdge τ (outputEdge C) := h _ (by simp [graph])
  have hout : wireValue C τ C.output = true := by
    change (τ (Sum.inl C.output), τ (Sum.inl C.output)) ∈ outputRel at houtput
    rw [mem_outputRel] at houtput
    exact houtput.2
  rw [PCP.Circuit.satByInput, value_eq_wireValue_of_gateEdges C τ hgate]
  exact hout

theorem circuit_satisfiable_of_graph (C : PCP.Circuit n) (h : (graph C).Satisfiable) :
    C.Satisfiable := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨inputOfAssignment C τ, circuit_satisfies_of_graph_satisfies C τ hτ⟩

/-- The local trace graph is satisfiable exactly when the circuit is. -/
theorem graph_satisfiable_iff (C : PCP.Circuit n) :
    (graph C).Satisfiable ↔ C.Satisfiable :=
  ⟨circuit_satisfiable_of_graph C, graph_satisfiable_of_circuit C⟩

end
end CircuitTrace
end ConstraintGraph
end
end PCP.Dinur
