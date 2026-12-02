import PCP.HPS.SatReduction
import PCP.BGHSV04.Circuit.Basic

/-!
# Straight-line circuits in the TwoIndex circuit model

The Circuit Value language `circuitValueLanguage` used by `exists_mainConstruct` is stated with
the straight-line `PCP.Circuit` representation, while `PCP.BGHSV04.TwoIndex.Circuit` requires its
output to be a gate node.  This file converts the former into the latter, adding only two
structural nodes: a false constant for the unused second input of a NOT gate and a final identity
gate for the output.
-/

namespace PCP.BGHSV04.TwoIndex

open PCP

namespace StraightLineBridge

noncomputable section

/-- The extra constant-`false` node, placed right after the copies of the wires of `C`. -/
def falseIndex {n : ℕ} (C : PCP.Circuit n) : Fin (C.numVars + 2) :=
  Fin.natAdd C.numVars ⟨0, by omega⟩

/-- The extra output node, the last node of the translated circuit. -/
def outputIndex {n : ℕ} (C : PCP.Circuit n) : Fin (C.numVars + 2) :=
  Fin.natAdd C.numVars ⟨1, by omega⟩

/-- The translated node for wire `i` of `C`: an input wire `i < n` becomes the variable node `i`,
an AND gate is copied, and a NOT gate becomes the gate `fun x _ => !x` whose unused second input is
the `falseIndex` node. -/
def sourceNode {n : ℕ} (C : PCP.Circuit n) (i : Fin C.numVars) :
    NodeKind (C.numVars + 2) n :=
  if hi : (i : ℕ) < n then
    NodeKind.var ⟨i, hi⟩
  else
    let t : Fin (C.numVars - n) := ⟨(i : ℕ) - n, by omega⟩
    match C.gate t with
    | PCP.Gate.andGate j k =>
        NodeKind.gate andGate (Fin.castAdd 2 j) (Fin.castAdd 2 k)
    | PCP.Gate.notGate j =>
        NodeKind.gate (fun x _ => !x : GateLabel) (Fin.castAdd 2 j) (falseIndex C)

/-- The node map of the translated circuit: the wires of `C` (by `sourceNode`), then the constant
`false`, then an identity gate reading the output wire of `C`. -/
def translatedNode {n : ℕ} (C : PCP.Circuit n) :
    Fin (C.numVars + 2) → NodeKind (C.numVars + 2) n :=
  Fin.addCases (sourceNode C) (fun j =>
    if j = (0 : Fin 2) then
      NodeKind.const false
    else
      NodeKind.gate (fun x _ => x : GateLabel) (Fin.castAdd 2 C.output) (falseIndex C))

@[simp] lemma translatedNode_old {n : ℕ} (C : PCP.Circuit n) (i : Fin C.numVars) :
    translatedNode C (Fin.castAdd 2 i) = sourceNode C i := by
  unfold translatedNode
  rw [Fin.addCases_left]

@[simp] lemma translatedNode_false {n : ℕ} (C : PCP.Circuit n) :
    translatedNode C (falseIndex C) = NodeKind.const false := by
  have hfalse : falseIndex C = Fin.natAdd C.numVars (0 : Fin 2) := by
    apply Fin.ext
    rfl
  rw [hfalse]
  unfold translatedNode
  rw [Fin.addCases_right]
  rfl

@[simp] lemma translatedNode_output {n : ℕ} (C : PCP.Circuit n) :
    translatedNode C (outputIndex C) =
      NodeKind.gate (fun x _ => x : GateLabel) (Fin.castAdd 2 C.output) (falseIndex C) := by
  have houtput : outputIndex C = Fin.natAdd C.numVars (1 : Fin 2) := by
    apply Fin.ext
    rfl
  rw [houtput]
  unfold translatedNode
  rw [Fin.addCases_right]
  rfl

/-- A rank on the translated nodes that strictly increases along every edge (the `false` node has
rank `0`, wire `i` rank `i + 1`, the output node the largest rank); it proves acyclicity. -/
def translatedRank {n : ℕ} (C : PCP.Circuit n) : Fin (C.numVars + 2) → ℕ :=
  Fin.addCases (fun i => (i : ℕ) + 1) (fun j =>
    if j = (0 : Fin 2) then 0 else C.numVars + 2)

@[simp] lemma translatedRank_old {n : ℕ} (C : PCP.Circuit n) (i : Fin C.numVars) :
    translatedRank C (Fin.castAdd 2 i) = (i : ℕ) + 1 := by
  simp [translatedRank, Fin.addCases]

@[simp] lemma translatedRank_false {n : ℕ} (C : PCP.Circuit n) :
    translatedRank C (falseIndex C) = 0 := by
  unfold translatedRank falseIndex
  rw [Fin.addCases_right]
  simp

@[simp] lemma translatedRank_output {n : ℕ} (C : PCP.Circuit n) :
    translatedRank C (outputIndex C) = C.numVars + 2 := by
  unfold translatedRank outputIndex
  rw [Fin.addCases_right]
  simp

lemma translatedNode_edge_rank_lt {n : ℕ} (C : PCP.Circuit n)
    {u v : Fin (C.numVars + 2)}
    (h : nodeEdgeTo (translatedNode C) u v) :
    translatedRank C u < translatedRank C v := by
  classical
  revert h
  refine Fin.addCases (fun v => ?_) (fun v => ?_) v
  · intro h
    by_cases hi : (v : ℕ) < n
    · simp [translatedNode, sourceNode, nodeEdgeTo, Fin.addCases, hi] at h
    · let t : Fin (C.numVars - n) := ⟨(v : ℕ) - n, by omega⟩
      have ht : n + (t : ℕ) = (v : ℕ) := by
        simp [t]
        omega
      cases hgate : C.gate t with
      | andGate j k =>
          have hbound : max (j : ℕ) (k : ℕ) < n + (t : ℕ) := by
            simpa [hgate, PCP.Gate.maxRef] using C.wf t
          simp [translatedNode, sourceNode, nodeEdgeTo,
            Fin.addCases, hi, t, hgate] at h
          rcases h with h | h
          · subst u
            rw [translatedRank_old, translatedRank_old]
            omega
          · subst u
            rw [translatedRank_old, translatedRank_old]
            omega
      | notGate j =>
          have hbound : (j : ℕ) < n + (t : ℕ) := by
            simpa [hgate, PCP.Gate.maxRef] using C.wf t
          simp [translatedNode, sourceNode, nodeEdgeTo,
            Fin.addCases, hi, t, hgate] at h
          rcases h with h | h
          · subst u
            rw [translatedRank_old, translatedRank_old]
            omega
          · subst u
            rw [translatedRank_false, translatedRank_old]
            omega
  · intro h
    fin_cases v
    · simp [translatedNode, nodeEdgeTo, Fin.addCases] at h
    · simp [translatedNode, nodeEdgeTo, Fin.addCases] at h
      rcases h with h | h
      · subst u
        have houtput : Fin.natAdd C.numVars (1 : Fin 2) = outputIndex C := by
          apply Fin.ext
          rfl
        change translatedRank C (Fin.castAdd 2 C.output) <
          translatedRank C (Fin.natAdd C.numVars (1 : Fin 2))
        rw [translatedRank_old, houtput, translatedRank_output]
        omega
      · subst u
        have houtput : Fin.natAdd C.numVars (1 : Fin 2) = outputIndex C := by
          apply Fin.ext
          rfl
        change translatedRank C (falseIndex C) <
          translatedRank C (Fin.natAdd C.numVars (1 : Fin 2))
        rw [translatedRank_false, houtput, translatedRank_output]
        omega

/-- The gate nodes of the translated circuit. -/
noncomputable def translatedGates {n : ℕ} (C : PCP.Circuit n) :
    Finset (Fin (C.numVars + 2)) :=
  by
    classical
    exact Finset.univ.filter (fun i => isGate (translatedNode C) i)

/-- The straight-line circuit `C` as a two-index circuit with `C.numVars + 2` nodes. -/
noncomputable def translatedCircuit {n : ℕ} (C : PCP.Circuit n) :
    Circuit (C.numVars + 2) n where
  node := translatedNode C
  output := outputIndex C
  gates := translatedGates C
  gates_are_gates := by
    classical
    intro g hg
    exact (Finset.mem_filter.mp (show g ∈
      Finset.univ.filter (fun i => isGate (translatedNode C) i) from hg)).2
  gates_complete := by
    classical
    intro g hg
    change g ∈ Finset.univ.filter (fun i => isGate (translatedNode C) i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
  output_in_gates := by
    classical
    change outputIndex C ∈
      Finset.univ.filter (fun i => isGate (translatedNode C) i)
    simp [translatedNode, outputIndex, falseIndex, isGate, Fin.addCases]
  acyclic := by
    intro g hcycle
    have hlt : ∀ a, Relation.TransGen (nodeEdgeTo (translatedNode C)) g a →
        translatedRank C g < translatedRank C a := by
      intro a hpath
      induction hpath with
      | single h => exact translatedNode_edge_rank_lt C h
      | tail hpath hedge ih =>
          exact lt_trans ih (translatedNode_edge_rank_lt C hedge)
    exact Nat.lt_irrefl _ (hlt g hcycle)

theorem translated_eval_false {n : ℕ} (C : PCP.Circuit n) (inp : Fin n → Bool) :
    (translatedCircuit C).eval inp (falseIndex C) = false := by
  apply Circuit.eval_const (C := translatedCircuit C)
  simp only [translatedCircuit]
  rw [translatedNode_false C]

theorem translated_eval_old {n : ℕ} (C : PCP.Circuit n) (inp : Fin n → Bool) :
    ∀ i : Fin C.numVars,
      (translatedCircuit C).eval inp (Fin.castAdd 2 i) = C.value inp i := by
  intro i
  refine Nat.strong_induction_on
    (motive := fun v => ∀ j : Fin C.numVars, (j : ℕ) = v →
      (translatedCircuit C).eval inp (Fin.castAdd 2 j) = C.value inp j)
    (i : ℕ) ?_ i rfl
  intro v ih j hj
  by_cases hinput : v < n
  · have hjinput : (j : ℕ) < n := by omega
    rw [Circuit.eval_eq (C := translatedCircuit C) inp (Fin.castAdd 2 j)]
    simp [translatedCircuit, sourceNode, hjinput]
    rw [PCP.Circuit.value_input C inp j hjinput]
  · let t : Fin (C.numVars - n) := ⟨v - n, by omega⟩
    have ht : n + (t : ℕ) = v := by
      simp [t]
      omega
    have htj : (j : ℕ) - n = (t : ℕ) := by omega
    have hjnotinput : ¬(j : ℕ) < n := by omega
    have htj_fin : (⟨(j : ℕ) - n, by omega⟩ : Fin (C.numVars - n)) = t := by
      apply Fin.ext
      exact htj
    cases hgate : C.gate t with
    | andGate a b =>
        have hbound : max (a : ℕ) (b : ℕ) < n + (t : ℕ) := by
          simpa [hgate, PCP.Gate.maxRef] using C.wf t
        have ha_lt : (a : ℕ) < v := by omega
        have hb_lt : (b : ℕ) < v := by omega
        have ha := ih (a : ℕ) ha_lt a rfl
        have hb := ih (b : ℕ) hb_lt b rfl
        have hnode : sourceNode C j =
            NodeKind.gate andGate (Fin.castAdd 2 a) (Fin.castAdd 2 b) := by
          simp [sourceNode, hjnotinput, htj_fin, hgate]
        have hnode' : (translatedCircuit C).node (Fin.castAdd 2 j) =
            NodeKind.gate andGate (Fin.castAdd 2 a) (Fin.castAdd 2 b) := by
          simp only [translatedCircuit]
          rw [translatedNode_old C j, hnode]
        have heval := Circuit.eval_gate (C := translatedCircuit C) (σ := inp) hnode'
        rw [heval, ha, hb]
        simp [GateLabel.eval, andGate]
        rw [PCP.Circuit.value_gate C inp t j (by omega)]
        simp [hgate, PCP.Gate.eval]
    | notGate a =>
        have hbound : (a : ℕ) < n + (t : ℕ) := by
          simpa [hgate, PCP.Gate.maxRef] using C.wf t
        have ha_lt : (a : ℕ) < v := by omega
        have ha := ih (a : ℕ) ha_lt a rfl
        have hnode : sourceNode C j =
            NodeKind.gate (fun x _ => !x : GateLabel)
              (Fin.castAdd 2 a) (falseIndex C) := by
          simp [sourceNode, hjnotinput, htj_fin, hgate]
        have hnode' : (translatedCircuit C).node (Fin.castAdd 2 j) =
            NodeKind.gate (fun x _ => !x : GateLabel)
              (Fin.castAdd 2 a) (falseIndex C) := by
          simp only [translatedCircuit]
          rw [translatedNode_old C j, hnode]
        have heval := Circuit.eval_gate (C := translatedCircuit C) (σ := inp) hnode'
        rw [heval, ha, translated_eval_false C inp]
        simp [GateLabel.eval]
        rw [PCP.Circuit.value_gate C inp t j (by omega)]
        simp [hgate, PCP.Gate.eval]

/-- The translated circuit computes, at its output, the value of `C`. -/
theorem translated_eval_output {n : ℕ} (C : PCP.Circuit n) (inp : Fin n → Bool) :
    (translatedCircuit C).eval inp (outputIndex C) = C.value inp C.output := by
  have hnode : (translatedCircuit C).node (outputIndex C) =
      NodeKind.gate (fun x _ => x : GateLabel)
        (Fin.castAdd 2 C.output) (falseIndex C) := by
    simp only [translatedCircuit]
    rw [translatedNode_output C]
  have heval := Circuit.eval_gate (C := translatedCircuit C) (σ := inp) hnode
  rw [heval, translated_eval_old C inp C.output, translated_eval_false C inp]
  simp [GateLabel.eval]

/-- The translated circuit is satisfiable iff `C` is. -/
theorem translatedCircuit_satisfiable_iff {n : ℕ} (C : PCP.Circuit n) :
    (translatedCircuit C).Satisfiable ↔ C.Satisfiable := by
  constructor
  · rintro ⟨inp, h⟩
    refine ⟨inp, ?_⟩
    change (translatedCircuit C).eval inp (outputIndex C) = true at h
    rw [translated_eval_output C inp] at h
    exact h
  · rintro ⟨inp, h⟩
    refine ⟨inp, ?_⟩
    change (translatedCircuit C).eval inp (outputIndex C) = true
    rw [translated_eval_output C inp]
    exact h

end

end StraightLineBridge

end PCP.BGHSV04.TwoIndex
