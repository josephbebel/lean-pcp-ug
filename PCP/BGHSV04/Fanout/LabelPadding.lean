import PCP.BGHSV04.Fanout.StructuredFull

/-!
# Padding the input labels of a circuit

`CircuitValueInput n` allows a circuit with `k ≤ n` meaningful input wires while the PCPP oracle
has length `n`. The construction of the Structured-CktSAT instance is indexed by the input-label
type `Fin nVars` of a `PCP.BGHSV04.TwoIndex.Circuit`, so this file relabels the inputs of a circuit
over `Fin k` into `Fin n` along `Fin.castLE`, leaving the node graph unchanged. The lifted circuit
ignores the last `n - k` inputs (`liftInputCircuit_eval`) and is satisfiable exactly when the
original one is (`liftInputCircuit_satisfiable_iff`).
-/

namespace PCP.BGHSV04.TwoIndex

noncomputable section

/-- Relabel the variable of an input node along `Fin.castLE hk : Fin k → Fin n`; constants and
gates are unchanged. -/
def liftInputNode {nNodes k n : ℕ} (hk : k ≤ n) :
    NodeKind nNodes k → NodeKind nNodes n
  | NodeKind.var i => NodeKind.var (Fin.castLE hk i)
  | NodeKind.const b => NodeKind.const b
  | NodeKind.gate l u v => NodeKind.gate l u v

/-- The circuit `C` over `k` input labels viewed as a circuit over `n ≥ k` input labels: every
input node is relabeled by `liftInputNode`, and the gates, edges and output node are those of
`C`. -/
def liftInputCircuit {nNodes k n : ℕ} (C : Circuit nNodes k) (hk : k ≤ n) :
    Circuit nNodes n where
  node := fun i => liftInputNode hk (C.node i)
  output := C.output
  gates := C.gates
  gates_are_gates := by
    intro g hg
    cases hnode : C.node g with
    | var i =>
        exfalso
        simpa [isGate, hnode] using C.gates_are_gates g hg
    | const b =>
        exfalso
        simpa [isGate, hnode] using C.gates_are_gates g hg
    | gate l u v => simp [liftInputNode, hnode, isGate]
  gates_complete := by
    intro g hg
    cases hnode : C.node g with
    | var i => simp [liftInputNode, hnode, isGate] at hg
    | const b => simp [liftInputNode, hnode, isGate] at hg
    | gate l u v => exact C.gates_complete g (by simp [isGate, hnode])
  output_in_gates := C.output_in_gates
  acyclic := by
    intro g hcycle
    have hedge : ∀ u v,
        nodeEdgeTo (fun i => liftInputNode hk (C.node i)) u v ↔
          nodeEdgeTo C.node u v := by
      intro u v
      cases hnode : C.node v <;>
        simp [liftInputNode, nodeEdgeTo, hnode]
    exact C.acyclic g
      (Relation.TransGen.mono (fun u v huv => (hedge u v).mp huv) _ _ hcycle)

/-- The lifted circuit evaluated at `σ : Fin n → Bool` agrees with `C` evaluated at the restriction
of `σ` to the first `k` labels. -/
theorem liftInputCircuit_eval
    {nNodes k n : ℕ} (C : Circuit nNodes k) (hk : k ≤ n)
    (σ : Fin n → Bool) (g : Fin nNodes) :
    (liftInputCircuit C hk).eval σ g =
      C.eval (fun i => σ (Fin.castLE hk i)) g := by
  apply WellFounded.induction (C.circuit_well_founded) g
  intro g ih
  rw [Circuit.eval_eq, Circuit.eval_eq]
  cases hnode : C.node g with
  | var i => simp [liftInputCircuit, liftInputNode, hnode]
  | const b => simp [liftInputCircuit, liftInputNode, hnode]
  | gate l u v =>
      have hu : Relation.TransGen C.edgeTo u g := by
        exact Relation.TransGen.single (by simp [Circuit.edgeTo, hnode])
      have hv : Relation.TransGen C.edgeTo v g := by
        exact Relation.TransGen.single (by simp [Circuit.edgeTo, hnode])
      have hnodeLift : (liftInputCircuit C hk).node g = NodeKind.gate l u v := by
        simp [liftInputCircuit, liftInputNode, hnode]
      simp only [hnodeLift]
      rw [ih u hu, ih v hv]

/-- Lifting the input labels preserves satisfiability. -/
theorem liftInputCircuit_satisfiable_iff
    {nNodes k n : ℕ} (C : Circuit nNodes k) (hk : k ≤ n) :
    (liftInputCircuit C hk).Satisfiable ↔ C.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ (Fin.castLE hk i), ?_⟩
    change (liftInputCircuit C hk).eval σ (C.output) = true at hσ
    rw [liftInputCircuit_eval] at hσ
    exact hσ
  · rintro ⟨σ, hσ⟩
    let σ' : Fin n → Bool := fun i =>
      if hi : (i : ℕ) < k then σ ⟨i, hi⟩ else false
    refine ⟨σ', ?_⟩
    have hrestrict : ∀ i : Fin k, σ' (Fin.castLE hk i) = σ i := by
      intro i
      simp [σ', i.isLt]
    change (liftInputCircuit C hk).eval σ' C.output = true
    rw [liftInputCircuit_eval]
    simpa [hrestrict] using hσ

end

end PCP.BGHSV04.TwoIndex
