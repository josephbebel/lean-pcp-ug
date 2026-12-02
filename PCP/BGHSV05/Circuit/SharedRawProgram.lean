import PCP.BGHSV05.Circuit.Depth
import PCP.BGHSV05.Circuit.RawExtension

/-!
# Translating a shared Boolean DAG into a `RawProgram`

Every output of a `SharedBinaryEncoderCircuit` with at least one input is computed by an AND/NOT
straight-line program with at most `3 + 7 · size` gates (`exists_rawProgram_of_sharedCircuit`).
The translation processes nodes in order of `nodeDepth` (`PCP.BGHSV05.Circuit.Depth`), one depth
at a time. Variable, constant and wire nodes become references to existing values; NOT and AND use
one gate and XOR at most seven (`sharedNodeRawCost` charges `7` to every gate node). Each node is
translated once, however many nodes read it, so sharing is kept and every gate of the DAG is
counted only once.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman SharedBinaryEncoderCircuit

/-- Every node reference `refs g` of a partial translation is a valid reference of `p`. -/
def SharedNodeRefsValid {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (p : RawProgram inputs)
    (refs : Fin C.nNodes → ℕ) : Prop :=
  ∀ g, refs g < inputs + p.numGates

/-- For every node `g` of depth `< k`, the reference `refs g` of `p` computes the value of `g` on
every input. -/
def SharedNodeRefsCorrectBelow {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (p : RawProgram inputs)
    (refs : Fin C.nNodes → ℕ) (k : ℕ) : Prop :=
  ∀ (inp : Fin inputs → Bool) (g : Fin C.nNodes), nodeDepth C g < k →
    p.val inp (refs g) = C.eval inp g

/-- The number of gates charged to translating one node: `0` for variable, constant and wire nodes,
`7` (the cost of XOR, an upper bound for NOT and AND) for gate nodes. -/
def sharedNodeRawCost {inputs nodes : ℕ} : SharedNode inputs nodes → ℕ
  | .var _ | .const _ | .wire _ => 0
  | .not _ | .and _ _ | .xor _ _ => 7

/-- Translating one node: if every node of smaller depth already has a correct reference in `p`,
and `p` has constant false and true references, then some extension `q` of `p` with at most
`sharedNodeRawCost (C.node g)` new gates has a reference computing node `g`. -/
theorem exists_compileSharedNode {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (p : RawProgram inputs)
    (refs : Fin C.nNodes → ℕ) (g : Fin C.nNodes)
    (falseRef trueRef : ℕ)
    (hfalse : falseRef < inputs + p.numGates)
    (htrue : trueRef < inputs + p.numGates)
    (hfalseVal : ∀ inp, p.val inp falseRef = false)
    (htrueVal : ∀ inp, p.val inp trueRef = true)
    (hrefs : SharedNodeRefsValid C p refs)
    (hcorrect : ∀ (inp : Fin inputs → Bool) (u : Fin C.nNodes),
      nodeDepth C u < nodeDepth C g → p.val inp (refs u) = C.eval inp u) :
    ∃ (q : RawProgram inputs) (r : ℕ),
      RawProgramExtends p q ∧
      r < inputs + q.numGates ∧
      q.numGates ≤ p.numGates + sharedNodeRawCost (C.node g) ∧
      ∀ inp, q.val inp r = C.eval inp g := by
  classical
  cases hnode : C.node g with
  | var i =>
      refine ⟨p, i, RawProgramExtends.refl p, by omega, ?_, ?_⟩
      · simp
      · intro inp
        have heval := C.eval_eq inp g
        rw [hnode] at heval
        rw [p.val_input inp i.isLt, heval]
  | const b =>
      cases b with
      | false =>
          refine ⟨p, falseRef, RawProgramExtends.refl p, hfalse, ?_, ?_⟩
          · simp
          · intro inp
            have heval := C.eval_eq inp g
            rw [hnode] at heval
            rw [hfalseVal, heval]
      | true =>
          refine ⟨p, trueRef, RawProgramExtends.refl p, htrue, ?_, ?_⟩
          · simp
          · intro inp
            have heval := C.eval_eq inp g
            rw [hnode] at heval
            rw [htrueVal, heval]
  | wire w =>
      refine ⟨p, refs w, RawProgramExtends.refl p, hrefs w, ?_, ?_⟩
      · simp
      · intro inp
        have hgdepth : nodeDepth C g = nodeDepth C w + 1 := by
          rw [nodeDepth_eq C g, hnode]
        have heval := C.eval_eq inp g
        rw [hnode] at heval
        rw [hcorrect inp w (by omega), heval]
  | not w =>
      obtain ⟨q, r, hpq, hr, hcount, heval⟩ :=
        exists_rawProgram_not_extension p (refs w) (hrefs w)
      refine ⟨q, r, hpq, hr, ?_, ?_⟩
      · simp only [sharedNodeRawCost]
        omega
      · intro inp
        have hgdepth : nodeDepth C g = nodeDepth C w + 1 := by
          rw [nodeDepth_eq C g, hnode]
        have hshared := C.eval_eq inp g
        rw [hnode] at hshared
        rw [heval, hcorrect inp w (by omega), hshared]
  | and l r =>
      obtain ⟨q, out, hpq, hout, hcount, heval⟩ :=
        exists_rawProgram_and_extension p (refs l) (refs r) (hrefs l) (hrefs r)
      refine ⟨q, out, hpq, hout, ?_, ?_⟩
      · simpa [hnode, sharedNodeRawCost] using hcount.trans (by omega)
      · intro inp
        have hgdepth : nodeDepth C g = max (nodeDepth C l) (nodeDepth C r) + 1 := by
          rw [nodeDepth_eq C g, hnode]
        have hshared := C.eval_eq inp g
        rw [hnode] at hshared
        rw [heval, hcorrect inp l (by omega), hcorrect inp r (by omega), hshared]
  | xor l r =>
      obtain ⟨q, out, hpq, hout, hcount, heval⟩ :=
        exists_rawProgram_xor_extension p falseRef (refs l) (refs r)
          hfalse hfalseVal (hrefs l) (hrefs r)
      refine ⟨q, out, hpq, hout, ?_, ?_⟩
      · simpa [hnode, sharedNodeRawCost] using hcount
      · intro inp
        have hgdepth : nodeDepth C g = max (nodeDepth C l) (nodeDepth C r) + 1 := by
          rw [nodeDepth_eq C g, hnode]
        have hshared := C.eval_eq inp g
        rw [hnode] at hshared
        rw [heval, hcorrect inp l (by omega), hcorrect inp r (by omega), hshared]

/-- The references `refs g` of `p` compute the value of `g` for every node `g` of depth `< k` and
for every node of depth exactly `k` in `done`. -/
def SharedNodeRefsCorrectAt {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (p : RawProgram inputs)
    (refs : Fin C.nNodes → ℕ) (k : ℕ) (done : Finset (Fin C.nNodes)) : Prop :=
  ∀ (inp : Fin inputs → Bool) (g : Fin C.nNodes),
    nodeDepth C g < k ∨ (nodeDepth C g = k ∧ g ∈ done) →
      p.val inp (refs g) = C.eval inp g

/-- Translating a finite set of nodes, all of depth `k`, when every node of depth `< k` is already
correct: the extension costs at most the sum of `sharedNodeRawCost` over the set and keeps the
earlier references correct. -/
theorem exists_compileSharedDepthSet {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ)
    (nodes : Finset (Fin C.nNodes))
    (hnodes : ∀ g ∈ nodes, nodeDepth C g = k)
    (p : RawProgram inputs) (refs : Fin C.nNodes → ℕ)
    (falseRef trueRef : ℕ)
    (hfalse : falseRef < inputs + p.numGates)
    (htrue : trueRef < inputs + p.numGates)
    (hfalseVal : ∀ inp, p.val inp falseRef = false)
    (htrueVal : ∀ inp, p.val inp trueRef = true)
    (hrefs : SharedNodeRefsValid C p refs)
    (hcorrect : SharedNodeRefsCorrectBelow C p refs k) :
    ∃ (q : RawProgram inputs) (nextRefs : Fin C.nNodes → ℕ),
      RawProgramExtends p q ∧
      SharedNodeRefsValid C q nextRefs ∧
      SharedNodeRefsCorrectAt C q nextRefs k nodes ∧
      q.numGates ≤ p.numGates + ∑ g ∈ nodes, sharedNodeRawCost (C.node g) := by
  classical
  induction nodes using Finset.induction_on with
  | empty =>
      refine ⟨p, refs, RawProgramExtends.refl p, hrefs, ?_, by simp⟩
      intro inp g hg
      exact hcorrect inp g (by simpa using hg)
  | @insert g nodes hg ih =>
      have hnodesTail : ∀ u ∈ nodes, nodeDepth C u = k := by
        intro u hu
        exact hnodes u (Finset.mem_insert_of_mem hu)
      obtain ⟨p1, refs1, hp1, hrefs1, hcorrect1, hcount1⟩ :=
        ih hnodesTail
      have hfalse1 : falseRef < inputs + p1.numGates :=
        lt_of_lt_of_le hfalse (Nat.add_le_add_left hp1.1 inputs)
      have htrue1 : trueRef < inputs + p1.numGates :=
        lt_of_lt_of_le htrue (Nat.add_le_add_left hp1.1 inputs)
      have hfalseVal1 : ∀ inp, p1.val inp falseRef = false := by
        intro inp
        rw [hp1.2 inp falseRef hfalse, hfalseVal]
      have htrueVal1 : ∀ inp, p1.val inp trueRef = true := by
        intro inp
        rw [hp1.2 inp trueRef htrue, htrueVal]
      have hgdepth : nodeDepth C g = k := hnodes g (by simp)
      obtain ⟨p2, r, hp2, hr, hcount2, heval⟩ :=
        exists_compileSharedNode C p1 refs1 g falseRef trueRef
          hfalse1 htrue1 hfalseVal1 htrueVal1 hrefs1
          (by
            intro inp u hu
            exact hcorrect1 inp u (Or.inl (by omega)))
      let refs2 : Fin C.nNodes → ℕ := Function.update refs1 g r
      refine ⟨p2, refs2, hp1.trans hp2, ?_, ?_, ?_⟩
      · intro u
        by_cases hug : u = g
        · subst u
          simpa only [refs2, Function.update_self]
        · simp only [refs2, Function.update_of_ne hug]
          exact lt_of_lt_of_le (hrefs1 u) (Nat.add_le_add_left hp2.1 inputs)
      · intro inp u hu
        by_cases hug : u = g
        · subst u
          simp only [refs2, Function.update_self]
          exact heval inp
        · simp only [refs2, Function.update_of_ne hug]
          rw [hp2.2 inp (refs1 u) (hrefs1 u)]
          apply hcorrect1 inp u
          rcases hu with hu | ⟨hudepth, huinsert⟩
          · exact Or.inl hu
          · exact Or.inr ⟨hudepth, (Finset.mem_insert.mp huinsert).resolve_left hug⟩
      · rw [Finset.sum_insert hg]
        omega

/-- The nodes occurring at one exact depth. -/
noncomputable def sharedNodesAtDepth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    Finset (Fin C.nNodes) :=
  Finset.univ.filter fun g => nodeDepth C g = k

/-- The total gate charge `sharedNodeRawCost` of the nodes of depth `< k`. -/
noncomputable def sharedRawCostBelow {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) : ℕ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin C.nNodes => nodeDepth C g < k),
    sharedNodeRawCost (C.node g)

theorem sharedRawCostBelow_succ {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    sharedRawCostBelow C (k + 1) =
      sharedRawCostBelow C k +
        ∑ g ∈ sharedNodesAtDepth C k, sharedNodeRawCost (C.node g) := by
  classical
  let below := Finset.univ.filter (fun g : Fin C.nNodes => nodeDepth C g < k)
  let exact := sharedNodesAtDepth C k
  have hdis : Disjoint below exact := by
    rw [Finset.disjoint_left]
    intro g hbelow hexact
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hbelow
    simp only [exact, sharedNodesAtDepth, Finset.mem_filter, Finset.mem_univ,
      true_and] at hexact
    omega
  have hunion : below ∪ exact =
      Finset.univ.filter (fun g : Fin C.nNodes => nodeDepth C g < k + 1) := by
    ext g
    simp only [below, exact, sharedNodesAtDepth, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  rw [sharedRawCostBelow, sharedRawCostBelow, ← hunion,
    Finset.sum_union hdis]

theorem sharedNodeRawCost_eq_gateIndicator {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (g : Fin C.nNodes) :
    sharedNodeRawCost (C.node g) = if g ∈ C.gates then 7 else 0 := by
  have hgate : g ∈ C.gates ↔ (C.node g).isGate :=
    ⟨C.gates_are_gates g, C.gates_complete g⟩
  cases hnode : C.node g <;>
    simp [sharedNodeRawCost, SharedNode.isGate, hnode] at hgate ⊢
  all_goals assumption

theorem sum_sharedNodeRawCost_eq {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (∑ g : Fin C.nNodes, sharedNodeRawCost (C.node g)) = 7 * C.size := by
  classical
  calc
    (∑ g : Fin C.nNodes, sharedNodeRawCost (C.node g)) =
        ∑ g : Fin C.nNodes, if g ∈ C.gates then 7 else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          exact sharedNodeRawCost_eq_gateIndicator C g
    _ = 7 * C.gates.card := by simp [Nat.mul_comm]
    _ = 7 * C.size := by simp [SharedBinaryEncoderCircuit.size]

/-- Translating every node of depth `< k`, starting from a program with constant false and true
references, with at most `sharedRawCostBelow C k` new gates. -/
theorem exists_compileSharedBelow {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ)
    (p : RawProgram inputs) (refs : Fin C.nNodes → ℕ)
    (falseRef trueRef : ℕ)
    (hfalse : falseRef < inputs + p.numGates)
    (htrue : trueRef < inputs + p.numGates)
    (hfalseVal : ∀ inp, p.val inp falseRef = false)
    (htrueVal : ∀ inp, p.val inp trueRef = true)
    (hrefs : SharedNodeRefsValid C p refs) :
    ∃ (q : RawProgram inputs) (nextRefs : Fin C.nNodes → ℕ),
      RawProgramExtends p q ∧
      SharedNodeRefsValid C q nextRefs ∧
      SharedNodeRefsCorrectBelow C q nextRefs k ∧
      q.numGates ≤ p.numGates + sharedRawCostBelow C k := by
  induction k with
  | zero =>
      refine ⟨p, refs, RawProgramExtends.refl p, hrefs, ?_, by simp [sharedRawCostBelow]⟩
      intro inp g hg
      omega
  | succ k ih =>
      obtain ⟨p1, refs1, hp1, hrefs1, hcorrect1, hcount1⟩ := ih
      have hfalse1 : falseRef < inputs + p1.numGates :=
        lt_of_lt_of_le hfalse (Nat.add_le_add_left hp1.1 inputs)
      have htrue1 : trueRef < inputs + p1.numGates :=
        lt_of_lt_of_le htrue (Nat.add_le_add_left hp1.1 inputs)
      have hfalseVal1 : ∀ inp, p1.val inp falseRef = false := by
        intro inp
        rw [hp1.2 inp falseRef hfalse, hfalseVal]
      have htrueVal1 : ∀ inp, p1.val inp trueRef = true := by
        intro inp
        rw [hp1.2 inp trueRef htrue, htrueVal]
      have hnodes : ∀ g ∈ sharedNodesAtDepth C k, nodeDepth C g = k := by
        intro g hg
        simpa [sharedNodesAtDepth] using hg
      obtain ⟨p2, refs2, hp2, hrefs2, hcorrect2, hcount2⟩ :=
        exists_compileSharedDepthSet C k (sharedNodesAtDepth C k) hnodes
          p1 refs1 falseRef trueRef hfalse1 htrue1 hfalseVal1 htrueVal1
          hrefs1 hcorrect1
      refine ⟨p2, refs2, hp1.trans hp2, hrefs2, ?_, ?_⟩
      · intro inp g hg
        apply hcorrect2 inp g
        by_cases hlt : nodeDepth C g < k
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, by simp [sharedNodesAtDepth]; omega⟩
      · rw [sharedRawCostBelow_succ]
        omega

/-- The accumulated charge below any frontier is bounded by seven times the shared gate count. -/
theorem sharedRawCostBelow_le_size {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    sharedRawCostBelow C k ≤ 7 * C.size := by
  classical
  calc
    sharedRawCostBelow C k ≤
        ∑ g : Fin C.nNodes, sharedNodeRawCost (C.node g) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro i hi hnot
        omega
    _ = 7 * C.size := sum_sharedNodeRawCost_eq C

/-- Every output `j` of a shared Boolean circuit with at least one input is computed by an AND/NOT
straight-line program with at most `3 + 7 · C.size` gates. -/
theorem exists_rawProgram_of_sharedCircuit {inputs outputs : ℕ}
    (hinputs : 0 < inputs) (C : SharedBinaryEncoderCircuit inputs outputs)
    (j : Fin outputs) :
    ∃ p : RawProgram inputs,
      p.numGates ≤ 3 + 7 * C.size ∧
      ∀ inp, p.val inp p.out = C.evalOutputs inp j := by
  let p0 := rawProgramBooleanConstants inputs hinputs
  let falseRef := inputs + 1
  let trueRef := inputs + 2
  let refs0 : Fin C.nNodes → ℕ := fun _ => falseRef
  have hfalse : falseRef < inputs + p0.numGates := by
    simp [falseRef, p0, rawProgramBooleanConstants]
  have htrue : trueRef < inputs + p0.numGates := by
    simp [trueRef, p0, rawProgramBooleanConstants]
  have hfalseVal : ∀ inp, p0.val inp falseRef = false := by
    intro inp
    exact rawProgramBooleanConstants_false inputs hinputs inp
  have htrueVal : ∀ inp, p0.val inp trueRef = true := by
    intro inp
    exact rawProgramBooleanConstants_true inputs hinputs inp
  have hrefs0 : SharedNodeRefsValid C p0 refs0 := by
    intro g
    exact hfalse
  obtain ⟨q, refs, hpq, hrefs, hcorrect, hcount⟩ :=
    exists_compileSharedBelow C (circuitDepth C + 1) p0 refs0 falseRef trueRef
      hfalse htrue hfalseVal htrueVal hrefs0
  let r := refs (C.outputs j)
  have hr : r < inputs + q.numGates := hrefs (C.outputs j)
  let result := rawProgramSetOutput q r hr
  refine ⟨result, ?_, ?_⟩
  · dsimp only [result]
    rw [rawProgramSetOutput_numGates]
    have hcost := sharedRawCostBelow_le_size C (circuitDepth C + 1)
    dsimp only [p0] at hcount
    simp only [rawProgramBooleanConstants] at hcount
    omega
  · intro inp
    change q.val inp r = C.evalOutputs inp j
    have hdepth := nodeDepth_outputs_le C j
    have hout := hcorrect inp (C.outputs j) (by omega)
    simpa [r, evalOutputs_apply] using hout

end
end PCP.BGHSV05
