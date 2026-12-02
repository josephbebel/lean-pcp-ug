import Codes.Spielman.VariableLength

/-!
# Depth of the shared encoder circuits

`SharedBinaryEncoderCircuit` is a DAG with a well-founded edge relation and has no depth measure,
so this file defines one. `nodeDepth` follows `SharedBinaryEncoderCircuit.eval` exactly, replacing
the Boolean operations by `max + 1`; a `wire` alias counts as one level. This can only
over-estimate the depth of the underlying Boolean circuit, and it is the depth seen by a
layer-by-layer evaluator, in which a copy also occupies a layer.

The main result is `spielmanSystematicCircuit_depth_le`: the systematic encoder of Spielman's
code (*Linear-time encodable and decodable error-correcting codes*, the `Codes.Spielman`
component) has depth `O(log N)` with an explicit constant. A layer-by-layer evaluator of the
encoder makes one pass per layer, so its cost is controlled by this depth bound; the size bound
alone does not suffice, since evaluating gate by gate costs `Θ(size · width)`.

The chain of estimates is the depth analogue of `spielmanSystematicCircuit_size_le`:

* `wireCircuit_circuitDepth`, `constFalseVector_circuitDepth`, `zeroExtendCircuit_circuitDepth`:
  the circuits that only rearrange or pad wires have depth `0`;
* `parallel_circuitDepth_le`: parallel assembly takes a `max`;
* `compose_circuitDepth_le`: serial composition adds, with `+ 1` for the wire alias that
  `composeRightNode` puts at every `var` of the second circuit;
* `paddedTannerCheckCircuit_circuitDepth_le`: the padded Tanner-code layer adds at most `2` to the
  depth of the fixed local circuit, independently of the expander size, since the expander enters
  only through `parallelFixedOutput`, which is a `max` over the vertex circuits;
* `recursiveCircuit_circuitDepth_le`: each recursion level adds a constant, and there are
  `Nat.log2 N + 1` levels.

The statements are for an arbitrary `StrongRecursiveData` `D`; the bounds depend on `D` only
through the depths of its base circuit `D.base` and of the local circuit `D.supply.circuit` of its
padded layers.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.DinurReingold.CodeAssembly
open Codes.Spielman.VariableLength

noncomputable section

/-! ### 1. The depth measure -/

/-- The longest path from a node back to inputs and constants. -/
noncomputable def nodeDepth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (g : Fin C.nNodes) : ℕ :=
  WellFounded.fix (C.wellFounded)
    (fun g' rec =>
      match h : C.node g' with
      | SharedNode.var _ => 0
      | SharedNode.const _ => 0
      | SharedNode.wire w => rec w (Relation.TransGen.single (by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h])) + 1
      | SharedNode.not w => rec w (Relation.TransGen.single (by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h])) + 1
      | SharedNode.and l r =>
          max (rec l (Relation.TransGen.single (by
                simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h])))
              (rec r (Relation.TransGen.single (by
                simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]))) + 1
      | SharedNode.xor l r =>
          max (rec l (Relation.TransGen.single (by
                simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h])))
              (rec r (Relation.TransGen.single (by
                simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]))) + 1)
    g

/-- The defining equation of `nodeDepth`, the exact analogue of
`SharedBinaryEncoderCircuit.eval_eq`. -/
theorem nodeDepth_eq {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (g : Fin C.nNodes) :
    nodeDepth C g = match C.node g with
      | SharedNode.var _ => 0
      | SharedNode.const _ => 0
      | SharedNode.wire w => nodeDepth C w + 1
      | SharedNode.not w => nodeDepth C w + 1
      | SharedNode.and l r => max (nodeDepth C l) (nodeDepth C r) + 1
      | SharedNode.xor l r => max (nodeDepth C l) (nodeDepth C r) + 1 := by
  unfold nodeDepth
  rw [WellFounded.fix_eq]
  split <;> simp_all

/-- The circuit's depth: the longest path feeding any output wire. -/
noncomputable def circuitDepth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) : ℕ :=
  Finset.univ.sup fun j : Fin outputs => nodeDepth C (C.outputs j)

theorem nodeDepth_outputs_le {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (j : Fin outputs) :
    nodeDepth C (C.outputs j) ≤ circuitDepth C :=
  Finset.le_sup (f := fun j : Fin outputs => nodeDepth C (C.outputs j)) (Finset.mem_univ j)

theorem circuitDepth_le_iff {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (b : ℕ) :
    circuitDepth C ≤ b ↔ ∀ j, nodeDepth C (C.outputs j) ≤ b := by
  simp [circuitDepth, Finset.sup_le_iff]

/-- Every predecessor of a node is strictly shallower.  This is what makes the layering of a
circuit by `nodeDepth` legal: a gate placed in layer `k` reads only values already present. -/
theorem nodeDepth_lt_of_edgeTo {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {u v : Fin C.nNodes} (h : C.edgeTo u v) :
    nodeDepth C u < nodeDepth C v := by
  rw [nodeDepth_eq (C := C) v]
  unfold SharedBinaryEncoderCircuit.edgeTo SharedNode.edgeTo at h
  cases hv : C.node v with
  | var i => rw [hv] at h; exact absurd h not_false
  | const b => rw [hv] at h; exact absurd h not_false
  | wire w => rw [hv] at h; subst h; simp
  | not w => rw [hv] at h; subst h; simp
  | and l r =>
      rw [hv] at h
      rcases h with rfl | rfl <;> simp
  | xor l r =>
      rw [hv] at h
      rcases h with rfl | rfl <;> simp

/-! ### 2. Structural circuits have depth zero -/

theorem nodeDepth_wireCircuit {inputs outputs : ℕ} (f : Fin outputs → Fin inputs)
    (g : Fin (wireCircuit f).nNodes) : nodeDepth (wireCircuit f) g = 0 := by
  rw [nodeDepth_eq]
  rfl

@[simp] theorem wireCircuit_circuitDepth {inputs outputs : ℕ} (f : Fin outputs → Fin inputs) :
    circuitDepth (wireCircuit f) = 0 := by
  refine Nat.le_antisymm ((circuitDepth_le_iff _ _).mpr ?_) (Nat.zero_le _)
  intro j
  exact le_of_eq (nodeDepth_wireCircuit f _)

@[simp] theorem castOutputs_circuitDepth {inputs outputs outputs' : ℕ}
    (h : outputs = outputs') (C : SharedBinaryEncoderCircuit inputs outputs) :
    circuitDepth (castOutputs h C) = circuitDepth C := by
  cases h
  rfl

/-! ### 3. Parallel assembly takes a maximum -/

theorem nodeDepth_parallel_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (i : Fin C.nNodes) :
    nodeDepth (parallel C D)
        (Fin.cast (parallel_nNodes C D).symm (leftNode (right := D.nNodes) i)) =
      nodeDepth C i := by
  let hnodes : (parallel C D).nNodes = C.nNodes + D.nNodes := parallel_nNodes C D
  change nodeDepth (parallel C D)
      (Fin.cast hnodes.symm (leftNode (right := D.nNodes) i)) = nodeDepth C i
  apply WellFounded.induction C.wellFounded i
  intro i ih
  rw [nodeDepth_eq (C := parallel C D), nodeDepth_eq (C := C)]
  have hnode : (parallel C D).node
      (Fin.cast hnodes.symm (leftNode (right := D.nNodes) i)) = parallelLeftNode C D i :=
    parallelNode_left C D i
  rw [hnode]
  cases h : C.node i with
  | var j => simp [parallelLeftNode, h]
  | const b => simp [parallelLeftNode, h]
  | wire w =>
      have hw : C.edgeTo w i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelLeftNode, h]
      change nodeDepth (parallel C D)
          (Fin.cast hnodes.symm (leftNode (right := D.nNodes) w)) + 1 = _
      rw [ih w (Relation.TransGen.single hw)]
  | not w =>
      have hw : C.edgeTo w i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelLeftNode, h]
      change nodeDepth (parallel C D)
          (Fin.cast hnodes.symm (leftNode (right := D.nNodes) w)) + 1 = _
      rw [ih w (Relation.TransGen.single hw)]
  | and l r =>
      have hl : C.edgeTo l i := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelLeftNode, h]
      change max (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) l)))
          (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) r))) + 1 = _
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : C.edgeTo l i := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelLeftNode, h]
      change max (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) l)))
          (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) r))) + 1 = _
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

theorem nodeDepth_parallel_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (j : Fin D.nNodes) :
    nodeDepth (parallel C D)
        (Fin.cast (parallel_nNodes C D).symm (rightNode (left := C.nNodes) j)) =
      nodeDepth D j := by
  let hnodes : (parallel C D).nNodes = C.nNodes + D.nNodes := parallel_nNodes C D
  change nodeDepth (parallel C D)
      (Fin.cast hnodes.symm (rightNode (left := C.nNodes) j)) = nodeDepth D j
  apply WellFounded.induction D.wellFounded j
  intro j ih
  rw [nodeDepth_eq (C := parallel C D), nodeDepth_eq (C := D)]
  have hnode : (parallel C D).node
      (Fin.cast hnodes.symm (rightNode (left := C.nNodes) j)) = parallelRightNode C D j :=
    parallelNode_right C D j
  rw [hnode]
  cases h : D.node j with
  | var k => simp [parallelRightNode, h]
  | const b => simp [parallelRightNode, h]
  | wire w =>
      have hw : D.edgeTo w j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelRightNode, h]
      change nodeDepth (parallel C D)
          (Fin.cast hnodes.symm (rightNode (left := C.nNodes) w)) + 1 = _
      rw [ih w (Relation.TransGen.single hw)]
  | not w =>
      have hw : D.edgeTo w j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelRightNode, h]
      change nodeDepth (parallel C D)
          (Fin.cast hnodes.symm (rightNode (left := C.nNodes) w)) + 1 = _
      rw [ih w (Relation.TransGen.single hw)]
  | and l r =>
      have hl : D.edgeTo l j := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelRightNode, h]
      change max (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) l)))
          (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) r))) + 1 = _
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : D.edgeTo l j := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [parallelRightNode, h]
      change max (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) l)))
          (nodeDepth (parallel C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) r))) + 1 = _
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

theorem parallel_circuitDepth_le {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    circuitDepth (parallel C D) ≤ max (circuitDepth C) (circuitDepth D) := by
  refine (circuitDepth_le_iff _ _).mpr ?_
  intro j
  induction j using Fin.addCases with
  | left j =>
      have hout : (parallel C D).outputs (Fin.castAdd outputs₂ j) =
          Fin.cast (parallel_nNodes C D).symm
            (leftNode (right := D.nNodes) (C.outputs j)) := by
        simp [parallel, Fin.append_left]
      rw [hout, nodeDepth_parallel_left]
      exact le_trans (nodeDepth_outputs_le C j) (le_max_left _ _)
  | right j =>
      have hout : (parallel C D).outputs (Fin.natAdd outputs₁ j) =
          Fin.cast (parallel_nNodes C D).symm
            (rightNode (left := C.nNodes) (D.outputs j)) := by
        simp [parallel, Fin.append_right]
      rw [hout, nodeDepth_parallel_right]
      exact le_trans (nodeDepth_outputs_le D j) (le_max_right _ _)

/-! ### 4. Serial composition adds

`composeRightNode` sends each `var` of the second circuit to a `wire` alias of the corresponding
output node of the first, so the second circuit's nodes sit exactly `circuitDepth C + 1` levels
above where they sat on their own. -/

theorem nodeDepth_compose_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (i : Fin C.nNodes) :
    nodeDepth (compose C D)
        (Fin.cast (compose_nNodes C D).symm (leftNode (right := D.nNodes) i)) =
      nodeDepth C i := by
  let hnodes : (compose C D).nNodes = C.nNodes + D.nNodes := compose_nNodes C D
  change nodeDepth (compose C D)
      (Fin.cast hnodes.symm (leftNode (right := D.nNodes) i)) = nodeDepth C i
  apply WellFounded.induction C.wellFounded i
  intro i ih
  rw [nodeDepth_eq (C := compose C D), nodeDepth_eq (C := C)]
  have hnode : (compose C D).node
      (Fin.cast hnodes.symm (leftNode (right := D.nNodes) i)) = composeLeftNode C D i :=
    composeNode_left C D i
  rw [hnode]
  cases h : C.node i with
  | var j => simp [composeLeftNode, h]
  | const b => simp [composeLeftNode, h]
  | wire w =>
      have hw : C.edgeTo w i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeLeftNode, h]
      change nodeDepth (compose C D)
          (Fin.cast hnodes.symm (leftNode (right := D.nNodes) w)) + 1 = _
      rw [ih w (Relation.TransGen.single hw)]
  | not w =>
      have hw : C.edgeTo w i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeLeftNode, h]
      change nodeDepth (compose C D)
          (Fin.cast hnodes.symm (leftNode (right := D.nNodes) w)) + 1 = _
      rw [ih w (Relation.TransGen.single hw)]
  | and l r =>
      have hl : C.edgeTo l i := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeLeftNode, h]
      change max (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) l)))
          (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) r))) + 1 = _
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : C.edgeTo l i := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeLeftNode, h]
      change max (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) l)))
          (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (leftNode (right := D.nNodes) r))) + 1 = _
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

theorem nodeDepth_compose_right_le {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (j : Fin D.nNodes) :
    nodeDepth (compose C D)
        (Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) j)) ≤
      nodeDepth D j + (circuitDepth C + 1) := by
  let hnodes : (compose C D).nNodes = C.nNodes + D.nNodes := compose_nNodes C D
  change nodeDepth (compose C D)
      (Fin.cast hnodes.symm (rightNode (left := C.nNodes) j)) ≤ _
  apply WellFounded.induction D.wellFounded j
  intro j ih
  rw [nodeDepth_eq (C := compose C D), nodeDepth_eq (C := D)]
  have hnode : (compose C D).node
      (Fin.cast hnodes.symm (rightNode (left := C.nNodes) j)) = composeRightNode C D j :=
    composeNode_right C D j
  rw [hnode]
  cases h : D.node j with
  | var k =>
      simp only [composeRightNode, h]
      change nodeDepth (compose C D)
          (Fin.cast hnodes.symm (leftNode (right := D.nNodes) (C.outputs k))) + 1 ≤ _
      rw [nodeDepth_compose_left C D (C.outputs k)]
      have := nodeDepth_outputs_le C k
      omega
  | const b => simp [composeRightNode, h]
  | wire w =>
      have hw : D.edgeTo w j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeRightNode, h]
      change nodeDepth (compose C D)
          (Fin.cast hnodes.symm (rightNode (left := C.nNodes) w)) + 1 ≤ _
      have := ih w (Relation.TransGen.single hw)
      omega
  | not w =>
      have hw : D.edgeTo w j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeRightNode, h]
      change nodeDepth (compose C D)
          (Fin.cast hnodes.symm (rightNode (left := C.nNodes) w)) + 1 ≤ _
      have := ih w (Relation.TransGen.single hw)
      omega
  | and l r =>
      have hl : D.edgeTo l j := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeRightNode, h]
      change max (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) l)))
          (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) r))) + 1 ≤ _
      have h1 := ih l (Relation.TransGen.single hl)
      have h2 := ih r (Relation.TransGen.single hr)
      omega
  | xor l r =>
      have hl : D.edgeTo l j := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp only [composeRightNode, h]
      change max (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) l)))
          (nodeDepth (compose C D)
            (Fin.cast hnodes.symm (rightNode (left := C.nNodes) r))) + 1 ≤ _
      have h1 := ih l (Relation.TransGen.single hl)
      have h2 := ih r (Relation.TransGen.single hr)
      omega

theorem compose_circuitDepth_le {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    circuitDepth (compose C D) ≤ circuitDepth D + circuitDepth C + 1 := by
  refine (circuitDepth_le_iff _ _).mpr ?_
  intro j
  have hout : (compose C D).outputs j =
      Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) (D.outputs j)) := rfl
  rw [hout]
  have h1 := nodeDepth_compose_right_le C D (D.outputs j)
  have h2 := nodeDepth_outputs_le D j
  omega

/-! ### 5. The zero-padding circuits -/

@[simp] theorem constFalseSharedCircuit_circuitDepth (inputs : ℕ) :
    circuitDepth (constFalseSharedCircuit inputs) = 0 := by
  refine Nat.le_antisymm ((circuitDepth_le_iff _ _).mpr ?_) (Nat.zero_le _)
  intro j
  have hnode : (constFalseSharedCircuit inputs).node
      ((constFalseSharedCircuit inputs).outputs j) = SharedNode.const false := by
    simp [constFalseSharedCircuit]
  rw [nodeDepth_eq, hnode]

@[simp] theorem constFalseVector_circuitDepth (inputs outputs : ℕ) :
    circuitDepth (constFalseVector inputs outputs) = 0 := by
  induction outputs with
  | zero => simp [constFalseVector]
  | succ n ih =>
      have hpar := parallel_circuitDepth_le (constFalseVector inputs n)
        (constFalseSharedCircuit inputs)
      have hconst := constFalseSharedCircuit_circuitDepth inputs
      rw [constFalseVector]
      omega

@[simp] theorem zeroExtendCircuit_circuitDepth {inputs outputs : ℕ} (h : inputs ≤ outputs) :
    circuitDepth (zeroExtendCircuit h) = 0 := by
  have hpar := parallel_circuitDepth_le (wireCircuit (fun i : Fin inputs => i))
    (constFalseVector inputs (outputs - inputs))
  rw [zeroExtendCircuit, castOutputs_circuitDepth]
  simp at hpar
  omega

/-! ### 6. The Tanner assembly

`parallelFixedOutput` is where the expander's `n` vertices enter, and it is a `max`: this is the
step that makes the layer depth independent of the layer width. -/

theorem parallelFixedOutput_circuitDepth_le {inputs checkLength : ℕ} :
    ∀ {right : ℕ} (C : Fin right → SharedBinaryEncoderCircuit inputs checkLength) (B : ℕ),
      (∀ v, circuitDepth (C v) ≤ B) → circuitDepth (parallelFixedOutput C) ≤ B := by
  intro right
  induction right with
  | zero =>
      intro C B _
      simp [parallelFixedOutput]
  | succ n ih =>
      intro C B hC
      have htail := ih (fun v => C v.castSucc) B (fun v => hC v.castSucc)
      have hlast := hC (Fin.last n)
      have hpar := parallel_circuitDepth_le
        (parallelFixedOutput (fun v => C v.castSucc)) (C (Fin.last n))
      rw [parallelFixedOutput, castOutputs_circuitDepth]
      omega

theorem tannerNeighborhoodCircuit_circuitDepth_le
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) (v : Fin right) :
    circuitDepth (tannerNeighborhoodCircuit G C v) ≤ circuitDepth C + 1 := by
  have h := compose_circuitDepth_le (wireCircuit (G.neighborhood v)) C
  rw [tannerNeighborhoodCircuit]
  simp only [wireCircuit_circuitDepth] at h
  omega

theorem tannerCheckCircuit_circuitDepth_le
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    circuitDepth (tannerCheckCircuit G C) ≤ circuitDepth C + 1 :=
  parallelFixedOutput_circuitDepth_le _ _
    (fun v => tannerNeighborhoodCircuit_circuitDepth_le G C v)

theorem expanderTannerCheckCircuit_circuitDepth_le
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) (C : SharedBinaryEncoderCircuit D k) :
    circuitDepth (expanderTannerCheckCircuit X hE C) ≤ circuitDepth C + 1 :=
  tannerCheckCircuit_circuitDepth_le _ C

/-- **The padded Tanner layer over an ordered Tanner graph adds at most two levels**: one for the
wire aliases of the `zeroExtendCircuit` composition and one for the neighbourhood wiring of
`parallelFixedOutput`. The bound does not mention `n`, the number of expander vertices, and
depends on the wiring only through the given `OrderedTannerGraph`. -/
theorem paddedGraphTannerCheckCircuit_circuitDepth_le
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    circuitDepth (paddedGraphTannerCheckCircuit G hIn hOut C) ≤ circuitDepth C + 2 := by
  have htanner := tannerCheckCircuit_circuitDepth_le G C
  have hcomp := compose_circuitDepth_le (zeroExtendCircuit hIn) (tannerCheckCircuit G C)
  have hpar := parallel_circuitDepth_le
    (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
    (constFalseVector M (K - k * n))
  rw [paddedGraphTannerCheckCircuit, castOutputs_circuitDepth]
  simp only [zeroExtendCircuit_circuitDepth, constFalseVector_circuitDepth] at hcomp hpar
  omega

/-- **The padded Tanner layer adds at most two levels**: one for the wire aliases of the
`zeroExtendCircuit` composition and one for the neighbourhood wiring of `parallelFixedOutput`.
The bound does not mention `n`, the number of expander vertices. -/
theorem paddedTannerCheckCircuit_circuitDepth_le
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    circuitDepth (paddedTannerCheckCircuit X hE hIn hOut C) ≤ circuitDepth C + 2 := by
  have htanner := expanderTannerCheckCircuit_circuitDepth_le X hE C
  have hcomp := compose_circuitDepth_le (zeroExtendCircuit hIn)
    (expanderTannerCheckCircuit X hE C)
  have hpar := parallel_circuitDepth_le
    (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
    (constFalseVector M (K - k * n))
  rw [paddedTannerCheckCircuit, castOutputs_circuitDepth]
  simp only [zeroExtendCircuit_circuitDepth, constFalseVector_circuitDepth] at hcomp hpar
  omega

theorem StrongPaddedLayer_encoderCircuit_circuitDepth_le
    {F : StrongPaddedLayerSupply} {M K : ℕ} (L : StrongPaddedLayer F M K) :
    circuitDepth L.encoderCircuit ≤ circuitDepth F.circuit + 2 :=
  paddedGraphTannerCheckCircuit_circuitDepth_le _ _ _ _

/-! ### 7. One recursive level -/

/-- `recursiveStep` composes three blocks in series, each behind a wire selector, so its depth is
at most the sum of the three depths plus `4` for the aliases, independently of the widths. -/
theorem recursiveStep_circuitDepth_le {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') :
    circuitDepth (recursiveStep A L C) ≤
      circuitDepth A + circuitDepth L + circuitDepth C + 4 := by
  have hstep : recursiveStep A L C =
      compose (parallel (wireCircuit (fun i : Fin m' => i)) A)
        (compose (parallel (wireCircuit (Fin.castAdd m))
              (compose (wireCircuit (Fin.natAdd m')) L))
          (parallel (wireCircuit (fun i : Fin (m' + block) => i))
            (compose (wireCircuit (Fin.natAdd m')) C))) := rfl
  have hxA := parallel_circuitDepth_le (wireCircuit (fun i : Fin m' => i)) A
  have hlower := compose_circuitDepth_le (wireCircuit (Fin.natAdd m' (m := m))) L
  have hxLower := parallel_circuitDepth_le (wireCircuit (Fin.castAdd (n := m') m))
    (compose (wireCircuit (Fin.natAdd m' (m := m))) L)
  have hfinal := compose_circuitDepth_le (wireCircuit (Fin.natAdd m' (m := block))) C
  have hkeep := parallel_circuitDepth_le (wireCircuit (fun i : Fin (m' + block) => i))
    (compose (wireCircuit (Fin.natAdd m' (m := block))) C)
  have hinner := compose_circuitDepth_le
    (parallel (wireCircuit (Fin.castAdd (n := m') m))
      (compose (wireCircuit (Fin.natAdd m' (m := m))) L))
    (parallel (wireCircuit (fun i : Fin (m' + block) => i))
      (compose (wireCircuit (Fin.natAdd m' (m := block))) C))
  have houter := compose_circuitDepth_le
    (parallel (wireCircuit (fun i : Fin m' => i)) A)
    (compose
      (parallel (wireCircuit (Fin.castAdd (n := m') m))
        (compose (wireCircuit (Fin.natAdd m' (m := m))) L))
      (parallel (wireCircuit (fun i : Fin (m' + block) => i))
        (compose (wireCircuit (Fin.natAdd m' (m := block))) C)))
  rw [hstep]
  simp only [wireCircuit_circuitDepth] at hxA hlower hxLower hfinal hkeep
  omega

/-! ### 8. The recursion: a constant per level -/

/-- The depth added by one level of `recursiveCircuit`: two padded-Tanner layers plus the four
alias levels of `recursiveStep`. -/
def spielmanLevelDepth (D : StrongRecursiveData) : ℕ :=
  2 * circuitDepth D.supply.circuit + 8

theorem recursiveCircuit_circuitDepth_le (D : StrongRecursiveData) (k : ℕ) :
    circuitDepth (recursiveCircuit D.encoderData k) ≤
      circuitDepth D.base + k * spielmanLevelDepth D := by
  induction k with
  | zero => simp [recursiveCircuit, StrongRecursiveData.encoderData]
  | succ k ih =>
      have hA : circuitDepth (D.layerA k).encoderCircuit ≤
          circuitDepth D.supply.circuit + 2 :=
        StrongPaddedLayer_encoderCircuit_circuitDepth_le _
      have hC : circuitDepth (D.layerC k).encoderCircuit ≤
          circuitDepth D.supply.circuit + 2 :=
        StrongPaddedLayer_encoderCircuit_circuitDepth_le _
      have hstep := recursiveStep_circuitDepth_le
        (D.layerA k).encoderCircuit (recursiveCircuit D.encoderData k)
        (D.layerC k).encoderCircuit
      have hunfold : recursiveCircuit D.encoderData (k + 1) =
          castOutputs (blockLength_succ D.n₀ k).symm
            (recursiveStep (D.layerA k).encoderCircuit (recursiveCircuit D.encoderData k)
              (D.layerC k).encoderCircuit) := rfl
      rw [hunfold, castOutputs_circuitDepth]
      have hmul : (k + 1) * spielmanLevelDepth D =
          k * spielmanLevelDepth D + spielmanLevelDepth D := by ring
      rw [hmul]
      simp only [spielmanLevelDepth] at *
      omega

/-! ### 9. The Spielman encoder -/

theorem spielmanCircuit_circuitDepth_le (D : StrongRecursiveData) (a : ℕ) :
    circuitDepth (spielmanCircuit D a) ≤
      circuitDepth D.base + (Nat.log2 a + 1) * spielmanLevelDepth D + 1 := by
  by_cases ha : a = 0
  · subst a
    simp only [spielmanCircuit]
    change circuitDepth (castOutputs (show 0 = spielmanBlockLength D 0 by
      simp [spielmanBlockLength]) (wireCircuit (Fin.elim0))) ≤ _
    rw [castOutputs_circuitDepth, wireCircuit_circuitDepth]
    exact Nat.zero_le _
  · have hrec := recursiveCircuit_circuitDepth_le D (Nat.log2 a + 1)
    have hcomp := compose_circuitDepth_le
      (zeroExtendCircuit (spielman_message_bounds D (Nat.pos_of_ne_zero ha)).1)
      (recursiveCircuit D.encoderData (Nat.log2 a + 1))
    have hunfold : circuitDepth (spielmanCircuit D a) =
        circuitDepth (compose
          (zeroExtendCircuit (spielman_message_bounds D (Nat.pos_of_ne_zero ha)).1)
          (recursiveCircuit D.encoderData (Nat.log2 a + 1))) := by
      simp only [spielmanCircuit, dite_eq_right ha]
      rw [castOutputs_circuitDepth]
    rw [hunfold]
    simp only [zeroExtendCircuit_circuitDepth] at hcomp
    omega

/-- **The Spielman systematic encoder circuit has logarithmic depth, with an explicit constant.**
The systematic prefix is a `wireCircuit` placed in parallel, so it costs nothing; each recursion
level costs `spielmanLevelDepth D`, which includes the `2` levels per padded Tanner layer; and
there are `Nat.log2 N + 1` recursion levels.

`spielmanLevelDepth D = 2 * circuitDepth D.supply.circuit + 8` and `circuitDepth D.base` do not
depend on `N`. -/
theorem spielmanSystematicCircuit_depth_le (D : StrongRecursiveData) (N : ℕ) :
    circuitDepth (spielmanSystematicCircuit D N) ≤
      circuitDepth D.base + (Nat.log2 N + 1) * spielmanLevelDepth D + 1 := by
  have hpar := parallel_circuitDepth_le (wireCircuit (fun i : Fin N => i))
    (spielmanCircuit D N)
  have hcirc := spielmanCircuit_circuitDepth_le D N
  have hunfold : circuitDepth (spielmanSystematicCircuit D N) =
      circuitDepth (parallel (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)) := rfl
  rw [hunfold]
  simp only [wireCircuit_circuitDepth] at hpar
  omega

/-- `spielmanSystematicCircuit_depth_le` with `Nat.log 2` in place of `Nat.log2`. -/
theorem spielmanSystematicCircuit_depth_le_log (D : StrongRecursiveData) (N : ℕ) :
    circuitDepth (spielmanSystematicCircuit D N) ≤
      circuitDepth D.base + (Nat.log 2 N + 1) * spielmanLevelDepth D + 1 := by
  simpa [Nat.log2_eq_log_two] using spielmanSystematicCircuit_depth_le D N

/-- **The Spielman systematic encoder circuit has depth `O(log N)`**: there is a constant `c`,
depending only on `D` (through `circuitDepth D.base` and `circuitDepth D.supply.circuit`), with
depth at most `c · (log₂ N + 1) + c` for every `N`. -/
theorem exists_spielmanSystematicCircuit_depth_bound (D : StrongRecursiveData) :
    ∃ c : ℕ, ∀ N : ℕ,
      circuitDepth (spielmanSystematicCircuit D N) ≤ c * (Nat.log 2 N + 1) + c := by
  refine ⟨circuitDepth D.base + spielmanLevelDepth D + 1, fun N => ?_⟩
  have h := spielmanSystematicCircuit_depth_le_log D N
  have hlin : (Nat.log 2 N + 1) * spielmanLevelDepth D ≤
      (circuitDepth D.base + spielmanLevelDepth D + 1) * (Nat.log 2 N + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (le_refl _)
  have hconst : circuitDepth D.base + 1 ≤ circuitDepth D.base + spielmanLevelDepth D + 1 := by
    omega
  omega

end

end
end PCP.BGHSV05
