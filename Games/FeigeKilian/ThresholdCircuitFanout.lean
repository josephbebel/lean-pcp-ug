import Games.FeigeKilian.ThresholdCircuit

/-!
# Feige–Kilian threshold circuit: input fan-out

The circuit condition of Section 5.2 of Feige–Kilian requires that each input bit feeds only
constantly many gates. In the shared-DAG circuit representation `SharedBinaryEncoderCircuit`, wire
nodes are explicit aliases, so this file follows wire aliases back to an original input variable
(`circuitInputSource`) and counts the gate operands whose source is a given input
(`circuitInputGateUseCount`). The count is additive under `parallel` and `compose`, and the main
result `circuitInputGateUseCount_thresholdAcceptCircuit_succ` shows that every input of the
threshold circuit `thresholdAcceptCircuit k (n + 1)` is used by exactly `2 * k + 1` gate operands.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Codes.Spielman
open SharedBinaryEncoderCircuit
open scoped BigOperators

/-! ### Wire-source and gate-input incidence -/

/-- The input variable a node reads through a chain of wire aliases: `some i` if following `wire`
nodes from `g` ends at the input variable `i`, and `none` if it ends at a constant or a gate. -/
noncomputable def circuitInputSource {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : Fin C.nNodes) : Option (Fin inputs) :=
  WellFounded.fix C.wellFounded
    (fun g' rec =>
      match h : C.node g' with
      | SharedNode.var i => some i
      | SharedNode.const _ => none
      | SharedNode.wire w =>
          rec w (Relation.TransGen.single (by
            simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]))
      | SharedNode.not _ => none
      | SharedNode.and _ _ => none
      | SharedNode.xor _ _ => none)
    g

/-- One-step unfolding of `circuitInputSource`. -/
theorem circuitInputSource_eq {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : Fin C.nNodes) :
    circuitInputSource C g = match C.node g with
      | SharedNode.var i => some i
      | SharedNode.const _ => none
      | SharedNode.wire w => circuitInputSource C w
      | SharedNode.not _ => none
      | SharedNode.and _ _ => none
      | SharedNode.xor _ _ => none := by
  unfold circuitInputSource
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem circuitInputSource_none_of_isGate {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : Fin C.nNodes) (hg : (C.node g).isGate) :
    circuitInputSource C g = none := by
  rw [circuitInputSource_eq]
  cases h : C.node g <;> simp [h, SharedNode.isGate] at hg ⊢

theorem circuitInputSource_compose_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin C.nNodes) :
    circuitInputSource (compose C D)
        (Fin.cast (compose_nNodes C D).symm
          (leftNode (right := D.nNodes) i)) =
      circuitInputSource C i := by
  apply WellFounded.induction C.wellFounded i
  intro i ih
  rw [circuitInputSource_eq, circuitInputSource_eq]
  have hnode : (compose C D).node
      (Fin.cast (compose_nNodes C D).symm
        (leftNode (right := D.nNodes) i)) =
      composeLeftNode C D i := by
    exact composeNode_left C D i
  rw [hnode]
  cases h : C.node i with
  | var j => simp [composeLeftNode, h]
  | const b => simp [composeLeftNode, h]
  | wire w =>
      simp [composeLeftNode, h]
      exact ih w (Relation.TransGen.single (by
        simp [edgeTo, h, SharedNode.edgeTo]))
  | not w => simp [composeLeftNode, h]
  | and l r => simp [composeLeftNode, h]
  | xor l r => simp [composeLeftNode, h]

/-- Transport of an input source of `D` through a composition `compose C D`: the `k`-th input of `D`
is the `k`-th output of `C`, whose own source is `circuitInputSource C (C.outputs k)`. -/
noncomputable def circuitSourceMap {inputs middle : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (s : Option (Fin middle)) : Option (Fin inputs) :=
  s.bind (fun k => circuitInputSource C (C.outputs k))

theorem circuitInputSource_compose_right_map {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (j : Fin D.nNodes) :
    circuitInputSource (compose C D)
        (Fin.cast (compose_nNodes C D).symm
          (rightNode (left := C.nNodes) j)) =
      circuitSourceMap C (match D.node j with
        | SharedNode.var k => some k
        | SharedNode.const _ => none
        | SharedNode.wire w => circuitInputSource D w
        | SharedNode.not _ => none
        | SharedNode.and _ _ => none
        | SharedNode.xor _ _ => none) := by
  apply WellFounded.induction D.wellFounded j
  intro j ih
  rw [circuitInputSource_eq]
  have hnode : (compose C D).node
      (Fin.cast (compose_nNodes C D).symm
        (rightNode (left := C.nNodes) j)) =
      composeRightNode C D j := by
    exact composeNode_right C D j
  rw [hnode]
  cases h : D.node j with
  | var k =>
      simp [composeRightNode, circuitSourceMap, h]
      simpa using circuitInputSource_compose_left C D (C.outputs k)
  | const b => simp [composeRightNode, circuitSourceMap, h]
  | wire w =>
      simp [composeRightNode, circuitSourceMap, h]
      rw [circuitInputSource_eq D w]
      exact ih w (Relation.TransGen.single (by
        simp [edgeTo, h, SharedNode.edgeTo]))
  | not w => simp [composeRightNode, circuitSourceMap, h]
  | and l r => simp [composeRightNode, circuitSourceMap, h]
  | xor l r => simp [composeRightNode, circuitSourceMap, h]

theorem circuitInputSource_compose_output_none_of_isGate
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (j : Fin outputs)
    (hgate : (D.node (D.outputs j)).isGate) :
    circuitInputSource (compose C D) ((compose C D).outputs j) = none := by
  apply circuitInputSource_none_of_isGate
  change ((compose C D).node
      (Fin.cast (compose_nNodes C D).symm
        (rightNode (left := C.nNodes) (D.outputs j)))).isGate
  have hnode : (compose C D).node
      (Fin.cast (compose_nNodes C D).symm
        (rightNode (left := C.nNodes) (D.outputs j))) =
      composeRightNode C D (D.outputs j) := by
    exact composeNode_right C D (D.outputs j)
  rw [hnode]
  exact (composeRightNode_isGate C D (D.outputs j)).2 hgate

theorem circuitInputSource_compose_output_eq_sourceMap
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (j : Fin outputs) :
    circuitInputSource (compose C D) ((compose C D).outputs j) =
      circuitSourceMap C (circuitInputSource D (D.outputs j)) := by
  change circuitInputSource (compose C D)
      (Fin.cast (compose_nNodes C D).symm
        (rightNode (left := C.nNodes) (D.outputs j))) = _
  rw [circuitInputSource_compose_right_map]
  rw [circuitInputSource_eq D (D.outputs j)]

theorem circuitInputSource_compose_output_none_of_source_none
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (j : Fin outputs)
    (hsource : circuitInputSource D (D.outputs j) = none) :
    circuitInputSource (compose C D) ((compose C D).outputs j) = none := by
  rw [circuitInputSource_compose_output_eq_sourceMap]
  simp [circuitSourceMap, hsource]

theorem thresholdNotGate_output_isGate :
    (thresholdNotGate.node (thresholdNotGate.outputs 0)).isGate := by
  apply thresholdNotGate.gates_are_gates
  change (Fin.last 1 : Fin 2) ∈ ({Fin.last 1} : Finset (Fin 2))
  simp

theorem thresholdAndGate_output_isGate :
    (thresholdAndGate.node (thresholdAndGate.outputs 0)).isGate := by
  apply thresholdAndGate.gates_are_gates
  change (Fin.last 2 : Fin 3) ∈ ({Fin.last 2} : Finset (Fin 3))
  simp

theorem thresholdNotGate_output_source_none :
    circuitInputSource thresholdNotGate (thresholdNotGate.outputs 0) = none := by
  apply circuitInputSource_none_of_isGate
  exact thresholdNotGate_output_isGate

theorem thresholdAndGate_output_source_none :
    circuitInputSource thresholdAndGate (thresholdAndGate.outputs 0) = none := by
  apply circuitInputSource_none_of_isGate
  exact thresholdAndGate_output_isGate

theorem thresholdNotOn_output_source_none {n : ℕ} (a : Fin n) :
    circuitInputSource (thresholdNotOn a)
        ((thresholdNotOn a).outputs 0) = none := by
  simpa [thresholdNotOn] using
    (circuitInputSource_compose_output_none_of_isGate
      (wireCircuit (thresholdOneWire a)) thresholdNotGate 0 thresholdNotGate_output_isGate)

theorem thresholdAndOn_output_source_none {n : ℕ} (a b : Fin n) :
    circuitInputSource (thresholdAndOn a b)
        ((thresholdAndOn a b).outputs 0) = none := by
  simpa [thresholdAndOn] using
    (circuitInputSource_compose_output_none_of_isGate
      (wireCircuit (thresholdTwoWire a b)) thresholdAndGate 0 thresholdAndGate_output_isGate)

theorem thresholdAndOutputs_output_source_none {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) :
    circuitInputSource (thresholdAndOutputs A B)
        ((thresholdAndOutputs A B).outputs 0) = none := by
  simpa [thresholdAndOutputs] using
    (circuitInputSource_compose_output_none_of_source_none
      (parallel A B) thresholdAndGate 0 thresholdAndGate_output_source_none)

theorem thresholdOrGate_output_source_none :
    circuitInputSource thresholdOrGate (thresholdOrGate.outputs 0) = none := by
  simpa [thresholdOrGate] using
    (circuitInputSource_compose_output_none_of_source_none
      (compose
        (parallel (thresholdNotOn (0 : Fin 2)) (thresholdNotOn (1 : Fin 2)))
        thresholdAndGate)
      thresholdNotGate 0 thresholdNotGate_output_source_none)

theorem thresholdOrOutputs_output_source_none {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) :
    circuitInputSource (thresholdOrOutputs A B)
        ((thresholdOrOutputs A B).outputs 0) = none := by
  simpa [thresholdOrOutputs] using
    (circuitInputSource_compose_output_none_of_source_none
      (parallel A B) thresholdOrGate 0 thresholdOrGate_output_source_none)

theorem circuitInputSource_parallel_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (i : Fin C.nNodes) :
    circuitInputSource (parallel C D)
        (Fin.cast (parallel_nNodes C D).symm
          (leftNode (right := D.nNodes) i)) =
      circuitInputSource C i := by
  apply WellFounded.induction C.wellFounded i
  intro i ih
  rw [circuitInputSource_eq, circuitInputSource_eq]
  have hnode : (parallel C D).node
      (Fin.cast (parallel_nNodes C D).symm
        (leftNode (right := D.nNodes) i)) =
      parallelLeftNode C D i := by
    exact parallelNode_left C D i
  rw [hnode]
  cases h : C.node i with
  | var j => simp [parallelLeftNode, h]
  | const b => simp [parallelLeftNode, h]
  | wire w =>
      simp [parallelLeftNode, h]
      exact ih w (Relation.TransGen.single (by
        simp [edgeTo, h, SharedNode.edgeTo]))
  | not w => simp [parallelLeftNode, h]
  | and l r => simp [parallelLeftNode, h]
  | xor l r => simp [parallelLeftNode, h]

theorem circuitInputSource_parallel_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (j : Fin D.nNodes) :
    circuitInputSource (parallel C D)
        (Fin.cast (parallel_nNodes C D).symm
          (rightNode (left := C.nNodes) j)) =
      circuitInputSource D j := by
  apply WellFounded.induction D.wellFounded j
  intro j ih
  rw [circuitInputSource_eq, circuitInputSource_eq]
  have hnode : (parallel C D).node
      (Fin.cast (parallel_nNodes C D).symm
        (rightNode (left := C.nNodes) j)) =
      parallelRightNode C D j := by
    exact parallelNode_right C D j
  rw [hnode]
  cases h : D.node j with
  | var k => simp [parallelRightNode, h]
  | const b => simp [parallelRightNode, h]
  | wire w =>
      simp [parallelRightNode, h]
      exact ih w (Relation.TransGen.single (by
        simp [edgeTo, h, SharedNode.edgeTo]))
  | not w => simp [parallelRightNode, h]
  | and l r => simp [parallelRightNode, h]
  | xor l r => simp [parallelRightNode, h]

theorem circuitInputSource_parallel_output_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (j : Fin outputs₁) :
    circuitInputSource (parallel C D) ((parallel C D).outputs (Fin.castAdd outputs₂ j)) =
      circuitInputSource C (C.outputs j) := by
  have houtput : (parallel C D).outputs (Fin.castAdd outputs₂ j) =
      Fin.cast (parallel_nNodes C D).symm
        (leftNode (right := D.nNodes) (C.outputs j)) := by
    simp [parallel, Fin.append_left]
  rw [houtput]
  exact circuitInputSource_parallel_left C D (C.outputs j)

theorem circuitInputSource_parallel_output_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (j : Fin outputs₂) :
    circuitInputSource (parallel C D) ((parallel C D).outputs (Fin.natAdd outputs₁ j)) =
      circuitInputSource D (D.outputs j) := by
  have houtput : (parallel C D).outputs (Fin.natAdd outputs₁ j) =
      Fin.cast (parallel_nNodes C D).symm
        (rightNode (left := C.nNodes) (D.outputs j)) := by
    simp [parallel, Fin.append_right]
  rw [houtput]
  exact circuitInputSource_parallel_right C D (D.outputs j)

theorem circuitInputSource_parallel_outputs_none {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (hC : ∀ j, circuitInputSource C (C.outputs j) = none)
    (hD : ∀ j, circuitInputSource D (D.outputs j) = none) :
    ∀ j, circuitInputSource (parallel C D) ((parallel C D).outputs j) = none := by
  intro j
  induction j using Fin.addCases with
  | left j =>
      rw [circuitInputSource_parallel_output_left, hC j]
  | right j =>
      rw [circuitInputSource_parallel_output_right, hD j]

theorem circuitInputSource_thresholdParallel_outputs_none
    {inputs outputs : ℕ}
    (cs : Fin outputs → SharedBinaryEncoderCircuit inputs 1)
    (hcs : ∀ j, circuitInputSource (cs j) ((cs j).outputs 0) = none) :
    ∀ j, circuitInputSource (thresholdParallel cs)
      ((thresholdParallel cs).outputs j) = none := by
  induction outputs with
  | zero =>
      intro j
      exact Fin.elim0 j
  | succ outputs ih =>
      intro j
      induction j using Fin.addCases with
      | left j =>
          change circuitInputSource
            (parallel (thresholdParallel (fun j => cs j.castSucc))
              (cs (Fin.last outputs)))
            ((parallel (thresholdParallel (fun j => cs j.castSucc))
              (cs (Fin.last outputs))).outputs (Fin.castAdd 1 j)) = none
          rw [circuitInputSource_parallel_output_left]
          exact ih (fun j => cs j.castSucc) (fun j => hcs j.castSucc) j
      | right j =>
          have hj : j = 0 := Fin.eq_zero j
          subst j
          change circuitInputSource
            (parallel (thresholdParallel (fun j => cs j.castSucc))
              (cs (Fin.last outputs)))
            ((parallel (thresholdParallel (fun j => cs j.castSucc))
              (cs (Fin.last outputs))).outputs (Fin.natAdd outputs 0)) = none
          rw [circuitInputSource_parallel_output_right]
          exact hcs (Fin.last outputs)

theorem circuitInputSource_thresholdStepOutput_none {k : ℕ} (j : Fin (k + 1)) :
    circuitInputSource (thresholdStepOutput k j)
      ((thresholdStepOutput k j).outputs 0) = none := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change circuitInputSource
      (thresholdAndOn (thresholdStateInput (0 : Fin (k + 1)))
        (thresholdFreshInput k))
      ((thresholdAndOn (thresholdStateInput (0 : Fin (k + 1)))
        (thresholdFreshInput k)).outputs 0) = none
    exact thresholdAndOn_output_source_none _ _
  · change circuitInputSource
      (thresholdOrOutputs
        (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
        (thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k))))
      ((thresholdOrOutputs
        (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
        (thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k)))).outputs 0) = none
    exact thresholdOrOutputs_output_source_none _ _

theorem circuitInputSource_thresholdStep_outputs_none {k : ℕ} :
    ∀ j, circuitInputSource (thresholdStep k) ((thresholdStep k).outputs j) = none := by
  intro j
  change circuitInputSource (thresholdParallel (thresholdStepOutput k))
    ((thresholdParallel (thresholdStepOutput k)).outputs j) = none
  apply circuitInputSource_thresholdParallel_outputs_none
  intro j
  exact circuitInputSource_thresholdStepOutput_none j

theorem circuitInputSource_thresholdStateCircuit_outputs_none {k n : ℕ} :
    ∀ j, circuitInputSource (thresholdStateCircuit k n)
      ((thresholdStateCircuit k n).outputs j) = none := by
  induction n with
  | zero =>
      intro j
      change circuitInputSource
        (thresholdConstantCircuit (fun j => decide ((0 : ℕ) = (j : ℕ))))
        ((thresholdConstantCircuit (fun j => decide ((0 : ℕ) = (j : ℕ)))).outputs j) = none
      rw [circuitInputSource_eq]
      rfl
  | succ n ih =>
      intro j
      change circuitInputSource
        (compose
          (parallel
            (compose (wireCircuit (fun i : Fin n => i.castSucc))
              (thresholdStateCircuit k n))
            (wireCircuit (fun _ : Fin 1 => Fin.last n)))
          (thresholdStep k))
        ((compose
          (parallel
            (compose (wireCircuit (fun i : Fin n => i.castSucc))
              (thresholdStateCircuit k n))
            (wireCircuit (fun _ : Fin 1 => Fin.last n)))
          (thresholdStep k)).outputs j) = none
      exact circuitInputSource_compose_output_none_of_source_none _ _
        j (circuitInputSource_thresholdStep_outputs_none j)

/-- The number of operands of node `g` (`0`, `1` or `2`) whose source, in the sense of
`circuitInputSource`, is the input variable `i`. Non-gate nodes count `0`. -/
noncomputable def circuitGateInputUse {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (i : Fin inputs) (g : Fin C.nNodes) : ℕ :=
  match C.node g with
  | SharedNode.not w =>
      if circuitInputSource C w = some i then 1 else 0
  | SharedNode.and l r =>
      (if circuitInputSource C l = some i then 1 else 0) +
        (if circuitInputSource C r = some i then 1 else 0)
  | SharedNode.xor l r =>
      (if circuitInputSource C l = some i then 1 else 0) +
        (if circuitInputSource C r = some i then 1 else 0)
  | _ => 0

/-- The fan-out of input `i`: the total number of gate operands, over all nodes of `C`, whose source
is the input variable `i`. -/
noncomputable def circuitInputGateUseCount {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (i : Fin inputs) : ℕ :=
  ∑ g : Fin C.nNodes, circuitGateInputUse C i g

/-- The analogue of `circuitGateInputUse` for a node `j` of the second circuit in `compose C D`:
the operands of `j` whose source, transported through `C` by `circuitSourceMap`, is the input `i`
of `C`. -/
noncomputable def circuitMappedGateInputUse {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) (j : Fin D.nNodes) : ℕ :=
  match D.node j with
  | SharedNode.not w =>
      if circuitSourceMap C (circuitInputSource D w) = some i then 1 else 0
  | SharedNode.and l r =>
      (if circuitSourceMap C (circuitInputSource D l) = some i then 1 else 0) +
        (if circuitSourceMap C (circuitInputSource D r) = some i then 1 else 0)
  | SharedNode.xor l r =>
      (if circuitSourceMap C (circuitInputSource D l) = some i then 1 else 0) +
        (if circuitSourceMap C (circuitInputSource D r) = some i then 1 else 0)
  | _ => 0

theorem circuitGateInputUse_parallel_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (i : Fin inputs) (g : Fin C.nNodes) :
    circuitGateInputUse (parallel C D) i
        (Fin.cast (parallel_nNodes C D).symm
          (leftNode (right := D.nNodes) g)) =
      circuitGateInputUse C i g := by
  have hnode : (parallel C D).node
      (Fin.cast (parallel_nNodes C D).symm
        (leftNode (right := D.nNodes) g)) =
      parallelLeftNode C D g := by
    exact parallelNode_left C D g
  rw [circuitGateInputUse, hnode]
  cases h : C.node g with
  | var j => simp [parallelLeftNode, h, circuitGateInputUse]
  | const b => simp [parallelLeftNode, h, circuitGateInputUse]
  | wire w => simp [parallelLeftNode, h, circuitGateInputUse]
  | not w =>
      simp [parallelLeftNode, h, circuitGateInputUse]
      change (if circuitInputSource (parallel C D)
        (Fin.cast (parallel_nNodes C D).symm
          (leftNode (right := D.nNodes) w)) = some i then 1 else 0) =
        (if circuitInputSource C w = some i then 1 else 0)
      rw [circuitInputSource_parallel_left]
  | and l r =>
      simp [parallelLeftNode, h, circuitGateInputUse]
      change
        ((if circuitInputSource (parallel C D)
          (Fin.cast (parallel_nNodes C D).symm
            (leftNode (right := D.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (parallel C D)
            (Fin.cast (parallel_nNodes C D).symm
              (leftNode (right := D.nNodes) r)) = some i then 1 else 0)) =
        (if circuitInputSource C l = some i then 1 else 0) +
          (if circuitInputSource C r = some i then 1 else 0)
      rw [circuitInputSource_parallel_left, circuitInputSource_parallel_left]
  | xor l r =>
      simp [parallelLeftNode, h, circuitGateInputUse]
      change
        ((if circuitInputSource (parallel C D)
          (Fin.cast (parallel_nNodes C D).symm
            (leftNode (right := D.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (parallel C D)
            (Fin.cast (parallel_nNodes C D).symm
              (leftNode (right := D.nNodes) r)) = some i then 1 else 0)) =
        (if circuitInputSource C l = some i then 1 else 0) +
          (if circuitInputSource C r = some i then 1 else 0)
      rw [circuitInputSource_parallel_left, circuitInputSource_parallel_left]

theorem circuitGateInputUse_parallel_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (i : Fin inputs) (g : Fin D.nNodes) :
    circuitGateInputUse (parallel C D) i
        (Fin.cast (parallel_nNodes C D).symm
          (rightNode (left := C.nNodes) g)) =
      circuitGateInputUse D i g := by
  have hnode : (parallel C D).node
      (Fin.cast (parallel_nNodes C D).symm
        (rightNode (left := C.nNodes) g)) =
      parallelRightNode C D g := by
    exact parallelNode_right C D g
  rw [circuitGateInputUse, hnode]
  cases h : D.node g with
  | var j => simp [parallelRightNode, h, circuitGateInputUse]
  | const b => simp [parallelRightNode, h, circuitGateInputUse]
  | wire w => simp [parallelRightNode, h, circuitGateInputUse]
  | not w =>
      simp [parallelRightNode, h, circuitGateInputUse]
      change (if circuitInputSource (parallel C D)
        (Fin.cast (parallel_nNodes C D).symm
          (rightNode (left := C.nNodes) w)) = some i then 1 else 0) =
        (if circuitInputSource D w = some i then 1 else 0)
      rw [circuitInputSource_parallel_right]
  | and l r =>
      simp [parallelRightNode, h, circuitGateInputUse]
      change
        ((if circuitInputSource (parallel C D)
          (Fin.cast (parallel_nNodes C D).symm
            (rightNode (left := C.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (parallel C D)
            (Fin.cast (parallel_nNodes C D).symm
              (rightNode (left := C.nNodes) r)) = some i then 1 else 0)) =
        (if circuitInputSource D l = some i then 1 else 0) +
          (if circuitInputSource D r = some i then 1 else 0)
      rw [circuitInputSource_parallel_right, circuitInputSource_parallel_right]
  | xor l r =>
      simp [parallelRightNode, h, circuitGateInputUse]
      change
        ((if circuitInputSource (parallel C D)
          (Fin.cast (parallel_nNodes C D).symm
            (rightNode (left := C.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (parallel C D)
            (Fin.cast (parallel_nNodes C D).symm
              (rightNode (left := C.nNodes) r)) = some i then 1 else 0)) =
        (if circuitInputSource D l = some i then 1 else 0) +
          (if circuitInputSource D r = some i then 1 else 0)
      rw [circuitInputSource_parallel_right, circuitInputSource_parallel_right]

/-- Fan-out is additive under `parallel`. -/
theorem circuitInputGateUseCount_parallel {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (i : Fin inputs) :
    circuitInputGateUseCount (parallel C D) i =
      circuitInputGateUseCount C i + circuitInputGateUseCount D i := by
  unfold circuitInputGateUseCount
  have hsum :
      (∑ g : Fin (parallel C D).nNodes, circuitGateInputUse (parallel C D) i g) =
        ∑ g : Fin (C.nNodes + D.nNodes),
          circuitGateInputUse (parallel C D) i
            (Fin.cast (parallel_nNodes C D).symm g) := by
    exact Fintype.sum_equiv (Equiv.cast (congrArg Fin (parallel_nNodes C D)))
      (fun g : Fin (parallel C D).nNodes => circuitGateInputUse (parallel C D) i g)
      (fun g : Fin (C.nNodes + D.nNodes) =>
        circuitGateInputUse (parallel C D) i
          (Fin.cast (parallel_nNodes C D).symm g)) (by
            intro g
            rfl)
  rw [hsum, Fin.sum_univ_add]
  have hleft :
      (∑ g : Fin C.nNodes, circuitGateInputUse (parallel C D) i
        (Fin.cast (parallel_nNodes C D).symm
          (leftNode (right := D.nNodes) g))) =
      ∑ g : Fin C.nNodes, circuitGateInputUse C i g := by
    apply Finset.sum_congr rfl
    intro g hg
    exact circuitGateInputUse_parallel_left C D i g
  have hright :
      (∑ g : Fin D.nNodes, circuitGateInputUse (parallel C D) i
        (Fin.cast (parallel_nNodes C D).symm
          (rightNode (left := C.nNodes) g))) =
      ∑ g : Fin D.nNodes, circuitGateInputUse D i g := by
    apply Finset.sum_congr rfl
    intro g hg
    exact circuitGateInputUse_parallel_right C D i g
  change
    (∑ g : Fin C.nNodes, circuitGateInputUse (parallel C D) i
      (Fin.cast (parallel_nNodes C D).symm
        (leftNode (right := D.nNodes) g))) +
    (∑ g : Fin D.nNodes, circuitGateInputUse (parallel C D) i
      (Fin.cast (parallel_nNodes C D).symm
        (rightNode (left := C.nNodes) g))) =
      circuitInputGateUseCount C i + circuitInputGateUseCount D i
  rw [hleft, hright]
  rfl

theorem circuitInputGateUseCount_thresholdParallel {inputs outputs : ℕ}
    (cs : Fin outputs → SharedBinaryEncoderCircuit inputs 1)
    (i : Fin inputs) :
    circuitInputGateUseCount (thresholdParallel cs) i =
      ∑ j : Fin outputs, circuitInputGateUseCount (cs j) i := by
  induction outputs with
  | zero =>
      unfold circuitInputGateUseCount
      simp [thresholdParallel, circuitGateInputUse, wireCircuit]
  | succ outputs ih =>
      change circuitInputGateUseCount
        (parallel (thresholdParallel (fun j => cs j.castSucc))
          (cs (Fin.last outputs))) i = _
      rw [circuitInputGateUseCount_parallel, ih]
      rw [Fin.sum_univ_castSucc]

theorem circuitGateInputUse_compose_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) (g : Fin C.nNodes) :
    circuitGateInputUse (compose C D) i
        (Fin.cast (compose_nNodes C D).symm
          (leftNode (right := D.nNodes) g)) =
      circuitGateInputUse C i g := by
  have hnode : (compose C D).node
      (Fin.cast (compose_nNodes C D).symm
        (leftNode (right := D.nNodes) g)) =
      composeLeftNode C D g := by
    exact composeNode_left C D g
  rw [circuitGateInputUse, hnode]
  cases h : C.node g with
  | var j => simp [composeLeftNode, h, circuitGateInputUse]
  | const b => simp [composeLeftNode, h, circuitGateInputUse]
  | wire w => simp [composeLeftNode, h, circuitGateInputUse]
  | not w =>
      simp [composeLeftNode, h, circuitGateInputUse]
      change (if circuitInputSource (compose C D)
        (Fin.cast (compose_nNodes C D).symm
          (leftNode (right := D.nNodes) w)) = some i then 1 else 0) =
        (if circuitInputSource C w = some i then 1 else 0)
      rw [circuitInputSource_compose_left]
  | and l r =>
      simp [composeLeftNode, h, circuitGateInputUse]
      change
        ((if circuitInputSource (compose C D)
          (Fin.cast (compose_nNodes C D).symm
            (leftNode (right := D.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (compose C D)
            (Fin.cast (compose_nNodes C D).symm
              (leftNode (right := D.nNodes) r)) = some i then 1 else 0)) =
        (if circuitInputSource C l = some i then 1 else 0) +
          (if circuitInputSource C r = some i then 1 else 0)
      rw [circuitInputSource_compose_left, circuitInputSource_compose_left]
  | xor l r =>
      simp [composeLeftNode, h, circuitGateInputUse]
      change
        ((if circuitInputSource (compose C D)
          (Fin.cast (compose_nNodes C D).symm
            (leftNode (right := D.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (compose C D)
            (Fin.cast (compose_nNodes C D).symm
              (leftNode (right := D.nNodes) r)) = some i then 1 else 0)) =
        (if circuitInputSource C l = some i then 1 else 0) +
          (if circuitInputSource C r = some i then 1 else 0)
      rw [circuitInputSource_compose_left, circuitInputSource_compose_left]

theorem circuitGateInputUse_compose_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) (j : Fin D.nNodes) :
    circuitGateInputUse (compose C D) i
        (Fin.cast (compose_nNodes C D).symm
          (rightNode (left := C.nNodes) j)) =
      circuitMappedGateInputUse C D i j := by
  have hnode : (compose C D).node
      (Fin.cast (compose_nNodes C D).symm
        (rightNode (left := C.nNodes) j)) =
      composeRightNode C D j := by
    exact composeNode_right C D j
  rw [circuitGateInputUse, hnode]
  cases h : D.node j with
  | var k => simp [composeRightNode, circuitMappedGateInputUse, h]
  | const b => simp [composeRightNode, circuitMappedGateInputUse, h]
  | wire w => simp [composeRightNode, circuitMappedGateInputUse, h]
  | not w =>
      simp [composeRightNode, circuitMappedGateInputUse, h]
      change (if circuitInputSource (compose C D)
        (Fin.cast (compose_nNodes C D).symm
          (rightNode (left := C.nNodes) w)) = some i then 1 else 0) =
        (if circuitSourceMap C (circuitInputSource D w) = some i then 1 else 0)
      rw [circuitInputSource_compose_right_map C D w, circuitInputSource_eq D w]
  | and l r =>
      simp [composeRightNode, circuitMappedGateInputUse, h]
      change
        ((if circuitInputSource (compose C D)
          (Fin.cast (compose_nNodes C D).symm
            (rightNode (left := C.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (compose C D)
            (Fin.cast (compose_nNodes C D).symm
              (rightNode (left := C.nNodes) r)) = some i then 1 else 0)) =
        (if circuitSourceMap C (circuitInputSource D l) = some i then 1 else 0) +
          (if circuitSourceMap C (circuitInputSource D r) = some i then 1 else 0)
      rw [circuitInputSource_compose_right_map C D l, circuitInputSource_eq D l,
        circuitInputSource_compose_right_map C D r, circuitInputSource_eq D r]
  | xor l r =>
      simp [composeRightNode, circuitMappedGateInputUse, h]
      change
        ((if circuitInputSource (compose C D)
          (Fin.cast (compose_nNodes C D).symm
            (rightNode (left := C.nNodes) l)) = some i then 1 else 0) +
          (if circuitInputSource (compose C D)
            (Fin.cast (compose_nNodes C D).symm
              (rightNode (left := C.nNodes) r)) = some i then 1 else 0)) =
        (if circuitSourceMap C (circuitInputSource D l) = some i then 1 else 0) +
          (if circuitSourceMap C (circuitInputSource D r) = some i then 1 else 0)
      rw [circuitInputSource_compose_right_map C D l, circuitInputSource_eq D l,
        circuitInputSource_compose_right_map C D r, circuitInputSource_eq D r]

/-- The sum of `circuitMappedGateInputUse C D i` over the nodes of `D`: the gate operands of `D`
that read input `i` of `C` through an output of `C`. -/
noncomputable def circuitMappedInputGateUseCount {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) : ℕ :=
  ∑ j : Fin D.nNodes, circuitMappedGateInputUse C D i j

/-- The fan-out of an input of `compose C D` is its fan-out in `C` plus the operands of `D` that
read it through an output of `C`. -/
theorem circuitInputGateUseCount_compose {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) :
    circuitInputGateUseCount (compose C D) i =
      circuitInputGateUseCount C i + circuitMappedInputGateUseCount C D i := by
  unfold circuitInputGateUseCount
  have hsum :
      (∑ g : Fin (compose C D).nNodes, circuitGateInputUse (compose C D) i g) =
        ∑ g : Fin (C.nNodes + D.nNodes),
          circuitGateInputUse (compose C D) i
            (Fin.cast (compose_nNodes C D).symm g) := by
    exact Fintype.sum_equiv (Equiv.cast (congrArg Fin (compose_nNodes C D)))
      (fun g : Fin (compose C D).nNodes => circuitGateInputUse (compose C D) i g)
      (fun g : Fin (C.nNodes + D.nNodes) =>
        circuitGateInputUse (compose C D) i
          (Fin.cast (compose_nNodes C D).symm g)) (by
            intro g
            rfl)
  rw [hsum, Fin.sum_univ_add]
  have hleft :
      (∑ g : Fin C.nNodes, circuitGateInputUse (compose C D) i
        (Fin.cast (compose_nNodes C D).symm
          (leftNode (right := D.nNodes) g))) =
      ∑ g : Fin C.nNodes, circuitGateInputUse C i g := by
    apply Finset.sum_congr rfl
    intro g hg
    exact circuitGateInputUse_compose_left C D i g
  have hright :
      (∑ g : Fin D.nNodes, circuitGateInputUse (compose C D) i
        (Fin.cast (compose_nNodes C D).symm
          (rightNode (left := C.nNodes) g))) =
      ∑ g : Fin D.nNodes, circuitMappedGateInputUse C D i g := by
    apply Finset.sum_congr rfl
    intro g hg
    exact circuitGateInputUse_compose_right C D i g
  change
    (∑ g : Fin C.nNodes, circuitGateInputUse (compose C D) i
      (Fin.cast (compose_nNodes C D).symm
        (leftNode (right := D.nNodes) g))) +
    (∑ g : Fin D.nNodes, circuitGateInputUse (compose C D) i
      (Fin.cast (compose_nNodes C D).symm
        (rightNode (left := C.nNodes) g))) =
      circuitInputGateUseCount C i + circuitMappedInputGateUseCount C D i
  rw [hleft, hright]
  rfl

theorem circuitSourceMap_ne_some_of_output_sources_ne
    {inputs middle : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (i : Fin inputs)
    (hsource : ∀ k, circuitInputSource C (C.outputs k) ≠ some i) :
    ∀ s, circuitSourceMap C s ≠ some i := by
  intro s
  cases s with
  | none => simp [circuitSourceMap]
  | some k =>
      simpa [circuitSourceMap] using hsource k

theorem circuitSourceMap_eq_some_iff_of_unique_output_source
    {inputs middle : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (i : Fin inputs) (q : Fin middle)
    (hq : circuitInputSource C (C.outputs q) = some i)
    (hother : ∀ k, k ≠ q → circuitInputSource C (C.outputs k) ≠ some i) :
    ∀ s, circuitSourceMap C s = some i ↔ s = some q := by
  intro s
  cases s with
  | none => simp [circuitSourceMap]
  | some k =>
      by_cases hk : k = q
      · subst k
        simp [circuitSourceMap, hq]
      · have hne := hother k hk
        simp [circuitSourceMap, hne, hk]

theorem circuitMappedGateInputUse_zero_of_output_sources_ne
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs)
    (hsource : ∀ k, circuitInputSource C (C.outputs k) ≠ some i) :
    ∀ j, circuitMappedGateInputUse C D i j = 0 := by
  intro j
  have hmap := circuitSourceMap_ne_some_of_output_sources_ne C i hsource
  cases h : D.node j <;>
    simp [circuitMappedGateInputUse, h, hmap]

/-- If no output of `C` has source `i`, then `D` adds nothing to the fan-out of `i` in
`compose C D`. -/
theorem circuitInputGateUseCount_compose_of_no_selected_source
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs)
    (hsource : ∀ k, circuitInputSource C (C.outputs k) ≠ some i) :
    circuitInputGateUseCount (compose C D) i =
      circuitInputGateUseCount C i := by
  rw [circuitInputGateUseCount_compose]
  unfold circuitMappedInputGateUseCount
  simp only [circuitMappedGateInputUse_zero_of_output_sources_ne C D i hsource,
    Finset.sum_const_zero, add_zero]

theorem circuitInputGateUseCount_thresholdAndOutputs_of_no_selected_source
    {n : ℕ} (A B : SharedBinaryEncoderCircuit n 1) (i : Fin n)
    (hsource : ∀ q, circuitInputSource (parallel A B)
      ((parallel A B).outputs q) ≠ some i) :
    circuitInputGateUseCount (thresholdAndOutputs A B) i =
      circuitInputGateUseCount A i + circuitInputGateUseCount B i := by
  change circuitInputGateUseCount (compose (parallel A B) thresholdAndGate) i = _
  rw [circuitInputGateUseCount_compose_of_no_selected_source
    (parallel A B) thresholdAndGate i hsource]
  rw [circuitInputGateUseCount_parallel]

theorem circuitInputGateUseCount_thresholdOrOutputs_of_no_selected_source
    {n : ℕ} (A B : SharedBinaryEncoderCircuit n 1) (i : Fin n)
    (hsource : ∀ q, circuitInputSource (parallel A B)
      ((parallel A B).outputs q) ≠ some i) :
    circuitInputGateUseCount (thresholdOrOutputs A B) i =
      circuitInputGateUseCount A i + circuitInputGateUseCount B i := by
  change circuitInputGateUseCount (compose (parallel A B) thresholdOrGate) i = _
  rw [circuitInputGateUseCount_compose_of_no_selected_source
    (parallel A B) thresholdOrGate i hsource]
  rw [circuitInputGateUseCount_parallel]

theorem circuitMappedGateInputUse_eq_of_unique_output_source
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) (q : Fin middle)
    (hq : circuitInputSource C (C.outputs q) = some i)
    (hother : ∀ k, k ≠ q → circuitInputSource C (C.outputs k) ≠ some i) :
    ∀ j, circuitMappedGateInputUse C D i j = circuitGateInputUse D q j := by
  intro j
  have hmap := circuitSourceMap_eq_some_iff_of_unique_output_source C i q hq hother
  cases h : D.node j <;>
    simp [circuitMappedGateInputUse, circuitGateInputUse, h, hmap]

/-- If exactly one output `q` of `C` has source `i`, the fan-out of `i` in `compose C D` is its
fan-out in `C` plus the fan-out of input `q` in `D`. -/
theorem circuitInputGateUseCount_compose_of_unique_output_source
    {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin inputs) (q : Fin middle)
    (hq : circuitInputSource C (C.outputs q) = some i)
    (hother : ∀ k, k ≠ q → circuitInputSource C (C.outputs k) ≠ some i) :
    circuitInputGateUseCount (compose C D) i =
      circuitInputGateUseCount C i + circuitInputGateUseCount D q := by
  rw [circuitInputGateUseCount_compose]
  unfold circuitMappedInputGateUseCount
  rw [show (∑ j : Fin D.nNodes, circuitMappedGateInputUse C D i j) =
      ∑ j : Fin D.nNodes, circuitGateInputUse D q j by
    apply Finset.sum_congr rfl
    intro j hj
    exact circuitMappedGateInputUse_eq_of_unique_output_source C D i q hq hother j]
  simp [circuitInputGateUseCount]

theorem circuitInputSource_wireCircuit {inputs outputs : ℕ}
    (f : Fin outputs → Fin inputs) (g : Fin inputs) :
    circuitInputSource (wireCircuit f)
        (Fin.cast (wireCircuit_nNodes f).symm g) = some g := by
  rw [circuitInputSource_eq]
  simp [wireCircuit]

theorem circuitInputSource_wireCircuit_output {inputs outputs : ℕ}
    (f : Fin outputs → Fin inputs) (j : Fin outputs) :
    circuitInputSource (wireCircuit f) ((wireCircuit f).outputs j) = some (f j) := by
  change circuitInputSource (wireCircuit f)
      (Fin.cast (wireCircuit_nNodes f).symm (f j)) = some (f j)
  exact circuitInputSource_wireCircuit f (f j)

theorem parallel_wire_thresholdNotOn_output_source_ne {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) :
    ∀ q : Fin (1 + 1),
      circuitInputSource
          (parallel (wireCircuit (thresholdOneWire a)) (thresholdNotOn b))
          ((parallel (wireCircuit (thresholdOneWire a)) (thresholdNotOn b)).outputs q) ≠
        some b := by
  intro q
  induction q using Fin.addCases with
  | left q =>
      have hq : q = 0 := Fin.eq_zero q
      subst q
      rw [circuitInputSource_parallel_output_left,
        circuitInputSource_wireCircuit_output]
      exact fun h => hab (Option.some.inj h)
  | right q =>
      have hq : q = 0 := Fin.eq_zero q
      subst q
      rw [circuitInputSource_parallel_output_right,
        thresholdNotOn_output_source_none]
      simp

theorem circuitInputGateUseCount_wireCircuit {inputs outputs : ℕ}
    (f : Fin outputs → Fin inputs) (i : Fin inputs) :
    circuitInputGateUseCount (wireCircuit f) i = 0 := by
  unfold circuitInputGateUseCount
  simp [circuitGateInputUse, wireCircuit]

theorem thresholdNotGate_node_zero :
    thresholdNotGate.node
        (Fin.cast (show 2 = thresholdNotGate.nNodes by rfl) (0 : Fin 2)) =
      SharedNode.var (0 : Fin 1) := by
  dsimp [thresholdNotGate]
  rfl

theorem thresholdNotGate_node_last :
    thresholdNotGate.node
        (Fin.cast (show 2 = thresholdNotGate.nNodes by rfl) (1 : Fin 2)) =
      SharedNode.not
        (Fin.cast (by rfl) (Fin.castSucc (0 : Fin 1))) := by
  dsimp [thresholdNotGate]
  have hlast : (1 : Fin 2) = Fin.last 1 := by
    ext
    rfl
  rw [hlast, Fin.lastCases_last]

theorem thresholdAndGate_node_zero :
    thresholdAndGate.node
        (Fin.cast (show 3 = thresholdAndGate.nNodes by rfl) (0 : Fin 3)) =
      SharedNode.var (0 : Fin 2) := by
  dsimp [thresholdAndGate]
  rfl

theorem thresholdAndGate_node_one :
    thresholdAndGate.node
        (Fin.cast (show 3 = thresholdAndGate.nNodes by rfl) (1 : Fin 3)) =
      SharedNode.var (1 : Fin 2) := by
  dsimp [thresholdAndGate]
  rfl

theorem thresholdAndGate_node_last :
    thresholdAndGate.node
        (Fin.cast (show 3 = thresholdAndGate.nNodes by rfl) (2 : Fin 3)) =
      SharedNode.and
        (Fin.cast (by rfl) (Fin.castSucc (0 : Fin 2)))
        (Fin.cast (by rfl) (Fin.castSucc (1 : Fin 2))) := by
  dsimp [thresholdAndGate]
  have hlast : (2 : Fin 3) = Fin.last 2 := by
    ext
    rfl
  rw [hlast, Fin.lastCases_last]

theorem circuitInputGateUseCount_thresholdNotGate :
    circuitInputGateUseCount thresholdNotGate (0 : Fin 1) = 1 := by
  unfold circuitInputGateUseCount
  have hsum :
      (∑ g : Fin thresholdNotGate.nNodes,
        circuitGateInputUse thresholdNotGate (0 : Fin 1) g) =
        ∑ g : Fin 2, circuitGateInputUse thresholdNotGate (0 : Fin 1)
          (Fin.cast (by rfl) g) := by
    exact Fintype.sum_equiv (Equiv.cast (congrArg Fin (show thresholdNotGate.nNodes = 2 by rfl)))
      (fun g : Fin thresholdNotGate.nNodes =>
        circuitGateInputUse thresholdNotGate (0 : Fin 1) g)
      (fun g : Fin 2 => circuitGateInputUse thresholdNotGate (0 : Fin 1)
        (Fin.cast (by rfl) g)) (by
          intro g
          rfl)
  rw [hsum]
  change (∑ g : Fin 2, circuitGateInputUse thresholdNotGate (0 : Fin 1)
    (Fin.cast (by rfl) g)) = 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [circuitGateInputUse]
  change (0 + (if circuitInputSource thresholdNotGate
      (Fin.cast (by rfl) (Fin.castSucc (0 : Fin 1))) = some (0 : Fin 1) then
        1 else 0)) = 1
  rw [circuitInputSource_eq]
  dsimp [thresholdNotGate]
  rfl

theorem circuitInputGateUseCount_thresholdNotOn {n : ℕ} (a : Fin n) :
    circuitInputGateUseCount (thresholdNotOn a) a = 1 := by
  have h := circuitInputGateUseCount_compose_of_unique_output_source
    (wireCircuit (thresholdOneWire a)) thresholdNotGate a 0
    (circuitInputSource_wireCircuit_output (thresholdOneWire a) 0)
    (by
      intro q hq
      exact (hq (Fin.eq_zero q)).elim)
  rw [circuitInputGateUseCount_wireCircuit] at h
  rw [circuitInputGateUseCount_thresholdNotGate] at h
  simpa [thresholdNotOn] using h

theorem circuitInputGateUseCount_thresholdAndGate_one :
    circuitInputGateUseCount thresholdAndGate (1 : Fin 2) = 1 := by
  unfold circuitInputGateUseCount
  have hsum :
      (∑ g : Fin thresholdAndGate.nNodes,
        circuitGateInputUse thresholdAndGate (1 : Fin 2) g) =
        ∑ g : Fin 3, circuitGateInputUse thresholdAndGate (1 : Fin 2)
          (Fin.cast (by rfl) g) := by
    exact Fintype.sum_equiv (Equiv.cast (congrArg Fin (show thresholdAndGate.nNodes = 3 by rfl)))
      (fun g : Fin thresholdAndGate.nNodes =>
        circuitGateInputUse thresholdAndGate (1 : Fin 2) g)
      (fun g : Fin 3 => circuitGateInputUse thresholdAndGate (1 : Fin 2)
        (Fin.cast (by rfl) g)) (by
          intro g
          rfl)
  rw [hsum]
  change (∑ g : Fin 3, circuitGateInputUse thresholdAndGate (1 : Fin 2)
    (Fin.cast (by rfl) g)) = 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [circuitGateInputUse]
  rw [thresholdAndGate_node_zero]
  simp only
  change (0 + (circuitGateInputUse thresholdAndGate (1 : Fin 2)
      (Fin.cast (by rfl) (1 : Fin 3)) +
    circuitGateInputUse thresholdAndGate (1 : Fin 2)
      (Fin.cast (by rfl) (2 : Fin 3)))) = 1
  rw [circuitGateInputUse]
  rw [thresholdAndGate_node_one]
  rw [circuitGateInputUse]
  rw [thresholdAndGate_node_last]
  simp only
  rw [circuitInputSource_eq, circuitInputSource_eq]
  dsimp [thresholdAndGate]
  rfl

theorem circuitInputGateUseCount_thresholdAndGate_zero :
    circuitInputGateUseCount thresholdAndGate (0 : Fin 2) = 1 := by
  unfold circuitInputGateUseCount
  have hsum :
      (∑ g : Fin thresholdAndGate.nNodes,
        circuitGateInputUse thresholdAndGate (0 : Fin 2) g) =
        ∑ g : Fin 3, circuitGateInputUse thresholdAndGate (0 : Fin 2)
          (Fin.cast (by rfl) g) := by
    exact Fintype.sum_equiv (Equiv.cast (congrArg Fin (show thresholdAndGate.nNodes = 3 by rfl)))
      (fun g : Fin thresholdAndGate.nNodes =>
        circuitGateInputUse thresholdAndGate (0 : Fin 2) g)
      (fun g : Fin 3 => circuitGateInputUse thresholdAndGate (0 : Fin 2)
        (Fin.cast (by rfl) g)) (by
          intro g
          rfl)
  rw [hsum]
  change (∑ g : Fin 3, circuitGateInputUse thresholdAndGate (0 : Fin 2)
    (Fin.cast (by rfl) g)) = 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [circuitGateInputUse]
  rw [thresholdAndGate_node_zero]
  simp only
  change (0 + (circuitGateInputUse thresholdAndGate (0 : Fin 2)
      (Fin.cast (by rfl) (1 : Fin 3)) +
    circuitGateInputUse thresholdAndGate (0 : Fin 2)
      (Fin.cast (by rfl) (2 : Fin 3)))) = 1
  rw [circuitGateInputUse]
  rw [thresholdAndGate_node_one]
  rw [circuitGateInputUse]
  rw [thresholdAndGate_node_last]
  simp only
  rw [circuitInputSource_eq, circuitInputSource_eq]
  dsimp [thresholdAndGate]
  rfl

theorem circuitInputGateUseCount_thresholdAndOn_left {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) :
    circuitInputGateUseCount (thresholdAndOn a b) a = 1 := by
  have h := circuitInputGateUseCount_compose_of_unique_output_source
    (wireCircuit (thresholdTwoWire a b)) thresholdAndGate a 0
    (by
      have hsource :
          circuitInputSource (wireCircuit (thresholdTwoWire a b))
              ((wireCircuit (thresholdTwoWire a b)).outputs (0 : Fin 2)) =
            some (thresholdTwoWire a b (0 : Fin 2)) :=
        circuitInputSource_wireCircuit_output (thresholdTwoWire a b) (0 : Fin 2)
      have hzero : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := by
        ext
        rfl
      have hvalue : thresholdTwoWire a b (0 : Fin 2) = a := by
        unfold thresholdTwoWire
        rw [hzero, Fin.lastCases_castSucc]
      simpa only [hvalue] using hsource)
    (by
      intro q hq
      fin_cases q
      · exact (hq rfl).elim
      · rw [circuitInputSource_wireCircuit_output]
        have hone : (1 : Fin 2) = Fin.last 1 := by
          ext
          rfl
        change some (thresholdTwoWire a b (1 : Fin 2)) ≠ some a
        have hvalue : thresholdTwoWire a b (1 : Fin 2) = b := by
          unfold thresholdTwoWire
          rw [hone, Fin.lastCases_last]
        rw [hvalue]
        exact fun h => Ne.symm hab (Option.some.inj h))
  rw [circuitInputGateUseCount_wireCircuit] at h
  rw [circuitInputGateUseCount_thresholdAndGate_zero] at h
  simpa [thresholdAndOn] using h

theorem circuitInputGateUseCount_thresholdAndOn_right {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) :
    circuitInputGateUseCount (thresholdAndOn a b) b = 1 := by
  have h := circuitInputGateUseCount_compose_of_unique_output_source
    (wireCircuit (thresholdTwoWire a b)) thresholdAndGate b 1
    (by
      have hsource :
          circuitInputSource (wireCircuit (thresholdTwoWire a b))
              ((wireCircuit (thresholdTwoWire a b)).outputs (1 : Fin 2)) =
            some (thresholdTwoWire a b (1 : Fin 2)) :=
        circuitInputSource_wireCircuit_output (thresholdTwoWire a b) (1 : Fin 2)
      have hone : (1 : Fin 2) = Fin.last 1 := by
        ext
        rfl
      have hvalue : thresholdTwoWire a b (1 : Fin 2) = b := by
        unfold thresholdTwoWire
        rw [hone, Fin.lastCases_last]
      simpa only [hvalue] using hsource)
    (by
      intro q hq
      fin_cases q
      · rw [circuitInputSource_wireCircuit_output]
        have hzero : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := by
          ext
          rfl
        change some (thresholdTwoWire a b (0 : Fin 2)) ≠ some b
        have hvalue : thresholdTwoWire a b (0 : Fin 2) = a := by
          unfold thresholdTwoWire
          rw [hzero, Fin.lastCases_castSucc]
        rw [hvalue]
        exact fun h => hab (Option.some.inj h)
      · exact (hq rfl).elim)
  rw [circuitInputGateUseCount_wireCircuit] at h
  rw [circuitInputGateUseCount_thresholdAndGate_one] at h
  simpa [thresholdAndOn] using h

theorem circuitInputGateUseCount_thresholdAndOutputs_wire_thresholdNotOn
    {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    circuitInputGateUseCount
        (thresholdAndOutputs (wireCircuit (thresholdOneWire a)) (thresholdNotOn b)) b = 1 := by
  rw [circuitInputGateUseCount_thresholdAndOutputs_of_no_selected_source
    (wireCircuit (thresholdOneWire a)) (thresholdNotOn b) b
    (parallel_wire_thresholdNotOn_output_source_ne hab)]
  rw [circuitInputGateUseCount_wireCircuit, circuitInputGateUseCount_thresholdNotOn]

theorem thresholdStateInput_ne_fresh {k : ℕ} (i : Fin (k + 1)) :
    thresholdStateInput i ≠ thresholdFreshInput k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [thresholdStateInput, thresholdFreshInput] at hv
  omega

theorem circuitInputGateUseCount_thresholdStepOutput_fresh {k : ℕ}
    (j : Fin (k + 1)) :
    circuitInputGateUseCount (thresholdStepOutput k j) (thresholdFreshInput k) =
      Fin.cases 1 (fun _ => 2) j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change circuitInputGateUseCount
      (thresholdAndOn (thresholdStateInput (0 : Fin (k + 1)))
        (thresholdFreshInput k)) (thresholdFreshInput k) = 1
    apply circuitInputGateUseCount_thresholdAndOn_right
    exact thresholdStateInput_ne_fresh (0 : Fin (k + 1))
  · change circuitInputGateUseCount
      (thresholdOrOutputs
        (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
        (thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k)))) (thresholdFreshInput k) = 2
    have hfirst : circuitInputGateUseCount
        (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
        (thresholdFreshInput k) = 1 := by
      apply circuitInputGateUseCount_thresholdAndOn_right
      exact thresholdStateInput_ne_fresh i.succ
    have hsecond : circuitInputGateUseCount
        (thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k))) (thresholdFreshInput k) = 1 := by
      apply circuitInputGateUseCount_thresholdAndOutputs_wire_thresholdNotOn
      exact thresholdStateInput_ne_fresh i.castSucc
    have hA : ∀ q : Fin 1, circuitInputSource
        (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
        ((thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k)).outputs q) = none := by
      intro q
      have hq : q = 0 := Fin.eq_zero q
      subst q
      exact thresholdAndOn_output_source_none _ _
    have hB : ∀ q : Fin 1, circuitInputSource
        (thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k)))
        ((thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k))).outputs q) = none := by
      intro q
      have hq : q = 0 := Fin.eq_zero q
      subst q
      exact thresholdAndOutputs_output_source_none _ _
    have hsource : ∀ q, circuitInputSource
        (parallel
          (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
          (thresholdAndOutputs
            (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
            (thresholdNotOn (thresholdFreshInput k))))
        ((parallel
          (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
          (thresholdAndOutputs
            (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
            (thresholdNotOn (thresholdFreshInput k)))).outputs q) ≠
      some (thresholdFreshInput k) := by
      intro q
      rw [circuitInputSource_parallel_outputs_none _ _ hA hB q]
      simp
    rw [circuitInputGateUseCount_thresholdOrOutputs_of_no_selected_source
      _ _ _ hsource]
    rw [hfirst, hsecond]

theorem sum_fin_cases_one_two (k : ℕ) :
    (∑ j : Fin (k + 1), Fin.cases 1 (fun _ => 2) j) = 2 * k + 1 := by
  rw [Fin.sum_univ_succ]
  norm_num
  omega

theorem circuitInputGateUseCount_thresholdStep_fresh (k : ℕ) :
    circuitInputGateUseCount (thresholdStep k) (thresholdFreshInput k) = 2 * k + 1 := by
  change circuitInputGateUseCount (thresholdParallel (thresholdStepOutput k))
      (thresholdFreshInput k) = 2 * k + 1
  rw [circuitInputGateUseCount_thresholdParallel]
  simp_rw [circuitInputGateUseCount_thresholdStepOutput_fresh]
  exact sum_fin_cases_one_two k

theorem circuitInputGateUseCount_thresholdStateCircuit_last (k m : ℕ) :
    circuitInputGateUseCount (thresholdStateCircuit k (m + 1)) (Fin.last m) =
      2 * k + 1 := by
  let P : SharedBinaryEncoderCircuit (m + 1) (k + 1) :=
    compose (wireCircuit (fun i : Fin m => i.castSucc))
      (thresholdStateCircuit k m)
  let W : SharedBinaryEncoderCircuit (m + 1) 1 :=
    wireCircuit (fun _ : Fin 1 => Fin.last m)
  let A : SharedBinaryEncoderCircuit (m + 1) ((k + 1) + 1) := parallel P W
  have hPsource : ∀ q, circuitInputSource P (P.outputs q) = none := by
    intro q
    simpa [P] using
      (circuitInputSource_compose_output_none_of_source_none
        (wireCircuit (fun i : Fin m => i.castSucc))
        (thresholdStateCircuit k m) q
        (circuitInputSource_thresholdStateCircuit_outputs_none q))
  have hAleft : ∀ q : Fin (k + 1),
      circuitInputSource A (A.outputs (Fin.castAdd 1 q)) = none := by
    intro q
    change circuitInputSource (parallel P W)
      ((parallel P W).outputs (Fin.castAdd 1 q)) = none
    rw [circuitInputSource_parallel_output_left]
    exact hPsource q
  have hAright :
      circuitInputSource A
          (A.outputs (Fin.natAdd (k + 1) (0 : Fin 1))) =
        some (Fin.last m) := by
    change circuitInputSource (parallel P W)
      ((parallel P W).outputs (Fin.natAdd (k + 1) (0 : Fin 1))) =
        some (Fin.last m)
    rw [circuitInputSource_parallel_output_right,
      circuitInputSource_wireCircuit_output]
  have hq : circuitInputSource A (A.outputs (thresholdFreshInput k)) =
      some (Fin.last m) := by
    have hidx : thresholdFreshInput k = Fin.natAdd (k + 1) (0 : Fin 1) := by
      ext
      rfl
    rw [hidx]
    exact hAright
  have hsource : ∀ q, q ≠ thresholdFreshInput k →
      circuitInputSource A (A.outputs q) ≠ some (Fin.last m) := by
    intro q
    refine Fin.lastCases ?_ (fun q => ?_) q
    · intro hq'
      exact (hq' (by ext; simp [thresholdFreshInput])).elim
    · intro hq'
      have hidx : q.castSucc = Fin.castAdd 1 q := by
        ext
        rfl
      rw [hidx, hAleft q]
      simp
  have hprefix :
      ∀ q : Fin m, circuitInputSource
          (wireCircuit (fun i : Fin m => i.castSucc))
          ((wireCircuit (fun i : Fin m => i.castSucc)).outputs q) ≠
        some (Fin.last m) := by
    intro q
    rw [circuitInputSource_wireCircuit_output]
    intro h
    have hv := congrArg Fin.val (Option.some.inj h)
    have hv' : (q : ℕ) = m := by
      simpa using hv
    omega
  have hPcount := circuitInputGateUseCount_compose_of_no_selected_source
    (wireCircuit (fun i : Fin m => i.castSucc))
    (thresholdStateCircuit k m) (Fin.last m) hprefix
  rw [circuitInputGateUseCount_wireCircuit] at hPcount
  have hcountA : circuitInputGateUseCount A (Fin.last m) = 0 := by
    calc
      circuitInputGateUseCount A (Fin.last m) =
          circuitInputGateUseCount P (Fin.last m) +
            circuitInputGateUseCount W (Fin.last m) := by
        simpa [A] using circuitInputGateUseCount_parallel P W (Fin.last m)
      _ = 0 := by
        rw [hPcount, circuitInputGateUseCount_wireCircuit]
  have hcount := circuitInputGateUseCount_compose_of_unique_output_source
    A (thresholdStep k) (Fin.last m) (thresholdFreshInput k) hq hsource
  rw [hcountA, circuitInputGateUseCount_thresholdStep_fresh] at hcount
  simpa [thresholdStateCircuit, P, W, A] using hcount

/-- Every input of the counter circuit `thresholdStateCircuit k (n + 1)` feeds exactly `2 * k + 1`
gate operands. -/
theorem circuitInputGateUseCount_thresholdStateCircuit_succ
    (k n : ℕ) (i : Fin (n + 1)) :
    circuitInputGateUseCount (thresholdStateCircuit k (n + 1)) i = 2 * k + 1 := by
  induction n with
  | zero =>
      have hi : i = (0 : Fin 1) := Fin.eq_zero i
      subst i
      simpa using circuitInputGateUseCount_thresholdStateCircuit_last k 0
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using circuitInputGateUseCount_thresholdStateCircuit_last k (n + 1)
      · let P : SharedBinaryEncoderCircuit (n + 2) (k + 1) :=
          compose (wireCircuit (fun i : Fin (n + 1) => i.castSucc))
            (thresholdStateCircuit k (n + 1))
        let W : SharedBinaryEncoderCircuit (n + 2) 1 :=
          wireCircuit (fun _ : Fin 1 => Fin.last (n + 1))
        let A : SharedBinaryEncoderCircuit (n + 2) ((k + 1) + 1) := parallel P W
        have hPsource : ∀ q, circuitInputSource P (P.outputs q) = none := by
          intro q
          simpa [P] using
            (circuitInputSource_compose_output_none_of_source_none
              (wireCircuit (fun i : Fin (n + 1) => i.castSucc))
              (thresholdStateCircuit k (n + 1)) q
              (circuitInputSource_thresholdStateCircuit_outputs_none q))
        have hAleft : ∀ q : Fin (k + 1),
            circuitInputSource A (A.outputs (Fin.castAdd 1 q)) = none := by
          intro q
          change circuitInputSource (parallel P W)
            ((parallel P W).outputs (Fin.castAdd 1 q)) = none
          rw [circuitInputSource_parallel_output_left]
          exact hPsource q
        have hAright :
            circuitInputSource A
                (A.outputs (Fin.natAdd (k + 1) (0 : Fin 1))) =
              some (Fin.last (n + 1)) := by
          change circuitInputSource (parallel P W)
            ((parallel P W).outputs (Fin.natAdd (k + 1) (0 : Fin 1))) =
              some (Fin.last (n + 1))
          rw [circuitInputSource_parallel_output_right,
            circuitInputSource_wireCircuit_output]
        have hsource : ∀ q, q ≠ thresholdFreshInput k →
            circuitInputSource A (A.outputs q) ≠ some (j.castSucc) := by
          intro q
          refine Fin.lastCases ?_ (fun q => ?_) q
          · intro hq'
            exact (hq' (by ext; simp [thresholdFreshInput])).elim
          · intro hq'
            have hidx : q.castSucc = Fin.castAdd 1 q := by
              ext
              rfl
            rw [hidx, hAleft q]
            simp
        have hprefix_hq :
            circuitInputSource (wireCircuit (fun i : Fin (n + 1) => i.castSucc))
                ((wireCircuit (fun i : Fin (n + 1) => i.castSucc)).outputs j) =
              some (j.castSucc) :=
          circuitInputSource_wireCircuit_output
            (fun i : Fin (n + 1) => i.castSucc) j
        have hprefix_hother : ∀ q, q ≠ j →
            circuitInputSource (wireCircuit (fun i : Fin (n + 1) => i.castSucc))
              ((wireCircuit (fun i : Fin (n + 1) => i.castSucc)).outputs q) ≠
                some (j.castSucc) := by
          intro q hq
          rw [circuitInputSource_wireCircuit_output]
          intro h
          have hv := congrArg Fin.val (Option.some.inj h)
          apply hq
          apply Fin.ext
          simpa using hv
        have hPcount :
            circuitInputGateUseCount P (j.castSucc) =
              circuitInputGateUseCount (thresholdStateCircuit k (n + 1)) j := by
          have h := circuitInputGateUseCount_compose_of_unique_output_source
            (wireCircuit (fun i : Fin (n + 1) => i.castSucc))
            (thresholdStateCircuit k (n + 1)) (j.castSucc) j
            hprefix_hq hprefix_hother
          rw [circuitInputGateUseCount_wireCircuit] at h
          simpa [P] using h
        have hAcount :
            circuitInputGateUseCount A (j.castSucc) =
              circuitInputGateUseCount (thresholdStateCircuit k (n + 1)) j := by
          calc
            circuitInputGateUseCount A (j.castSucc) =
                circuitInputGateUseCount P (j.castSucc) +
                  circuitInputGateUseCount W (j.castSucc) := by
              simpa [A] using circuitInputGateUseCount_parallel P W (j.castSucc)
            _ = circuitInputGateUseCount (thresholdStateCircuit k (n + 1)) j := by
              rw [hPcount, circuitInputGateUseCount_wireCircuit]
              simp
        have hsource_old : ∀ q, circuitInputSource A (A.outputs q) ≠ some (j.castSucc) := by
          intro q
          refine Fin.lastCases ?_ (fun q => ?_) q
          · have hidx : (Fin.last (k + 1) : Fin (k + 2)) =
                Fin.natAdd (k + 1) (0 : Fin 1) := by
              ext
              rfl
            rw [hidx, hAright]
            intro h
            have hv := congrArg Fin.val (Option.some.inj h)
            have hv' : n + 1 = (j : ℕ) := by
              simpa using hv
            omega
          · have hidx : q.castSucc = Fin.castAdd 1 q := by
              ext
              rfl
            rw [hidx, hAleft q]
            simp
        have hcount := circuitInputGateUseCount_compose_of_no_selected_source
          A (thresholdStep k) (j.castSucc) hsource_old
        rw [hAcount, ih j] at hcount
        simpa [thresholdStateCircuit, P, W, A] using hcount

/-- Every input of the threshold circuit `thresholdAcceptCircuit k (n + 1)` feeds exactly
`2 * k + 1` gate operands, a bound independent of `n` as the circuit condition of Section 5.2
requires. -/
theorem circuitInputGateUseCount_thresholdAcceptCircuit_succ
    (k n : ℕ) (i : Fin (n + 1)) :
    circuitInputGateUseCount (thresholdAcceptCircuit k (n + 1)) i = 2 * k + 1 := by
  have hsource : ∀ q, circuitInputSource (thresholdStateCircuit k (n + 1))
      ((thresholdStateCircuit k (n + 1)).outputs q) ≠ some i := by
    intro q
    rw [circuitInputSource_thresholdStateCircuit_outputs_none]
    simp
  have hcount := circuitInputGateUseCount_compose_of_no_selected_source
    (thresholdStateCircuit k (n + 1))
    (thresholdAnyCircuit (k + 1)) i hsource
  change circuitInputGateUseCount
      (compose (thresholdStateCircuit k (n + 1))
        (thresholdAnyCircuit (k + 1))) i = 2 * k + 1
  rw [hcount, circuitInputGateUseCount_thresholdStateCircuit_succ]

end
end
end Games.FeigeKilian
