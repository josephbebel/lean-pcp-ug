import PCP.BGHSV05.Machine.Request.Size

/-!
# Layering a circuit by its *live* nodes

`circuitLayeredProgram` (in `PCP.BGHSV05.Machine.Transducer.Circuit`) carries one gate per node
in every layer, so its size is `circuitDepth C * C.nNodes`. That is too large for the Spielman
encoder: `spielmanSystematicCircuit_nNodes_ge_sq` gives `2 * N * N ≤ strongFiberDegree *
(spielmanSystematicCircuit D N).nNodes`, because `tannerNeighborhoodCircuit G C v = compose
(wireCircuit (G.neighborhood v)) C` allocates one `SharedNode.var` alias per
`(vertex, message position)` pair (the whole message width, not the `degree` positions the
neighbourhood reads), and `constFalseSharedCircuit inputs` likewise allocates `inputs` aliases to
emit a single constant.

Those aliases are dead: nothing reachable from an output wire mentions them. This file defines a
layering that carries only the nodes an output depends on.

## The construction

* `LiveNode C g`: some output wire depends on `g`
  (`Relation.ReflTransGen C.edgeTo g (C.outputs j)`). It is closed downwards under `edgeTo`
  (`LiveNode.of_edgeTo`), which is the only property the correctness proof uses.
* `liveList C` enumerates the live nodes once and for all, and `livePos C g` is `g`'s position in
  that enumeration. Every layer is indexed by `liveList C`, so a gate reads its arguments at
  `livePos`, not at the raw node index.
* `circuitLiveProgram C` is the resulting program: `circuitDepth C` node layers of width
  `liveCount C`, then one output layer of width `outputs`.

`circuitLiveProgram_eval` is the analogue of `circuitLayeredProgram_eval`, and
`circuitLiveProgram_size` replaces `circuitDepth C * C.nNodes + outputs` by

  `circuitDepth C * liveCount C + outputs`.

For the Spielman encoder `liveCount` is linear (every alias that `wireCircuit`/`constFalseVector`
allocates beyond its own output width is dead), so the program has `O(N log N)` gates rather than
`Ω(N² log N)`, and `length_encodeRequest_circuitLiveProgram_le` turns that into an
`O(N log² N)` request word. The linear `liveCount` bound is
`liveCount_spielmanSystematicCircuit_le` (in `PCP.BGHSV05.Machine.Transducer.LiveCount`), stated
in the form `exists_spielmanSystematicCircuit_liveCount_le`.

Sections 5 to 9 rewrite the live set, the depth test and the layer count as finite sweeps over
the node vector, the form in which the transducer of `exists_eccStarRequestTM` computes them.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

noncomputable section

/-! ### 1. Live nodes -/

/-- A node is **live** when some output wire depends on it. -/
def LiveNode {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : Fin C.nNodes) : Prop :=
  ∃ j : Fin outputs, Relation.ReflTransGen C.edgeTo g (C.outputs j)

/-- Output wires are live. -/
theorem LiveNode.outputs {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (j : Fin outputs) : LiveNode C (C.outputs j) :=
  ⟨j, Relation.ReflTransGen.refl⟩

/-- **Liveness is closed under taking arguments.**  This is the only structural fact the layering's
correctness proof needs: a live gate's inputs are themselves carried. -/
theorem LiveNode.of_edgeTo {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    {u v : Fin C.nNodes} (h : C.edgeTo u v) (hv : LiveNode C v) : LiveNode C u := by
  obtain ⟨j, hj⟩ := hv
  exact ⟨j, Relation.ReflTransGen.head h hj⟩

/-- The live nodes, as a `Finset`. -/
def liveFinset {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    Finset (Fin C.nNodes) :=
  letI := Classical.decPred (LiveNode C)
  Finset.univ.filter (LiveNode C)

@[simp] theorem mem_liveFinset {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (g : Fin C.nNodes) :
    g ∈ liveFinset C ↔ LiveNode C g := by
  unfold liveFinset
  simp

/-- The live nodes, enumerated in increasing node order. Every layer of `circuitLiveProgram` is
indexed by this list, so `livePos` is the same address in every layer.

The order is `Finset.sort (· ≤ ·)`, not `Finset.toList`: `Finset.toList` goes through
`Quot.out`, so no lemma pins down which permutation of the live nodes it produces, and a fixed
transducer could not be proved to emit `circuitLiveProgram`. `Finset.sort` is a
`List.mergeSort`, which is specified, and increasing node order is what a backward liveness sweep
produces. -/
def liveList {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    List (Fin C.nNodes) :=
  (liveFinset C).sort (· ≤ ·)

/-- The number of live nodes — the width of every node layer. -/
def liveCount {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) : ℕ :=
  (liveFinset C).card

@[simp] theorem mem_liveList {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (g : Fin C.nNodes) :
    g ∈ liveList C ↔ LiveNode C g := by
  simp [liveList]

@[simp] theorem length_liveList {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (liveList C).length = liveCount C := by
  simp [liveList, liveCount]

/-- A live node's address in the value vector. -/
def livePos {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : Fin C.nNodes) : ℕ :=
  (liveList C).idxOf g

/-- Every address is within the layer, dead nodes included (`List.idxOf` returns the length). -/
theorem livePos_le {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : Fin C.nNodes) : livePos C g ≤ liveCount C := by
  simpa [livePos] using List.idxOf_le_length (l := liveList C) (a := g)

theorem livePos_lt {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    {g : Fin C.nNodes} (hg : LiveNode C g) : livePos C g < liveCount C := by
  simpa [livePos] using List.idxOf_lt_length_of_mem ((mem_liveList C g).mpr hg)

/-- **Reading a live node back out of a layer.**  A layer is `liveList C` mapped over some gate
function, so the value at `livePos C g` is exactly that function's value at `g`. -/
theorem getD_map_livePos {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (f : Fin C.nNodes → Bool) {g : Fin C.nNodes} (hg : LiveNode C g) :
    ((liveList C).map f).getD (livePos C g) false = f g := by
  have hmem : g ∈ liveList C := (mem_liveList C g).mpr hg
  have hlt : livePos C g < ((liveList C).map f).length := by
    simpa [livePos] using List.idxOf_lt_length_of_mem hmem
  have hlt' : (liveList C).idxOf g < (liveList C).length :=
    List.idxOf_lt_length_of_mem hmem
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]
  exact congrArg f (List.getElem_idxOf hlt')

/-! ### 2. The layering -/

/-- The gate that layer `k` uses for the live node `g`: a carry-forward `copy` from `g`'s own
address if `g` is already computed, and otherwise `g`'s own operation, reading its arguments at
*their* addresses in the previous layer.  Layer `0` reads `var` nodes off the input word, exactly
as `circuitLayerGate` does. -/
def liveLayerGate {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (k : ℕ) (g : Fin C.nNodes) : LayerGate :=
  if nodeDepth C g < k then LayerGate.copy (livePos C g)
  else
    match C.node g with
    | SharedNode.var i => LayerGate.copy i
    | SharedNode.const b => LayerGate.const b
    | SharedNode.wire w => LayerGate.copy (livePos C w)
    | SharedNode.not w => LayerGate.neg (livePos C w)
    | SharedNode.and l r => LayerGate.conj (livePos C l) (livePos C r)
    | SharedNode.xor l r => LayerGate.excl (livePos C l) (livePos C r)

/-- One node layer: one gate per *live* node. -/
def liveNodeLayer {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (k : ℕ) : List LayerGate :=
  (liveList C).map (liveLayerGate C k)

/-- The final layer, indexed by the output wires. -/
def liveOutputLayer {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    List LayerGate :=
  List.ofFn fun j : Fin outputs => liveLayerGate C (circuitDepth C) (C.outputs j)

/-- **The live-node layered program.**  Same shape as `circuitLayeredProgram`, but each node layer
is `liveCount C` gates wide instead of `C.nNodes`. -/
def circuitLiveProgram {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    LayeredProgram :=
  (List.range (circuitDepth C)).map (liveNodeLayer C) ++ [liveOutputLayer C]

/-- `v` already holds the value of every live node strictly shallower than `k`, at its address. -/
def LiveValuesUpTo {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (k : ℕ) (v : List Bool) : Prop :=
  ∀ g : Fin C.nNodes, LiveNode C g → nodeDepth C g < k →
    v.getD (livePos C g) false = C.eval x g

/-! ### 3. Correctness -/

/-- A depth-zero node is a variable or a constant, so layer `0` reads it straight off the input
word. -/
theorem liveLayerGate_eval_zero {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool)
    (g : Fin C.nNodes) (hg : nodeDepth C g ≤ 0) :
    LayerGate.eval (List.ofFn x) (liveLayerGate C 0 g) = C.eval x g := by
  have hdepth := nodeDepth_eq C g
  rw [SharedBinaryEncoderCircuit.eval_eq]
  cases h : C.node g with
  | var i =>
      simp only [liveLayerGate, h, Nat.not_lt_zero, LayerGate.eval]
      exact getD_ofFn x i
  | const b => simp [liveLayerGate, h, LayerGate.eval]
  | wire w => rw [h] at hdepth; simp at hdepth; omega
  | not w => rw [h] at hdepth; simp at hdepth; omega
  | and l r => rw [h] at hdepth; simp at hdepth; omega
  | xor l r => rw [h] at hdepth; simp at hdepth; omega

/-- The generic layer step: with every live node of depth `< k + 1` available, layer `k + 1` gets
every live node of depth `≤ k + 1` right. -/
theorem liveLayerGate_eval_succ {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) (k : ℕ)
    (v : List Bool) (hv : LiveValuesUpTo C x (k + 1) v)
    (g : Fin C.nNodes) (hlive : LiveNode C g) (hg : nodeDepth C g ≤ k + 1) :
    LayerGate.eval v (liveLayerGate C (k + 1) g) = C.eval x g := by
  by_cases hlt : nodeDepth C g < k + 1
  · simpa [liveLayerGate, hlt, LayerGate.eval] using hv g hlive hlt
  · have hdepth := nodeDepth_eq C g
    rw [SharedBinaryEncoderCircuit.eval_eq]
    cases h : C.node g with
    | var i => rw [h] at hdepth; simp at hdepth; omega
    | const b => rw [h] at hdepth; simp at hdepth; omega
    | wire w =>
        have hw : C.edgeTo w g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hwlt := nodeDepth_lt_of_edgeTo C hw
        simp only [liveLayerGate, h, hlt, ite_false, LayerGate.eval]
        exact hv w (LiveNode.of_edgeTo C hw hlive) (by omega)
    | not w =>
        have hw : C.edgeTo w g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hwlt := nodeDepth_lt_of_edgeTo C hw
        simp only [liveLayerGate, h, hlt, ite_false, LayerGate.eval]
        rw [hv w (LiveNode.of_edgeTo C hw hlive) (by omega)]
    | and l r =>
        have hl : C.edgeTo l g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hr : C.edgeTo r g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hllt := nodeDepth_lt_of_edgeTo C hl
        have hrlt := nodeDepth_lt_of_edgeTo C hr
        simp only [liveLayerGate, h, hlt, ite_false, LayerGate.eval]
        rw [hv l (LiveNode.of_edgeTo C hl hlive) (by omega),
          hv r (LiveNode.of_edgeTo C hr hlive) (by omega)]
    | xor l r =>
        have hl : C.edgeTo l g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hr : C.edgeTo r g := by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
        have hllt := nodeDepth_lt_of_edgeTo C hl
        have hrlt := nodeDepth_lt_of_edgeTo C hr
        simp only [liveLayerGate, h, hlt, ite_false, LayerGate.eval]
        rw [hv l (LiveNode.of_edgeTo C hl hlive) (by omega),
          hv r (LiveNode.of_edgeTo C hr hlive) (by omega)]

/-- The value vector produced by the first `k` live node layers. -/
def livePrefixValues {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (k : ℕ) : List Bool :=
  LayeredProgram.eval ((List.range k).map (liveNodeLayer C)) (List.ofFn x)

theorem livePrefixValues_zero {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) :
    livePrefixValues C x 0 = List.ofFn x := rfl

theorem livePrefixValues_succ {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) (k : ℕ) :
    livePrefixValues C x (k + 1) =
      (liveList C).map fun g =>
        LayerGate.eval (livePrefixValues C x k) (liveLayerGate C k g) := by
  unfold livePrefixValues
  rw [List.range_succ, List.map_append, LayeredProgram.eval_append]
  simp [liveNodeLayer, List.map_map, Function.comp_def]

theorem livePrefixValues_correct {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) (k : ℕ) :
    LiveValuesUpTo C x k (livePrefixValues C x k) := by
  induction k with
  | zero => intro g _ hg; omega
  | succ k ih =>
      intro g hlive hg
      rw [livePrefixValues_succ, getD_map_livePos C _ hlive]
      cases k with
      | zero =>
          rw [livePrefixValues_zero]
          exact liveLayerGate_eval_zero C x g (by omega)
      | succ k =>
          exact liveLayerGate_eval_succ C x k _ ih g hlive (by omega)

/-- **The live-node layering computes the circuit.**  The analogue of
`circuitLayeredProgram_eval`. -/
theorem circuitLiveProgram_eval {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) :
    (circuitLiveProgram C).eval (List.ofFn x) = List.ofFn (C.evalOutputs x) := by
  unfold circuitLiveProgram
  rw [LayeredProgram.eval_append]
  change (liveOutputLayer C).map (LayerGate.eval (livePrefixValues C x (circuitDepth C))) = _
  rw [liveOutputLayer, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  have hj : nodeDepth C (C.outputs j) ≤ circuitDepth C := nodeDepth_outputs_le C j
  have hcorrect := livePrefixValues_correct C x (circuitDepth C)
  cases hD : circuitDepth C with
  | zero =>
      rw [hD] at hj
      have hzero : livePrefixValues C x 0 = List.ofFn x := livePrefixValues_zero C x
      simp only [Function.comp_apply, hzero]
      exact liveLayerGate_eval_zero C x (C.outputs j) hj
  | succ k =>
      rw [hD] at hj hcorrect
      simp only [Function.comp_apply]
      exact liveLayerGate_eval_succ C x k _ hcorrect (C.outputs j)
        (LiveNode.outputs C j) hj

/-! ### 4. Size accounting -/

@[simp] theorem length_liveNodeLayer {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    (liveNodeLayer C k).length = liveCount C := by
  simp [liveNodeLayer]

@[simp] theorem length_liveOutputLayer {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (liveOutputLayer C).length = outputs := by
  simp [liveOutputLayer]

theorem circuitLiveProgram_depth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (circuitLiveProgram C).depth = circuitDepth C + 1 := by
  simp [circuitLiveProgram, LayeredProgram.depth]

/-- **The size, with no alias nodes in it.**  `circuitLayeredProgram_size` has `C.nNodes` where
this has `liveCount C`. -/
theorem circuitLiveProgram_size {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (circuitLiveProgram C).size = circuitDepth C * liveCount C + outputs := by
  simp [circuitLiveProgram, LayeredProgram.size, Function.comp_def]

/-! ### 4b. The request word

The hypotheses of `length_encodeRequest_le`, discharged for `circuitLiveProgram`. Every gate
argument is either an input index or a live address, and both are bounded structurally: a dead
node's address is `liveCount C` itself, which is still in range. -/

theorem gateBounded_liveLayerGate {inputs outputs M : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hlive : liveCount C ≤ M) (hin : inputs ≤ M) (k : ℕ) (g : Fin C.nNodes) :
    GateBounded M (liveLayerGate C k g) := by
  have hpos : ∀ w : Fin C.nNodes, livePos C w ≤ M :=
    fun w => le_trans (livePos_le C w) hlive
  by_cases hk : nodeDepth C g < k
  · exact ⟨by simpa [liveLayerGate, hk, LayerGate.args] using hpos g,
      by simp [liveLayerGate, hk, LayerGate.args]⟩
  · cases h : C.node g with
    | var i =>
        exact ⟨by simpa [liveLayerGate, hk, h, LayerGate.args] using
            le_of_lt (lt_of_lt_of_le i.2 hin),
          by simp [liveLayerGate, hk, h, LayerGate.args]⟩
    | const b => exact ⟨by simp [liveLayerGate, hk, h, LayerGate.args],
        by simp [liveLayerGate, hk, h, LayerGate.args]⟩
    | wire w =>
        exact ⟨by simpa [liveLayerGate, hk, h, LayerGate.args] using hpos w,
          by simp [liveLayerGate, hk, h, LayerGate.args]⟩
    | not w =>
        exact ⟨by simpa [liveLayerGate, hk, h, LayerGate.args] using hpos w,
          by simp [liveLayerGate, hk, h, LayerGate.args]⟩
    | and l r =>
        exact ⟨by simpa [liveLayerGate, hk, h, LayerGate.args] using hpos l,
          by simpa [liveLayerGate, hk, h, LayerGate.args] using hpos r⟩
    | xor l r =>
        exact ⟨by simpa [liveLayerGate, hk, h, LayerGate.args] using hpos l,
          by simpa [liveLayerGate, hk, h, LayerGate.args] using hpos r⟩

theorem gateBounded_of_mem_circuitLiveProgram {inputs outputs M : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hlive : liveCount C ≤ M) (hin : inputs ≤ M)
    {l : List LayerGate} (hl : l ∈ circuitLiveProgram C) {g : LayerGate} (hg : g ∈ l) :
    GateBounded M g := by
  simp only [circuitLiveProgram, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hl
  rcases hl with ⟨k, _, rfl⟩ | rfl
  · rw [liveNodeLayer, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact gateBounded_liveLayerGate C hlive hin k i
  · rw [liveOutputLayer, List.mem_ofFn] at hg
    obtain ⟨j, rfl⟩ := hg
    exact gateBounded_liveLayerGate C hlive hin _ _

theorem length_of_mem_circuitLiveProgram {inputs outputs M : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hlive : liveCount C ≤ M) (hout : outputs ≤ M)
    {l : List LayerGate} (hl : l ∈ circuitLiveProgram C) :
    l.length ≤ M := by
  simp only [circuitLiveProgram, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hl
  rcases hl with ⟨k, _, rfl⟩ | rfl
  · simpa using hlive
  · simpa using hout

/-- **The request word of a live-node layering.**  `natFieldWidth M = Θ(log M)` bits per field,
`1 + depth` headers and `3 * size` gate fields — and `size` is
`circuitDepth C * liveCount C + outputs`, with no alias nodes in it. -/
theorem length_encodeRequest_circuitLiveProgram_le {inputs outputs M : ℕ} (hM : 4 ≤ M)
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : List Bool)
    (hlive : liveCount C ≤ M) (hin : inputs ≤ M) (hout : outputs ≤ M) :
    (encodeRequest (circuitLiveProgram C) x).length ≤
      natFieldWidth M *
        (1 + (circuitDepth C + 1) + 3 * (circuitDepth C * liveCount C + outputs)) +
        x.length := by
  have h := length_encodeRequest_le hM (circuitLiveProgram C) x
    (fun l hl => length_of_mem_circuitLiveProgram C hlive hout hl)
    (fun l hl g hg => gateBounded_of_mem_circuitLiveProgram C hlive hin hl hg)
  rwa [circuitLiveProgram_depth, circuitLiveProgram_size] at h

/-! ### 5. The backward liveness sweep

`liveFinset` is `Finset.univ.filter (LiveNode C)` through `Classical.decPred`, so as written it
says nothing about how to find the live nodes: `LiveNode` is a `Relation.ReflTransGen`, an
existential over paths. This section expresses it as a finite backward sweep (start from the
output wires and repeatedly add the arguments of everything already collected) and proves the two
agree after `circuitDepth C` rounds.

The sweep is `Finset` arithmetic on `nodeArgs`, with no `Classical.choice` in its value, and
`circuitDepth C` rounds is `O(log l)` rounds for the Spielman encoder. The bound is
`circuitDepth C` rather than `nNodes` rounds because `nodeDepth` strictly increases along `edgeTo`
(`nodeDepth_lt_of_edgeTo`), so every path into an output wire has length at most
`circuitDepth C`. -/

/-- The immediate arguments of a node, as a `Finset`.  This is `C.edgeTo · v` made explicit. -/
def nodeArgs {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (v : Fin C.nNodes) : Finset (Fin C.nNodes) :=
  match C.node v with
  | SharedNode.var _ => ∅
  | SharedNode.const _ => ∅
  | SharedNode.wire w => {w}
  | SharedNode.not w => {w}
  | SharedNode.and l r => {l, r}
  | SharedNode.xor l r => {l, r}

@[simp] theorem mem_nodeArgs {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (u v : Fin C.nNodes) :
    u ∈ nodeArgs C v ↔ C.edgeTo u v := by
  unfold nodeArgs SharedBinaryEncoderCircuit.edgeTo SharedNode.edgeTo
  cases C.node v <;> simp

/-- One round of the sweep: keep what you have and add every argument of it. -/
def liveSweepStep {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (S : Finset (Fin C.nNodes)) : Finset (Fin C.nNodes) :=
  S ∪ S.biUnion (nodeArgs C)

/-- The output wires, where the sweep starts. -/
def outputFinset {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    Finset (Fin C.nNodes) :=
  Finset.univ.image C.outputs

@[simp] theorem mem_outputFinset {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (g : Fin C.nNodes) :
    g ∈ outputFinset C ↔ ∃ j : Fin outputs, C.outputs j = g := by
  simp [outputFinset]

/-- `k` rounds of the backward sweep from the output wires. -/
def liveSweep {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    Finset (Fin C.nNodes) :=
  (liveSweepStep C)^[k] (outputFinset C)

theorem subset_liveSweepStep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (S : Finset (Fin C.nNodes)) :
    S ⊆ liveSweepStep C S := Finset.subset_union_left

theorem liveSweepStep_mono {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {S T : Finset (Fin C.nNodes)} (h : S ⊆ T) :
    liveSweepStep C S ⊆ liveSweepStep C T :=
  Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ h)

theorem subset_iterate_liveSweepStep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (S : Finset (Fin C.nNodes)) (k : ℕ) :
    S ⊆ (liveSweepStep C)^[k] S := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_liveSweepStep C _)

/-- The sweep only grows with the number of rounds. -/
theorem iterate_liveSweepStep_mono {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (S : Finset (Fin C.nNodes)) {k k' : ℕ}
    (h : k ≤ k') : (liveSweepStep C)^[k] S ⊆ (liveSweepStep C)^[k'] S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact subset_iterate_liveSweepStep C _ d

/-! #### The sweep is sound -/

/-- Everything the sweep collects is live, provided it starts from a live set. -/
theorem iterate_liveSweepStep_subset {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {S : Finset (Fin C.nNodes)}
    (hS : ∀ g ∈ S, LiveNode C g) (k : ℕ) :
    ∀ g ∈ (liveSweepStep C)^[k] S, LiveNode C g := by
  induction k with
  | zero => simpa using hS
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact ih g h
      · obtain ⟨v, hv, hgv⟩ := Finset.mem_biUnion.mp h
        exact LiveNode.of_edgeTo C ((mem_nodeArgs C g v).mp hgv) (ih v hv)

theorem liveSweep_subset_liveFinset {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    liveSweep C k ⊆ liveFinset C := by
  intro g hg
  refine (mem_liveFinset C g).mpr (iterate_liveSweepStep_subset C ?_ k g hg)
  intro g' hg'
  obtain ⟨j, rfl⟩ := (mem_outputFinset C g').mp hg'
  exact LiveNode.outputs C j

/-! #### The sweep is complete -/

/-- Depth is monotone along a chain of `edgeTo` steps. -/
theorem nodeDepth_le_of_reflTransGen {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {g v : Fin C.nNodes}
    (h : Relation.ReflTransGen C.edgeTo g v) : nodeDepth C g ≤ nodeDepth C v := by
  induction h with
  | refl => exact le_rfl
  | tail hrest hstep ih => exact le_trans ih (le_of_lt (nodeDepth_lt_of_edgeTo C hstep))

/-- **The sweep reaches every ancestor of its starting set**, in as many rounds as the depth gap
costs.  This is the induction that pins the round count. -/
theorem mem_iterate_liveSweepStep_of_reflTransGen {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {S : Finset (Fin C.nNodes)}
    {g v : Fin C.nNodes} (h : Relation.ReflTransGen C.edgeTo g v) (hv : v ∈ S) :
    ∀ k : ℕ, nodeDepth C v ≤ nodeDepth C g + k → g ∈ (liveSweepStep C)^[k] S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun k _ => subset_iterate_liveSweepStep C S k hv
  | head hstep hrest ih =>
      intro k hk
      have hgb := nodeDepth_lt_of_edgeTo C hstep
      have hbv := nodeDepth_le_of_reflTransGen C hrest
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hb := ih k' (by omega)
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨_, hb, (mem_nodeArgs C _ _).mpr hstep⟩)

theorem liveFinset_subset_liveSweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ} (hk : circuitDepth C ≤ k) :
    liveFinset C ⊆ liveSweep C k := by
  intro g hg
  obtain ⟨j, hj⟩ := (mem_liveFinset C g).mp hg
  refine mem_iterate_liveSweepStep_of_reflTransGen C hj
    ((mem_outputFinset C _).mpr ⟨j, rfl⟩) k ?_
  have := nodeDepth_outputs_le C j
  omega

/-- The live set is the `k`-round backward sweep for every `k ≥ circuitDepth C`. `liveFinset`, an
existential over `Relation.ReflTransGen` paths decided by `Classical.decPred`, is thus the
`k`-fold backward closure of the output wires under `nodeArgs`, which is plain `Finset`
arithmetic.

For the Spielman encoder this is `circuitDepth C = O(log l)` rounds over a set of `O(l)` nodes,
so computing the live set costs `O(l)` per round rather than a reachability search per node. -/
theorem liveFinset_eq_liveSweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ} (hk : circuitDepth C ≤ k) :
    liveFinset C = liveSweep C k :=
  Finset.Subset.antisymm (liveFinset_subset_liveSweep C hk) (liveSweep_subset_liveFinset C k)

/-- The enumeration the layering is indexed by, as an explicit sweep-then-sort. -/
theorem liveList_eq_sort_liveSweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ} (hk : circuitDepth C ≤ k) :
    liveList C = (liveSweep C k).sort (· ≤ ·) := by
  rw [liveList, liveFinset_eq_liveSweep C hk]

/-- The sweep stabilises: one more round adds nothing once it has run `circuitDepth C` times. -/
theorem liveSweepStep_liveSweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ} (hk : circuitDepth C ≤ k) :
    liveSweepStep C (liveSweep C k) = liveSweep C k := by
  have h1 : liveSweepStep C (liveSweep C k) = liveSweep C (k + 1) := by
    rw [liveSweep, liveSweep, Function.iterate_succ_apply']
  rw [h1, ← liveFinset_eq_liveSweep C hk, ← liveFinset_eq_liveSweep C (hk.trans (Nat.le_succ k))]

/-! ### 6. Computing depths by relaxation

`liveLayerGate` tests `nodeDepth C g < k`, so a transducer emitting `circuitLiveProgram` needs
`nodeDepth` for every live node. `nodeDepth` is defined by `WellFounded.fix`; recomputing it
separately at each node is a reachability search per node and costs `Θ(l²)`.

`depthRelax` is a layered relaxation instead: one round applies the local rule
`max (depth of arguments) + 1` to the whole node vector at once, and
`depthRelax_eq_nodeDepth_of_live` says that `circuitDepth C` rounds agree with `nodeDepth` on
every live node. So the depth vector costs `O(log l)` sweeps over an `O(l)`-long vector, like the
liveness sweep of §5. -/

/-- `k` rounds of the local depth rule, starting from the all-zero vector. -/
def depthRelax {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    ℕ → Fin C.nNodes → ℕ
  | 0, _ => 0
  | k + 1, g =>
      match C.node g with
      | SharedNode.var _ => 0
      | SharedNode.const _ => 0
      | SharedNode.wire w => depthRelax C k w + 1
      | SharedNode.not w => depthRelax C k w + 1
      | SharedNode.and l r => max (depthRelax C k l) (depthRelax C k r) + 1
      | SharedNode.xor l r => max (depthRelax C k l) (depthRelax C k r) + 1

/-- **The relaxation converges after `nodeDepth` rounds.** For every `k ≥ nodeDepth C g`, the
`k`-round relaxation at `g` equals `nodeDepth C g`. The induction works because the depth of an
argument is strictly smaller (`nodeDepth_lt_of_edgeTo`). -/
theorem depthRelax_eq_nodeDepth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    ∀ (k : ℕ) (g : Fin C.nNodes), nodeDepth C g ≤ k → depthRelax C k g = nodeDepth C g := by
  intro k
  induction k with
  | zero =>
      intro g hg
      rw [depthRelax]
      omega
  | succ k ih =>
      intro g hg
      cases hnode : C.node g with
      | var i =>
          have hd : nodeDepth C g = 0 := by rw [nodeDepth_eq C g, hnode]
          rw [depthRelax, hnode]; dsimp only; omega
      | const b =>
          have hd : nodeDepth C g = 0 := by rw [nodeDepth_eq C g, hnode]
          rw [depthRelax, hnode]; dsimp only; omega
      | wire w =>
          have hd : nodeDepth C g = nodeDepth C w + 1 := by rw [nodeDepth_eq C g, hnode]
          rw [depthRelax, hnode]; dsimp only
          rw [ih w (by omega)]; omega
      | not w =>
          have hd : nodeDepth C g = nodeDepth C w + 1 := by rw [nodeDepth_eq C g, hnode]
          rw [depthRelax, hnode]; dsimp only
          rw [ih w (by omega)]; omega
      | and l r =>
          have hd : nodeDepth C g = max (nodeDepth C l) (nodeDepth C r) + 1 := by
            rw [nodeDepth_eq C g, hnode]
          rw [depthRelax, hnode]; dsimp only
          rw [ih l (by omega), ih r (by omega)]; omega
      | xor l r =>
          have hd : nodeDepth C g = max (nodeDepth C l) (nodeDepth C r) + 1 := by
            rw [nodeDepth_eq C g, hnode]
          rw [depthRelax, hnode]; dsimp only
          rw [ih l (by omega), ih r (by omega)]; omega

/-- After any number `k ≥ circuitDepth C` of rounds, the relaxation equals `nodeDepth` on every
live node, which is all that `liveLayerGate` uses. -/
theorem depthRelax_eq_nodeDepth_of_live {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {k : ℕ} (hk : circuitDepth C ≤ k)
    {g : Fin C.nNodes} (hg : LiveNode C g) : depthRelax C k g = nodeDepth C g := by
  obtain ⟨j, hj⟩ := hg
  have h1 : nodeDepth C g ≤ nodeDepth C (C.outputs j) := nodeDepth_le_of_reflTransGen C hj
  have h2 := nodeDepth_outputs_le C j
  exact depthRelax_eq_nodeDepth C k g (by omega)

/-- The layer gate, read off the relaxation instead of off `nodeDepth`. -/
theorem liveLayerGate_depthRelax {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d)
    (k : ℕ) {g : Fin C.nNodes} (hg : LiveNode C g) :
    liveLayerGate C k g =
      (if depthRelax C d g < k then LayerGate.copy (livePos C g)
        else
          match C.node g with
          | SharedNode.var i => LayerGate.copy i
          | SharedNode.const b => LayerGate.const b
          | SharedNode.wire w => LayerGate.copy (livePos C w)
          | SharedNode.not w => LayerGate.neg (livePos C w)
          | SharedNode.and l r => LayerGate.conj (livePos C l) (livePos C r)
          | SharedNode.xor l r => LayerGate.excl (livePos C l) (livePos C r)) := by
  rw [liveLayerGate, depthRelax_eq_nodeDepth_of_live C hd hg]

/-! ### 7. The whole layering from the sweeps

§5 and §6 remove `Relation.ReflTransGen` from the node set and `WellFounded.fix` from the depth
test. One occurrence of `circuitDepth` remains, and it determines the length of the word:
`circuitLiveProgram` maps over `List.range (circuitDepth C)`, and `liveOutputLayer` reads
`liveLayerGate C (circuitDepth C)`. Here an upper bound on the depth does not suffice: it would
produce extra layers, and `ComputesInTime` is about the exact output word.

The layer count is nevertheless computable from the relaxation. `circuitDepth` is the sup over
the output wires alone, output wires are live (`LiveNode.outputs`), and the relaxation is exact
on live nodes (`depthRelax_eq_nodeDepth_of_live`). So the layer count is a max of `depthRelax`
over the output vector. `sweepDepth_eq_circuitDepth` is that identity and
`circuitLiveProgram_eq_sweep` writes the whole program in terms of the sweeps. -/

/-- The largest relaxed depth over the output wires, after `d` rounds; it is the layer count for
`d ≥ circuitDepth C`. -/
def sweepDepth {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (d : ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin outputs => depthRelax C d (C.outputs j)

/-- For every round count `d ≥ circuitDepth C`, the max of the relaxation over the output wires
is `circuitDepth C`. -/
theorem sweepDepth_eq_circuitDepth {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d) :
    sweepDepth C d = circuitDepth C := by
  show (Finset.univ.sup fun j : Fin outputs => depthRelax C d (C.outputs j)) =
    Finset.univ.sup fun j : Fin outputs => nodeDepth C (C.outputs j)
  exact Finset.sup_congr rfl fun j _ =>
    depthRelax_eq_nodeDepth_of_live C hd (LiveNode.outputs C j)

/-- The `d`-round backward sweep, sorted; it is `liveList C` for `d ≥ circuitDepth C`. -/
def sweepList {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (d : ℕ) : List (Fin C.nNodes) :=
  (liveSweep C d).sort (· ≤ ·)

/-- `liveLayerGate` with the `d`-round relaxation in place of `nodeDepth`. -/
def sweepGate {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (d k : ℕ) (g : Fin C.nNodes) : LayerGate :=
  if depthRelax C d g < k then LayerGate.copy (livePos C g)
  else
    match C.node g with
    | SharedNode.var i => LayerGate.copy i
    | SharedNode.const b => LayerGate.const b
    | SharedNode.wire w => LayerGate.copy (livePos C w)
    | SharedNode.not w => LayerGate.neg (livePos C w)
    | SharedNode.and l r => LayerGate.conj (livePos C l) (livePos C r)
    | SharedNode.xor l r => LayerGate.excl (livePos C l) (livePos C r)

theorem liveNodeLayer_eq_sweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d) (k : ℕ) :
    liveNodeLayer C k = (sweepList C d).map (sweepGate C d k) := by
  rw [sweepList, ← liveList_eq_sort_liveSweep C hd, liveNodeLayer]
  exact List.map_congr_left fun g hg =>
    liveLayerGate_depthRelax C hd k ((mem_liveList C g).mp hg)

theorem liveOutputLayer_eq_sweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d) :
    liveOutputLayer C =
      List.ofFn fun j : Fin outputs => sweepGate C d (sweepDepth C d) (C.outputs j) := by
  rw [liveOutputLayer, sweepDepth_eq_circuitDepth C hd]
  exact congrArg List.ofFn
    (funext fun j => liveLayerGate_depthRelax C hd _ (LiveNode.outputs C j))

/-- **The live-node layering, in sweep form.** For `d ≥ circuitDepth C`, `circuitLiveProgram C`
is built from the two `d`-round sweeps: the layer count is `sweepDepth C d`, the node list is
`sweepList C d`, and every gate is a `sweepGate`, so nothing on the right refers to `nodeDepth` or
`circuitDepth`. (The addresses `livePos` are indices in `sweepList C d`, by
`livePos_eq_idxOf_sweepList`.) This is the form of the word written by the transducer of
`quasiLinTime_eccStarProgramSegment`. -/
theorem circuitLiveProgram_eq_sweep {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d) :
    circuitLiveProgram C =
      (List.range (sweepDepth C d)).map (fun k => (sweepList C d).map (sweepGate C d k)) ++
        [List.ofFn fun j : Fin outputs => sweepGate C d (sweepDepth C d) (C.outputs j)] := by
  have hsd := sweepDepth_eq_circuitDepth C hd
  rw [circuitLiveProgram, liveOutputLayer_eq_sweep C hd]
  simp only [hsd]
  exact congrArg (· ++ _) (List.map_congr_left fun k _ => liveNodeLayer_eq_sweep C hd k)

/-! ### 8. The sweep as a list recursion

§7 leaves the sweep as `Finset` arithmetic. A transducer holds a list, so this section replays one
round on lists: each marked node contributes its at most two argument indices (`nodeArgList`),
the round appends these to the current list, and sorting and deduplicating puts the result back
in `Finset.sort (· ≤ ·)` order (on a tape this is done by the radix sort of
`radixSortTM_hoareTime`).

The bound of two arguments keeps a round linear: a round emits at most `2 * |S|` records and sorts
them, so `O(log l)` rounds cost `O(l · polylog l)`. Marking instead by scanning, for each node,
whether some node using it is marked would cost `Θ(l²)`, as the node-indexed layering does. -/

/-- The immediate arguments of a node, as an explicit list of at most two entries. -/
def nodeArgList {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (v : Fin C.nNodes) : List (Fin C.nNodes) :=
  match C.node v with
  | SharedNode.var _ => []
  | SharedNode.const _ => []
  | SharedNode.wire w => [w]
  | SharedNode.not w => [w]
  | SharedNode.and l r => [l, r]
  | SharedNode.xor l r => [l, r]

@[simp] theorem mem_nodeArgList {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (u v : Fin C.nNodes) :
    u ∈ nodeArgList C v ↔ C.edgeTo u v := by
  unfold nodeArgList SharedBinaryEncoderCircuit.edgeTo SharedNode.edgeTo
  cases C.node v <;> simp

/-- Every node has at most two arguments. -/
theorem length_nodeArgList_le {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (v : Fin C.nNodes) :
    (nodeArgList C v).length ≤ 2 := by
  unfold nodeArgList
  cases C.node v <;> simp

/-- One round adds at most twice as many records as the marked list has. -/
theorem length_flatMap_nodeArgList_le {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (l : List (Fin C.nNodes)) :
    (l.flatMap (nodeArgList C)).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha := length_nodeArgList_le C a
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- One round of the sweep on lists: append every marked node's argument list, then re-sort. -/
def sweepRound {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (l : List (Fin C.nNodes)) : List (Fin C.nNodes) :=
  ((l ++ l.flatMap (nodeArgList C)).toFinset).sort (· ≤ ·)

/-- The scatter carries exactly one round's worth of nodes. -/
theorem toFinset_append_flatMap {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (l : List (Fin C.nNodes)) :
    (l ++ l.flatMap (nodeArgList C)).toFinset = liveSweepStep C l.toFinset := by
  ext g
  simp only [List.mem_toFinset, liveSweepStep, Finset.mem_union, Finset.mem_biUnion,
    List.mem_append, List.mem_flatMap, mem_nodeArgs, mem_nodeArgList, List.mem_toFinset]

/-- A round is exactly `liveSweepStep`, delivered already sorted. -/
theorem sweepRound_eq_sort {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (l : List (Fin C.nNodes)) :
    sweepRound C l = (liveSweepStep C l.toFinset).sort (· ≤ ·) := by
  rw [sweepRound, toFinset_append_flatMap]

theorem toFinset_sweepRound {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (l : List (Fin C.nNodes)) :
    (sweepRound C l).toFinset = liveSweepStep C l.toFinset := by
  ext g
  simp [sweepRound_eq_sort]

/-- The sweep's starting list: the output wires, in wire order. -/
theorem toFinset_ofFn_outputs {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (List.ofFn C.outputs).toFinset = outputFinset C := by
  ext g
  simp [outputFinset, eq_comm]

theorem toFinset_iterate_sweepRound {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {l : List (Fin C.nNodes)}
    (hl : l.toFinset = outputFinset C) (k : ℕ) :
    ((sweepRound C)^[k] l).toFinset = liveSweep C k := by
  induction k with
  | zero => simpa [liveSweep] using hl
  | succ k ih =>
      rw [Function.iterate_succ_apply', toFinset_sweepRound, ih, liveSweep, liveSweep,
        Function.iterate_succ_apply']

/-- **The sweep list, computed by iterating a list round.** Starting from any list with the output
wires as its set of entries and running `sweepRound` for `k + 1` rounds produces
`sweepList C (k + 1)`. Each round adds at most two records per marked node and sorts, so the whole
computation is `O(log l)` sorts of an `O(l)`-record list. -/
theorem iterate_sweepRound_eq_sweepList {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {l : List (Fin C.nNodes)}
    (hl : l.toFinset = outputFinset C) (k : ℕ) :
    (sweepRound C)^[k + 1] l = sweepList C (k + 1) := by
  rw [Function.iterate_succ_apply', sweepRound_eq_sort, toFinset_iterate_sweepRound C hl,
    sweepList, liveSweep, liveSweep, Function.iterate_succ_apply']

/-! ### 9. The depth relaxation as one local vector map

`depthRelax` is defined by recursion on the number of rounds. It is the iterate of one local map
on the whole node vector (`depthRelax_eq_iterate`): round `k + 1` reads only each node's own
operation and the round-`k` entries at its at most two argument addresses. So the relaxation is a
sorted pass over an `O(l)` vector per round, not a separate expansion at each node. -/

/-- One relaxation round: the local `max`-of-arguments rule applied to the whole node vector. -/
def depthStep {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (dv : Fin C.nNodes → ℕ) : Fin C.nNodes → ℕ := fun g =>
  match C.node g with
  | SharedNode.var _ => 0
  | SharedNode.const _ => 0
  | SharedNode.wire w => dv w + 1
  | SharedNode.not w => dv w + 1
  | SharedNode.and l r => max (dv l) (dv r) + 1
  | SharedNode.xor l r => max (dv l) (dv r) + 1

/-- The relaxation is the iterate of `depthStep` from the all-zero vector. -/
theorem depthRelax_eq_iterate {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    depthRelax C k = (depthStep C)^[k] (fun _ => 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      funext g
      show depthRelax C (k + 1) g = depthStep C (depthRelax C k) g
      rw [depthRelax, depthStep]

/-- **The relaxation is closed on the live nodes.** A round at a live node reads the previous
round only at live nodes, because every argument of a live node is live (`LiveNode.of_edgeTo`).
So the depth vector only needs to be `liveCount C` wide, not `C.nNodes` wide; for the Spielman
systematic circuit that is the difference between `O(l)` and `Θ(l²)`
(`spielmanSystematicCircuit_nNodes_ge_sq` against
`exists_spielmanSystematicCircuit_liveCount_le`), the same reason the request uses
`circuitLiveProgram` rather than `circuitLayeredProgram`. -/
theorem depthStep_congr_of_live {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {dv dv' : Fin C.nNodes → ℕ}
    (h : ∀ u, LiveNode C u → dv u = dv' u) {g : Fin C.nNodes} (hg : LiveNode C g) :
    depthStep C dv g = depthStep C dv' g := by
  have harg : ∀ u, C.edgeTo u g → dv u = dv' u := fun u hu => h u (LiveNode.of_edgeTo C hu hg)
  cases hn : C.node g with
  | var i => simp [depthStep, hn]
  | const b => simp [depthStep, hn]
  | wire w =>
      have hw : C.edgeTo w g := by
        simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, hn]
      simp [depthStep, hn, harg w hw]
  | not w =>
      have hw : C.edgeTo w g := by
        simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, hn]
      simp [depthStep, hn, harg w hw]
  | and l r =>
      have hl : C.edgeTo l g := by
        simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, hn]
      have hr : C.edgeTo r g := by
        simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, hn]
      simp [depthStep, hn, harg l hl, harg r hr]
  | xor l r =>
      have hl : C.edgeTo l g := by
        simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, hn]
      have hr : C.edgeTo r g := by
        simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, hn]
      simp [depthStep, hn, harg l hl, harg r hr]

/-- The same closure for the liveness scatter: a marked live node only ever scatters live
addresses, so `sweepRound` never leaves the live set. -/
theorem live_of_mem_nodeArgList {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {u v : Fin C.nNodes}
    (hu : u ∈ nodeArgList C v) (hv : LiveNode C v) : LiveNode C u :=
  LiveNode.of_edgeTo C ((mem_nodeArgList C u v).mp hu) hv

/-- **The marked list never exceeds the live count.** Together with
`length_flatMap_nodeArgList_le`, each round sorts at most `3 * liveCount C` records. -/
theorem length_sweepList_le {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) (k : ℕ) :
    (sweepList C k).length ≤ liveCount C := by
  rw [sweepList, Finset.length_sort]
  exact Finset.card_le_card (liveSweep_subset_liveFinset C k)

/-- For `d ≥ circuitDepth C`, the address `livePos C g` used by `sweepGate` is the index of `g` in
the sweep list `sweepList C d`, so it can be read off while walking that list. -/
theorem livePos_eq_idxOf_sweepList {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d)
    (g : Fin C.nNodes) : livePos C g = (sweepList C d).idxOf g := by
  rw [livePos, sweepList, ← liveList_eq_sort_liveSweep C hd]

end

end
end PCP.BGHSV05
