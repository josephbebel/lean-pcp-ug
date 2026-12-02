import PCP.BGHSV05.Machine.Transducer.LiveLayering

/-!
# Live-node counts of the circuit combinators

A node of a shared circuit is *live* if some output wire depends on it, and `liveCount C` is the
number of live nodes.  Layering a circuit by its live nodes (`PCP.BGHSV05.circuitLiveProgram`)
gives a layered program with `circuitDepth C * liveCount C + outputs` gates
(`circuitLiveProgram_size`).  This file bounds `liveCount` along the circuit combinators, the same
way `size` and `circuitDepth` are bounded, and concludes that the Spielman systematic encoder has a
linear number of live nodes (`liveCount_spielmanSystematicCircuit_le`), although its raw node
count is quadratic.

## Main results

* `liveCount_parallel_le`, `liveCount_compose_le`: subadditivity;
* `liveCount_castOutputs`: invariance under casting the output width;
* `liveCount_parallelFixedOutput_le`: additivity over the Tanner assembly;
* `liveCount_wireCircuit_le`, `liveCount_constFalseVector_le`, `liveCount_zeroExtendCircuit_le`:
  each alias block costs only its output width;
* `liveCount_recursiveCircuit_le`, `liveCount_spielmanCircuit_le`,
  `liveCount_spielmanSystematicCircuit_le`: linear bounds for the encoders.

The combinator bounds rest on two reachability transport lemmas (`reflTransGen_image`,
`composeLive_left`): liveness is a reachability property, so it is transported along
`leftNode`/`rightNode` in the same way as `nodeDepth_parallel_left` and
`nodeDepth_compose_right_le` in `PCP.BGHSV05.Circuit.Depth`.

For `compose`, edges cross from `C`'s output nodes into `D`'s `var` nodes.  `composeLive_left`
tracks the crossing point: a path that starts in `C` and ends in `D` leaves `C` through one of
`C`'s output wires, so its source is live in `C`.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.DinurReingold.CodeAssembly

noncomputable section

/-! ### 1. Reachability transport -/

/-- **Pushing a path forward along an embedding.**  If every edge out of the image of `e` lands
back in the image and comes from an `r`-edge, then every `s`-path out of the image stays in the
image and is the image of an `r`-path. -/
theorem reflTransGen_image {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {e : α → β}
    (hpush : ∀ (u : α) (v : β), s (e u) v → ∃ v', v = e v' ∧ r u v')
    {g : α} {b : β} (h : Relation.ReflTransGen s (e g) b) :
    ∃ b', b = e b' ∧ Relation.ReflTransGen r g b' := by
  induction h with
  | refl => exact ⟨g, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
      obtain ⟨b', rfl, hpath⟩ := ih
      obtain ⟨c', rfl, hrc⟩ := hpush b' _ hbc
      exact ⟨c', rfl, hpath.tail hrc⟩

/-- Liveness pulls back along a node embedding with no outgoing cross edges. -/
theorem liveNode_of_embed {inputs outputs inputs' outputs' : ℕ}
    {C : SharedBinaryEncoderCircuit inputs outputs}
    {P : SharedBinaryEncoderCircuit inputs' outputs'}
    {e : Fin C.nNodes → Fin P.nNodes}
    (hpush : ∀ (u : Fin C.nNodes) (v : Fin P.nNodes), P.edgeTo (e u) v →
      ∃ v', v = e v' ∧ C.edgeTo u v')
    (hout : ∀ (b : Fin C.nNodes) (j : Fin outputs'), P.outputs j = e b → LiveNode C b)
    {u : Fin C.nNodes} (h : LiveNode P (e u)) : LiveNode C u := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨b, hb, hpath⟩ := reflTransGen_image hpush hj
  obtain ⟨j', hj'⟩ := hout b j hb
  exact ⟨j', hpath.trans hj'⟩

/-- A cover of the live set bounds `liveCount`. -/
theorem liveCount_le_of_subset {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) {s : Finset (Fin C.nNodes)}
    (h : liveFinset C ⊆ s) : liveCount C ≤ s.card :=
  Finset.card_le_card h

/-- `liveCount` never exceeds the raw node count. -/
theorem liveCount_le_nNodes {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) : liveCount C ≤ C.nNodes := by
  have h : liveCount C ≤ (Finset.univ : Finset (Fin C.nNodes)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa using h

/-! ### 2. `castOutputs` -/

@[simp] theorem liveCount_castOutputs {inputs outputs outputs' : ℕ} (h : outputs = outputs')
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    liveCount (castOutputs h C) = liveCount C := by
  cases h
  rfl

/-! ### 3. `parallel` -/

theorem parallel_push_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (u : Fin C.nNodes) (v : Fin (parallel C D).nNodes)
    (h : (parallel C D).edgeTo (leftNode (right := D.nNodes) u) v) :
    ∃ v', v = leftNode (right := D.nNodes) v' ∧ C.edgeTo u v' := by
  induction v using Fin.addCases with
  | left v => exact ⟨v, rfl, (parallelEdgeTo_left_left C D u v).mp h⟩
  | right v => exact absurd h (parallelEdgeTo_cross C D u v).1

theorem parallel_push_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (u : Fin D.nNodes) (v : Fin (parallel C D).nNodes)
    (h : (parallel C D).edgeTo (rightNode (left := C.nNodes) u) v) :
    ∃ v', v = rightNode (left := C.nNodes) v' ∧ D.edgeTo u v' := by
  induction v using Fin.addCases with
  | left v => exact absurd h (parallelEdgeTo_cross C D v u).2
  | right v => exact ⟨v, rfl, (parallelEdgeTo_right_right C D u v).mp h⟩

@[simp] theorem parallel_outputs_castAdd {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (i : Fin outputs₁) :
    (parallel C D).outputs (Fin.castAdd outputs₂ i) =
      leftNode (right := D.nNodes) (C.outputs i) := by
  exact Fin.append_left (fun i => leftNode (right := D.nNodes) (C.outputs i))
    (fun j => rightNode (left := C.nNodes) (D.outputs j)) i

@[simp] theorem parallel_outputs_natAdd {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (i : Fin outputs₂) :
    (parallel C D).outputs (Fin.natAdd outputs₁ i) =
      rightNode (left := C.nNodes) (D.outputs i) := by
  exact Fin.append_right (fun i => leftNode (right := D.nNodes) (C.outputs i))
    (fun j => rightNode (left := C.nNodes) (D.outputs j)) i

theorem liveNode_parallel_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) {u : Fin C.nNodes}
    (h : LiveNode (parallel C D) (leftNode (right := D.nNodes) u)) : LiveNode C u := by
  refine liveNode_of_embed (parallel_push_left C D) ?_ h
  intro b j hb
  induction j using Fin.addCases with
  | left i =>
      rw [parallel_outputs_castAdd] at hb
      exact (leftNode_injective hb) ▸ LiveNode.outputs C i
  | right i =>
      rw [parallel_outputs_natAdd] at hb
      exact absurd hb (leftNode_ne_rightNode b (D.outputs i)).symm

theorem liveNode_parallel_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) {u : Fin D.nNodes}
    (h : LiveNode (parallel C D) (rightNode (left := C.nNodes) u)) : LiveNode D u := by
  refine liveNode_of_embed (parallel_push_right C D) ?_ h
  intro b j hb
  induction j using Fin.addCases with
  | left i =>
      rw [parallel_outputs_castAdd] at hb
      exact absurd hb (leftNode_ne_rightNode (C.outputs i) b)
  | right i =>
      rw [parallel_outputs_natAdd] at hb
      exact (rightNode_injective hb) ▸ LiveNode.outputs D i

/-- `liveCount` is subadditive over `parallel`. -/
theorem liveCount_parallel_le {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    liveCount (parallel C D) ≤ liveCount C + liveCount D := by
  classical
  have hsub : liveFinset (parallel C D) ⊆
      (liveFinset C).image (leftNode (right := D.nNodes)) ∪
        (liveFinset D).image (rightNode (left := C.nNodes)) := by
    intro g hg
    rw [mem_liveFinset] at hg
    induction g using Fin.addCases with
    | left u =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u, (mem_liveFinset C u).mpr (liveNode_parallel_left C D hg), rfl⟩)
    | right u =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨u, (mem_liveFinset D u).mpr (liveNode_parallel_right C D hg), rfl⟩)
  calc liveCount (parallel C D) ≤ _ := liveCount_le_of_subset _ hsub
    _ ≤ ((liveFinset C).image (leftNode (right := D.nNodes))).card +
          ((liveFinset D).image (rightNode (left := C.nNodes))).card :=
        Finset.card_union_le _ _
    _ ≤ liveCount C + liveCount D :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-! ### 4. `compose`

Unlike `parallel`, the composed circuit has cross edges: a `var` node of `D` becomes a `wire`
alias for the corresponding output node of `C`.  `composeLive_left` tracks that crossing. -/

@[simp] theorem compose_outputs {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (j : Fin outputs) :
    (compose C D).outputs j = rightNode (left := C.nNodes) (D.outputs j) := rfl

/-- The only edges from `C` into `D` leave through an output wire of `C`. -/
theorem compose_edge_left_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (w : Fin C.nNodes) (v : Fin D.nNodes)
    (h : (compose C D).edgeTo (leftNode (right := D.nNodes) w)
      (rightNode (left := C.nNodes) v)) :
    ∃ k, w = C.outputs k := by
  have h' : SharedNode.edgeTo (composeNode C D) (leftNode (right := D.nNodes) w)
      (rightNode (left := C.nNodes) v) := h
  simp only [SharedNode.edgeTo] at h'
  rw [composeNode_right] at h'
  cases hv : D.node v with
  | var k =>
      refine ⟨k, leftNode_injective (right := D.nNodes) ?_⟩
      simpa [composeRightNode, hv] using h'
  | const b => simp [composeRightNode, hv] at h'
  | wire w' => simp [composeRightNode, hv, leftNode_ne_rightNode] at h'
  | not w' => simp [composeRightNode, hv, leftNode_ne_rightNode] at h'
  | and l r => simp [composeRightNode, hv, leftNode_ne_rightNode] at h'
  | xor l r => simp [composeRightNode, hv, leftNode_ne_rightNode] at h'

theorem compose_push_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (u : Fin D.nNodes) (v : Fin (compose C D).nNodes)
    (h : (compose C D).edgeTo (rightNode (left := C.nNodes) u) v) :
    ∃ v', v = rightNode (left := C.nNodes) v' ∧ D.edgeTo u v' := by
  induction v using Fin.addCases with
  | left v => exact absurd h (composeEdgeTo_right_left C D u v)
  | right v => exact ⟨v, rfl, (composeEdgeTo_right_right C D u v).mp h⟩

theorem liveNode_compose_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) {u : Fin D.nNodes}
    (h : LiveNode (compose C D) (rightNode (left := C.nNodes) u)) : LiveNode D u := by
  refine liveNode_of_embed (compose_push_right C D) ?_ h
  intro b j hb
  rw [compose_outputs] at hb
  exact (rightNode_injective hb) ▸ LiveNode.outputs D j

/-- A path out of `C` either stays in `C` or has already passed an output wire of `C`. -/
theorem composeLive_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (u : Fin C.nNodes) {b : Fin (compose C D).nNodes}
    (h : Relation.ReflTransGen (compose C D).edgeTo (leftNode (right := D.nNodes) u) b) :
    (∃ w, b = leftNode (right := D.nNodes) w ∧ Relation.ReflTransGen C.edgeTo u w) ∨
      LiveNode C u := by
  induction h with
  | refl => exact Or.inl ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
      rcases ih with ⟨w, rfl, hpath⟩ | hlive
      · rename_i c _
        induction c using Fin.addCases with
        | left c =>
            exact Or.inl ⟨c, rfl, hpath.tail ((composeEdgeTo_left_left C D w c).mp hbc)⟩
        | right c =>
            obtain ⟨k, rfl⟩ := compose_edge_left_right C D w c hbc
            exact Or.inr ⟨k, hpath⟩
      · exact Or.inr hlive

theorem liveNode_compose_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) {u : Fin C.nNodes}
    (h : LiveNode (compose C D) (leftNode (right := D.nNodes) u)) : LiveNode C u := by
  obtain ⟨j, hj⟩ := h
  rcases composeLive_left C D u hj with ⟨w, hw, _⟩ | hlive
  · rw [compose_outputs] at hw
    exact absurd hw (rightNode_ne_leftNode (D.outputs j) w)
  · exact hlive

/-- `liveCount` is subadditive over `compose`. -/
theorem liveCount_compose_le {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    liveCount (compose C D) ≤ liveCount C + liveCount D := by
  classical
  have hsub : liveFinset (compose C D) ⊆
      (liveFinset C).image (leftNode (right := D.nNodes)) ∪
        (liveFinset D).image (rightNode (left := C.nNodes)) := by
    intro g hg
    rw [mem_liveFinset] at hg
    induction g using Fin.addCases with
    | left u =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u, (mem_liveFinset C u).mpr (liveNode_compose_left C D hg), rfl⟩)
    | right u =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨u, (mem_liveFinset D u).mpr (liveNode_compose_right C D hg), rfl⟩)
  calc liveCount (compose C D) ≤ _ := liveCount_le_of_subset _ hsub
    _ ≤ ((liveFinset C).image (leftNode (right := D.nNodes))).card +
          ((liveFinset D).image (rightNode (left := C.nNodes))).card :=
        Finset.card_union_le _ _
    _ ≤ liveCount C + liveCount D :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le


/-! ### 5. The alias blocks

These circuits have many more nodes than live nodes: `wireCircuit` allocates one node per input,
as does `constFalseSharedCircuit`, and both expose only their own output width. -/

/-- A circuit with no internal edges has at most one live node per output wire. -/
theorem liveCount_le_outputs_of_no_edges {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (hno : ∀ u v : Fin C.nNodes, ¬ C.edgeTo u v) :
    liveCount C ≤ outputs := by
  have hsub : liveFinset C ⊆ Finset.image C.outputs Finset.univ := by
    intro g hg
    obtain ⟨j, hj⟩ := (mem_liveFinset C g).mp hg
    have hgj : g = C.outputs j := by
      cases hj with
      | refl => rfl
      | tail _ hstep => exact absurd hstep (hno _ _)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hgj.symm⟩
  calc liveCount C ≤ (Finset.image C.outputs Finset.univ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin outputs)).card := Finset.card_image_le
    _ = outputs := by simp

/-- `wireCircuit f` has `inputs` nodes but at most `outputs` live ones.  For
`wireCircuit (G.neighborhood v)` that is `degree` instead of `message`, which removes the factor
`N` in `spielmanSystematicCircuit_nNodes_ge_sq`. -/
theorem liveCount_wireCircuit_le {inputs outputs : ℕ} (f : Fin outputs → Fin inputs) :
    liveCount (wireCircuit f) ≤ outputs := by
  refine liveCount_le_outputs_of_no_edges _ ?_
  intro u v h
  simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, wireCircuit] at h

/-- `constFalseSharedCircuit inputs` allocates `inputs + 1` nodes to emit a single constant; only
the constant node is live. -/
theorem liveCount_constFalseSharedCircuit_le (inputs : ℕ) :
    liveCount (constFalseSharedCircuit inputs) ≤ 1 := by
  refine liveCount_le_outputs_of_no_edges _ ?_
  intro u v h
  have h' : SharedNode.edgeTo
      (Fin.lastCases (SharedNode.const false) (fun i => SharedNode.var i)) u v := h
  induction v using Fin.lastCases with
  | last => simp [SharedNode.edgeTo] at h'
  | cast i => simp [SharedNode.edgeTo] at h'

/-- The constant block has at most `outputs` live nodes, rather than `inputs * outputs` nodes. -/
theorem liveCount_constFalseVector_le (inputs outputs : ℕ) :
    liveCount (constFalseVector inputs outputs) ≤ outputs := by
  induction outputs with
  | zero =>
      simpa [constFalseVector] using liveCount_wireCircuit_le (fun i : Fin 0 => Fin.elim0 i)
  | succ n ih =>
      have hp := liveCount_parallel_le (constFalseVector inputs n)
        (constFalseSharedCircuit inputs)
      have hlast := liveCount_constFalseSharedCircuit_le inputs
      have hunfold : liveCount (constFalseVector inputs (n + 1)) =
          liveCount (parallel (constFalseVector inputs n) (constFalseSharedCircuit inputs)) := rfl
      omega

theorem liveCount_zeroExtendCircuit_le {inputs outputs : ℕ} (h : inputs ≤ outputs) :
    liveCount (zeroExtendCircuit h) ≤ outputs := by
  have hp := liveCount_parallel_le (wireCircuit (fun i : Fin inputs => i))
    (constFalseVector inputs (outputs - inputs))
  have hw := liveCount_wireCircuit_le (fun i : Fin inputs => i)
  have hc := liveCount_constFalseVector_le inputs (outputs - inputs)
  have hunfold : liveCount (zeroExtendCircuit h) =
      liveCount (parallel (wireCircuit (fun i : Fin inputs => i))
        (constFalseVector inputs (outputs - inputs))) := by
    rw [zeroExtendCircuit, liveCount_castOutputs]
  omega

/-! ### 6. The Tanner assembly

`parallelFixedOutput` is a right-nested tree of `parallel`s, so `liveCount` is subadditive over it:
a uniform per-vertex bound multiplies up.  This is the step where the `degree` bound of
`liveCount_wireCircuit_le` replaces the `message` bound of `tannerCheckCircuit_nNodes_ge`. -/

theorem liveCount_parallelFixedOutput_le
    {inputs checkLength right : ℕ}
    (C : Fin right → SharedBinaryEncoderCircuit inputs checkLength)
    (B : ℕ) (hC : ∀ v, liveCount (C v) ≤ B) :
    liveCount (parallelFixedOutput C) ≤ right * B := by
  induction right with
  | zero =>
      simpa [parallelFixedOutput] using liveCount_wireCircuit_le (fun i : Fin 0 => Fin.elim0 i)
  | succ right ih =>
      have htail := ih (fun v => C v.castSucc) (fun v => hC v.castSucc)
      have hlast := hC (Fin.last right)
      have hp := liveCount_parallel_le (parallelFixedOutput (fun v => C v.castSucc))
        (C (Fin.last right))
      have hunfold : liveCount (parallelFixedOutput C) =
          liveCount (parallel (parallelFixedOutput (fun v => C v.castSucc))
            (C (Fin.last right))) := by
        rw [parallelFixedOutput, liveCount_castOutputs]
      have hsucc : (right + 1) * B = right * B + B := by ring
      omega

/-- One Tanner vertex has at most `degree + liveCount C` live nodes, where
`tannerNeighborhoodCircuit_nNodes` gives `message + C.nNodes` nodes. -/
theorem liveCount_tannerNeighborhoodCircuit_le
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) (v : Fin right) :
    liveCount (tannerNeighborhoodCircuit G C v) ≤ degree + liveCount C := by
  have h := liveCount_compose_le (wireCircuit (G.neighborhood v)) C
  have hw := liveCount_wireCircuit_le (G.neighborhood v)
  have hunfold : liveCount (tannerNeighborhoodCircuit G C v) =
      liveCount (compose (wireCircuit (G.neighborhood v)) C) := rfl
  omega

theorem liveCount_tannerCheckCircuit_le
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    liveCount (tannerCheckCircuit G C) ≤ right * (degree + liveCount C) :=
  liveCount_parallelFixedOutput_le (tannerNeighborhoodCircuit G C) _
    (fun v => liveCount_tannerNeighborhoodCircuit_le G C v)

theorem liveCount_expanderTannerCheckCircuit_le
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) (C : SharedBinaryEncoderCircuit D k) :
    liveCount (expanderTannerCheckCircuit X hE C) ≤ n * (D + liveCount C) :=
  liveCount_tannerCheckCircuit_le (expanderOrderedTannerGraph X hE) C

/-- The live-node bound for the padded Tanner check circuit over an arbitrary
`OrderedTannerGraph`: at most `M' + n * (D + liveCount C) + K` live nodes. -/
theorem liveCount_paddedGraphTannerCheckCircuit_le
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    liveCount (paddedGraphTannerCheckCircuit G hIn hOut C) ≤
      M' + n * (D + liveCount C) + K := by
  have hzero := liveCount_zeroExtendCircuit_le hIn
  have htan := liveCount_tannerCheckCircuit_le G C
  have hcomp := liveCount_compose_le (zeroExtendCircuit hIn) (tannerCheckCircuit G C)
  have hconst := liveCount_constFalseVector_le M (K - k * n)
  have hpar := liveCount_parallel_le
    (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
    (constFalseVector M (K - k * n))
  have hunfold : liveCount (paddedGraphTannerCheckCircuit G hIn hOut C) =
      liveCount (parallel
        (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
        (constFalseVector M (K - k * n))) := by
    rw [paddedGraphTannerCheckCircuit, liveCount_castOutputs]
  omega

theorem liveCount_paddedTannerCheckCircuit_le
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    liveCount (paddedTannerCheckCircuit X hE hIn hOut C) ≤
      M' + n * (D + liveCount C) + K := by
  have hzero := liveCount_zeroExtendCircuit_le hIn
  have htan := liveCount_expanderTannerCheckCircuit_le X hE C
  have hcomp := liveCount_compose_le (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C)
  have hconst := liveCount_constFalseVector_le M (K - k * n)
  have hpar := liveCount_parallel_le
    (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
    (constFalseVector M (K - k * n))
  have hunfold : liveCount (paddedTannerCheckCircuit X hE hIn hOut C) =
      liveCount (parallel
        (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
        (constFalseVector M (K - k * n))) := by
    rw [paddedTannerCheckCircuit, liveCount_castOutputs]
  omega

/-! ### 7. The padded layer

`StrongPaddedLayer.check_le` bounds the vertex count `n` by the layer's *output* width `K`, and
`expanderEdgeCard` bounds the padded input width by `strongFiberDegree * n`.  Both are linear in
`K`, so the layer's live-node count is. -/

/-- The per-layer live-node constant: how many live nodes a padded Tanner layer spends per output
bit. -/
def liveLayerConst (F : StrongPaddedLayerSupply) : ℕ :=
  2 * strongFiberDegree + liveCount F.circuit + 1

/-- A padded Tanner layer has `O(K)` live nodes, where `K` is its output width, as against the
`Ω(K²)` nodes of `StrongPaddedLayer_encoderCircuit_nNodes_ge_sq`. -/
theorem liveCount_StrongPaddedLayer_encoderCircuit_le
    {F : StrongPaddedLayerSupply} {M K : ℕ} (L : StrongPaddedLayer F M K) :
    liveCount L.encoderCircuit ≤ liveLayerConst F * K := by
  have hbound := liveCount_paddedGraphTannerCheckCircuit_le L.tannerGraph L.message_le
    L.check_le F.circuit
  have hunfold : liveCount L.encoderCircuit =
      liveCount (paddedGraphTannerCheckCircuit L.tannerGraph L.message_le L.check_le
        F.circuit) := rfl
  have hcard : Fintype.card L.graph.E = strongFiberDegree * L.n / 2 :=
    expanderEdgeCard L.graph
  have hn : L.n ≤ K := by
    have hq := F.q_pos
    have := L.check_le
    nlinarith [L.check_le, F.q_pos]
  have hnmul : L.n * (strongFiberDegree + liveCount F.circuit) ≤
      K * (strongFiberDegree + liveCount F.circuit) :=
    Nat.mul_le_mul_right _ hn
  have hE : Fintype.card L.graph.E ≤ strongFiberDegree * K := by
    have : strongFiberDegree * L.n ≤ strongFiberDegree * K := Nat.mul_le_mul_left _ hn
    omega
  have hconst : liveLayerConst F * K =
      strongFiberDegree * K + K * (strongFiberDegree + liveCount F.circuit) + K := by
    simp only [liveLayerConst]
    ring
  omega

/-! ### 8. The recursion

One level of `recursiveStep` glues five alias blocks around the three circuits `A`, `L`, `C`; each
alias block is charged its own output width, so the level's overhead is `O(messageLength)` and the
levels sum geometrically. -/

/-- One recursion level has at most the live nodes of its three circuits plus
`3m' + m + 2·block` live alias nodes.  Compare `recursiveStep_size`, where the alias blocks cost
nothing because they carry no gates. -/
theorem liveCount_recursiveStep_le {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') :
    liveCount (recursiveStep A L C) ≤
      liveCount A + liveCount L + liveCount C + (3 * m' + m + 2 * block) := by
  set lower : SharedBinaryEncoderCircuit (m' + m) block :=
    compose (wireCircuit (Fin.natAdd m' : Fin m → Fin (m' + m))) L with hlower
  set final : SharedBinaryEncoderCircuit (m' + block) m' :=
    compose (wireCircuit (Fin.natAdd m' : Fin block → Fin (m' + block))) C with hfinal
  set xA : SharedBinaryEncoderCircuit m' (m' + m) :=
    parallel (wireCircuit (fun i : Fin m' => i)) A with hxA
  set xLower : SharedBinaryEncoderCircuit (m' + m) (m' + block) :=
    parallel (wireCircuit (Fin.castAdd m : Fin m' → Fin (m' + m))) lower with hxLower
  set keep : SharedBinaryEncoderCircuit (m' + block) ((m' + block) + m') :=
    parallel (wireCircuit (fun i : Fin (m' + block) => i)) final with hkeep
  have hw1 := liveCount_wireCircuit_le (fun i : Fin m' => i)
  have hw2 := liveCount_wireCircuit_le (Fin.natAdd m' : Fin m → Fin (m' + m))
  have hw3 := liveCount_wireCircuit_le (Fin.castAdd m : Fin m' → Fin (m' + m))
  have hw4 := liveCount_wireCircuit_le (Fin.natAdd m' : Fin block → Fin (m' + block))
  have hw5 := liveCount_wireCircuit_le (fun i : Fin (m' + block) => i)
  have hlow := liveCount_compose_le
    (wireCircuit (Fin.natAdd m' : Fin m → Fin (m' + m))) L
  have hfin := liveCount_compose_le
    (wireCircuit (Fin.natAdd m' : Fin block → Fin (m' + block))) C
  have hxAle := liveCount_parallel_le (wireCircuit (fun i : Fin m' => i)) A
  have hxLowerle := liveCount_parallel_le
    (wireCircuit (Fin.castAdd m : Fin m' → Fin (m' + m))) lower
  have hkeeple := liveCount_parallel_le (wireCircuit (fun i : Fin (m' + block) => i)) final
  have hinner := liveCount_compose_le xLower keep
  have houter := liveCount_compose_le xA (compose xLower keep)
  have hunfold : liveCount (recursiveStep A L C) = liveCount (compose xA (compose xLower keep)) :=
    rfl
  rw [hunfold]
  rw [← hlower] at hlow
  rw [← hfinal] at hfin
  rw [← hxA] at hxAle
  rw [← hxLower] at hxLowerle
  rw [← hkeep] at hkeeple
  omega

/-- The recursive encoder's live-node count is linear in its message width; the analogue of
`recursiveCircuit_size_le`. -/
theorem liveCount_recursiveCircuit_le (D : StrongRecursiveData) (k : ℕ) :
    liveCount (recursiveCircuit D.encoderData k) ≤
      liveCount D.base + 3 * (liveLayerConst D.supply * messageLength D.n₀ k) +
        15 * messageLength D.n₀ k := by
  induction k with
  | zero =>
      have hbase : liveCount (recursiveCircuit D.encoderData 0) = liveCount D.base := rfl
      omega
  | succ k ih =>
      have hstep := liveCount_recursiveStep_le (D.encoderData.reductionA k).circuit
        (recursiveCircuit D.encoderData k) (D.encoderData.reductionC k).circuit
      have hA : liveCount (D.encoderData.reductionA k).circuit ≤
          liveLayerConst D.supply * messageLength D.n₀ k :=
        liveCount_StrongPaddedLayer_encoderCircuit_le (D.layerA k)
      have hC : liveCount (D.encoderData.reductionC k).circuit ≤
          liveLayerConst D.supply * messageLength D.n₀ (k + 1) :=
        liveCount_StrongPaddedLayer_encoderCircuit_le (D.layerC k)
      have hunfold : liveCount (recursiveCircuit D.encoderData (k + 1)) =
          liveCount (recursiveStep (D.encoderData.reductionA k).circuit
            (recursiveCircuit D.encoderData k) (D.encoderData.reductionC k).circuit) := by
        rw [recursiveCircuit, liveCount_castOutputs]
      have hm : messageLength D.n₀ (k + 1) = 2 * messageLength D.n₀ k :=
        messageLength_succ D.n₀ k
      have hblock : blockLength D.n₀ k = 4 * messageLength D.n₀ k := by
        rw [blockLength_eq_messageLength_succ_succ, messageLength, messageLength]
        ring
      have hX : liveLayerConst D.supply * messageLength D.n₀ (k + 1) =
          2 * (liveLayerConst D.supply * messageLength D.n₀ k) := by
        rw [hm]; ring
      omega

/-- The Spielman encoder at scale `a ≠ 0` has `O(messageLength)` live nodes. -/
theorem liveCount_spielmanCircuit_le (D : StrongRecursiveData) {a : ℕ} (ha : a ≠ 0) :
    liveCount (spielmanCircuit D a) ≤
      liveCount D.base +
        3 * (liveLayerConst D.supply * messageLength D.n₀ (Nat.log2 a + 1)) +
        16 * messageLength D.n₀ (Nat.log2 a + 1) := by
  have hbounds := spielman_message_bounds D (Nat.pos_of_ne_zero ha)
  have hzero := liveCount_zeroExtendCircuit_le hbounds.1
  have hcomp := liveCount_compose_le (zeroExtendCircuit hbounds.1)
    (recursiveCircuit D.encoderData (Nat.log2 a + 1))
  have hrec := liveCount_recursiveCircuit_le D (Nat.log2 a + 1)
  have hunfold : liveCount (spielmanCircuit D a) =
      liveCount (compose (zeroExtendCircuit hbounds.1)
        (recursiveCircuit D.encoderData (Nat.log2 a + 1))) := by
    simp only [spielmanCircuit, dite_eq_right ha]
    rw [liveCount_castOutputs]
  omega

/-- The Spielman systematic encoder at length `N ≠ 0` has `O(N)` live nodes.  Its raw node count
is `Ω(N²)` (`spielmanSystematicCircuit_nNodes_ge_sq`); every node beyond this bound is dead. -/
theorem liveCount_spielmanSystematicCircuit_le (D : StrongRecursiveData) {N : ℕ} (hN : N ≠ 0) :
    liveCount (spielmanSystematicCircuit D N) ≤
      liveCount D.base + 6 * (liveLayerConst D.supply * (D.n₀ * N)) + 33 * (D.n₀ * N) := by
  have hbounds := spielman_message_bounds D (Nat.pos_of_ne_zero hN)
  have hspiel := liveCount_spielmanCircuit_le D hN
  have hpar := liveCount_parallel_le (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)
  have hw := liveCount_wireCircuit_le (fun i : Fin N => i)
  have hunfold : liveCount (spielmanSystematicCircuit D N) =
      liveCount (parallel (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)) := rfl
  have hmul : liveLayerConst D.supply * messageLength D.n₀ (Nat.log2 N + 1) ≤
      2 * (liveLayerConst D.supply * (D.n₀ * N)) := by
    have h := Nat.mul_le_mul_left (liveLayerConst D.supply) hbounds.2
    calc liveLayerConst D.supply * messageLength D.n₀ (Nat.log2 N + 1)
        ≤ liveLayerConst D.supply * (2 * D.n₀ * N) := h
      _ = 2 * (liveLayerConst D.supply * (D.n₀ * N)) := by ring
  have hlin : messageLength D.n₀ (Nat.log2 N + 1) ≤ 2 * (D.n₀ * N) := by
    calc messageLength D.n₀ (Nat.log2 N + 1) ≤ 2 * D.n₀ * N := hbounds.2
      _ = 2 * (D.n₀ * N) := by ring
  have hN₀ : N ≤ D.n₀ * N := Nat.le_mul_of_pos_left N D.n₀_pos
  omega

end

end
end PCP.BGHSV05
