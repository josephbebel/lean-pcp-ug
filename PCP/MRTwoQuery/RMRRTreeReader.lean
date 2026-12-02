import PCP.MRTwoQuery.LDRC
import PCP.MRTwoQuery.TreePath

/-!
# Tree-reader data for Reed–Muller right-readers (Definition 7.5)

In Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error", Definition 7.5 describes a
Reed–Muller right-reader (RM-RR) by a satisfiability tree `T_a` at each left vertex `a`, ancestor
points `P_{a,ξ}(h)` along its paths, evaluation points at each right vertex, and laws relating the
graph's satisfaction predicate `sat` and projection `proj` to these. The records
`RMRRConstructionAlgorithm` and `RMRPRConstructionAlgorithm` of `PCP.MRTwoQuery.LDRC` contain the
graphs and evaluators only; this file adds the tree structure, which Sections 16 and 18 use. It is
part of what it means, in the paper, for a construction algorithm to output RM-RRs.

## Main definitions

* `RMRRTreeReaderData`: the Definition 7.5 tree data of an RM-RR construction algorithm, with its
  satisfaction (7.5(1)), labeling (7.5(2)), projection (7.5(3)) and tuple-evaluation (7.5(4))
  laws.
* `RMRRTreeReaderGraphLabelEvalLaw`, `RMRRTreeReaderLeafProjSurjective`,
  `RMRRTreeReaderOmegaToLeafSurj`, `RMRRTreeReaderPathInterpolation`: further properties of a tree
  reader; `RMRRTreeReaderReconstructLaw_of_interpolation` derives the reconstruction law
  `RMRRTreeReaderReconstructLaw` of Proposition 18.4 from them.
* `RegularTreeShape.extendOneLevelInOmega`: a tree extended by one final branched level, the shape
  of the composed tree in Lemma 16.1.
* `swapTreeShape`, `swapLeafEvalOf`, `swapSat_iff_allLeavesAgree_value`: the depth-1 tree of the
  graph obtained by switching sides (Section 14) and its satisfaction law.
* `RMRPRTreeReaderData`: the depth-1 tree data of a Reed–Muller right+point-reader (RM-RPR), as
  induced by Definition 7.6(1).
* `Lemma161CompositionGeometry`, `Lemma161CompositionInput`, `Lemma161CompositionOutput`: the
  input and output of the composition Lemma 8.8 / Lemma 16.1.
* `lemma161TrivialCompositionInput`: an input built from one-vertex readers, showing that
  `Lemma161CompositionInput` is inhabited.
-/

namespace PCP.MRTwoQuery
section

/--
The tree data of Definition 7.5 for an RM-RR construction algorithm `outer`. For each output
instance (indexed by `tuple`) it gives the satisfiability tree `T_a` of each left vertex, of
constant depth, the ancestor points `P_{a,ξ}`, the target-domain query points of each right
vertex, and the identification of the target and source value types used by tuple evaluation,
together with the laws of Definition 7.5 relating these to the graph's `sat`, `proj` and right
evaluator.
-/
structure RMRRTreeReaderData (outer : RMRRConstructionAlgorithm) where
  /-- The reader label set `Ω`, the same for every instance. -/
  Omega : Type
  /-- `Omega` is finite. -/
  omegaFintype : Fintype Omega
  /-- `Omega` has decidable equality. -/
  omegaDecEq : DecidableEq Omega
  /-- The reader label set has at most `degLeft` labels. -/
  omega_card_le_degLeft : @Fintype.card Omega omegaFintype ≤ outer.params.degLeft
  /-- The outer graph label type identified with the reader leaf set `Ω_out`. -/
  readerOmega :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.Omega → Omega
  /-- The reader-label map is an identification of graph labels with reader leaves. -/
  readerOmega_injective :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point),
      Function.Injective (readerOmega tuple)
  /-- The `degleft` outgoing edges of each left vertex, used to index composed
  labels by the outer-neighbor slot. -/
  outEdges :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (a : (outer.instanceOf tuple).evalGraph.graph.A) →
      Fin outer.params.degLeft ≃
        {e : (outer.instanceOf tuple).evalGraph.graph.Edge //
          (outer.instanceOf tuple).evalGraph.graph.left e = a}
  /-- The common number of outgoing edges of a fixed left vertex carrying a
  fixed reader label. -/
  outLabelMultiplicity : ℕ
  /-- **Def 7.5(2) Labeling**: for fixed `a`, every reader label is carried by
  the same number of outgoing edges. -/
  outLabelFiber_card :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (xi : Omega),
      Fintype.card
        {e_out : {e_out : (outer.instanceOf tuple).evalGraph.graph.Edge //
            (outer.instanceOf tuple).evalGraph.graph.left e_out = a} //
          readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out.1) = xi}
        = outLabelMultiplicity
  /-- **Def 7.5(2) Labeling, positivity.** The label multiplicity is positive: at every left
  vertex, every reader label is carried by at least one outgoing edge. -/
  outLabelMultiplicity_pos : 0 < outLabelMultiplicity
  /-- The per-left-vertex satisfiability tree `T_a`. -/
  treeShape :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.A → RegularTreeShape
  /-- The reader leaf-set element identified with a concrete leaf of `T_a`. -/
  omegaToLeaf :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (a : (outer.instanceOf tuple).evalGraph.graph.A) → Omega → (treeShape tuple a).Leaf
  /-- **Def 7.5(1) Labeling, injectivity.** Distinct reader labels give distinct leaves of
  `T_a` (in the paper the leaves of `T_a` are the labels `Ω`). Lemma 16.1 uses this to recover the
  outer label from a leaf of the composed tree. -/
  omegaToLeaf_injective :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A),
      Function.Injective (omegaToLeaf tuple a)
  /-- Every satisfiability tree has the constant outer depth. -/
  treeShape_depth_eq :
    ∀ tuple a, (treeShape tuple a).depth = outer.params.depth
  /-- The ancestor point-specification `P_{a,xi}(h)`. -/
  pointSpec :
    ∀ tuple a, (treeShape tuple a).Leaf → Fin outer.params.depth → outer.targetDomain.Point
  /-- The target and source value types are the same field in the paper. They are separate
  `FunctionDomain.Value` types here, so the reader records the identification used by tuple
  evaluation. -/
  valueEquiv : outer.targetDomain.Value ≃ outer.sourceDomain.Value
  /-- The `k` target-domain vertex-query points `p_1,…,p_k ∈ F^w` of each outer
  right vertex (Def. 7.5(4)). -/
  targetEvalPoints :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B → Fin outer.tupleArity →
        outer.targetDomain.Point
  /-- **Def 7.5(4) Tuple Evaluation**: the right evaluator reads a decoded
  target-domain message by evaluating it at the target-domain vertex-query
  points and transporting the value through `valueEquiv`. -/
  eval_targetEvalPoints :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (b : (outer.instanceOf tuple).evalGraph.graph.B)
      (σ : outer.targetDomain.Decoded)
      (j : Fin outer.tupleArity),
      (outer.instanceOf tuple).evalGraph.eval b σ j =
        valueEquiv (σ.1 (targetEvalPoints tuple b j))
  /-- **Def 7.5(1) codeword-evaluation geometry**: each decoded `sigma`
  determines, per leaf and depth, the field value at the corresponding
  satisfiability-tree point. -/
  leafEvalOf :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (a : (outer.instanceOf tuple).evalGraph.graph.A) →
      (outer.instanceOf tuple).SigmaA.Decoded →
      (treeShape tuple a).Leaf → Fin (treeShape tuple a).depth →
      outer.targetDomain.Value
  /-- **Def 7.5(1) Satisfaction**: the abstract `sat` predicate is exactly
  tree-consistency of `leafEvalOf`. -/
  sat_treeSat_iff :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (σ : (outer.instanceOf tuple).SigmaA.Decoded),
      (outer.instanceOf tuple).evalGraph.graph.sat a σ ↔
        TreeConsistent (treeShape tuple a) (leafEvalOf tuple a σ)
  /-- **Def 7.5(3) leaf projection**: the decoded outer message assigned to a
  reader label. -/
  leafProj :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (a : (outer.instanceOf tuple).evalGraph.graph.A) →
      (outer.instanceOf tuple).SigmaA.Decoded →
      (outer.instanceOf tuple).evalGraph.graph.Omega → outer.targetDomain.Decoded
  /-- **Def 7.5(3) Projection**: the abstract graph projection agrees with the
  reader's leaf projection. -/
  proj_eq_leaf :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (σ : (outer.instanceOf tuple).SigmaA.Decoded)
      (ξ : (outer.instanceOf tuple).evalGraph.graph.Omega),
      (outer.instanceOf tuple).evalGraph.graph.proj a σ ξ = leafProj tuple a σ ξ

attribute [instance] RMRRTreeReaderData.omegaFintype RMRRTreeReaderData.omegaDecEq

/--
The reader label set has at most `degLeft` elements.

For each label `ξ`, Def. 7.5(2) gives a nonempty outgoing-edge fiber over `ξ`.
Choosing one edge from every such fiber and transporting it through the
`outEdges : Fin degLeft ≃ outgoingEdges` enumeration gives an injection
`Ω_out ↪ Fin degLeft`.
-/
theorem RMRRTreeReaderData.card_omega_le_degLeft
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A) :
    Fintype.card data.Omega ≤ outer.params.degLeft := by
  classical
  let outgoing :=
    {e : (outer.instanceOf tuple).evalGraph.graph.Edge //
      (outer.instanceOf tuple).evalGraph.graph.left e = a}
  have hnonempty :
      ∀ xi : data.Omega,
        Nonempty
          {e_out : outgoing //
            data.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out.1) =
              xi} := by
    intro xi
    have hcard := data.outLabelFiber_card tuple a xi
    have hpos :
        0 <
          Fintype.card
            {e_out : outgoing //
              data.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out.1) =
                xi} := by
      rw [hcard]
      exact data.outLabelMultiplicity_pos
    exact Fintype.card_pos_iff.mp hpos
  let pick :
      (xi : data.Omega) →
        {e_out : outgoing //
          data.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out.1) =
            xi} := fun xi => Classical.choice (hnonempty xi)
  let slot : data.Omega → Fin outer.params.degLeft :=
    fun xi => (data.outEdges tuple a).symm (pick xi).1
  have hslot : Function.Injective slot := by
    intro xi eta h
    have hedge : (pick xi).1 = (pick eta).1 := by
      have hcongr := congrArg (fun i => (data.outEdges tuple a) i) h
      simpa [slot] using hcongr
    have hlabel := congrArg
      (fun e : outgoing =>
        data.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e.1)) hedge
    exact (pick xi).2.symm.trans (hlabel.trans (pick eta).2)
  simpa using Fintype.card_le_of_injective slot hslot

/--
The codeword-evaluation law of Definition 7.5 for graph labels: for every graph label `ξ`,
evaluating the projection `proj a σ ξ` at the ancestor point of the reader leaf
`omegaToLeaf (readerOmega ξ)` at depth `h` gives the entry of `leafEvalOf a σ` at that leaf and
depth. Section 18 uses it to transfer satisfaction to the Reed–Muller/Hadamard composition.
-/
def RMRRTreeReaderGraphLabelEvalLaw
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer) : Prop :=
  ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (outer.instanceOf tuple).SigmaA.Decoded)
    (ξ : (outer.instanceOf tuple).evalGraph.graph.Omega)
    (h : Fin outer.params.depth),
    ((outer.instanceOf tuple).evalGraph.graph.proj a σ ξ).1
        (data.pointSpec tuple a
          (data.omegaToLeaf tuple a (data.readerOmega tuple ξ)) h) =
      data.leafEvalOf tuple a σ
        (data.omegaToLeaf tuple a (data.readerOmega tuple ξ))
        ⟨h.1, by
          rw [data.treeShape_depth_eq tuple a]
          exact h.2⟩

/--
The reconstruction law (soundness direction, Definition 7.5(5)): for every node-value table
`na : T_a.Node → 𝔽` at a left vertex `a` there is a decoded assignment `σ` whose
codeword-evaluation table reads `na` along every ancestor path,
`leafEvalOf a σ ξ h = na (nodeAt ξ h)`. It is the converse of the forward `leafEvalOf` geometry,
and the input of the σ-reconstruction of Sections 17 and 18.4 (`ReconstructSatDatum`).
`RMRRTreeReaderReconstructLaw_of_interpolation` derives it from per-path interpolation.
-/
def RMRRTreeReaderReconstructLaw
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer) : Prop :=
  ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (na : (data.treeShape tuple a).Node → outer.targetDomain.Value),
    ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
      ∀ (ξ : (data.treeShape tuple a).Leaf) (h : Fin (data.treeShape tuple a).depth),
        data.leafEvalOf tuple a σ ξ h =
          na ((data.treeShape tuple a).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)

/--
Function-space surjectivity of the leaf projection (Definition 7.5(3)). The alphabet `Σ_A` of a
left vertex is the function space `Ω → 𝒟_dec`, so every assignment `g : Ω → 𝒟_dec` of decoded
target messages to labels is the leaf projection of some decoded `σ`: `leafProj a σ ξ = g ξ`.
With `proj_eq_leaf` this gives `proj a σ ξ = g ξ`. This is the projection half of the
σ-reconstruction of Proposition 18.4. -/
def RMRRTreeReaderLeafProjSurjective
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer) : Prop :=
  ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (g : (outer.instanceOf tuple).evalGraph.graph.Omega → outer.targetDomain.Decoded),
    ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
      ∀ ξ : (outer.instanceOf tuple).evalGraph.graph.Omega,
        data.leafProj tuple a σ ξ = g ξ

/--
Leaf-set surjectivity (Definition 7.5(1)): every leaf of `T_a` is `omegaToLeaf (readerOmega ω)`
for some graph label `ω`, so the leaves of `T_a` are exactly the labels. This reduces a
`TreeConsistent` statement, which quantifies over all leaves, to the leaves covered by
`RMRRTreeReaderGraphLabelEvalLaw`. -/
def RMRRTreeReaderOmegaToLeafSurj
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer) : Prop :=
  ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A),
    Function.Surjective
      (fun ω : (outer.instanceOf tuple).evalGraph.graph.Omega =>
        data.omegaToLeaf tuple a (data.readerOmega tuple ω))

/--
**Per-path interpolation** (Definition 7.5(5); Proposition 18.4: "such exists since
`depth_out ≤ d₁'`"). For every node-value table `na` and every reader label `ξ` there is a single
decoded target message `f : 𝒟_dec` taking the values of `na` at the ancestor points along the
root-to-leaf path of `ξ`: `f.1 (pointSpec a (omegaToLeaf (readerOmega ξ)) h) = na (nodeAt … h)`
for every depth `h`.

For a Reed–Muller target domain this is Lagrange interpolation: along each path the `depth`
ancestor points are distinct and `depth_out ≤ d₁'`, so a codeword of degree at most `d₁'` through
the prescribed values exists. It does not follow from the fields of `RMRRTreeReaderData`. -/
def RMRRTreeReaderPathInterpolation
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer) : Prop :=
  ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (na : (data.treeShape tuple a).Node → outer.targetDomain.Value)
    (ξ : (outer.instanceOf tuple).evalGraph.graph.Omega),
    ∃ f : outer.targetDomain.Decoded,
      ∀ h : Fin outer.params.depth,
        f.1 (data.pointSpec tuple a
            (data.omegaToLeaf tuple a (data.readerOmega tuple ξ)) h) =
          na ((data.treeShape tuple a).nodeAt
            (data.omegaToLeaf tuple a (data.readerOmega tuple ξ))
            ⟨h.1, by rw [data.treeShape_depth_eq tuple a]; exact Nat.lt_succ_of_lt h.2⟩)

/-- **Reconstruction from per-path interpolation** (Proposition 18.4). The reconstruction law
`RMRRTreeReaderReconstructLaw` follows from four reader properties:

* `hInterp : RMRRTreeReaderPathInterpolation` gives, for each label `ξ`, a decoded message `f_ξ`
  through the values of `na` along the path of `ξ`;
* `hSurj : RMRRTreeReaderLeafProjSurjective` realizes the family `ξ ↦ f_ξ` by a single decoded
  `σ`, with `leafProj a σ ξ = f_ξ`;
* `hLaw : RMRRTreeReaderGraphLabelEvalLaw` identifies `leafEvalOf σ (omegaToLeaf (readerOmega ξ)) h`
  with `(proj a σ ξ).1 (pointSpec …)`, so the table of `σ` reads `na` at the image leaves;
* `hOmega : RMRRTreeReaderOmegaToLeafSurj` says every leaf is an image leaf.

This is the paper's per-leaf assignment `σ_{a,j,ι}`: one decoded message per leaf, interpolating
the node values along its path. -/
theorem RMRRTreeReaderReconstructLaw_of_interpolation
    (outer : RMRRConstructionAlgorithm) (data : RMRRTreeReaderData outer)
    (hLaw : RMRRTreeReaderGraphLabelEvalLaw outer data)
    (hSurj : RMRRTreeReaderLeafProjSurjective outer data)
    (hOmega : RMRRTreeReaderOmegaToLeafSurj outer data)
    (hInterp : RMRRTreeReaderPathInterpolation outer data) :
    RMRRTreeReaderReconstructLaw outer data := by
  classical
  intro tuple a na
  -- Per label `ξ`, choose the interpolating decoded message `f_ξ`.
  choose f hf using fun ξ => hInterp tuple a na ξ
  -- Realize the per-label family `ξ ↦ f_ξ` by a single decoded `σ`.
  obtain ⟨σ, hσ⟩ := hSurj tuple a f
  refine ⟨σ, ?_⟩
  intro leaf h
  -- Every leaf is `omegaToLeaf (readerOmega ξ)` for some label `ξ`.
  obtain ⟨ξ, hξ⟩ := hOmega tuple a leaf
  subst hξ
  have hlt : h.1 < outer.params.depth := by
    rw [← data.treeShape_depth_eq tuple a]; exact h.2
  set h' : Fin outer.params.depth := ⟨h.1, hlt⟩ with hh'
  -- `leafEvalOf σ (omegaToLeaf (readerOmega ξ)) h = (proj a σ ξ).1 (pointSpec …)`
  rw [← hLaw tuple a σ ξ h']
  -- `proj a σ ξ = leafProj a σ ξ = f_ξ`, evaluated at `pointSpec` gives `na`.
  rw [data.proj_eq_leaf tuple a σ ξ, hσ ξ]
  exact hf ξ h'


/-! ### Extending a regular tree by one final single-branch level

`extendOneLevel` adds one final level with a single branch, so the leaves of the extended tree
correspond to those of `S` (`extendLeaf`, `restrictLeaf`). The composition of Lemma 16.1 uses the
branched extension `extendOneLevelInOmega` of the next section. -/

/-- Extend a `RegularTreeShape` by one final single-branch level.
`(S.extendOneLevel).depth = S.depth + 1`; the leaves are in canonical bijection
with the leaves of `S` (the unique final branch adds no choices). -/
def RegularTreeShape.extendOneLevel (S : RegularTreeShape) : RegularTreeShape where
  depth := S.depth + 1
  Branch h :=
    if hlt : h.1 < S.depth then S.Branch ⟨h.1, hlt⟩ else PUnit
  branchFintype h := by
    by_cases hlt : h.1 < S.depth
    · simp only [hlt, dite_eq_left]; exact S.branchFintype ⟨h.1, hlt⟩
    · simp only [hlt, dite_eq_right, not_false_iff]; infer_instance
  branchNonempty h := by
    by_cases hlt : h.1 < S.depth
    · simp only [hlt, dite_eq_left]; exact S.branchNonempty ⟨h.1, hlt⟩
    · simp only [hlt, dite_eq_right, not_false_iff]; infer_instance

@[simp]
theorem RegularTreeShape.extendOneLevel_depth (S : RegularTreeShape) :
    S.extendOneLevel.depth = S.depth + 1 := rfl

/-- The canonical leaf of the extended tree obtained from a leaf of `S` by
choosing the unique final branch.  A `Fin (S.depth)` prefix of the original tree
extends to a `Fin (S.depth + 1)` prefix by reading `S`-branches on the first
`S.depth` levels and `PUnit.unit` on the last. -/
def RegularTreeShape.extendLeaf (S : RegularTreeShape) (leaf : S.Leaf) :
    S.extendOneLevel.Leaf := by
  intro j
  by_cases hlt : j.1 < S.depth
  · simp only [extendOneLevel, hlt, dite_eq_left]
    exact leaf ⟨j.1, hlt⟩
  · simp only [extendOneLevel, hlt, dite_eq_right, not_false_iff]
    exact PUnit.unit

/-- The leaf of `S` underlying an extended leaf (drop the final single branch). -/
def RegularTreeShape.restrictLeaf (S : RegularTreeShape)
    (leaf : S.extendOneLevel.Leaf) : S.Leaf := by
  intro j
  have hlt : j.1 < S.depth := Nat.lt_of_lt_of_le j.2 (Nat.le_refl _)
  have := leaf ⟨j.1, Nat.lt_succ_of_lt hlt⟩
  simpa only [extendOneLevel, hlt, dite_eq_left] using this

/-! ### Extending a regular tree by one final branched level

In the composition of Lemma 16.1 (step 8) each outer leaf receives a depth-1 subtree whose leaves
are the inner labels `ξ = ⟨i, ξ_in⟩`. `extendOneLevelInOmega S B` adds a final level branched over
the inner label set `B`. An extended leaf then determines both the outer leaf and the inner label
(`restrictLeafInOmega`), and the satisfaction law of the composed reader is a `TreeConsistent`
statement on the extended tree. -/

/-- Extend a `RegularTreeShape` by one final level that branches over a type `B`. The
final-level `Branch h` is `B` when `h.1 = S.depth`, and `S.Branch h` for `h.1 < S.depth`. -/
def RegularTreeShape.extendOneLevelInOmega (S : RegularTreeShape) (B : Type)
    [Fintype B] [Nonempty B] : RegularTreeShape where
  depth := S.depth + 1
  Branch h :=
    if hlt : h.1 < S.depth then S.Branch ⟨h.1, hlt⟩ else B
  branchFintype h := by
    by_cases hlt : h.1 < S.depth
    · simp only [hlt, dite_eq_left]; exact S.branchFintype ⟨h.1, hlt⟩
    · simp only [hlt, dite_eq_right, not_false_iff]; infer_instance
  branchNonempty h := by
    by_cases hlt : h.1 < S.depth
    · simp only [hlt, dite_eq_left]; exact S.branchNonempty ⟨h.1, hlt⟩
    · simp only [hlt, dite_eq_right, not_false_iff]; infer_instance

@[simp]
theorem RegularTreeShape.extendOneLevelInOmega_depth (S : RegularTreeShape) (B : Type)
    [Fintype B] [Nonempty B] :
    (S.extendOneLevelInOmega B).depth = S.depth + 1 := rfl

/-- The canonical leaf of the extended `Ω`-branched tree obtained from a leaf of
`S` and a branch choice `b : B`.  At each level `< S.depth` it reads the
corresponding `S`-branch from the original leaf; at the final level it uses the
supplied branch choice `b`. -/
def RegularTreeShape.extendLeafInOmega (S : RegularTreeShape) (B : Type)
    [Fintype B] [Nonempty B] (leaf : S.Leaf) (b : B) :
    (S.extendOneLevelInOmega B).Leaf := by
  intro j
  by_cases hlt : j.1 < S.depth
  · simp only [extendOneLevelInOmega, hlt, dite_eq_left]
    exact leaf ⟨j.1, hlt⟩
  · simp only [extendOneLevelInOmega, hlt, dite_eq_right, not_false_iff]
    exact b

/-- The restriction of an extended `Ω`-branched leaf back to the original leaf
and the final-level branch choice.  Recovers the pair `(S.Leaf, B)` from a leaf of
the extended tree. -/
def RegularTreeShape.restrictLeafInOmega (S : RegularTreeShape) (B : Type)
    [Fintype B] [Nonempty B] (leaf : (S.extendOneLevelInOmega B).Leaf) :
    S.Leaf × B := by
  refine ⟨fun j => ?_, ?_⟩
  · have hlt : j.1 < S.depth := Nat.lt_of_lt_of_le j.2 (Nat.le_refl _)
    have hval := leaf ⟨j.1, Nat.lt_succ_of_lt hlt⟩
    simpa only [extendOneLevelInOmega, hlt, dite_eq_left] using hval
  · have hval := leaf ⟨S.depth, Nat.lt_succ_self S.depth⟩
    simpa only [extendOneLevelInOmega, Nat.lt_irrefl, dite_eq_right, not_false_iff] using hval

/-- Round-trip: the original leaf is recovered from `extendLeafInOmega`. -/
theorem RegularTreeShape.restrictLeafInOmega_extendLeafInOmega_fst
    (S : RegularTreeShape) (B : Type) [Fintype B] [Nonempty B]
    (leaf : S.Leaf) (b : B) :
    (S.restrictLeafInOmega B (S.extendLeafInOmega B leaf b)).1 = leaf := by
  funext j
  have hlt : j.1 < S.depth := j.2
  simp only [restrictLeafInOmega, extendLeafInOmega, extendOneLevelInOmega, hlt,
    dite_eq_left, eq_mp_eq_cast, eq_mpr_eq_cast, id]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- Round-trip: the branch choice is recovered from `extendLeafInOmega`. -/
theorem RegularTreeShape.restrictLeafInOmega_extendLeafInOmega_snd
    (S : RegularTreeShape) (B : Type) [Fintype B] [Nonempty B]
    (leaf : S.Leaf) (b : B) :
    (S.restrictLeafInOmega B (S.extendLeafInOmega B leaf b)).2 = b := by
  simp only [restrictLeafInOmega, extendLeafInOmega, extendOneLevelInOmega,
    Nat.lt_irrefl, dite_eq_right, not_false_iff, eq_mp_eq_cast, eq_mpr_eq_cast, id]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- Reverse round-trip: every extended leaf is `extendLeafInOmega` of its own restricted outer
leaf and final branch. Section 16 uses this to decompose the leaves of the composed tree. -/
theorem RegularTreeShape.extendLeafInOmega_restrictLeafInOmega
    (S : RegularTreeShape) (B : Type) [Fintype B] [Nonempty B]
    (leaf : (S.extendOneLevelInOmega B).Leaf) :
    S.extendLeafInOmega B (S.restrictLeafInOmega B leaf).1 (S.restrictLeafInOmega B leaf).2
      = leaf := by
  funext j
  by_cases hlt : j.1 < S.depth
  · -- Prefix level: both sides read `leaf` at level `j` (through `restrict.1`).
    simp only [extendLeafInOmega, restrictLeafInOmega, extendOneLevelInOmega, hlt,
      dite_eq_left, eq_mp_eq_cast, eq_mpr_eq_cast, id]
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  · -- Final level `j.1 = S.depth`: both sides read `leaf` at the final level (`restrict.2`).
    have hj : j.1 = S.depth := by
      have := j.2
      simp only [extendOneLevelInOmega] at this
      omega
    obtain ⟨jv, hjv⟩ := j
    simp only at hj
    subst hj
    simp only [extendLeafInOmega, restrictLeafInOmega, extendOneLevelInOmega, hlt,
      dite_eq_right, not_false_iff, eq_mp_eq_cast, eq_mpr_eq_cast, id]
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- The one-branch depth-one tree used by the degenerate Lemma 16.1 witness. -/
def trivialDepthOneTreeShape : RegularTreeShape where
  depth := 1
  Branch := fun _ => Unit
  branchFintype := fun _ => inferInstance
  branchNonempty := fun _ => inferInstance

/-! ### The depth-1 satisfiability tree of the switched graph (Section 14)

Switching sides (Section 14; `swapSatPred` in `PCP.MRTwoQuery.LDRC`) produces a graph whose
satisfaction predicate says that all leaves project to a common value at the root. The
definitions below give the paper's depth-1 tree `T_b` of the switched graph (Definition 7.5(1):
root `b`, one child per element of `Ω̄`) and prove that `swapSatPred` holds exactly when all
leaves agree, against a codeword table with values in a `Value` type. This is the form of the
satisfaction law in `RMRROuterUniformData`, used for the outer reader of Lemma 9.1. The proofs
build on `swapSatPred_iff_allLeavesAgree`. -/

/-- **Def 7.5(1) depth-1 satisfiability tree of the swapped graph** (root
`b`, children `Ω̄`, each leaf a single incoming edge).  `Branch _ := enum.OmegaBar`. -/
def swapTreeShape {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) : RegularTreeShape where
  depth := 1
  Branch := fun _ => enum.OmegaBar
  branchFintype := fun _ => enum.omegaFintype
  branchNonempty := fun _ => enum.omegaNonempty

@[simp] theorem swapTreeShape_depth {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple) (enum : SwapEdgeEnum G) :
    (swapTreeShape G enum).depth = 1 := rfl

/-- **Def 7.5(1) leaf-labelling bijection `Ω̄ ≃ Leaf(T_b)`.**  For a depth-1 tree with
`Branch _ := Ω̄`, a `Leaf` is `(j : Fin 1) → Ω̄`, identified with `Ω̄` by evaluation at `0`. -/
def swapOmegaToLeafEquiv {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) : enum.OmegaBar ≃ (swapTreeShape G enum).Leaf where
  toFun := fun w => fun _ => w
  invFun := fun l => l ⟨0, by simp [swapTreeShape]⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro l; funext j
    have hj : j = (⟨0, by simp [swapTreeShape]⟩ : Fin (swapTreeShape G enum).depth) :=
      Fin.ext (Nat.lt_one_iff.mp j.2)
    subst hj; rfl

/-- **Def 7.5(1) Value-typed codeword-evaluation table for the swapped graph.**  Leaf `ξ` (=
incoming-edge index `i = leaf 0`) records the field value of the input graph's projection of leaf
`i`'s restricted assignment, via the chosen value extractor `valueAt`. For the field-value Target
this is "evaluate at the unique point" and Decoded-equality reduces to Value-equality
(`fieldValue_decoded_eq_iff_value`). -/
def swapLeafEvalOf {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) (valueAt : Target.Decoded → Target.Value)
    (b : G.graph.B) (σ : (swapSigmaA G enum).Decoded)
    (leaf : (swapTreeShape G enum).Leaf) (_h : Fin (swapTreeShape G enum).depth) :
    Target.Value :=
  let i := (swapOmegaToLeafEquiv G enum).symm leaf
  valueAt
    (G.graph.proj (G.graph.left (enum.incomingEdge b i)) (fnRestrict σ i)
      (G.graph.label (enum.incomingEdge b i)))

/-- **Def 7.5(1) satisfaction for the switched graph.** The switched satisfaction predicate
`swapSatPred b σ` holds exactly when all leaves of `T_b` agree on the root value, provided the
value extractor `valueAt` is injective (for the field-value target this holds by
`fieldValue_decoded_eq_iff_value`). The proof combines `swapSatPred_iff_allLeavesAgree` with
injectivity of `valueAt`. It gives the `sat_iff_allLeavesAgree` law of the outer reader of
Lemma 9.1. -/
theorem swapSat_iff_allLeavesAgree_value {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple) (enum : SwapEdgeEnum G)
    (valueAt : Target.Decoded → Target.Value)
    (hvalue : ∀ r r' : Target.Decoded, valueAt r = valueAt r' → r = r')
    (b : G.graph.B) (σ : (swapSigmaA G enum).Decoded) :
    swapSatPred G enum b σ ↔
      ∀ (ξ ξ' : (swapTreeShape G enum).Leaf) (h : Fin (swapTreeShape G enum).depth),
        swapLeafEvalOf G enum valueAt b σ ξ h = swapLeafEvalOf G enum valueAt b σ ξ' h := by
  rw [swapSatPred_iff_allLeavesAgree]
  constructor
  · intro hagree ξ ξ' _h
    simp only [swapLeafEvalOf]
    exact congrArg valueAt (hagree _ _)
  · intro hagree i i'
    have h0 := hagree ((swapOmegaToLeafEquiv G enum) i) ((swapOmegaToLeafEquiv G enum) i')
      ⟨0, by simp [swapTreeShape]⟩
    simp only [swapLeafEvalOf, Equiv.symm_apply_apply] at h0
    exact hvalue _ _ h0

/-- **Def 7.5(1) codeword-evaluation table with values in an arbitrary type `V`.** As
`swapLeafEvalOf`, with a chosen extractor `valueAt : Target.Decoded → V`. The outer reader of
Lemma 9.1 has as target domain the switched left alphabet `SigmaA`, so its table takes values in
`SigmaA.Value` rather than in the input graph's `Target.Value`. -/
def swapLeafEvalOfIn {D SigmaA Target : FunctionDomain} {k N : ℕ} {V : Type}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (enum : SwapEdgeEnum G) (valueAt : Target.Decoded → V)
    (b : G.graph.B) (σ : (swapSigmaA G enum).Decoded)
    (leaf : (swapTreeShape G enum).Leaf) (_h : Fin (swapTreeShape G enum).depth) : V :=
  let i := (swapOmegaToLeafEquiv G enum).symm leaf
  valueAt
    (G.graph.proj (G.graph.left (enum.incomingEdge b i)) (fnRestrict σ i)
      (G.graph.label (enum.incomingEdge b i)))

/-- **Def 7.5(1) satisfaction with values in `V`.** For every injective extractor
`valueAt : Target.Decoded → V`, `swapSatPred b σ` holds exactly when all leaves of `T_b` agree
against the table `swapLeafEvalOfIn`. `swapSat_iff_allLeavesAgree_value` is the case
`V = Target.Value`. -/
theorem swapSat_iff_allLeavesAgree_valueIn {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {V : Type} {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple) (enum : SwapEdgeEnum G)
    (valueAt : Target.Decoded → V)
    (hvalue : ∀ r r' : Target.Decoded, valueAt r = valueAt r' → r = r')
    (b : G.graph.B) (σ : (swapSigmaA G enum).Decoded) :
    swapSatPred G enum b σ ↔
      ∀ (ξ ξ' : (swapTreeShape G enum).Leaf) (h : Fin (swapTreeShape G enum).depth),
        swapLeafEvalOfIn G enum valueAt b σ ξ h = swapLeafEvalOfIn G enum valueAt b σ ξ' h := by
  rw [swapSatPred_iff_allLeavesAgree]
  constructor
  · intro hagree ξ ξ' _h
    simp only [swapLeafEvalOfIn]
    exact congrArg valueAt (hagree _ _)
  · intro hagree i i'
    have h0 := hagree ((swapOmegaToLeafEquiv G enum) i) ((swapOmegaToLeafEquiv G enum) i')
      ⟨0, by simp [swapTreeShape]⟩
    simp only [swapLeafEvalOfIn, Equiv.symm_apply_apply] at h0
    exact hvalue _ _ h0

/-- The tree-reader data of the degenerate outer RM-RR `trivialOuterRMRR`: one label,
depth-one trees with a single leaf, and all points and values in `Unit`. -/
noncomputable def trivialOuterRMRRTreeReader
    (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ) :
    RMRRTreeReaderData (trivialOuterRMRR d hpos hlt k) where
  Omega := Unit
  omegaFintype := inferInstance
  omegaDecEq := inferInstance
  omega_card_le_degLeft := by simp [trivialOuterRMRR]
  readerOmega := fun _ _ => ()
  readerOmega_injective := by
    intro tuple a b _
    cases a
    cases b
    rfl
  outEdges := fun tuple a =>
    (Fintype.equivFinOfCardEq
      ((trivialOuterRMRR d hpos hlt k).output_leftDegree_eq tuple a)).symm
  outLabelMultiplicity := 1
  outLabelFiber_card := by
    intro tuple a xi
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext (Subtype.ext rfl)⟩, ⟨⟨⟨(), rfl⟩, rfl⟩⟩⟩
  outLabelMultiplicity_pos := Nat.one_pos
  treeShape := fun _ _ => trivialDepthOneTreeShape
  omegaToLeaf := fun _ _ _ _ => ()
  omegaToLeaf_injective := fun _ _ a b _ => Subsingleton.elim a b
  treeShape_depth_eq := fun _ _ => rfl
  pointSpec := fun _ _ _ _ => ()
  valueEquiv := Equiv.refl _
  targetEvalPoints := fun _ _ _ => ()
  eval_targetEvalPoints := fun _ _ _ _ => rfl
  leafEvalOf := fun _ _ _ _ _ => ()
  sat_treeSat_iff := by
    intro _tuple _a _σ
    constructor
    · intro _
      exact ⟨fun _ => (), fun _ _ => rfl⟩
    · intro _
      trivial
  leafProj := fun _ _ _ _ => trivialDecodedMsg
  proj_eq_leaf := fun _ _ _ _ => rfl

/--
The Definition 7.5(1) tree data of an inner RM-RPR construction algorithm.

By Definition 7.6(1) an RM-RPR induces an RM-RR, so its per-vertex predicate `sat` is described
by Definition 7.5(1): there are a satisfiability tree `T_a` and ancestor points `P_{a,ξ}`, and
`sat(a, σ_a)` holds iff the per-leaf codeword-evaluation table `Q_ξ(P_{a,ξ}(h))` is
tree-consistent, i.e. iff a single node assignment `U_a → 𝔽` agrees with every leaf's opinion.
Each opinion is a field value (`inner.targetDomain.Value`), not a decoded message.

The inner reader has depth 1 (`RMRPRConstructionAlgorithm.depth_eq_one`), so its tree is a single
level branched by the labels, and "all leaves agree on the root" is agreement on one field value.
Besides the tree, the table and the satisfaction law `sat_treeSat_iff` (the inner analogue of
`RMRRTreeReaderData.sat_treeSat_iff`), the record contains the point-root law of
Definition 7.6(1), the ancestor points, the leaf projection and the tuple-evaluation points with
their laws.
-/
structure RMRPRTreeReaderData (inner : RMRPRConstructionAlgorithm) where
  /-- The per-left-vertex satisfiability tree `T_a` of the induced RM-RR. -/
  treeShape :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (inner.instanceOf tuple).evalGraph.base.graph.A → RegularTreeShape
  /-- Every satisfiability tree has the constant inner depth (`= 1`). -/
  treeShape_depth_eq :
    ∀ tuple a, (treeShape tuple a).depth = inner.params.depth
  /-- The inner satisfiability-tree leaf identified with an inner graph label `ξ`
  (paper Def 7.5(1): the leaves of `T_a` are the labels `Ω`). -/
  omegaToLeaf :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A) →
      (inner.instanceOf tuple).evalGraph.base.graph.Omega → (treeShape tuple a).Leaf
  /-- **Def 7.5(1) leaf labelling is onto**: every leaf of `T_a` is `omegaToLeaf` of some label.
  For the depth-1 tree this makes "all leaves agree on the root" the same as "all labels agree",
  which Lemma 16.1 uses to recover the inner satisfaction from a tree-consistent table of the
  composed tree. -/
  omegaToLeaf_surjective :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A),
      Function.Surjective (omegaToLeaf tuple a)
  /-- **Def 7.5(1) codeword-evaluation geometry** (value variant): each decoded
  left assignment `σ` determines, per leaf and depth, the **field value**
  `Q_ξ(P_{a,ξ}(h)) ∈ 𝔽` at the corresponding satisfiability-tree point.  A single
  `inner.targetDomain.Value`, matching the paper's value-consistency semantics. -/
  leafEvalOf :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A) →
      (inner.instanceOf tuple).SigmaA.Decoded →
      (treeShape tuple a).Leaf → Fin (treeShape tuple a).depth →
      inner.targetDomain.Value
  /-- **Def 7.5(1) Satisfaction** (via Def 7.6(1)): the inner predicate `sat` is exactly
  tree-consistency of `leafEvalOf`, that is, consistency of field values rather than equality of
  decoded messages. -/
  sat_treeSat_iff :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
      (σ : (inner.instanceOf tuple).SigmaA.Decoded),
      (inner.instanceOf tuple).evalGraph.base.graph.sat a σ ↔
        TreeConsistent (treeShape tuple a) (leafEvalOf tuple a σ)
  /-- **Def 7.6(1) point-root law**: the point evaluation of an RM-RPR is the opinion of any leaf
  at the root, `evalp(a,σ) = σ(ξ₀)(P_{a,ξ₀}(0))`. Formally: if the table `leafEvalOf a σ` is
  tree-consistent, then each of its entries, transported by `inner.targetEvalValueEquiv`, equals
  `evalPoint a σ`. Lemma 16.1 uses this at the final level of the composed tree. -/
  leafEvalOf_root_eq_evalPoint :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
      (σ : (inner.instanceOf tuple).SigmaA.Decoded),
      TreeConsistent (treeShape tuple a) (leafEvalOf tuple a σ) →
        ∀ (leaf : (treeShape tuple a).Leaf)
          (h : Fin (treeShape tuple a).depth),
          inner.targetEvalValueEquiv tuple (leafEvalOf tuple a σ leaf h) =
            (inner.instanceOf tuple).evalGraph.evalPoint a σ
  /-- **Def 7.5(3) ancestor points `P_{a,ξ}(h)`** (the inner analogue of
  `RMRRTreeReaderData.pointSpec`): the inner-target-domain point read by the projection along the
  path of the leaf `ξ` at depth `h`; see `RMRPRTreeReaderGraphLabelEvalLaw`. -/
  pointSpec :
    ∀ tuple a, (treeShape tuple a).Leaf → Fin inner.params.depth → inner.targetDomain.Point
  /-- **Def 7.5(3) leaf projection (inner mirror of `RMRRTreeReaderData.leafProj`).**  The
  decoded inner-target message assigned to a reader label by the decoded inner-left message
  `σ`.  In the §9.4 construction this is the graph's own `proj`, so `proj_eq_leaf` is
  `rfl` there. -/
  leafProj :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A) →
      (inner.instanceOf tuple).SigmaA.Decoded →
      (inner.instanceOf tuple).evalGraph.base.graph.Omega → inner.targetDomain.Decoded
  /-- **Def 7.5(3) Projection (inner mirror of `RMRRTreeReaderData.proj_eq_leaf`).**  The
  abstract inner graph projection agrees with the reader's leaf projection. -/
  proj_eq_leaf :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
      (σ : (inner.instanceOf tuple).SigmaA.Decoded)
      (ξ : (inner.instanceOf tuple).evalGraph.base.graph.Omega),
      (inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ = leafProj tuple a σ ξ
  /-- **Def 7.5(4) tuple-evaluation points** (the inner analogue of
  `RMRRTreeReaderData.targetEvalPoints`): the `k` inner-target-domain query points of each inner
  right vertex. -/
  targetEvalPoints :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (inner.instanceOf tuple).evalGraph.base.graph.B → Fin inner.tupleArity →
        inner.targetDomain.Point
  /-- **Def 7.5(4) Tuple Evaluation (inner mirror of
  `RMRRTreeReaderData.eval_targetEvalPoints`).**  The inner right evaluator reads a decoded
  inner-target message by evaluating it at `targetEvalPoints`, transported through
  `inner.targetEvalValueEquiv`. -/
  eval_targetEvalPoints :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (b : (inner.instanceOf tuple).evalGraph.base.graph.B)
      (σ : inner.targetDomain.Decoded)
      (j : Fin inner.tupleArity),
      (inner.instanceOf tuple).evalGraph.base.eval b σ j =
        inner.targetEvalValueEquiv tuple (σ.1 (targetEvalPoints tuple b j))

/--
The codeword-evaluation law for graph labels of an inner tree reader (the inner analogue of
`RMRRTreeReaderGraphLabelEvalLaw`): for every inner graph label `ξ`, evaluating the projection
`proj a σ ξ` at the ancestor point of the leaf `omegaToLeaf ξ` gives the entry of `leafEvalOf` at
that leaf and depth. The inner reader has depth 1, so the only depth is the root `⟨0⟩`. It is used
to prove `RMRRTreeReaderGraphLabelEvalLaw` for the composed reader of Lemma 16.1 at its final
level. -/
def RMRPRTreeReaderGraphLabelEvalLaw
    (inner : RMRPRConstructionAlgorithm) (data : RMRPRTreeReaderData inner) : Prop :=
  ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
    (σ : (inner.instanceOf tuple).SigmaA.Decoded)
    (ξ : (inner.instanceOf tuple).evalGraph.base.graph.Omega)
    (h : Fin inner.params.depth),
    ((inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ).1
        (data.pointSpec tuple a (data.omegaToLeaf tuple a ξ) h) =
      data.leafEvalOf tuple a σ (data.omegaToLeaf tuple a ξ)
        ⟨h.1, by
          rw [data.treeShape_depth_eq tuple a]
          exact h.2⟩

/--
Function-space surjectivity of the inner leaf projection (the inner analogue of
`RMRRTreeReaderLeafProjSurjective`): the alphabet `Σ_A` of an inner left vertex is the function
space `Ω → 𝒟_dec`, so every assignment `g : Ω → 𝒟_dec` is the leaf projection of some decoded `σ`.
It is used to prove `RMRRTreeReaderLeafProjSurjective` for the composed reader of Lemma 16.1. -/
def RMRPRTreeReaderLeafProjSurjective
    (inner : RMRPRConstructionAlgorithm) (data : RMRPRTreeReaderData inner) : Prop :=
  ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
    (g : (inner.instanceOf tuple).evalGraph.base.graph.Omega → inner.targetDomain.Decoded),
    ∃ σ : (inner.instanceOf tuple).SigmaA.Decoded,
      ∀ ξ : (inner.instanceOf tuple).evalGraph.base.graph.Omega,
        data.leafProj tuple a σ ξ = g ξ

/-- The one-branch depth-one tree used by the degenerate inner RM-RPR witness. -/
def trivialInnerDepthOneTreeShape : RegularTreeShape where
  depth := 1
  Branch := fun _ => Unit
  branchFintype := fun _ => inferInstance
  branchNonempty := fun _ => inferInstance

/-- The inner tree-reader data of the degenerate inner RM-RPR `trivialInnerRMRPR`. Its `sat`
is constantly `True` and its target values lie in `Unit`, so every law holds trivially. -/
noncomputable def trivialInnerRMRPRTreeReader
    (d : ℝ) (hpos : 0 < d) (hlt : d < 1) (k : ℕ) :
    RMRPRTreeReaderData (trivialInnerRMRPR d hpos hlt k) where
  treeShape := fun _ _ => trivialInnerDepthOneTreeShape
  treeShape_depth_eq := fun _ _ => rfl
  omegaToLeaf := fun _ _ _ => fun _ => ()
  omegaToLeaf_surjective := by
    intro _tuple _a leaf
    refine ⟨(), ?_⟩
    funext j
    exact Subsingleton.elim _ _
  leafEvalOf := fun _ _ _ _ _ => ()
  sat_treeSat_iff := by
    intro _tuple _a _σ
    constructor
    · intro _
      exact ⟨fun _ => (), fun _ _ => rfl⟩
    · intro _
      trivial
  leafEvalOf_root_eq_evalPoint := by
    -- All values lie in `Unit`, so the point-root law holds trivially.
    intro _tuple _a _σ _hcons _leaf _h
    exact @Subsingleton.elim Unit _ _ _
  -- The target points of the trivial inner reader lie in `Unit`,
  -- so the ancestor/eval point maps are the constant `()`.
  pointSpec := fun _ _ _ _ => ()
  -- `leafProj` is the graph projection itself, so `proj_eq_leaf` is `rfl`.
  leafProj := fun tuple a σ ξ =>
    ((trivialInnerRMRPR d hpos hlt k).instanceOf tuple).evalGraph.base.graph.proj a σ ξ
  proj_eq_leaf := fun _ _ _ _ => rfl
  targetEvalPoints := fun _ _ _ => ()
  eval_targetEvalPoints := by
    -- The target values lie in `Unit`, so both sides of the Def 7.5(4) law agree.
    intro _tuple _b _σ _j
    exact @Subsingleton.elim Unit _ _ _

/--
The construction data of the composition of Lemma 16.1 beyond the two construction algorithms:
identifications of the inner source domain with the outer target domain and of the value types
(all the same field in the paper), the queried points and slots of the composed right vertices,
the inner codewords of an outer encoding with their reading and satisfaction consistency laws,
and the outer completion step of Definition 7.5. Section 16 builds its `Section16Geometry` from
this record.
-/
structure Lemma161CompositionGeometry
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (inner : RMRPRConstructionAlgorithm) where
  /-- `D₁ = F^w`: the inner source point space is the outer target point space. -/
  innerSourceEquiv : inner.sourceDomain.Point ≃ outer.targetDomain.Point
  /-- The inner source values and the outer target values are both the same field. -/
  innerValueEquiv : inner.sourceDomain.Value ≃ outer.targetDomain.Value
  /-- The inner target values and the outer source values are the same field `𝔽`. This gives the
  `valueEquiv` of the composed RM-RR, whose target values are `inner.targetDomain.Value` and whose
  source values are `outer.sourceDomain.Value`. -/
  targetValueEquiv : inner.targetDomain.Value ≃ outer.sourceDomain.Value
  /-- The inner target point space `D₂ = 𝔽^{w'}` is nonempty. -/
  targetPointNonempty : Nonempty inner.targetDomain.Point
  /-- The inner label set `Ω_in` is nonempty. This gives the `Nonempty` instance for the branched
  final level of the composed tree (`extendOneLevelInOmega`, Lemma 16.1 step 8). -/
  omegaNonempty : Nonempty inner.uniform.Omega
  /-- Transport an inner-source decoded message to an outer-target decoded message. -/
  innerMsgToOuterTarget : inner.sourceDomain.Decoded → outer.targetDomain.Decoded
  /-- The edge-path queried points assigned to each outer right vertex. -/
  edgeQueriedPoint :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B →
      Fin (outer.params.degRight * outer.params.depth) → inner.sourceDomain.Point
  /-- The block slot used by an outer edge and tree depth in the queried tuple. -/
  edgePathSlot :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (e_out : (outer.instanceOf tuple).evalGraph.graph.Edge) →
      Fin outer.params.depth → Fin (outer.params.degRight * outer.params.depth)
  /-- The inner right evaluator at each slot, as a function independent of the right vertex. -/
  innerEvalAtSlot :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      inner.targetDomain.Decoded → Fin inner.tupleArity → inner.sourceDomain.Value
  /-- The slot evaluator agrees with the inner right evaluator at every right vertex. -/
  innerEvalAtSlot_eq :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (b : (inner.instanceOf tuple).evalGraph.base.graph.B)
      (σ : inner.targetDomain.Decoded)
      (j : Fin inner.tupleArity),
      innerEvalAtSlot tuple σ j =
        (inner.instanceOf tuple).evalGraph.base.eval b σ j
  /-- The inner-source codeword of `f` used on the right side of each outer right vertex. -/
  innerCodeword :
    (f : outer.sourceDomain.Encoded) →
      (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B → inner.sourceDomain.Encoded
  /-- Reading consistency: for an outer encoding `f`, the inner codeword at the right vertex
  `b_out`, evaluated at the inner-source point corresponding to the `q`-th query point
  `targetEvalPoints b_out q`, equals `f` at the `q`-th point of the tuple of `b_out`, after the
  value identifications. -/
  reading_consistency :
    ∀ (f : outer.sourceDomain.Encoded)
      (tupleD' : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (b_out : (outer.instanceOf tupleD').evalGraph.graph.B)
      (q : Fin outer.tupleArity),
      outerTree.valueEquiv
          (innerValueEquiv
            ((FunctionDomain.encodedToDecoded inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (innerSourceEquiv.symm
                (outerTree.targetEvalPoints tupleD' b_out q)))) =
        f.1 (tupleD' ((outer.instanceOf tupleD').evalGraph.tupleIndex b_out) q)
  /-- Satisfaction consistency: for an outer encoding `f`, an outer left vertex `a_out` and an
  inner left vertex `a_in` there is a node-value table of `T_{a_out}` such that, for each outgoing
  edge `e_out` of `a_out` with right endpoint `b_out`, the inner codeword at `b_out`
  * evaluated at the queried point of slot `edgePathSlot e_out h`, equals the table's value at the
    depth-`h` node on the path to the leaf of `e_out`'s label, for every depth `h`;
  * evaluated at the point `pointAssoc a_in`, equals the table's value at that leaf. -/
  satisfaction_consistency :
    ∀ (f : outer.sourceDomain.Encoded)
      (tupleD' : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tupleD').evalGraph.graph.A)
      (a_in : inner.uniform.A),
      ∃ nodeVal : (outerTree.treeShape tupleD' a_out).Node → outer.targetDomain.Value,
        (∀ (i_out : Fin outer.params.degLeft)
            (_xi_in : inner.uniform.Omega)
            (h : Fin outer.params.depth),
          let e_out := ((outerTree.outEdges tupleD' a_out) i_out).1
          let b_out := (outer.instanceOf tupleD').evalGraph.graph.right e_out
          innerValueEquiv
            ((FunctionDomain.encodedToDecoded inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (edgeQueriedPoint tupleD' b_out (edgePathSlot tupleD' e_out h))) =
            nodeVal ((outerTree.treeShape tupleD' a_out).nodeAt
              (outerTree.omegaToLeaf tupleD' a_out
                (outerTree.readerOmega tupleD'
                  ((outer.instanceOf tupleD').evalGraph.graph.label e_out)))
              ⟨h.1, by
                rw [outerTree.treeShape_depth_eq tupleD' a_out]
                exact Nat.lt_succ_of_lt h.2⟩)) ∧
        (∀ i_out : Fin outer.params.degLeft,
          let e_out := ((outerTree.outEdges tupleD' a_out) i_out).1
          let b_out := (outer.instanceOf tupleD').evalGraph.graph.right e_out
          innerValueEquiv
            ((FunctionDomain.encodedToDecoded inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (inner.uniform.pointAssoc a_in)) =
            nodeVal ((outerTree.treeShape tupleD' a_out).nodeAt
              (outerTree.omegaToLeaf tupleD' a_out
                (outerTree.readerOmega tupleD'
                  ((outer.instanceOf tupleD').evalGraph.graph.label e_out)))
              ⟨(outerTree.treeShape tupleD' a_out).depth, Nat.lt_succ_self _⟩))
  /-- Pointwise decoded-message transport from inner source to outer target. -/
  innerMsgToOuterTarget_value :
    ∀ (fin : inner.sourceDomain.Decoded) (p : outer.targetDomain.Point),
      (innerMsgToOuterTarget fin).1 p =
        innerValueEquiv (fin.1 (innerSourceEquiv.symm p))
  /-- The completion step of Definition 7.5 used in the satisfaction proof of Section 16: if
  `Selected` assigns at most one inner decoded message to each outer label, and (when some message
  is selected) a node-value table of `T_{a_out}` agrees with every selected message along its
  path, then some decoded `σ` satisfies `sat a_out σ` and projects every selected label to the
  transported selected message. -/
  outerPartialCompletion :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tuple).evalGraph.graph.A)
      (Selected : outerTree.Omega → inner.sourceDomain.Decoded → Prop),
      (∀ xi_out f g, Selected xi_out f → Selected xi_out g → f = g) →
      ((∃ xi_out f, Selected xi_out f) →
        ∃ nodeVal : (outerTree.treeShape tuple a_out).Node → outer.targetDomain.Value,
          ∀ xi_out f, Selected xi_out f →
            ∀ h : Fin outer.params.depth,
              innerValueEquiv
                  (f.1 (innerSourceEquiv.symm
                    (outerTree.pointSpec tuple a_out
                      (outerTree.omegaToLeaf tuple a_out xi_out) h))) =
                nodeVal ((outerTree.treeShape tuple a_out).nodeAt
                  (outerTree.omegaToLeaf tuple a_out xi_out)
                  ⟨h.1, by
                    rw [outerTree.treeShape_depth_eq tuple a_out]
                    exact Nat.lt_succ_of_lt h.2⟩)) →
      ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
        (outer.instanceOf tuple).evalGraph.graph.sat a_out σ ∧
          ∀ ξ f, Selected (outerTree.readerOmega tuple ξ) f →
            (outer.instanceOf tuple).evalGraph.graph.proj a_out σ ξ =
              innerMsgToOuterTarget f
  /-- The queried point at slot `edgePathSlot e_out h` of the right endpoint of `e_out` is the
  depth-`h` ancestor point `pointSpec` of the leaf of `e_out`'s label in the outer tree. -/
  edgeQueriedPoint_spec :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (e_out : (outer.instanceOf tuple).evalGraph.graph.Edge)
      (h : Fin outer.params.depth),
      edgeQueriedPoint tuple
          ((outer.instanceOf tuple).evalGraph.graph.right e_out)
          (edgePathSlot tuple e_out h) =
        innerSourceEquiv.symm
          (outerTree.pointSpec tuple
            ((outer.instanceOf tuple).evalGraph.graph.left e_out)
            (outerTree.omegaToLeaf tuple
              ((outer.instanceOf tuple).evalGraph.graph.left e_out)
              (outerTree.readerOmega tuple
                ((outer.instanceOf tuple).evalGraph.graph.label e_out)))
            h)
  /-- **Compatibility of the value identifications (Def 7.5(4)).** `targetValueEquiv` is the
  composite of `inner.targetEvalValueEquiv`, `innerValueEquiv` and `outerTree.valueEquiv`; in the
  paper all of these are the identity of `𝔽`. The tuple-evaluation law of the composed reader
  uses this. -/
  targetValueEquiv_factors :
    ∀ (tupleIn : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (x : inner.targetDomain.Value),
      targetValueEquiv x =
        outerTree.valueEquiv (innerValueEquiv (inner.targetEvalValueEquiv tupleIn x))
  /-- **Def 7.5(1) leaf labelling is onto for the outer tree**: every leaf of `T_{a_out}` is
  `outerTree.omegaToLeaf` of some outer label. Section 16 uses this for leaves of the composed tree
  that are not images of composed labels: the outer part of such a leaf is the leaf of an outer
  label, so its values along the path are fixed by the outer node-value table. The composed tree
  built by `extendOneLevelInOmega` has leaf set `Ω_out × Ω_in`, and its leaf map is not required
  to be onto. -/
  outerOmegaToLeaf_surjective :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tuple).evalGraph.graph.A),
      Function.Surjective (outerTree.omegaToLeaf tuple a_out)

/--
The input of Lemma 8.8 / Lemma 16.1: an outer RM-RR with its Definition 7.5 tree data, an inner
RM-RPR with its tree data, the composition geometry, and the hypotheses of the lemma: the inner
source is the outer target, the fields agree, the inner tuple arity is the outer arity plus the
`degRight · depth` queried points, one inner tuple, the depth condition `depth_out ≤ d₁'`, the
inner list-size bound `b₁ / δ^b₂` (with `b₁, b₂ ≥ 1`) for all `0 < δ < 1`, and the composed error
threshold `lemma161DeltaMin` below `1`.
-/
structure Lemma161CompositionInput where
  outer : RMRRConstructionAlgorithm
  outerTree : RMRRTreeReaderData outer
  inner : RMRPRConstructionAlgorithm
  /-- The tree-reader data of the inner RM-RPR (Definition 7.6(1) and 7.5(1)): its per-vertex
  `sat` is depth-1 consistency of field values. It gives the final level of the composed
  `sat_treeSat_iff` in Lemma 16.1. -/
  innerTree : RMRPRTreeReaderData inner
  geometry : Lemma161CompositionGeometry outer outerTree inner
  inner_source_eq : inner.source = outer.target
  outer_same_field : outer.source.fieldCard = outer.target.fieldCard
  inner_target_same_field : inner.target.fieldCard = outer.target.fieldCard
  inner_tupleArity_eq :
    inner.tupleArity = outer.tupleArity + outer.params.degRight * outer.params.depth
  inner_tupleCount_eq : inner.tupleCount = 1
  outer_depth_le_decoding : outer.params.depth ≤ outer.target.decodingDegree
  b₁ : ℝ
  b₂ : ℝ
  b₁_ge_one : 1 ≤ b₁
  b₂_ge_one : 1 ≤ b₂
  inner_list_bound :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      inner.quality.listMax.bound δ ≤ b₁ / Real.rpow δ b₂
  composed_deltaMin_lt_one :
    lemma161DeltaMin b₁ b₂ outer.quality.deltaMin inner.quality.deltaMin
      outer.target.decodingDegree outer.target.fieldCard < 1

/-- The output promised by Lemma 8.8 / Lemma 16.1, including all parameter formulas. -/
structure Lemma161CompositionOutput (input : Lemma161CompositionInput) where
  algorithm : RMRRConstructionAlgorithm
  /-- The tree-reader data of the composed RM-RR (paper step 8): the composed satisfiability
  tree extends the outer tree by one final level branched over the inner labels. Section 9.5 uses
  it as the outer tree of the next composition. -/
  outputTree : RMRRTreeReaderData algorithm
  source_eq : algorithm.source = input.outer.source
  /-- The composed source domain is the outer source domain (the composition reduces
  `D ↦ D₂` without changing `D`). Recorded as a field so that it can be used without unfolding the
  composed algorithm, as in Section 9.3. -/
  sourceDomain_eq : algorithm.sourceDomain = input.outer.sourceDomain
  /-- The composed target domain is the inner target domain. Recorded as a field so that
  Section 9.5 can use it without unfolding the composed algorithm. -/
  targetDomain_eq : algorithm.targetDomain = input.inner.targetDomain
  target_eq : algorithm.target = input.inner.target
  tupleArity_eq : algorithm.tupleArity = input.outer.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.outer.tupleCount
  size_le : algorithm.params.size ≤ input.outer.params.size * input.inner.params.size
  block_eq : algorithm.params.block = input.outer.params.degLeft * input.inner.params.block
  degLeft_eq : algorithm.params.degLeft = input.outer.params.degLeft * input.inner.params.degLeft
  degRight_eq :
    algorithm.params.degRight = input.outer.params.degRight * input.inner.params.degRight
  depth_eq : algorithm.params.depth = input.outer.params.depth + 1
  deltaMin_eq :
    algorithm.quality.deltaMin =
      lemma161DeltaMin input.b₁ input.b₂ input.outer.quality.deltaMin
        input.inner.quality.deltaMin input.outer.target.decodingDegree
        input.outer.target.fieldCard
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        lemma161ListMax input.b₁ input.b₂ input.outer.quality.listMax.bound δ

/-- The composition geometry of the degenerate one-point readers, used by
`lemma161TrivialCompositionInput`. -/
noncomputable def trivialLemma161CompositionGeometry :
    Lemma161CompositionGeometry
      (trivialOuterRMRR (1 / 4) (by norm_num) (by norm_num) 1)
      (trivialOuterRMRRTreeReader (1 / 4) (by norm_num) (by norm_num) 1)
      (trivialInnerRMRPR (1 / 2) (by norm_num) (by norm_num) 2) := by
  let outer := trivialOuterRMRR (1 / 4) (by norm_num) (by norm_num) 1
  let outerTree := trivialOuterRMRRTreeReader (1 / 4) (by norm_num) (by norm_num) 1
  let inner := trivialInnerRMRPR (1 / 2) (by norm_num) (by norm_num) 2
  let : Subsingleton inner.sourceDomain.Point := by
    change Subsingleton Unit
    infer_instance
  let : Subsingleton inner.sourceDomain.Value := by
    change Subsingleton Unit
    infer_instance
  let : Subsingleton outer.sourceDomain.Value := by
    change Subsingleton Unit
    infer_instance
  let : Subsingleton outer.targetDomain.Value := by
    change Subsingleton Unit
    infer_instance
  have : Unique inner.targetDomain.Value := by
    change Unique Unit
    infer_instance
  have : Unique outer.sourceDomain.Value := by
    change Unique Unit
    infer_instance
  refine {
    innerSourceEquiv := Equiv.refl _
    innerValueEquiv := Equiv.refl _
    targetValueEquiv := Equiv.ofUnique _ _
    targetPointNonempty := ?_
    omegaNonempty := ?_
    innerMsgToOuterTarget := fun f => f
    edgeQueriedPoint := fun _ _ _ => ()
    edgePathSlot := fun _ _ _ => ⟨0, ?_⟩
    innerEvalAtSlot := fun _ _ _ => ()
    innerEvalAtSlot_eq := ?_
    innerCodeword := fun _ _ _ => ⟨fun _ => (), trivial⟩
    reading_consistency := ?_
    satisfaction_consistency := ?_
    innerMsgToOuterTarget_value := ?_
    outerPartialCompletion := ?_
    edgeQueriedPoint_spec := ?_
    targetValueEquiv_factors := ?_
    outerOmegaToLeaf_surjective := ?_ }
  · change Nonempty Unit
    infer_instance
  · change Nonempty Unit
    infer_instance
  · change 0 < 1 * 1
    norm_num
  · intro tuple b σ j
    exact Subsingleton.elim _ _
  · intro f tupleD' b_out q
    exact Subsingleton.elim _ _
  · intro f tupleD' a_out a_in
    refine ⟨fun _ => (), ?_, ?_⟩
    · intro i_out xi_in h
      exact Subsingleton.elim _ _
    · intro i_out
      exact Subsingleton.elim _ _
  · intro fin p
    exact Subsingleton.elim _ _
  · intro tuple a_out Selected huniq hcomplete
    refine ⟨trivialDecodedMsg, ?_, ?_⟩
    · trivial
    · intro ξ f hsel
      exact trivialFunctionDomain_decoded_eq _ _
  · intro tuple e_out h
    exact Subsingleton.elim _ _
  · intro tupleIn x
    exact Subsingleton.elim _ _
  · -- The trivial outer tree has `Unit` leaves, so `omegaToLeaf` is onto by `Subsingleton`.
    intro _tuple _a_out leaf
    refine ⟨(), ?_⟩
    funext j
    rfl

/--
An explicit `Lemma161CompositionInput` built from the degenerate one-vertex readers
`trivialOuterRMRR` and `trivialInnerRMRPR`, with `b₁ = b₂ = 1`. It shows that all hypotheses of
Lemma 16.1, including the inner list bound and `composed_deltaMin_lt_one`, can be met, so the
lemma is not vacuous.
-/
noncomputable def lemma161TrivialCompositionInput : Lemma161CompositionInput := by
  refine {
    outer := trivialOuterRMRR (1 / 4) (by norm_num) (by norm_num) 1
    outerTree := trivialOuterRMRRTreeReader (1 / 4) (by norm_num) (by norm_num) 1
    inner := trivialInnerRMRPR (1 / 2) (by norm_num) (by norm_num) 2
    innerTree := trivialInnerRMRPRTreeReader (1 / 2) (by norm_num) (by norm_num) 2
    geometry := trivialLemma161CompositionGeometry
    inner_source_eq := rfl
    outer_same_field := rfl
    inner_target_same_field := rfl
    inner_tupleArity_eq := ?harity
    inner_tupleCount_eq := rfl
    outer_depth_le_decoding := ?hdepth
    b₁ := 1
    b₂ := 1
    b₁_ge_one := le_refl _
    b₂_ge_one := le_refl _
    inner_list_bound := ?hbound
    composed_deltaMin_lt_one := ?hδ }
  case harity =>
    show (2 : ℕ) = 1 + 1 * 1
    norm_num
  case hdepth =>
    show (1 : ℕ) ≤ 1
    norm_num
  case hbound =>
    intro δ hδpos hδlt
    show (1 : ℝ) ≤ 1 / Real.rpow δ 1
    rw [show Real.rpow δ 1 = δ from Real.rpow_one δ]
    rw [le_div_iff₀ hδpos]
    linarith [hδlt]
  case hδ =>
    exact lemma161Witness_deltaMin_lt_one

/-- `Lemma161CompositionInput` is inhabited (by `lemma161TrivialCompositionInput`), so Lemma 16.1
is not vacuous. -/
theorem Lemma161CompositionInput_inhabited : Nonempty Lemma161CompositionInput :=
  ⟨lemma161TrivialCompositionInput⟩

end
end PCP.MRTwoQuery
