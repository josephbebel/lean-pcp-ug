import PCP.MRTwoQuery.RMRRTreeReader

/-!
# The depth-1 inner tree reader of §9.2

This file builds the tree reader `RMRPRTreeReaderData inner` of a depth-1 inner RM-RPR
(Reed–Muller right+point-reader, Definitions 7.5 and 7.6 of Moshkovitz–Raz (MR), "Two Query PCP
with Sub-Constant Error") from a smaller record of tree geometry, `RMRPRInnerUniformData inner`.
The composition input `Lemma161CompositionInput` used by `lemma93_compositionBridge` needs such a
reader for the inner algorithm of §9.2 (`lemma92_innerRMRPR_construction`), whose depth is 1
(`RMRPRConstructionAlgorithm.depth_eq_one`).

The geometry consists of the satisfiability tree `T_a` of each left vertex, the identification
`Ω ≃ Leaf` of its leaves with the labels, a per-leaf value table, ancestor and tuple-evaluation
points, and two properties of these maps: satisfaction is agreement of all leaves
(`sat_iff_allLeavesAgree`), and under agreement each leaf's root value is the point evaluation
(`leafEval_root_eq_evalPoint`).  Since the tree has depth 1, tree consistency is agreement of all
leaves on a single field value, and `lemma92InnerTreeReader` derives the reader's Def 7.5(1)
satisfaction law (`lemma92Inner_sat_treeSat_iff`) and Def 7.6(1) point-root law
(`lemma92Inner_leafEvalOf_root_eq_evalPoint`) from the depth-1 lemmas
`TreeConsistent.depth_one_all_agree` and `treeConsistent_of_depth_one_all_agree`.

The file also defines the Def 7.5(1) graph-label evaluation law `RMRPRInnerGraphLabelEvalLaw` for
the geometry and transfers it to the reader.  `PCP.MRTwoQuery.Section9.InnerSwitchBundle`
constructs the geometry for the §9.2 inner algorithm, where satisfaction is the depth-1
`swapSatPred` of the switching-sides step and the point-root law is `swapEvalPoint_of_sat`.  The
outer counterpart is `lemma91OuterTreeReader`, built from `RMRROuterUniformData`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open RegularTreeShape

/--
The tree geometry of an inner RM-RPR construction algorithm, from which `lemma92InnerTreeReader`
builds its tree reader: for every tuple and left vertex `a`, the satisfiability tree `T_a`, the
identification of its leaves with the labels, the per-leaf field-value table, ancestor and
tuple-evaluation points, and the properties of these maps that the Def 7.5 and 7.6 reader laws
need.  It is the inner analogue of `RMRROuterUniformData`.
-/
structure RMRPRInnerUniformData (inner : RMRPRConstructionAlgorithm) where
  /-- The per-left-vertex satisfiability tree `T_a` of the induced inner RM-RR. -/
  treeShape :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (inner.instanceOf tuple).evalGraph.base.graph.A → RegularTreeShape
  /-- Each inner satisfiability tree has the constant inner depth (`= 1`). -/
  treeShape_depth_eq :
    ∀ tuple a, (treeShape tuple a).depth = inner.params.depth
  /-- The leaf of `T_a` identified with a label `ξ` (Def 7.5(1): the leaves of `T_a` are the
  labels `Ω`), as an equivalence `Ω ≃ Leaf`; leaf-labelling surjectivity is its surjectivity. -/
  omegaToLeafEquiv :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A) →
      (inner.instanceOf tuple).evalGraph.base.graph.Omega ≃ (treeShape tuple a).Leaf
  /-- The Def-7.5(1) codeword-evaluation table (value variant): each decoded left
  assignment `σ` determines, per leaf and depth, the field value at the
  corresponding satisfiability-tree point. -/
  leafEvalOf :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A) →
      (inner.instanceOf tuple).SigmaA.Decoded →
      (treeShape tuple a).Leaf → Fin (treeShape tuple a).depth →
      inner.targetDomain.Value
  /-- The satisfaction predicate `sat a σ` is equivalent to agreement of all leaves of `T_a` on
  the root value in the table `leafEvalOf`.  For the §9.2 inner algorithm, `sat` is the depth-1
  `swapSatPred` of the switching-sides step (Lemma 8.6), "every leaf projects to a common root",
  which right-degree reduction (Lemma 8.5) preserves. -/
  sat_iff_allLeavesAgree :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
      (σ : (inner.instanceOf tuple).SigmaA.Decoded),
      (inner.instanceOf tuple).evalGraph.base.graph.sat a σ ↔
        ∀ (ξ ξ' : (treeShape tuple a).Leaf) (h : Fin (treeShape tuple a).depth),
          leafEvalOf tuple a σ ξ h = leafEvalOf tuple a σ ξ' h
  /-- When all leaves of `T_a` agree on the root, every leaf's root value, transported along
  `inner.targetEvalValueEquiv`, equals the point evaluation `evalPoint a σ`.  For the §9.2 inner
  algorithm this follows from `swapEvalPoint_of_sat`: under leaf agreement the swapped point
  evaluator equals the input point evaluator at the common root. -/
  leafEval_root_eq_evalPoint :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
      (σ : (inner.instanceOf tuple).SigmaA.Decoded),
      (∀ (ξ ξ' : (treeShape tuple a).Leaf) (h : Fin (treeShape tuple a).depth),
        leafEvalOf tuple a σ ξ h = leafEvalOf tuple a σ ξ' h) →
      ∀ (leaf : (treeShape tuple a).Leaf) (h : Fin (treeShape tuple a).depth),
        inner.targetEvalValueEquiv tuple (leafEvalOf tuple a σ leaf h) =
          (inner.instanceOf tuple).evalGraph.evalPoint a σ
  /-- The Def 7.5(3) ancestor point read by the graph projection along the path of leaf `ξ` at
  depth `h` (inner analogue of `RMRROuterUniformData.pointSpec`).  In the §9.2 construction it is
  derived from the §10 RM-LPR's `leftProjPoints`. -/
  pointSpec :
    ∀ tuple a, (treeShape tuple a).Leaf → Fin inner.params.depth → inner.targetDomain.Point
  /-- The Def 7.5(4) tuple-evaluation points: the `k` target-domain points queried by each right
  vertex (inner analogue of `RMRROuterUniformData.targetEvalPoints`). -/
  targetEvalPoints :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      (inner.instanceOf tuple).evalGraph.base.graph.B → Fin inner.tupleArity →
        inner.targetDomain.Point
  /-- Def 7.5(4) tuple evaluation: the right evaluator reads the decoded target message at the
  points `targetEvalPoints`, transported along `inner.targetEvalValueEquiv` (inner analogue of
  `RMRROuterUniformData.eval_targetEvalPoints`). -/
  eval_targetEvalPoints :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (b : (inner.instanceOf tuple).evalGraph.base.graph.B)
      (σ : inner.targetDomain.Decoded)
      (j : Fin inner.tupleArity),
      (inner.instanceOf tuple).evalGraph.base.eval b σ j =
        inner.targetEvalValueEquiv tuple (σ.1 (targetEvalPoints tuple b j))
  /-- Def 7.5(3) function-space projection surjectivity (inner analogue of
  `RMRROuterUniformData.leafProjSurj`): every family `g : Ω → 𝒟_dec` of target messages is the
  projection `ξ ↦ proj a σ ξ` of some decoded assignment `σ`.  This holds because the alphabet
  `Σ_A` is the function space `Ω → 𝒟̃_dec` (Def 7.5); it gives the reader law
  `RMRPRTreeReaderLeafProjSurjective`. -/
  leafProjSurj :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
      (g : (inner.instanceOf tuple).evalGraph.base.graph.Omega → inner.targetDomain.Decoded),
      ∃ σ : (inner.instanceOf tuple).SigmaA.Decoded,
        ∀ ξ : (inner.instanceOf tuple).evalGraph.base.graph.Omega,
          (inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ = g ξ

/-- Each satisfiability tree of the geometry has depth 1, by `treeShape_depth_eq` and
`inner.depth_eq_one`. -/
theorem lemma92Inner_treeShape_depth_eq_one
    (inner : RMRPRConstructionAlgorithm) (data : RMRPRInnerUniformData inner)
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (a : (inner.instanceOf tuple).evalGraph.base.graph.A) :
    (data.treeShape tuple a).depth = 1 := by
  rw [data.treeShape_depth_eq tuple a, inner.depth_eq_one]

/-- Def 7.5(1) satisfaction for the inner reader: `sat a σ` holds iff the value table
`leafEvalOf tuple a σ` is tree-consistent.  By `sat_iff_allLeavesAgree` and the depth-1 lemmas
`TreeConsistent.depth_one_all_agree` and `treeConsistent_of_depth_one_all_agree`. -/
theorem lemma92Inner_sat_treeSat_iff
    (inner : RMRPRConstructionAlgorithm) (data : RMRPRInnerUniformData inner)
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
    (σ : (inner.instanceOf tuple).SigmaA.Decoded) :
    (inner.instanceOf tuple).evalGraph.base.graph.sat a σ ↔
      TreeConsistent (data.treeShape tuple a) (data.leafEvalOf tuple a σ) := by
  have hd : (data.treeShape tuple a).depth = 1 :=
    lemma92Inner_treeShape_depth_eq_one inner data tuple a
  rw [data.sat_iff_allLeavesAgree tuple a σ]
  constructor
  · intro hagree
    exact treeConsistent_of_depth_one_all_agree hd hagree
  · intro hTC ξ ξ' h
    exact TreeConsistent.depth_one_all_agree hd hTC ξ ξ' h

/-- Def 7.6(1) point-root consistency for the inner reader: if the value table is
tree-consistent, every leaf's root value, transported along `inner.targetEvalValueEquiv`, equals
`evalPoint a σ`.  Tree consistency gives leaf agreement (`TreeConsistent.depth_one_all_agree`), to
which `leafEval_root_eq_evalPoint` applies. -/
theorem lemma92Inner_leafEvalOf_root_eq_evalPoint
    (inner : RMRPRConstructionAlgorithm) (data : RMRPRInnerUniformData inner)
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
    (σ : (inner.instanceOf tuple).SigmaA.Decoded)
    (hTC : TreeConsistent (data.treeShape tuple a) (data.leafEvalOf tuple a σ))
    (leaf : (data.treeShape tuple a).Leaf)
    (h : Fin (data.treeShape tuple a).depth) :
    inner.targetEvalValueEquiv tuple (data.leafEvalOf tuple a σ leaf h) =
      (inner.instanceOf tuple).evalGraph.evalPoint a σ := by
  have hd : (data.treeShape tuple a).depth = 1 :=
    lemma92Inner_treeShape_depth_eq_one inner data tuple a
  have hagree : ∀ (ξ ξ' : (data.treeShape tuple a).Leaf)
      (h : Fin (data.treeShape tuple a).depth),
      data.leafEvalOf tuple a σ ξ h = data.leafEvalOf tuple a σ ξ' h :=
    fun ξ ξ' h => TreeConsistent.depth_one_all_agree hd hTC ξ ξ' h
  exact data.leafEval_root_eq_evalPoint tuple a σ hagree leaf h

/--
The §9.2 depth-1 inner tree reader `RMRPRTreeReaderData inner` built from the geometry `data`.
The tree, the leaf identification, the value table and the points are those of `data`; the leaf
projection is the graph's own `proj`; the laws `sat_treeSat_iff` and
`leafEvalOf_root_eq_evalPoint` are `lemma92Inner_sat_treeSat_iff` and
`lemma92Inner_leafEvalOf_root_eq_evalPoint`.
-/
noncomputable def lemma92InnerTreeReader
    (inner : RMRPRConstructionAlgorithm)
    (data : RMRPRInnerUniformData inner) :
    RMRPRTreeReaderData inner where
  treeShape := data.treeShape
  treeShape_depth_eq := data.treeShape_depth_eq
  -- The leaves of `T_a` are the labels (Def 7.5(1)).
  omegaToLeaf := fun tuple a => data.omegaToLeafEquiv tuple a
  omegaToLeaf_surjective := fun tuple a => (data.omegaToLeafEquiv tuple a).surjective
  leafEvalOf := data.leafEvalOf
  -- Def 7.5(1) satisfaction.
  sat_treeSat_iff := fun tuple a σ =>
    lemma92Inner_sat_treeSat_iff inner data tuple a σ
  -- Def 7.6(1) point-root consistency.
  leafEvalOf_root_eq_evalPoint := fun tuple a σ hTC leaf h =>
    lemma92Inner_leafEvalOf_root_eq_evalPoint inner data tuple a σ hTC leaf h
  pointSpec := data.pointSpec
  -- The leaf projection is the graph's own projection, so the Def 7.5(3) law holds by `rfl`.
  leafProj := fun tuple a σ ξ =>
    (inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ
  proj_eq_leaf := fun _tuple _a _σ _ξ => rfl
  targetEvalPoints := data.targetEvalPoints
  eval_targetEvalPoints := fun tuple b σ j => data.eval_targetEvalPoints tuple b σ j

/-- Def 7.5(3) function-space projection surjectivity for the §9.2 inner reader: the reader law
`RMRPRTreeReaderLeafProjSurjective` holds for `lemma92InnerTreeReader inner data`.  The reader's
leaf projection is the graph's `proj`, so this is the field `leafProjSurj` of `data`.  Inner
analogue of `lemma91OuterTreeReader_leafProjSurj`. -/
theorem lemma92InnerTreeReader_leafProjSurj
    (inner : RMRPRConstructionAlgorithm)
    (data : RMRPRInnerUniformData inner) :
    RMRPRTreeReaderLeafProjSurjective inner (lemma92InnerTreeReader inner data) := by
  intro tuple a g
  obtain ⟨σ, hσ⟩ := data.leafProjSurj tuple a g
  exact ⟨σ, fun ξ => hσ ξ⟩

/--
The Def 7.5(1) graph-label evaluation law for an inner tree geometry (inner analogue of
`RMRROuterGraphLabelEvalLaw`): for every label `ξ` and depth `h`, the projection `proj a σ ξ`
evaluated at the ancestor point of leaf `omegaToLeafEquiv ξ` equals the value table `leafEvalOf`
at that leaf and depth.  It is proved for the §9.2 construction by
`switchBundleLPR_graphLabelEvalLaw` and transferred to the tree reader by
`RMRPRInnerGraphLabelEvalLaw.toTreeReader`.
-/
def RMRPRInnerGraphLabelEvalLaw
    (inner : RMRPRConstructionAlgorithm) (data : RMRPRInnerUniformData inner) : Prop :=
  ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (a : (inner.instanceOf tuple).evalGraph.base.graph.A)
    (σ : (inner.instanceOf tuple).SigmaA.Decoded)
    (ξ : (inner.instanceOf tuple).evalGraph.base.graph.Omega)
    (h : Fin inner.params.depth),
    ((inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ).1
        (data.pointSpec tuple a ((data.omegaToLeafEquiv tuple a) ξ) h) =
      data.leafEvalOf tuple a σ ((data.omegaToLeafEquiv tuple a) ξ)
        ⟨h.1, by
          rw [data.treeShape_depth_eq tuple a]
          exact h.2⟩

/-- The inner graph-label evaluation law of a geometry gives the same law
`RMRPRTreeReaderGraphLabelEvalLaw` for its tree reader `lemma92InnerTreeReader` (inner analogue of
`RMRROuterGraphLabelEvalLaw.toTreeReader`). -/
theorem RMRPRInnerGraphLabelEvalLaw.toTreeReader
    (inner : RMRPRConstructionAlgorithm)
    (data : RMRPRInnerUniformData inner)
    (hlaw : RMRPRInnerGraphLabelEvalLaw inner data) :
    RMRPRTreeReaderGraphLabelEvalLaw inner (lemma92InnerTreeReader inner data) := by
  intro tuple a σ ξ h
  exact hlaw tuple a σ ξ h

end

end
end PCP.MRTwoQuery
