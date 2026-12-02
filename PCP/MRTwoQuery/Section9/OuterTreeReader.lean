import PCP.MRTwoQuery.RMRRTreeReader

/-!
# The §9.1 depth-1 outer RM-RR tree reader

This file builds the Def-7.5 tree reader of the §9.1 outer construction of Moshkovitz–Raz,
*Two-query PCP with subconstant error*. The §16 composition input `Lemma161CompositionInput`,
used by `lemma93_compositionBridge`, requires an `outerTree : RMRRTreeReaderData outer` where
`outer` is the §9.1 outer RM-RR construction algorithm (`lemma91_outerRMRR_construction`), which
has `outer.params.depth = 1`.

The bare `RMRRConstructionAlgorithm` record exposes only the per-tuple abstract graph
`(outer.instanceOf tuple).evalGraph.graph` and the numeric profiles; unlike the inner
`RMRPRConstructionAlgorithm` it carries no `uniform` structure, so the uniform
label/tree/point geometry (the leaf set `Ω_out`, the per-vertex satisfiability tree `T_a`, the
ancestor point-spec `P_{a,ξ}`, the right-vertex eval points, and the codeword-evaluation table)
is not a field access.

This file collects that geometry in a data bundle `RMRROuterUniformData outer` (the analogue of
the inner's `uniform` field and of the outer-side uniform-label data of the §16
`Section16Geometry`), then builds the full `RMRRTreeReaderData outer` from it as
`lemma91OuterTreeReader`.

The bundle carries data and structural witnesses about its own maps, from which
`lemma91OuterTreeReader` derives the Def-7.5 reader laws, as for the §9.2 inner
`RMRPRInnerUniformData`. Specifically:

* Generic structural facts: `outEdges`, `outLabelMultiplicity`,
  `outLabelMultiplicity_pos`, `treeShape_depth_eq`, `valueEquiv`, the structural data fields,
  `proj_eq_leaf` (`rfl`, `leafProj` is the graph's `proj`), and `omegaToLeaf_injective`
  (immediate from the bundle's bijection `omegaToLeafEquiv : Ω_out ≃ Leaf`).
* Reader laws proved here from the structural witnesses:
  * `sat_treeSat_iff` (Def-7.5(1)) via `lemma91Outer_sat_treeSat_iff`: combines the
    bundle's witness `sat_iff_allLeavesAgree` (the abstract depth-1 `sat` is
    "all leaves agree on the root" over the value table) with the depth-1 `TreePath`
    lemmas `depth_one_all_agree`/`treeConsistent_of_depth_one_all_agree`, as in
    `lemma92Inner_sat_treeSat_iff`;
  * `eval_targetEvalPoints` (Def-7.5(4)) via `lemma91Outer_eval_targetEvalPoints`: unpacks
    the bundle's witness about its own `targetEvalPoints`/`valueEquiv` maps;
  * `outLabelFiber_card` (Def-7.5(2)) via `lemma91Outer_outLabelFiber_card`: the count is the
    common per-label multiplicity `outLabelFiberMult` (= `degLeft / |Ω_out|`, the §13
    multiplicity, not `degLeft`), from the witness `outLabelFiber_card_eq_mult`.

The witnesses (`sat_iff_allLeavesAgree`, `eval_targetEvalPoints`, `outLabelFiber_card_eq_mult`)
are facts about the bundle's own maps relative to the abstract `sat`/`eval`/labeling. For the
§9.1 construction (`lemma91_outerRMRR_construction_for`) they hold by construction: the §10 RM-LPR
base satisfaction and evaluation are carried through the five reshaping steps
`8.2→8.4(1)→8.5(1)→8.6(1)→8.5(4)` (each step preserving `sat`/`eval` definitionally), and the
fiber count is the §13 right-degree-reduced per-label fiber card (an `Equiv` argument).

The bundle additionally carries `completion_nodeVal_to_sat`, the §9.1 outer Def-7.5(5)
greedy-completion witness: given a depth-1-consistent node-value table and per-leaf message
pinning, it produces a satisfying outer `σ` with projection recovery. This is not a definitional
unfolding (the construction of `σ` uses the completeness of the §10 base), and it gives the
`Section16Geometry.outerPartialCompletion` law via the `outerCompletion` field of the §9.3
geometry `Lemma93GeometryData`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open RegularTreeShape

/--
The uniform Def-7.5 tree/point **geometry data** of an outer RM-RR construction algorithm (the
analogue of the inner `RMRPRConstructionAlgorithm.uniform` field, which the outer record lacks;
and of the outer-side uniform-label data of the §16 `Section16Geometry`).

This bundle carries the uniform Def-7.5 *geometry* (the leaf set, the per-tuple label
identification, the satisfiability tree, the ancestor point-spec, the right-vertex eval points,
the codeword-evaluation table, and the target↔source value identification), together with
structural witnesses relating it to the abstract graph: `outLabelFiber_card_eq_mult` (Def 7.5(2)
labeling regularity), `eval_targetEvalPoints` (Def 7.5(4) tuple evaluation),
`sat_iff_allLeavesAgree` (Def 7.5(1) satisfaction), `completion_nodeVal_to_sat` (Def 7.5(5)
completion), `leafProjSurj` (Def 7.5(3) projection surjectivity) and the constant message
`targetConstantMsg`.

These are Def-7.5 obligations of the construction, carried on the geometry bundle, in the same
way that the inner `RMRPRConstructionAlgorithm` carries `output_labelFiberCard_regular` /
`eval_targetEvalPoints` as algorithm fields.  The outer `RMRRConstructionAlgorithm` record does
not expose a `uniform`/eval/sat structure, so the outer Def-7.5 facts are carried here rather
than read off the bare algorithm.  The §9.1 construction (`lemma91_outerRMRR_construction_for`)
establishes them from the §10 RM-LPR base carried through the five-step reshape chain and the
§13 right-degree-reduced per-label fiber card (`section13ReducedComposableGraph_labelFiberCard`).
The Def-7.5(3) projection law and the (1)-injectivity hold by `rfl` in `lemma91OuterTreeReader`.
-/
structure RMRROuterUniformData (outer : RMRRConstructionAlgorithm) where
  /-- The uniform outer satisfiability-tree leaf set `Ω_out`. -/
  Omega : Type
  omegaFintype : Fintype Omega
  omegaDecEq : DecidableEq Omega
  /-- The reader label set has at most `degleft` labels. -/
  omega_card_le_degLeft : @Fintype.card Omega omegaFintype ≤ outer.params.degLeft
  /-- Per-tuple identification of the abstract graph's label type with `Ω_out`. -/
  readerOmega :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.Omega → Omega
  /-- The reader-label map is an identification, hence injective. -/
  readerOmega_injective :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point),
      Function.Injective (readerOmega tuple)
  /-- The reader-label map is an identification, hence also surjective (paper Def 7.5(1): the
  leaves of `T_a` are the labels `Ω_out`, a bijection, so the graph labels surject onto the reader
  carrier `Ω_out`).  At §8.6 the carrier `readerOmega = labelEquiv` is an `Equiv`; surjectivity is
  the other half not given by `readerOmega_injective` alone, needed to cover all outer
  satisfiability-tree leaves (`omegaToLeaf ∘ readerOmega` onto) in the §16 satisfaction step. -/
  readerOmega_surjective :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point),
      Function.Surjective (readerOmega tuple)
  /-- The per-left-vertex satisfiability tree `T_a`. -/
  treeShape :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.A → RegularTreeShape
  /-- Each satisfiability tree has the constant outer depth. -/
  treeShape_depth_eq :
    ∀ tuple a, (treeShape tuple a).depth = outer.params.depth
  /-- The reader leaf-set element identified with a concrete leaf of `T_a`, carried as
  a per-`(tuple, a)` **equivalence** `Ω_out ≃ Leaf` (paper Def 7.5(1): the leaves of
  `T_a` are the labels `Ω_out`, i.e. a bijection).  Carrying it as an `Equiv` makes the
  Def-7.5(1) leaf-labelling injectivity (and the §16-geometry surjectivity) immediate
  from the bundle's own bijective data. -/
  omegaToLeafEquiv :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (a : (outer.instanceOf tuple).evalGraph.graph.A) → Omega ≃ (treeShape tuple a).Leaf
  /-- **Def 7.5(2) labeling regularity: the common per-label fiber multiplicity.**  Every reader
  label `ξ ∈ Ω_out` is carried by exactly `outLabelFiberMult` outgoing edges of each left vertex
  `a` (a single uniform constant).  For the §9.1 construction this is the §13 right-degree-reduced
  per-label fiber card `section13ReducedComposableGraph_labelFiberCard` carried through the
  reshapes.  Its value is `degLeft / |Ω_out|` (the §13 multiplicity), not `degLeft`: in the paper
  `|Ω_out|` labels × `mult` edges each give `degLeft`, so `mult = degLeft` holds only when
  `|Ω_out| = 1`.  The Def-7.5(2) reader law `outLabelFiber_card` is proved by
  `lemma91Outer_outLabelFiber_card` from `outLabelFiber_card_eq_mult`. -/
  outLabelFiberMult : ℕ
  /-- **Structural witness.** Every per-label fiber has exactly `outLabelFiberMult` outgoing
  edges (§13, uniform over the labels of a fixed left vertex). -/
  outLabelFiber_card_eq_mult :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (xi : Omega),
      Fintype.card
        {e_out : {e_out : (outer.instanceOf tuple).evalGraph.graph.Edge //
            (outer.instanceOf tuple).evalGraph.graph.left e_out = a} //
          readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out.1) = xi}
        = outLabelFiberMult
  /-- **Structural witness.** The per-label fiber multiplicity is positive (every reader label
  is carried by at least one outgoing edge — the satisfiability tree's final branch is
  nonempty). -/
  outLabelFiberMult_pos : 0 < outLabelFiberMult
  /-- The ancestor point-spec `P_{a,ξ}(h)`. -/
  pointSpec :
    ∀ tuple a, (treeShape tuple a).Leaf → Fin outer.params.depth → outer.targetDomain.Point
  /-- The target↔source value identification (both `𝔽` in the paper). -/
  valueEquiv : outer.targetDomain.Value ≃ outer.sourceDomain.Value
  /-- The `k` right-vertex eval points (Def 7.5(4)). -/
  targetEvalPoints :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B → Fin outer.tupleArity →
        outer.targetDomain.Point
  /-- **Structural witness (Def 7.5(4) tuple evaluation).**  The abstract right evaluator
  `eval b σ j` reads the decoded target message at the bundle's own `targetEvalPoints`,
  transported through `valueEquiv`.  For the §9.1 outer RM-RR the abstract `eval` is the §10 base
  point evaluator `section10Eval` carried through the right-degree reductions (each of which
  copies `eval` definitionally), so this equation holds by construction.  The Def-7.5(4) reader
  law is then `lemma91Outer_eval_targetEvalPoints` (unpacking the witness). -/
  eval_targetEvalPoints :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (b : (outer.instanceOf tuple).evalGraph.graph.B)
      (σ : outer.targetDomain.Decoded)
      (j : Fin outer.tupleArity),
      (outer.instanceOf tuple).evalGraph.eval b σ j =
        valueEquiv (σ.1 (targetEvalPoints tuple b j))
  /-- The Def-7.5(1) codeword-evaluation table. -/
  leafEvalOf :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (a : (outer.instanceOf tuple).evalGraph.graph.A) →
      (outer.instanceOf tuple).SigmaA.Decoded →
      (treeShape tuple a).Leaf → Fin (treeShape tuple a).depth →
      outer.targetDomain.Value
  /-- **Structural witness (Def 7.5(1) satisfaction).**  The abstract reshape-graph satisfaction
  predicate `sat a σ` is exactly the depth-1 "all leaves of `T_a` agree on the root" condition
  over the codeword-evaluation table `leafEvalOf`.  For the §9.1 outer RM-RR (the §10 RM-LPR base
  satisfaction carried through the five-step reshape chain `8.2→8.4(1)→8.5(1)→8.6(1)→8.5(4)`,
  each of which preserves `sat` definitionally), the abstract `sat` is the existential "every leaf
  projects to a common root", so this equivalence holds by construction.  From it,
  `lemma91Outer_sat_treeSat_iff` proves the depth-1 Def-7.5(1) statement `sat_treeSat_iff` as
  `sat ↔ all-leaves-agree ↔ TreeConsistent` via the depth-1 `TreePath` lemmas, exactly as for the
  §9.2 inner `RMRPRInnerUniformData.sat_iff_allLeavesAgree`. -/
  sat_iff_allLeavesAgree :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (σ : (outer.instanceOf tuple).SigmaA.Decoded),
      (outer.instanceOf tuple).evalGraph.graph.sat a σ ↔
        ∀ (ξ ξ' : (treeShape tuple a).Leaf) (h : Fin (treeShape tuple a).depth),
          leafEvalOf tuple a σ ξ h = leafEvalOf tuple a σ ξ' h
  /-- **Structural witness (Def 7.5(5) outer completeness / greedy completion).**  Given a
  node-value table `nodeVal` on `T_a` that is depth-1 consistent (all leaves agree on the unique
  root value) and a target message `msg` whose value at each leaf's ancestor point matches the
  table, produces a decoded outer assignment `σ` that (a) satisfies `sat a σ` and (b) projects on
  every reader label to `msg`.  This is the backward "all-leaves-agree ⟹ sat" direction of
  `sat_treeSat_iff` together with the Def-7.5(3) projection recovery; it is substantive (not a
  definitional unfolding), coming from the completeness of the §10 RM-LPR base (the
  `encoding`/`uniformEncoding` field of the reshape chain reconstructs a satisfying σ from the
  consistent node-value table).  It gives the §16 law `Section16Geometry.outerPartialCompletion`.
  The hypotheses are exactly
  what the §16 greedy step supplies (`nodeVal` consistency + per-label projection pinning). -/
  completion_nodeVal_to_sat :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (msg : outer.targetDomain.Decoded)
      (nodeVal : (treeShape tuple a).Node → outer.targetDomain.Value),
      (∀ (ξ : (treeShape tuple a).Leaf) (h : Fin outer.params.depth),
        msg.1 (pointSpec tuple a ξ h) =
          nodeVal ((treeShape tuple a).nodeAt ξ
            ⟨h.1, by rw [treeShape_depth_eq tuple a]; exact Nat.lt_succ_of_lt h.2⟩)) →
      ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
        (outer.instanceOf tuple).evalGraph.graph.sat a σ ∧
          ∀ ξ : (outer.instanceOf tuple).evalGraph.graph.Omega,
            (outer.instanceOf tuple).evalGraph.graph.proj a σ ξ = msg
  /-- **Structural witness (Def 7.5(3) function-space projection surjectivity).**  The outer
  `A`-vertex alphabet `Σ_A` is the function space `Ω → 𝒟̃_dec` (paper Def 7.5), arising at
  the §8.6 switch as `swapSigmaA = Ω̄ → SigmaA` (`fnRestrict`).  Hence every per-label outer-target
  message family `g : Ω → 𝒟_dec` is realized by some decoded `σ` whose Def-7.5(3) projection is
  `g`: `proj a σ ξ = g ξ` for every label `ξ`.  This is the function-space lookup of the §10
  RM-LPR base (on `Σ_A = Ω → 𝒟̃_dec`) carried through the reshape chain; it is the per-label
  generalization of the projection half of `completion_nodeVal_to_sat` (which uses the constant
  family `ξ ↦ msg`).  It is the `RMRRTreeReaderLeafProjSurjective` hypothesis that the §18.4
  `leafProjReconstruct` argument uses for per-label projection control (paper Prop 18.4 and the
  §16 satisfaction step). -/
  leafProjSurj :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (g : (outer.instanceOf tuple).evalGraph.graph.Omega → outer.targetDomain.Decoded),
      ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
        ∀ ξ : (outer.instanceOf tuple).evalGraph.graph.Omega,
          (outer.instanceOf tuple).evalGraph.graph.proj a σ ξ = g ξ
  /-- **Structural witness (constant decoded outer-target message).**  The §9.1 outer target
  domain is the §10 Reed-Muller code `RM(F, 4b, d, d')`, whose decoded set contains every
  degree-`≤ d'` polynomial, in particular the constant polynomial `C v` for any value `v`.
  So for every value `v : 𝔽` there is a decoded message taking `v` at every point.  The §16
  satisfaction step ("Complete `σ` into a satisfying assignment [possible for depth ≤ d']") uses
  this to fill the uncovered labels with a message agreeing on the (depth-1) root value.  It is
  false for an arbitrary abstract `FunctionDomain`; in §9.1 it comes from
  `reedMullerDecodedEval (C v)`. -/
  targetConstantMsg : outer.targetDomain.Value → outer.targetDomain.Decoded
  /-- The constant message takes its value at every point. -/
  targetConstantMsg_apply :
    ∀ (v : outer.targetDomain.Value) (p : outer.targetDomain.Point),
      (targetConstantMsg v).1 p = v

attribute [instance] RMRROuterUniformData.omegaFintype RMRROuterUniformData.omegaDecEq

/-- The depth-1 fact for the outer satisfiability tree: `(treeShape tuple a).depth = 1`,
from the bundle's `treeShape_depth_eq` composed with the §9.1 depth constraint `hdepth`. -/
theorem lemma91Outer_treeShape_depth_eq_one
    (outer : RMRRConstructionAlgorithm) (hdepth : outer.params.depth = 1)
    (data : RMRROuterUniformData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A) :
    (data.treeShape tuple a).depth = 1 := by
  rw [data.treeShape_depth_eq tuple a, hdepth]

/-- **Def-7.5(1) satisfaction for the outer reader.**  The abstract outer
satisfaction predicate is exactly tree-consistency of the depth-1 codeword-evaluation table
`leafEvalOf`.  Combines the structural witness `data.sat_iff_allLeavesAgree` (the abstract
`sat` is the depth-1 "all leaves agree on the root") with the `TreePath` depth-1 lemmas:
forward via `TreeConsistent.depth_one_all_agree`, backward via
`treeConsistent_of_depth_one_all_agree`.  The outer analogue of `lemma92Inner_sat_treeSat_iff`. -/
theorem lemma91Outer_sat_treeSat_iff
    (outer : RMRRConstructionAlgorithm) (hdepth : outer.params.depth = 1)
    (data : RMRROuterUniformData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (outer.instanceOf tuple).SigmaA.Decoded) :
    (outer.instanceOf tuple).evalGraph.graph.sat a σ ↔
      TreeConsistent (data.treeShape tuple a) (data.leafEvalOf tuple a σ) := by
  have hd : (data.treeShape tuple a).depth = 1 :=
    lemma91Outer_treeShape_depth_eq_one outer hdepth data tuple a
  rw [data.sat_iff_allLeavesAgree tuple a σ]
  constructor
  · intro hagree
    exact treeConsistent_of_depth_one_all_agree hd hagree
  · intro hTC ξ ξ' h
    exact TreeConsistent.depth_one_all_agree hd hTC ξ ξ' h

/-- **Def-7.5(2) labeling regularity.**  Each reader label is carried by
exactly `data.outLabelFiberMult` outgoing edges (the common per-label fiber multiplicity =
`degLeft / |Ω_out|`, the §13 multiplicity).  Unpacks the bundle's structural fiber witness
`outLabelFiber_card_eq_mult`. -/
theorem lemma91Outer_outLabelFiber_card
    (outer : RMRRConstructionAlgorithm) (data : RMRROuterUniformData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (xi : data.Omega) :
    Fintype.card
      {e_out : {e_out : (outer.instanceOf tuple).evalGraph.graph.Edge //
          (outer.instanceOf tuple).evalGraph.graph.left e_out = a} //
        data.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out.1) = xi}
      = data.outLabelFiberMult :=
  data.outLabelFiber_card_eq_mult tuple a xi

/-- **Def-7.5(4) tuple evaluation.**  The abstract right evaluator reads the
decoded target message at the bundle's `targetEvalPoints`, transported through `valueEquiv`.
Unpacks the bundle's structural witness `eval_targetEvalPoints` (a fact about the bundle's own
`targetEvalPoints`/`valueEquiv` maps relative to the abstract `eval`). -/
theorem lemma91Outer_eval_targetEvalPoints
    (outer : RMRRConstructionAlgorithm) (data : RMRROuterUniformData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (b : (outer.instanceOf tuple).evalGraph.graph.B)
    (σ : outer.targetDomain.Decoded)
    (j : Fin outer.tupleArity) :
    (outer.instanceOf tuple).evalGraph.eval b σ j =
      data.valueEquiv (σ.1 (data.targetEvalPoints tuple b j)) :=
  data.eval_targetEvalPoints tuple b σ j

/--
**The §9.1 depth-1 outer RM-RR tree reader.**

Builds `RMRRTreeReaderData outer` from the uniform geometry `data` and the depth-1
fact `hdepth : outer.params.depth = 1`.

The structural fields follow the templates of the §18 `concreteTreeReader` and the §16
`section16ComposedTreeReader`: `outEdges` via `Fintype.equivFinOfCardEq (output_leftDegree_eq …)`,
`outLabelMultiplicity := data.outLabelFiberMult` with `outLabelMultiplicity_pos`,
`treeShape_depth_eq` from the bundle, `valueEquiv`, and the data fields.

The three substantive Def-7.5 laws, `outLabelFiber_card` (Def 7.5(2)),
`eval_targetEvalPoints` (Def 7.5(4)), and `sat_treeSat_iff` (Def 7.5(1)), come from
`lemma91Outer_outLabelFiber_card`, `lemma91Outer_eval_targetEvalPoints` and
`lemma91Outer_sat_treeSat_iff`, applied to the bundle's structural witnesses.  These relate the
abstract reshape-graph `sat`/`eval`/labeling to the bundle's tree/point/eval data; for the §9.1
construction they come from the §10 RM-LPR base through the five-step reshape chain
`8.2→8.4(1)→8.5(1)→8.6(1)→8.5(4)` plus the §13 reduced per-label fiber card, mirroring the
analogous algorithm fields of the inner `RMRPRConstructionAlgorithm`.
-/
noncomputable def lemma91OuterTreeReader
    (outer : RMRRConstructionAlgorithm)
    (hdepth : outer.params.depth = 1)
    (data : RMRROuterUniformData outer) :
    RMRRTreeReaderData outer where
  Omega := data.Omega
  omegaFintype := data.omegaFintype
  omegaDecEq := data.omegaDecEq
  omega_card_le_degLeft := data.omega_card_le_degLeft
  readerOmega := data.readerOmega
  readerOmega_injective := data.readerOmega_injective
  -- Structural: the `degLeft` outgoing edges of each left vertex, indexed by the
  -- outer-neighbor slot, via `output_leftDegree_eq`, as in the §18/§16 template.
  outEdges := fun tuple a =>
    (Fintype.equivFinOfCardEq (outer.output_leftDegree_eq tuple a)).symm
  -- Structural: the common per-label fiber multiplicity is the bundle's
  -- `outLabelFiberMult` (= `degLeft / |Ω_out|`, the §13 multiplicity), not `degLeft`
  -- (which over-counts by the factor `|Ω_out|`).
  outLabelMultiplicity := data.outLabelFiberMult
  -- Def-7.5(2) labeling regularity, by `lemma91Outer_outLabelFiber_card`,
  -- which unpacks the bundle's structural fiber witness `outLabelFiber_card_eq_mult`.
  outLabelFiber_card := fun tuple a xi =>
    lemma91Outer_outLabelFiber_card outer data tuple a xi
  outLabelMultiplicity_pos := data.outLabelFiberMult_pos
  treeShape := data.treeShape
  -- `omegaToLeaf` is the bundle's bijection `Ω_out ≃ Leaf` (paper Def
  -- 7.5(1): the leaves of `T_a` are the labels).
  omegaToLeaf := fun tuple a => data.omegaToLeafEquiv tuple a
  -- Def-7.5(1) leaf-labelling injectivity, from the bundle's bijection.
  omegaToLeaf_injective := fun tuple a => (data.omegaToLeafEquiv tuple a).injective
  treeShape_depth_eq := data.treeShape_depth_eq
  pointSpec := data.pointSpec
  valueEquiv := data.valueEquiv
  targetEvalPoints := data.targetEvalPoints
  -- Def-7.5(4) tuple evaluation, by `lemma91Outer_eval_targetEvalPoints`, which unpacks the
  -- bundle's witness `eval_targetEvalPoints`.
  eval_targetEvalPoints := fun tuple b σ j =>
    lemma91Outer_eval_targetEvalPoints outer data tuple b σ j
  leafEvalOf := data.leafEvalOf
  -- Def-7.5(1) satisfaction, by `lemma91Outer_sat_treeSat_iff` (the bundle's witness
  -- `sat_iff_allLeavesAgree` plus the depth-1 `TreePath` lemmas).
  sat_treeSat_iff := fun tuple a σ =>
    lemma91Outer_sat_treeSat_iff outer hdepth data tuple a σ
  -- The reader's leaf projection is the abstract graph's own projection
  -- (as in the §18 `concreteTreeReader`: `leafProj` is derived from the graph,
  -- so the Def-7.5(3) projection law is `rfl`).
  leafProj := fun tuple a σ ξ => (outer.instanceOf tuple).evalGraph.graph.proj a σ ξ
  -- Def-7.5(3) projection: `rfl` because `leafProj` is the graph's `proj`.
  proj_eq_leaf := fun _tuple _a _σ _ξ => rfl

/-- **Def-7.5(3) function-space projection surjectivity for the §9.1 reader.**
`lemma91OuterTreeReader` takes `leafProj` to be the graph's own `proj` (`proj_eq_leaf` is `rfl`),
so the abstract `RMRRTreeReaderLeafProjSurjective` reader law is exactly the bundle's structural
witness `leafProjSurj` (the §8.6 function-space lookup carried through the reshapes). -/
theorem lemma91OuterTreeReader_leafProjSurj
    (outer : RMRRConstructionAlgorithm) (hdepth : outer.params.depth = 1)
    (data : RMRROuterUniformData outer) :
    RMRRTreeReaderLeafProjSurjective outer (lemma91OuterTreeReader outer hdepth data) := by
  intro tuple a g
  obtain ⟨σ, hσ⟩ := data.leafProjSurj tuple a g
  exact ⟨σ, fun ξ => hσ ξ⟩

/--
**The §9.1 outer construction output together with its tree geometry.**

The §9.1 construction (`lemma91_outerRMRR_construction_for`) returns a
`Lemma91OuterRMRRConstructionOutput` whose `algorithm : RMRRConstructionAlgorithm` is the
result of the five reshaping steps `8.2→8.4(1)→8.5(1)→8.6(1)→8.5(4)`. That output
exposes only the numeric/structural witnesses; its `algorithm.instanceOf tuple` graph is
opaque, so the uniform Def-7.5 tree geometry (`RMRROuterUniformData algorithm`) is
not a field access off it.

This record is the §9.1 analogue of the §16 `Lemma161CompositionOutput.outputTree`: it bundles
the construction output `base` together with the outer tree geometry
`outputTree : RMRROuterUniformData base.algorithm`, from which the §9.6 composition data
(`Section96CompositionData.outerData`) is obtained.

`base` is the five-step construction output (Lemmas 8.4(1), 8.5(1), 8.5(4), 8.6(1)), whose
list-decoding input is the low-degree-test Theorem 18
(`theorem18_exists_candidates_for_all_oracles`), supplied via `ldData`. `outputTree` is the §10
RM-LPR base geometry carried through the five reshapes, with the §13 right-degree-reduced
per-label fiber card (`section13ReducedComposableGraph_labelFiberCard`) and the Def-7.5(5)
`completion_nodeVal_to_sat`. Because the bare `RMRRConstructionAlgorithm` record exposes no
tuple-uniform tree/codeword structure (its per-tuple `instanceOf tuple` graph is opaque, with a
*tuple-dependent* `Omega`/`A`/`B`), this geometry cannot be extracted by `rfl` from the
algorithm and is recorded separately in `outputTree`. -/
structure Lemma91OuterRMRRConstructionWithTree
    (c₀ : ℕ) (profile : RightDegreeReductionProfile)
    (input : Lemma91OuterRMRRConstructionInput c₀ profile) where
  /-- The five-step §9.1 construction output (Lemmas 8.4(1)/8.5(1)/8.5(4)/8.6(1), with the
  list-decoding input supplied via `ldData`). -/
  base : Lemma91OuterRMRRConstructionOutput c₀ profile input
  /-- The outer tree geometry over the produced algorithm: the
  §10/§13-through-reshapes structural-witness bundle (including
  `completion_nodeVal_to_sat`). -/
  outputTree : RMRROuterUniformData base.algorithm
  /-- The produced algorithm has outer depth `1` (re-exposed from `base.depth_eq` so that
  `lemma91OuterTreeReader` applies directly). -/
  outer_depth_eq_one : base.algorithm.params.depth = 1

end

end
end PCP.MRTwoQuery
