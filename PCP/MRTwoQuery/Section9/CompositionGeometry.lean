import PCP.MRTwoQuery.Section9.OuterTreeReader
import PCP.MRTwoQuery.Section9.InnerTreeReader

/-!
# §9.3: the §16 composition geometry

The §16 composition input `Lemma161CompositionInput`, used for Lemma 9.3 of Moshkovitz–Raz,
"Two Query PCP with Sub-Constant Error" (`lemma93_compositionBridge`), requires a
`geometry : Lemma161CompositionGeometry outer outerTree inner` relating the §9.1 outer
Reed-Muller right-reader construction (RM-RR, `RMRRConstructionAlgorithm`, with its Def-7.5
tree data `outerTree`) and the §9.2 inner Reed-Muller right+point-reader construction (RM-RPR,
`RMRPRConstructionAlgorithm`).

`Lemma161CompositionGeometry` (module `PCP.MRTwoQuery.RMRRTreeReader`) has data fields (the
domain/value equivalences, the queried-point slots, the inner codeword/evaluation maps, the
decoded-message transports) and law fields.

This file collects the data fields, together with facts about these maps, in the structure
`Lemma93GeometryData`, and builds the full `Lemma161CompositionGeometry` from it
(`lemma93CompositionGeometry`).  Each law of the geometry is a field of
`Lemma93GeometryData`, stated so that it matches the law verbatim:

* `innerEvalAtSlot_eq`, `innerMsgToOuterTarget_value`, `edgeQueriedPoint_spec`,
  `targetValueEquiv_factors` and `outerOmegaToLeaf_surjective` hold by definition of the
  maps (for the §9.1 outer reader, `omegaToLeaf` is the bijection
  `RMRROuterUniformData.omegaToLeafEquiv`);
* `innerCodeword_reads` gives the law `reading_consistency`, and
  `innerCodeword_treeConsistent` gives `satisfaction_consistency` (the §18 analogues in
  `PCP.MRTwoQuery.Section18.HonestGeometry` hold by `rfl` after `extractP_eq` and by the
  depth-1 φ-symbol node assignment);
* `outerCompletion` gives `outerPartialCompletion`, the greedy Def-7.5(5) completion
  producing a satisfying outer `σ`.  This is the Def-7.5(5) completeness of the §9.1 outer
  reader, which follows from the §10 base completeness; it is not a definitional fact.  The
  §16 analogue is `section16CheckedSelection_outerCompletion`.

The last three are the substantive content: constructing a `Lemma93GeometryData` requires
proving them.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open RegularTreeShape

/--
The data of the §16 composition geometry over a §9.1 outer RM-RR and a
§9.2 inner RM-RPR.

The data are the domain/value equivalences identifying the inner-source and outer-target
point and value types with the paper's common `𝔽^w` and `𝔽`, the edge-path queried points,
the block-slot map, the inner slot evaluator, and the inner codeword construction.  The
remaining fields are facts about these maps, from which `lemma93CompositionGeometry` obtains
the law fields of `Lemma161CompositionGeometry`.

Some of these facts hold by definition of the maps:
`innerMsgToOuterTarget_value` (the transport is pointwise the equivalence image),
`edgeQueriedPoint_spec` (the queried slot is the tree ancestor point), and
`innerEvalAtSlot_eq` (the slot evaluator agrees with the inner evaluator).
Others (`innerCodeword_reads`, `innerCodeword_treeConsistent`, `outerCompletion`) are
substantive.
-/
structure Lemma93GeometryData
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (inner : RMRPRConstructionAlgorithm) where
  /-- `D₁ = F^w`: inner source points are outer target points. -/
  innerSourceEquiv : inner.sourceDomain.Point ≃ outer.targetDomain.Point
  /-- Inner source values and outer target values are the same field. -/
  innerValueEquiv : inner.sourceDomain.Value ≃ outer.targetDomain.Value
  /-- Inner target values and outer source values are the same field `𝔽`. -/
  targetValueEquiv : inner.targetDomain.Value ≃ outer.sourceDomain.Value
  /-- The inner target point space is nonempty. -/
  targetPointNonempty : Nonempty inner.targetDomain.Point
  /-- The inner uniform label set `Ω_in` is nonempty. -/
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
  /-- The inner target-word slot evaluator, independent of the concrete right vertex. -/
  innerEvalAtSlot :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      inner.targetDomain.Decoded → Fin inner.tupleArity → inner.sourceDomain.Value
  /-- The honest inner-source codeword used on the right side of each outer right vertex. -/
  innerCodeword :
    (f : outer.sourceDomain.Encoded) →
      (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B → inner.sourceDomain.Encoded
  /-- The slot evaluator agrees with every inner right evaluator.  Holds by definition of
  `innerEvalAtSlot`, which reads the inner uniform evaluator. -/
  innerEvalAtSlot_eq :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (b : (inner.instanceOf tuple).evalGraph.base.graph.B)
      (σ : inner.targetDomain.Decoded)
      (j : Fin inner.tupleArity),
      innerEvalAtSlot tuple σ j =
        (inner.instanceOf tuple).evalGraph.base.eval b σ j
  /-- Pointwise transport of inner source decoded messages to the outer target.  Holds by
  definition of `innerMsgToOuterTarget`. -/
  innerMsgToOuterTarget_value :
    ∀ (fin : inner.sourceDomain.Decoded) (p : outer.targetDomain.Point),
      (innerMsgToOuterTarget fin).1 p =
        innerValueEquiv (fin.1 (innerSourceEquiv.symm p))
  /-- The edge-query slot is the corresponding outer tree ancestor point.  Holds by definition
  of `edgeQueriedPoint`, which reads the outer reader's `pointSpec`. -/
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
  /-- The composed reader's target/source `valueEquiv` factors through the inner Def-7.5(4)
  value transport.  Holds by definition of `targetValueEquiv`. -/
  targetValueEquiv_factors :
    ∀ (tupleIn : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (x : inner.targetDomain.Value),
      targetValueEquiv x =
        outerTree.valueEquiv (innerValueEquiv (inner.targetEvalValueEquiv tupleIn x))
  /-- **The Def-7.5(1) outer leaf labelling is onto.** The leaves of the
  outer satisfiability tree `T_{a_out}` are the outer reader labels `Ω_out`, so
  `outerTree.omegaToLeaf` is surjective.  For the §9.1 outer reader this is immediate: its
  `omegaToLeaf` is the bijection `Ω_out ≃ Leaf`
  (`lemma91OuterTreeReader` via `RMRROuterUniformData.omegaToLeafEquiv`), so
  `(omegaToLeafEquiv …).surjective` gives this field. -/
  outerOmegaToLeaf_surjective :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tuple).evalGraph.graph.A),
      Function.Surjective (outerTree.omegaToLeaf tuple a_out)
  /-- **The §16 encoding read law.** The inner
  codeword `innerCodeword f … b_out`, decoded and read at the queried point
  `innerSourceEquiv.symm (outerTree.targetEvalPoints … q)`, transported through
  `innerValueEquiv`/`outerTree.valueEquiv`, equals the outer encoding `f` at the outer tuple
  point.  For a §9.1/§9.2 pair the codeword is the honest concatenation of `f`'s
  projection (§10, Def-7.5(4)), so this holds by construction; the §18 version
  holds by `rfl` after `extractP_eq` (`PCP.MRTwoQuery.Section18.HonestGeometry`).  The
  geometry's `reading_consistency` law is this field. -/
  innerCodeword_reads :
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
  /-- **The §16 edge-path/leaf codeword tree-consistency.** For a satisfying outer left vertex
  `a_out` and inner point vertex `a_in`, the inner-codeword decodings along the outer
  satisfiability tree (path entries from each outgoing edge's right codeword at the edge-queried
  point; leaf entries from the same codeword at `pointAssoc a_in`) assemble into a single
  outer-tree node-value table.  For a §9.1/§9.2 pair this holds because the codewords are honest
  concatenations whose reads at the tree points are the node values (§16.1); the §18 version
  holds by the depth-1 φ-symbol node assignment (`PCP.MRTwoQuery.Section18.HonestGeometry`).
  The geometry's `satisfaction_consistency` law is this field. -/
  innerCodeword_treeConsistent :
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
  /-- **The §9.1 outer Def-7.5(5) greedy completion.**
  Given a node-value table `nodeVal` on the outer
  satisfiability tree `T_{a_out}` whose depth-`h` ancestor values match each selected inner
  codeword's reading at the outer tree point (the consistency hypothesis the §16 greedy step
  supplies), there is a satisfying outer assignment `σ` whose projection on every selected
  reader label recovers the transported inner message `innerMsgToOuterTarget f`.  This is the
  backward "all leaves agree ⟹ sat" direction of the §9.1 outer `sat_treeSat_iff` together
  with the Def-7.5(3) projection recovery: the Def-7.5(5) completeness of the §9.1 outer
  reader, which follows from the base completeness of the §10 Reed-Muller left+point-reader
  (RM-LPR), whose `encoding`/`uniformEncoding` field reconstructs σ from the consistent table.
  It is a substantive statement, not a definitional one, and matches the geometry's
  `outerPartialCompletion` law verbatim. -/
  outerCompletion :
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

/--
**The §9.3 §16-composition geometry.**

Builds `Lemma161CompositionGeometry outer outerTree inner` from the geometry `data`.

The data fields are those of `data`.  The laws `innerEvalAtSlot_eq`,
`innerMsgToOuterTarget_value`, `edgeQueriedPoint_spec`, `targetValueEquiv_factors` and
`outerOmegaToLeaf_surjective` are the corresponding fields of `data`.  The remaining laws are:
* `reading_consistency`, from `data.innerCodeword_reads`: the inner codeword's
  decoded value at the queried point, transported through the value equivalences, equals the
  outer encoding at that point;
* `satisfaction_consistency`, from `data.innerCodeword_treeConsistent`: for a
  satisfying outer left vertex, the inner codeword decodings along the outer tree assemble
  into a node-value table;
* `outerPartialCompletion`, the Def-7.5(5) completion step, from `data.outerCompletion`: a
  nonempty selection of inner codewords determines an outer tree node-value table (from the
  law's own hypothesis) from which a satisfying outer assignment is constructed.
-/
noncomputable def lemma93CompositionGeometry
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (inner : RMRPRConstructionAlgorithm)
    (data : Lemma93GeometryData outer outerTree inner) :
    Lemma161CompositionGeometry outer outerTree inner where
  innerSourceEquiv := data.innerSourceEquiv
  innerValueEquiv := data.innerValueEquiv
  targetValueEquiv := data.targetValueEquiv
  targetPointNonempty := data.targetPointNonempty
  omegaNonempty := data.omegaNonempty
  innerMsgToOuterTarget := data.innerMsgToOuterTarget
  edgeQueriedPoint := data.edgeQueriedPoint
  edgePathSlot := data.edgePathSlot
  innerEvalAtSlot := data.innerEvalAtSlot
  innerEvalAtSlot_eq := data.innerEvalAtSlot_eq
  innerCodeword := data.innerCodeword
  -- The §16 encoding read law is the field `innerCodeword_reads`.
  reading_consistency := data.innerCodeword_reads
  -- The §16 tree-satisfaction consistency law is the field `innerCodeword_treeConsistent`.
  satisfaction_consistency := data.innerCodeword_treeConsistent
  innerMsgToOuterTarget_value := data.innerMsgToOuterTarget_value
  -- The Def-7.5(5) greedy completion step: a selection of inner codewords (at most one per
  -- outer label) determines an outer-tree node-value table, and the Def-7.5(5) completeness
  -- `data.outerCompletion` turns it into a satisfying outer `σ` with
  -- `proj a_out σ ξ = innerMsgToOuterTarget f` on each selected label.
  outerPartialCompletion := fun tuple a_out Selected hfun hnode =>
    data.outerCompletion tuple a_out Selected hfun hnode
  edgeQueriedPoint_spec := data.edgeQueriedPoint_spec
  targetValueEquiv_factors := data.targetValueEquiv_factors
  -- Def-7.5(1) outer leaf-labelling surjectivity.
  outerOmegaToLeaf_surjective := data.outerOmegaToLeaf_surjective

end

end
end PCP.MRTwoQuery
