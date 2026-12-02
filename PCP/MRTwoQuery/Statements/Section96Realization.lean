import PCP.MRTwoQuery.Statements.Section96

/-!
# §9.6 balanced outer geometry, §16 geometry extraction, and Lemma 9.3 realization inputs

Part of the formalization of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error". This
file gives the balanced counterparts of the §9.6 outer-geometry lemmas, builds the §16
geometry-extraction datum `Lemma93GeometryExtractionData` over the §9.6-selected §9.1 outer and
§9.2 inner constructions (reading identity, tree consistency, and the outer completion of
Proposition 16.4), assembles `Lemma161CompositionInput` from `Section96CompositionData`, and
constructs `Section96Lemma93RealizationInputs` over the concrete outputs of the two constructions.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### §9.6 outer geometry over the balanced §9.1 construction

`_balanced` analogues of the §9.6 outer-geometry definitions and lemmas, built from the balanced
§9.1 outer construction (`section96RunOuterProducer_balanced` / `section96OuterData_of_balanced`),
which takes the hypothesis `Lemma82BalancedMaxDegreeMR21Data` in place of `ldData`.  Each follows
the corresponding unbalanced statement, using the balanced outer-geometry lemmas
(`lemma91_outerRMRR_{source,target}Domain_eq_rmCode_balanced`,
`lemma91Step3ValueEquiv_apply_heq_balanced`,
`lemma91OuterTreeReader_for_graphLabelEvalLaw_balanced`). -/

/-- Balanced counterpart of `section96GeometryOuter`: the RM-RR algorithm of the selected
balanced §9.1 outer construction, used in the §9.3/§9.5 geometry extraction. -/
noncomputable abbrev section96GeometryOuter_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRRConstructionAlgorithm :=
  (section96RunOuterProducer_balanced family sel balancedData).algorithm

/-- Balanced counterpart of `section96GeometryOuter_sourceDomain_eq_rmCode`: the §9.6-selected
balanced §9.1 outer algorithm's source domain is the §10 Reed-Muller code domain. -/
theorem section96GeometryOuter_sourceDomain_eq_rmCode_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    let := sel.toOuterRealization.snd.fieldF
    let := sel.toOuterRealization.snd.fintypeF
    let := sel.toOuterRealization.snd.decEqF
    (section96GeometryOuter_balanced family sel balancedData).sourceDomain =
      reedMullerFunctionDomain sel.toOuterRealization.snd.F
        sel.toOuterRealization.fst.source.dimension
        sel.toOuterRealization.fst.source.encodingDegree
        sel.toOuterRealization.fst.source.decodingDegree
        sel.toOuterRealization.fst.source.encodingDegree_le_decodingDegree :=
  lemma91_outerRMRR_sourceDomain_eq_rmCode_balanced family sel.toOuterRealization.fst
    sel.toOuterRealization.snd balancedData

/-- Balanced counterpart of `section96GeometryOuter_targetDomain_eq_rmCode`: the §9.6-selected
balanced §9.1 outer algorithm's target domain is the dim-4b power-reduced `𝒟̃` Reed-Muller code
domain. -/
theorem section96GeometryOuter_targetDomain_eq_rmCode_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    let := sel.toOuterRealization.snd.fieldF
    let := sel.toOuterRealization.snd.fintypeF
    let := sel.toOuterRealization.snd.decEqF
    (section96GeometryOuter_balanced family sel balancedData).targetDomain =
      reedMullerFunctionDomain sel.toOuterRealization.snd.F
        (4 * Nat.clog 2 ((sel.toOuterRealization.fst.tupleArity + 1) *
          sel.toOuterRealization.fst.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((sel.toOuterRealization.fst.tupleArity + 1) *
          sel.toOuterRealization.fst.source.encodingDegree + 1))
        (sel.toOuterRealization.fst.source.decodingDegree /
          ((sel.toOuterRealization.fst.tupleArity + 1) *
            sel.toOuterRealization.fst.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family sel.toOuterRealization.fst) :=
  lemma91_outerRMRR_targetDomain_eq_rmCode_balanced family sel.toOuterRealization.fst
    sel.toOuterRealization.snd balancedData

/-- Balanced counterpart of `section96GeometryOuterTree`: the outer tree-reader produced from
the selected balanced §9.1 bundle (`section96OuterData_of_balanced`). -/
noncomputable abbrev section96GeometryOuterTree_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRRTreeReaderData (section96GeometryOuter_balanced family sel balancedData) :=
  lemma91OuterTreeReader (section96GeometryOuter_balanced family sel balancedData)
    (section96RunOuterProducer_balanced family sel balancedData).depth_eq
    (section96OuterData_of_balanced family sel balancedData)

/-- Balanced counterpart of `section96GeometryOuterTree_valueEquiv_apply_heq`: the
§9.6-selected balanced outer tree-reader's value transport is a pure `F`-transport
(`HEq`-identity), via `lemma91Step3ValueEquiv_apply_heq_balanced`. -/
theorem section96GeometryOuterTree_valueEquiv_apply_heq_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (x : (section96GeometryOuter_balanced family sel balancedData).targetDomain.Value) :
    HEq ((section96GeometryOuterTree_balanced family sel balancedData).valueEquiv x) x :=
  lemma91Step3ValueEquiv_apply_heq_balanced family sel.toOuterRealization.fst
    sel.toOuterRealization.snd balancedData x

/-- Balanced counterpart of `section96GeometryOuterTree_graphLabelEvalLaw`: the §9.6-selected
balanced outer tree-reader carries the graph-label evaluation law proved in §9.1. -/
theorem section96GeometryOuterTree_graphLabelEvalLaw_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRRTreeReaderGraphLabelEvalLaw
      (section96GeometryOuter_balanced family sel balancedData)
      (section96GeometryOuterTree_balanced family sel balancedData) :=
  lemma91OuterTreeReader_for_graphLabelEvalLaw_balanced family
    sel.toOuterRealization.fst sel.toOuterRealization.snd balancedData

/--
The §16 composition geometry data `Lemma93GeometryData` over the §9.6-selected concrete
§9.1/§9.2 construction outputs, built from a geometry-extraction datum `geom`
(`section96GeometryExtractionData_of` constructs one).  The only field not copied from `geom` is
`outerOmegaToLeaf_surjective`, which follows from `RMRROuterUniformData.omegaToLeafEquiv`.

The graphs of both constructions are concrete: their source and target domains, evaluation maps
and tree-reader laws carry the Reed–Muller semantics the geometry needs.

1. Their source and target domains are `reedMullerFunctionDomain F · · ·`
   (`section96GeometryOuter/Inner_{source,target}Domain_eq_rmCode`).  So the domain/value
   equivalences (`innerSourceEquiv`/`innerValueEquiv`/`targetValueEquiv`) are
   `pointEquivOfEq`/`valueEquivOfEq` of those equalities, and `innerCodeword`'s polynomial
   witness `Classical.choose f.2` is available on the encoded set.

2. The graph `sat`/`proj`/`eval` are RM/polynomial evaluation by construction through the
   chain of constructions `§10 base → §8.4 power → §8.5 right-deg → §8.6 switch → §13 RM-RR`:
   * §10 base: `section10ComposableGraph.proj := fun _ σ ξ => fieldValueDecoded
     (section10Proj σ.1 ξ)` (`σ.1` read at `section10LabelPoint`),
     `eval := section10Eval scalars σ.1 j` (`σ.1` read at `section10TupleNodePoint`),
     `sat := fun _ _ => True` (RM-LR, Definition 7.1(1));
   * §8.4 power reduction (`lemma84_powerReduction`): the output is
     `{ input.algorithm with target := … }`, so `instanceOf` (hence `sat/proj/eval`) is
     inherited unchanged;
   * §8.5 right-degree reduction (`section13ReducedComposableGraph`):
     `sat := G.sat`, `proj := G.proj`, `eval := G.eval`; only the edge set changes;
   * §8.6 switching sides (`swapGraph`): `sat := swapSatPred G enum`
     (depth-1 tree consistency over the input graph's `proj`, see
     `swapSatPred_iff_allLeavesAgree`), `proj := swapProj G enum` (leaf restriction
     `fnRestrict σ i`), `eval := G.eval` (inherited, `swapEvalGraph`).

3. These graph-eval/RM-eval identities are recorded on the outer tree reader
   `section96GeometryOuterTree` (`lemma91OuterTreeReader … (section96OuterData_of …)`):
   `eval_targetEvalPoints` (Definition 7.5(4): `eval b σ j = valueEquiv (σ.1 (targetEvalPoints
   b j))`), `sat_treeSat_iff` (Definition 7.5(1): graph `sat` iff tree-consistency of
   `leafEvalOf`), `proj_eq_leaf` (Definition 7.5(3): graph `proj` = `leafProj`), and
   `RMRROuterUniformData.completion_nodeVal_to_sat` (Definition 7.5(5), greedy completion). -/
noncomputable def section96GeometryData_of
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (geom :
      Lemma93GeometryExtractionData
        (section96GeometryOuter family sel ldDataOuter)
        (section96GeometryOuterTree family sel ldDataOuter)
        (section96GeometryInner family sel ldDataInner)) :
    Lemma93GeometryData
      (section96GeometryOuter family sel ldDataOuter)
      (section96GeometryOuterTree family sel ldDataOuter)
      (section96GeometryInner family sel ldDataInner) where
  innerSourceEquiv := geom.innerSourceEquiv
  innerValueEquiv := geom.innerValueEquiv
  targetValueEquiv := geom.targetValueEquiv
  targetPointNonempty := geom.targetPointNonempty
  omegaNonempty := geom.omegaNonempty
  innerMsgToOuterTarget := geom.innerMsgToOuterTarget
  edgeQueriedPoint := geom.edgeQueriedPoint
  edgePathSlot := geom.edgePathSlot
  innerEvalAtSlot := geom.innerEvalAtSlot
  innerCodeword := geom.innerCodeword
  innerEvalAtSlot_eq := geom.innerEvalAtSlot_eq
  innerMsgToOuterTarget_value := geom.innerMsgToOuterTarget_value
  edgeQueriedPoint_spec := geom.edgeQueriedPoint_spec
  targetValueEquiv_factors := geom.targetValueEquiv_factors
  outerOmegaToLeaf_surjective := by
    intro tuple a_out
    exact ((section96OuterData_of family sel ldDataOuter).omegaToLeafEquiv tuple a_out).surjective
  innerCodeword_reads := geom.innerCodeword_reads
  innerCodeword_treeConsistent := geom.innerCodeword_treeConsistent
  outerCompletion := geom.outerCompletion

/-! ### The §16 geometry-extraction datum over the §9.6 constructions

This is the §16 geometry-extraction datum (Lemma 8.8 / Lemma 16.1 geometric realization) over
the §9.6-selected concrete §9.1 outer RM-RR / §9.2 inner RM-RPR constructions. The three
domain/value equivalences come from `section96GeometryInner_sourceDomain_eq_outer_targetDomain`
and its value counterpart; the structural fields and `innerCodeword` from the outer tree-reader
data and the `Classical.choose` polynomial witness; the three semantic fields
(`innerCodeword_reads`, `innerCodeword_treeConsistent`, `outerCompletion`) are the §16 encoding,
reading and satisfaction steps, the last one via `RMRROuterUniformData.completion_nodeVal_to_sat`.
-/

/-- The §9.2 inner construction's uniform label set `Ω_in` is nonempty.

The abstract `RMRPRUniformStructure` has a `labelEquiv tuple :
(instanceOf tuple).evalGraph.base.graph.Omega ≃ Omega` identifying concrete graph labels with the
fixed uniform label set.  An `Omega` element comes from a concrete graph edge: a concrete
tuple exists (`inner.sourcePointNonempty`), a concrete right/evaluating vertex exists
(`inner.uniformBNonempty`, transported to a base-graph `B` by `bEquiv.symm`), and that vertex has
positive right-degree (`output_rightDegree_eq` ▸ `params.degRight_pos`), so its incoming-edge
fiber is nonempty.  Any such edge carries a graph label, whose `labelEquiv` image is the desired
`Omega`. -/
theorem section96GeometryInner_omegaNonempty
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    Nonempty (section96GeometryInner family sel ldDataInner).uniform.Omega := by
  classical
  set inner := section96GeometryInner family sel ldDataInner with hinner
  obtain ⟨b0⟩ := inner.uniformBNonempty
  obtain ⟨p0⟩ := inner.sourcePointNonempty
  set tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point :=
    fun _ _ => p0 with htuple
  set b : (inner.instanceOf tuple).evalGraph.base.graph.B :=
    (inner.uniform.bEquiv tuple).symm b0 with hb
  have hdeg := inner.output_rightDegree_eq tuple b
  have hpos : 0 < Fintype.card {e : (inner.instanceOf tuple).evalGraph.base.graph.Edge //
      (inner.instanceOf tuple).evalGraph.base.graph.right e = b} := by
    have hp := inner.params.degRight_pos
    rw [← hdeg] at hp
    exact hp
  obtain ⟨e, _⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨inner.uniform.labelEquiv tuple
    ((inner.instanceOf tuple).evalGraph.base.graph.label e)⟩

/-- Enumeration of the incoming edges of an outer right vertex.  The `degRight` incoming
edges of a fixed outer right vertex `b`, indexed by `Fin degRight` via the right-degree
regularity `output_rightDegree_eq` (`rightDegreeAt b = Fintype.card {e // right e = b} =
degRight`).  This is the depth-1 inverse edge → (left, label) that the §16
`edgeQueriedPoint`/`edgePathSlot` need. -/
noncomputable def section96OuterIncomingEnum
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (tuple : Fin (section96GeometryOuter family sel ldDataOuter).tupleCount →
      Fin (section96GeometryOuter family sel ldDataOuter).tupleArity →
      (section96GeometryOuter family sel ldDataOuter).sourceDomain.Point)
    (b : ((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.B) :
    Fin (section96GeometryOuter family sel ldDataOuter).params.degRight ≃
      {e : ((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.Edge //
        ((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.right e = b} :=
  (Fintype.equivFinOfCardEq
    ((section96GeometryOuter family sel ldDataOuter).output_rightDegree_eq tuple b)).symm

/-- Depth-1 identification of path slots with `Fin degRight`.  With outer depth `1`
(`section96RunOuterProducer.depth_eq`), the §16 path-slot space `Fin (degRight * depth)`
collapses to `Fin degRight`. -/
noncomputable def section96OuterSlotEquiv
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    Fin ((section96GeometryOuter family sel ldDataOuter).params.degRight *
        (section96GeometryOuter family sel ldDataOuter).params.depth) ≃
      Fin (section96GeometryOuter family sel ldDataOuter).params.degRight :=
  finCongr (by rw [(section96RunOuterProducer family sel ldDataOuter).depth_eq, Nat.mul_one])

/-! ### The §16 reading identity (Lemma 16.1, encoding and reading)

The `innerCodeword` family is the outer B-vertex codeword `C_{B_out}(b_out) ∈ 𝒟₁_enc`
transported into `inner.sourceDomain` (which equals `outer.targetDomain` by
`section96GeometryInner_sourceDomain_eq_outer_targetDomain`), and its `reads` law is the outer
encoding's right-vertex read identity composed with `eval_targetEvalPoints`. -/

/-- The outer B-vertex codeword `C_{B_out}(b_out)`.  For an encoded source `f`, choose the outer
encoding's right-side assignment `C_B : B_out → 𝒟₁_enc` (the existential `encoding` property),
and read off the codeword at vertex `b_out`. -/
noncomputable def outerChosenCB
    (outer : RMRRConstructionAlgorithm)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (b : (outer.instanceOf tuple).evalGraph.graph.B) :
    outer.targetDomain.Encoded :=
  (Classical.choose ((Classical.choose_spec
    ((outer.instanceOf tuple).encoding f)))) b

/-- The chosen outer codeword reads `f` at the target evaluation points.  Specialising the
outer encoding's right-vertex `VertexReads` to an incoming edge of `b`, then rewriting the graph
`eval` via Definition 7.5(4) `eval_targetEvalPoints`, gives the paper's Reading identity
`valueEquiv (C_{B_out}(b).1 (targetEvalPoints b q)) = f.1 (tuple (tupleIndex b) q)`. -/
theorem outerChosenCB_reads
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (b : (outer.instanceOf tuple).evalGraph.graph.B)
    (q : Fin outer.tupleArity)
    (e : (outer.instanceOf tuple).evalGraph.graph.Edge)
    (he : (outer.instanceOf tuple).evalGraph.graph.right e = b) :
    outerTree.valueEquiv
        ((FunctionDomain.encodedToDecoded outer.targetDomain
            (outerChosenCB outer tuple f b)).1
          (outerTree.targetEvalPoints tuple b q)) =
      f.1 (tuple ((outer.instanceOf tuple).evalGraph.tupleIndex b) q) := by
  classical
  -- Unpack the existential encoding at the chosen `CA`, `CB`.
  set CA := Classical.choose ((outer.instanceOf tuple).encoding f) with hCA
  set CB := Classical.choose (Classical.choose_spec ((outer.instanceOf tuple).encoding f)) with hCB
  have hspec := Classical.choose_spec (Classical.choose_spec ((outer.instanceOf tuple).encoding f))
  -- The encoding's read identity at edge `e` (right-vertex reads `f`).
  have hread := (hspec e).2
  -- `EdgeReadsUnder` for the right reader is the right-vertex read identity.
  have hvertex :
      (outer.instanceOf tuple).evalGraph.eval
          ((outer.instanceOf tuple).evalGraph.graph.right e)
          (FunctionDomain.encodedToDecoded outer.targetDomain
            (CB ((outer.instanceOf tuple).evalGraph.graph.right e))) q =
        (FunctionDomain.encodedToDecoded outer.sourceDomain f).1
          (tuple ((outer.instanceOf tuple).evalGraph.tupleIndex
            ((outer.instanceOf tuple).evalGraph.graph.right e)) q) :=
    hread q
  -- Rewrite the graph eval via Definition 7.5(4).
  rw [outerTree.eval_targetEvalPoints tuple
      ((outer.instanceOf tuple).evalGraph.graph.right e)
      (FunctionDomain.encodedToDecoded outer.targetDomain
        (CB ((outer.instanceOf tuple).evalGraph.graph.right e))) q] at hvertex
  subst he
  simpa only [outerChosenCB, hCB,
    FunctionDomain.encodedToDecoded] using hvertex

/-- Transport cancellation for the inner codeword.  Let `hkey : inner.sourceDomain =
outer.targetDomain`, and let the inner codeword be `encodedEquivOfEq hkey.symm (C_{B_out}(b))`.
Evaluating it (through the value transport `valueEquivOfEq hkey` and the point transport
`(pointEquivOfEq hkey).symm`) at an outer target-evaluation point recovers the outer codeword's
evaluation.  This is the transport-cancellation half of the paper's Reading identity, stated
for a variable equality so that the `hkey.symm`/`hkey` transports cancel by `subst`. -/
theorem innerCodewordTransport_eval
    {Din Dout : FunctionDomain} (hkey : Din = Dout)
    (cb : Dout.Encoded) (p : Dout.Point) :
    (FunctionDomain.valueEquivOfEq hkey)
        ((FunctionDomain.encodedToDecoded Din
            (FunctionDomain.encodedEquivOfEq hkey.symm cb)).1
          ((FunctionDomain.pointEquivOfEq hkey).symm p)) =
      (FunctionDomain.encodedToDecoded Dout cb).1 p := by
  subst hkey; rfl

/-- The chosen outer A-side codeword: the left/query assignment `C_{A_out}` chosen from the §9.1
outer construction's encoding property for `f` (same choice as `outerChosenCB`). -/
noncomputable def outerChosenCA
    (outer : RMRRConstructionAlgorithm)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (a : (outer.instanceOf tuple).evalGraph.graph.A) :
    (outer.instanceOf tuple).SigmaA.Encoded :=
  (Classical.choose ((outer.instanceOf tuple).encoding f)) a

/-- The chosen A-codeword satisfies `sat` at every left vertex with an outgoing edge, by the
encoding's per-edge satisfaction (`SatisfiesEdgeUnder`). -/
theorem outerChosenCA_sat
    (outer : RMRRConstructionAlgorithm)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (e : (outer.instanceOf tuple).evalGraph.graph.Edge) :
    (outer.instanceOf tuple).evalGraph.graph.sat
      ((outer.instanceOf tuple).evalGraph.graph.left e)
      (FunctionDomain.encodedToDecoded (outer.instanceOf tuple).SigmaA
        (outerChosenCA outer tuple f ((outer.instanceOf tuple).evalGraph.graph.left e))) := by
  classical
  have hspec := Classical.choose_spec (Classical.choose_spec ((outer.instanceOf tuple).encoding f))
  exact ((hspec e).1).1

/-- The chosen B-codeword is the projection of the chosen A-codeword along the edge label, by
the encoding's per-edge `proj = C_B` identity (paper: `C_{B_out}(b_out) = proj a_out C_A ξ_out`). -/
theorem outerChosenCB_eq_proj
    (outer : RMRRConstructionAlgorithm)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (e : (outer.instanceOf tuple).evalGraph.graph.Edge) :
    (outer.instanceOf tuple).evalGraph.graph.proj
        ((outer.instanceOf tuple).evalGraph.graph.left e)
        (FunctionDomain.encodedToDecoded (outer.instanceOf tuple).SigmaA
          (outerChosenCA outer tuple f ((outer.instanceOf tuple).evalGraph.graph.left e)))
        ((outer.instanceOf tuple).evalGraph.graph.label e) =
      FunctionDomain.encodedToDecoded outer.targetDomain
        (outerChosenCB outer tuple f ((outer.instanceOf tuple).evalGraph.graph.right e)) := by
  classical
  have hspec := Classical.choose_spec (Classical.choose_spec ((outer.instanceOf tuple).encoding f))
  exact ((hspec e).1).2

/-- The chosen B-codeword depends only on the edge's reader leaf at a fixed `a_out`.
If two outgoing edges `e₁, e₂` of `a_out` carry the same reader leaf
`omegaToLeaf a_out (readerOmega (label ·))`, then `C_{B_out}(right e₁) = C_{B_out}(right e₂)`.
The §16 final-level node value relies on this (paper: `σ₂(ξ_out)` is single-valued per
`ξ_out`); it follows from the encoding's `proj = C_B` identity and reader-label/leaf injectivity. -/
theorem outerChosenCB_leaf_welldef
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (e₁ e₂ : (outer.instanceOf tuple).evalGraph.graph.Edge)
    (hl₁ : (outer.instanceOf tuple).evalGraph.graph.left e₁ = a)
    (hl₂ : (outer.instanceOf tuple).evalGraph.graph.left e₂ = a)
    (hleaf : outerTree.omegaToLeaf tuple a
          (outerTree.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e₁)) =
        outerTree.omegaToLeaf tuple a
          (outerTree.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e₂))) :
    outerChosenCB outer tuple f ((outer.instanceOf tuple).evalGraph.graph.right e₁) =
      outerChosenCB outer tuple f ((outer.instanceOf tuple).evalGraph.graph.right e₂) := by
  classical
  -- Same leaf ⟹ same reader label ⟹ same graph label.
  have hlabel : (outer.instanceOf tuple).evalGraph.graph.label e₁ =
      (outer.instanceOf tuple).evalGraph.graph.label e₂ :=
    outerTree.readerOmega_injective tuple
      (outerTree.omegaToLeaf_injective tuple a hleaf)
  -- `C_B(right eᵢ) = proj a (CA a) (label eᵢ)` (`encodedToDecoded` images), and the labels agree.
  have h1 := outerChosenCB_eq_proj outer tuple f e₁
  have h2 := outerChosenCB_eq_proj outer tuple f e₂
  rw [hl₁] at h1
  rw [hl₂] at h2
  -- Decoded images of the chosen B-codewords agree; `encodedToDecoded` is injective on the
  -- underlying function, so the encoded witnesses agree.
  have hdec :
      FunctionDomain.encodedToDecoded outer.targetDomain
          (outerChosenCB outer tuple f ((outer.instanceOf tuple).evalGraph.graph.right e₁)) =
        FunctionDomain.encodedToDecoded outer.targetDomain
          (outerChosenCB outer tuple f ((outer.instanceOf tuple).evalGraph.graph.right e₂)) := by
    rw [← h1, ← h2, hlabel]
  apply Subtype.ext
  have := congrArg (fun σ : outer.targetDomain.Decoded => σ.1) hdec
  simpa [FunctionDomain.encodedToDecoded] using this

/-- Condition 1 of tree consistency: the chosen B-codeword evaluated at an ancestor point is the
outer `leafEvalOf` table.  Combining the encoding's `C_B = proj a (CA a) (label e)` with the
Definition 7.5 graph-label codeword-evaluation law (`GraphLabelEvalLaw`) gives, for an outgoing
edge `e_out` of `a_out`:
`(C_{B_out}(right e_out)).1 (pointSpec a_out (omegaToLeaf (readerOmega (label e_out))) h)
   = leafEvalOf a_out (CA a_out) (omegaToLeaf (readerOmega (label e_out))) h`. -/
theorem outerChosenCB_pointSpec_eq_leafEvalOf
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (hlaw : RMRRTreeReaderGraphLabelEvalLaw outer outerTree)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (f : outer.sourceDomain.Encoded)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (e_out : (outer.instanceOf tuple).evalGraph.graph.Edge)
    (hl : (outer.instanceOf tuple).evalGraph.graph.left e_out = a)
    (h : Fin outer.params.depth) :
    (FunctionDomain.encodedToDecoded outer.targetDomain
          (outerChosenCB outer tuple f ((outer.instanceOf tuple).evalGraph.graph.right e_out))).1
        (outerTree.pointSpec tuple a
          (outerTree.omegaToLeaf tuple a
            (outerTree.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out))) h) =
      outerTree.leafEvalOf tuple a
        (FunctionDomain.encodedToDecoded (outer.instanceOf tuple).SigmaA
          (outerChosenCA outer tuple f a))
        (outerTree.omegaToLeaf tuple a
          (outerTree.readerOmega tuple ((outer.instanceOf tuple).evalGraph.graph.label e_out)))
        ⟨h.1, by rw [outerTree.treeShape_depth_eq tuple a]; exact h.2⟩ := by
  classical
  -- `C_B(right e_out) = proj a (CA a) (label e_out)`.
  have hproj := outerChosenCB_eq_proj outer tuple f e_out
  rw [hl] at hproj
  rw [← hproj]
  exact hlaw tuple a
    (FunctionDomain.encodedToDecoded (outer.instanceOf tuple).SigmaA
      (outerChosenCA outer tuple f a))
    ((outer.instanceOf tuple).evalGraph.graph.label e_out) h

/-- Forward transport of the inner codeword's evaluation.  Evaluating the transported
inner codeword `encodedEquivOfEq hkey.symm cb` at a point `q ∈ Din.Point` (through the
value transport) recovers the outer codeword evaluated at `pointEquivOfEq hkey q ∈ Dout.Point`.
The condition-2 (final-level) analogue of `innerCodewordTransport_eval`. -/
theorem innerCodewordTransport_eval_forward
    {Din Dout : FunctionDomain} (hkey : Din = Dout)
    (cb : Dout.Encoded) (q : Din.Point) :
    (FunctionDomain.valueEquivOfEq hkey)
        ((FunctionDomain.encodedToDecoded Din
            (FunctionDomain.encodedEquivOfEq hkey.symm cb)).1 q) =
      (FunctionDomain.encodedToDecoded Dout cb).1
        (FunctionDomain.pointEquivOfEq hkey q) := by
  subst hkey; rfl

/-- The depth-1 root node `nodeAt leaf ⟨0⟩` is leaf-independent: its prefix domain is `Fin 0`. -/
theorem section96OuterCompletion_rootNode_eq
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a_out : (outer.instanceOf tuple).evalGraph.graph.A)
    (leaf leaf' : (outerTree.treeShape tuple a_out).Leaf)
    (hbnd : (0 : ℕ) < (outerTree.treeShape tuple a_out).depth + 1) :
    (outerTree.treeShape tuple a_out).nodeAt leaf ⟨0, hbnd⟩ =
      (outerTree.treeShape tuple a_out).nodeAt leaf' ⟨0, hbnd⟩ := by
  -- the depth-0 prefix is the empty function `Fin 0 → Branch`, leaf-independent.
  simp only [RegularTreeShape.nodeAt]
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  exact absurd j.2 (Nat.not_lt_zero j.1)

/-- Per-image-leaf root value of the per-label completion σ equals the common `rootVal`
(`= nodeVal(root)`).  On a selected label it is the committed message's value (via `hnode`); on a
non-selected label it is the constant fallback `rootVal` (via `hconstMsg`); the depth-1 root node is
leaf-independent (`section96OuterCompletion_rootNode_eq`). -/
theorem section96OuterCompletion_leafEvalOf_eq_rootVal
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (innerSrc : FunctionDomain)
    (innerSourceEquiv : innerSrc.Point ≃ outer.targetDomain.Point)
    (innerValueEquiv : innerSrc.Value ≃ outer.targetDomain.Value)
    (innerMsgToOuterTarget : innerSrc.Decoded → outer.targetDomain.Decoded)
    (hmsgval : ∀ (fin : innerSrc.Decoded) (p : outer.targetDomain.Point),
      (innerMsgToOuterTarget fin).1 p = innerValueEquiv (fin.1 (innerSourceEquiv.symm p)))
    (constMsg : outer.targetDomain.Value → outer.targetDomain.Decoded)
    (hconstMsg : ∀ (v : outer.targetDomain.Value) (p : outer.targetDomain.Point),
      (constMsg v).1 p = v)
    (hlaw : RMRRTreeReaderGraphLabelEvalLaw outer outerTree)
    (hdepth : outer.params.depth = 1)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a_out : (outer.instanceOf tuple).evalGraph.graph.A)
    (htsd : (outerTree.treeShape tuple a_out).depth = 1)
    (Selected : outerTree.Omega → innerSrc.Decoded → Prop)
    (nodeVal : (outerTree.treeShape tuple a_out).Node → outer.targetDomain.Value)
    (hnode : ∀ xi_out f, Selected xi_out f →
      ∀ h : Fin outer.params.depth,
        innerValueEquiv
            (f.1 (innerSourceEquiv.symm
              (outerTree.pointSpec tuple a_out
                (outerTree.omegaToLeaf tuple a_out xi_out) h))) =
          nodeVal ((outerTree.treeShape tuple a_out).nodeAt
            (outerTree.omegaToLeaf tuple a_out xi_out)
            ⟨h.1, by rw [outerTree.treeShape_depth_eq tuple a_out]; exact Nat.lt_succ_of_lt h.2⟩))
    (rootVal : outer.targetDomain.Value)
    (g : (outer.instanceOf tuple).evalGraph.graph.Omega → outer.targetDomain.Decoded)
    (hg_sel : ∀ ξ (hξ : ∃ f, Selected (outerTree.readerOmega tuple ξ) f),
      g ξ = innerMsgToOuterTarget hξ.choose)
    (hg_unsel : ∀ ξ, ¬ (∃ f, Selected (outerTree.readerOmega tuple ξ) f) →
      g ξ = constMsg rootVal)
    (σ : (outer.instanceOf tuple).SigmaA.Decoded)
    (hσ : ∀ ξ, outerTree.leafProj tuple a_out σ ξ = g ξ)
    (hrootVal : ∀ xi : outerTree.Omega,
      rootVal = nodeVal ((outerTree.treeShape tuple a_out).nodeAt
        (outerTree.omegaToLeaf tuple a_out xi) ⟨0, by rw [htsd]; norm_num⟩))
    (ω : (outer.instanceOf tuple).evalGraph.graph.Omega)
    (h : Fin (outerTree.treeShape tuple a_out).depth) :
    outerTree.leafEvalOf tuple a_out σ
        (outerTree.omegaToLeaf tuple a_out (outerTree.readerOmega tuple ω)) h = rootVal := by
  classical
  -- `h.1 = 0` (depth 1).
  have hh0 : h.1 = 0 := by have := h.2; omega
  have hhd : h.1 < outer.params.depth := by rw [hdepth]; omega
  set hF : Fin outer.params.depth := ⟨h.1, hhd⟩ with hhF
  -- GraphLabelEvalLaw (backward): leafEvalOf = (proj a σ ω).1 (pointSpec ...).
  rw [show h = ⟨hF.1, by rw [outerTree.treeShape_depth_eq tuple a_out]; exact hF.2⟩ from by
        apply Fin.ext; rfl,
      ← hlaw tuple a_out σ ω hF, outerTree.proj_eq_leaf tuple a_out σ ω, hσ ω]
  by_cases hξ : ∃ f, Selected (outerTree.readerOmega tuple ω) f
  · -- selected: committed message; value = nodeVal(root) via `hnode` for the chosen `f`.
    rw [hg_sel ω hξ, hmsgval]
    have := hnode (outerTree.readerOmega tuple ω) hξ.choose hξ.choose_spec hF
    rw [this, hrootVal (outerTree.readerOmega tuple ω)]
    congr 2
    apply Fin.ext; exact hh0
  · -- not selected: constant fallback at `rootVal`.
    rw [hg_unsel ω hξ, hconstMsg]

/-- The constant-message completion (no selected labels): every leaf root value is the constant. -/
theorem section96OuterCompletion_constLeafEvalOf
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (constMsg : outer.targetDomain.Value → outer.targetDomain.Decoded)
    (hconstMsg : ∀ (v : outer.targetDomain.Value) (p : outer.targetDomain.Point),
      (constMsg v).1 p = v)
    (hlaw : RMRRTreeReaderGraphLabelEvalLaw outer outerTree)
    (hdepth : outer.params.depth = 1)
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a_out : (outer.instanceOf tuple).evalGraph.graph.A)
    (htsd : (outerTree.treeShape tuple a_out).depth = 1)
    (v0 : outer.targetDomain.Value)
    (σ : (outer.instanceOf tuple).SigmaA.Decoded)
    (hσ : ∀ ξ, outerTree.leafProj tuple a_out σ ξ = constMsg v0)
    (ω : (outer.instanceOf tuple).evalGraph.graph.Omega)
    (h : Fin (outerTree.treeShape tuple a_out).depth) :
    outerTree.leafEvalOf tuple a_out σ
        (outerTree.omegaToLeaf tuple a_out (outerTree.readerOmega tuple ω)) h = v0 := by
  classical
  have hhd : h.1 < outer.params.depth := by
    have := h.2; rw [hdepth]; omega
  set hF : Fin outer.params.depth := ⟨h.1, hhd⟩ with hhF
  rw [show h = ⟨hF.1, by rw [outerTree.treeShape_depth_eq tuple a_out]; exact hF.2⟩ from by
        apply Fin.ext; rfl,
      ← hlaw tuple a_out σ ω hF, outerTree.proj_eq_leaf tuple a_out σ ω, hσ ω, hconstMsg]

/--
The §16 outer completion (Proposition 16.4, the satisfaction step), for a depth-1 outer reader.

Given the §9.1 outer tree-reader `outerTree` carrying:
* the Definition 7.5(3) function-space projection surjectivity `hsurj` (`leafProjSurj`: every
  per-label `g : Ω → 𝒟̃_dec` is realized by some decoded `σ` with `proj a σ ξ = g ξ`),
* the constant-message datum `constMsg`/`hconstMsg` (the RM completion),
* the graph-label evaluation law `hlaw`, and the Definition 7.5(1) carrier surjectivities
  (`hReaderSurj` reader labels onto `Ω_out`, `hLeafSurj` `omegaToLeaf` onto the tree leaves),
* the depth-1 fact `hdepth` and a value carrier `innerValueEquiv`/`innerSourceEquiv` with the
  per-target-message readout law `hmsgval`,

there is a satisfying outer `σ` whose Definition 7.5(3) projection on every selected label is the
committed target message `innerMsgToOuterTarget f` (Proposition 16.4(a)+(b)).  The projection is
the per-label `g ξ`, not a single default message, and `sat` holds because at depth 1 every
leaf's root value equals the common `nodeVal(root)`: `innerMsgToOuterTarget f` on selected leaves
(via `hnode`) and the constant `nodeVal(root)` on the rest. -/
theorem section96OuterCompletion_generic
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (innerSrc : FunctionDomain)
    (innerSourceEquiv : innerSrc.Point ≃ outer.targetDomain.Point)
    (innerValueEquiv : innerSrc.Value ≃ outer.targetDomain.Value)
    (innerMsgToOuterTarget : innerSrc.Decoded → outer.targetDomain.Decoded)
    (hmsgval : ∀ (fin : innerSrc.Decoded) (p : outer.targetDomain.Point),
      (innerMsgToOuterTarget fin).1 p = innerValueEquiv (fin.1 (innerSourceEquiv.symm p)))
    (constMsg : outer.targetDomain.Value → outer.targetDomain.Decoded)
    (hconstMsg : ∀ (v : outer.targetDomain.Value) (p : outer.targetDomain.Point),
      (constMsg v).1 p = v)
    (hsurj : RMRRTreeReaderLeafProjSurjective outer outerTree)
    (hlaw : RMRRTreeReaderGraphLabelEvalLaw outer outerTree)
    (hReaderSurj : ∀ tuple, Function.Surjective (outerTree.readerOmega tuple))
    (hLeafSurj : ∀ tuple a, Function.Surjective (outerTree.omegaToLeaf tuple a))
    (targetValueNonempty : Nonempty outer.targetDomain.Value)
    (hdepth : outer.params.depth = 1) :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tuple).evalGraph.graph.A)
      (Selected : outerTree.Omega → innerSrc.Decoded → Prop),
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
              innerMsgToOuterTarget f := by
  classical
  intro tuple a_out Selected hfun himpl
  have htsd : (outerTree.treeShape tuple a_out).depth = 1 := by
    rw [outerTree.treeShape_depth_eq tuple a_out, hdepth]
  have : Nonempty (outerTree.treeShape tuple a_out).Leaf := inferInstance
  -- If some label is selected, the unselected labels get the constant message at the common
  -- root value `nodeVal(root)`; otherwise every label gets the same constant message.
  by_cases hex : ∃ xi_out f, Selected xi_out f
  · obtain ⟨nodeVal, hnode⟩ := himpl hex
    obtain ⟨xi0, f0, hsel0⟩ := hex
    set rootVal : outer.targetDomain.Value :=
      nodeVal ((outerTree.treeShape tuple a_out).nodeAt
        (outerTree.omegaToLeaf tuple a_out xi0)
        ⟨0, by rw [htsd]; norm_num⟩) with hrootVal0
    -- the root node is leaf-independent (depth-1), so `rootVal` reads the same node for any label.
    have hrootVal : ∀ xi : outerTree.Omega,
        rootVal = nodeVal ((outerTree.treeShape tuple a_out).nodeAt
          (outerTree.omegaToLeaf tuple a_out xi) ⟨0, by rw [htsd]; norm_num⟩) := by
      intro xi
      rw [hrootVal0]
      exact congrArg nodeVal
        (section96OuterCompletion_rootNode_eq outer outerTree tuple a_out
          (outerTree.omegaToLeaf tuple a_out xi0) (outerTree.omegaToLeaf tuple a_out xi)
          (by rw [htsd]; norm_num))
    -- the per-label family `g`: committed message on selected labels, constant fallback elsewhere.
    set g : (outer.instanceOf tuple).evalGraph.graph.Omega → outer.targetDomain.Decoded :=
      fun ξ => if hξ : ∃ f, Selected (outerTree.readerOmega tuple ξ) f then
        innerMsgToOuterTarget hξ.choose else constMsg rootVal with hg
    have hg_sel : ∀ ξ (hξ : ∃ f, Selected (outerTree.readerOmega tuple ξ) f),
        g ξ = innerMsgToOuterTarget hξ.choose := by
      intro ξ hξ; simp only [hg, dite_eq_left hξ]
    have hg_unsel : ∀ ξ, ¬ (∃ f, Selected (outerTree.readerOmega tuple ξ) f) →
        g ξ = constMsg rootVal := by
      intro ξ hξ; simp only [hg, dite_eq_right hξ]
    obtain ⟨σ, hσ⟩ := hsurj tuple a_out g
    refine ⟨σ, ?_, ?_⟩
    · -- sat: depth-1 ⟹ all leaves agree on the root value.
      rw [outerTree.sat_treeSat_iff tuple a_out σ]
      refine treeConsistent_of_depth_one_all_agree htsd ?_
      intro ξleaf ξleaf' h
      -- reduce both leaves to image leaves `omegaToLeaf (readerOmega ω)`.
      obtain ⟨leafCarrier, rfl⟩ := hLeafSurj tuple a_out ξleaf
      obtain ⟨ω, rfl⟩ := hReaderSurj tuple leafCarrier
      obtain ⟨leafCarrier', rfl⟩ := hLeafSurj tuple a_out ξleaf'
      obtain ⟨ω', rfl⟩ := hReaderSurj tuple leafCarrier'
      -- both leaf root values equal `rootVal` (the common nodeVal root).
      rw [section96OuterCompletion_leafEvalOf_eq_rootVal outer outerTree innerSrc innerSourceEquiv
            innerValueEquiv innerMsgToOuterTarget hmsgval constMsg hconstMsg hlaw hdepth
            tuple a_out htsd Selected nodeVal hnode rootVal g hg_sel hg_unsel σ hσ hrootVal ω h,
        section96OuterCompletion_leafEvalOf_eq_rootVal outer outerTree innerSrc innerSourceEquiv
            innerValueEquiv innerMsgToOuterTarget hmsgval constMsg hconstMsg hlaw hdepth
            tuple a_out htsd Selected nodeVal hnode rootVal g hg_sel hg_unsel σ hσ hrootVal ω' h]
    · -- per-label projection on selected labels.
      intro ξ f hsel
      rw [outerTree.proj_eq_leaf tuple a_out σ ξ, hσ ξ]
      -- `g ξ = innerMsgToOuterTarget (choice)`; `choice = f` by functionality.
      have hξ : ∃ f', Selected (outerTree.readerOmega tuple ξ) f' := ⟨f, hsel⟩
      rw [hg_sel ξ hξ]
      congr 1
      exact hfun _ _ _ hξ.choose_spec hsel
  · -- no selected label: the per-label conclusion is vacuous; build a satisfying σ via the
    -- constant fallback (every leaf projects to the same constant message).
    obtain ⟨σ, hσ⟩ := hsurj tuple a_out (fun _ => constMsg (Classical.choice targetValueNonempty))
    refine ⟨σ, ?_, ?_⟩
    · rw [outerTree.sat_treeSat_iff tuple a_out σ]
      refine treeConsistent_of_depth_one_all_agree htsd ?_
      intro ξleaf ξleaf' h
      obtain ⟨leafCarrier, rfl⟩ := hLeafSurj tuple a_out ξleaf
      obtain ⟨ω, rfl⟩ := hReaderSurj tuple leafCarrier
      obtain ⟨leafCarrier', rfl⟩ := hLeafSurj tuple a_out ξleaf'
      obtain ⟨ω', rfl⟩ := hReaderSurj tuple leafCarrier'
      rw [section96OuterCompletion_constLeafEvalOf outer outerTree constMsg hconstMsg hlaw hdepth
            tuple a_out htsd (Classical.choice targetValueNonempty) σ hσ ω h,
        section96OuterCompletion_constLeafEvalOf outer outerTree constMsg hconstMsg hlaw hdepth
            tuple a_out htsd (Classical.choice targetValueNonempty) σ hσ ω' h]
    · intro ξ f hsel
      exact absurd ⟨_, _, hsel⟩ hex

/-- The σ-reconstruction controlling projections (Proposition 18.4(a)), from the generic outer
tree-reader laws.

Given a functional per-label selection `Selected` whose codewords are consistent with the
node-value table `na` along every selected leaf path, there is a single decoded outer
assignment `σ` that (i) re-reads `na` along all ancestor paths (`leafEvalOf`) and (ii) projects
each selected label to its selected message (`leafProj`).

This reconstruction works at any depth, as the §9.3 composed RM-RR (depth 2) requires; unlike
`section96OuterCompletion_generic` it does not need `depth = 1`.  The per-label interpolant for
non-selected labels is recovered from `reconstruct` itself: the σ₀ that `reconstruct` builds for
`na` already re-reads `na`, so its leaf projection `leafProj a σ₀ ω` interpolates `na` along ω's
path (via `graphLabelEval` + `proj_eq_leaf`).  The final `σ` is then built by `leafProjSurj` from
the per-label family that uses the selected message on selected labels (controlling `leafProj`)
and the recovered interpolant `leafProj a σ₀ ω` elsewhere (still re-reading `na` because the
selected messages are `na`-consistent by hypothesis).  `omegaToLeafSurj` extends the image-leaf
re-read to all leaves. -/
theorem rmrrTreeReader_reconstructProj_of_laws
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (hLaw : RMRRTreeReaderGraphLabelEvalLaw outer outerTree)
    (hReconstruct : RMRRTreeReaderReconstructLaw outer outerTree)
    (hSurj : RMRRTreeReaderLeafProjSurjective outer outerTree)
    (hOmega : RMRRTreeReaderOmegaToLeafSurj outer outerTree) :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a : (outer.instanceOf tuple).evalGraph.graph.A)
      (Selected : outerTree.Omega → outer.targetDomain.Decoded → Prop)
      (na : (outerTree.treeShape tuple a).Node → outer.targetDomain.Value),
      (∀ xi f g, Selected xi f → Selected xi g → f = g) →
      (∀ xi f, Selected xi f → ∀ h : Fin outer.params.depth,
        f.1 (outerTree.pointSpec tuple a (outerTree.omegaToLeaf tuple a xi) h)
          = na ((outerTree.treeShape tuple a).nodeAt (outerTree.omegaToLeaf tuple a xi)
              ⟨h.1, by rw [outerTree.treeShape_depth_eq tuple a]; exact Nat.lt_succ_of_lt h.2⟩)) →
      ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
        (∀ (ξ : (outerTree.treeShape tuple a).Leaf)
            (h : Fin (outerTree.treeShape tuple a).depth),
          outerTree.leafEvalOf tuple a σ ξ h =
            na ((outerTree.treeShape tuple a).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)) ∧
        (∀ (ξ : (outer.instanceOf tuple).evalGraph.graph.Omega)
            (f : outer.targetDomain.Decoded),
          Selected (outerTree.readerOmega tuple ξ) f →
            outerTree.leafProj tuple a σ ξ = f) := by
  classical
  intro tuple a Selected na hfun hnode
  -- Step 1: `reconstruct` gives a σ₀ re-reading `na` at all leaves.
  obtain ⟨σ₀, hσ₀⟩ := hReconstruct tuple a na
  -- Step 2: the per-label family — selected message where selected, recovered interpolant else.
  set g : (outer.instanceOf tuple).evalGraph.graph.Omega → outer.targetDomain.Decoded :=
    fun ξ => if hξ : ∃ f, Selected (outerTree.readerOmega tuple ξ) f then hξ.choose
      else outerTree.leafProj tuple a σ₀ ξ with hg
  -- Step 3: realize `g` by a single decoded `σ` (`leafProj a σ ξ = g ξ`).
  obtain ⟨σ, hσ⟩ := hSurj tuple a g
  refine ⟨σ, ?_, ?_⟩
  · -- (i) na-reread, for all leaves (reduced to image leaves via `omegaToLeafSurj`).
    intro ζ h
    obtain ⟨ω, hω⟩ := hOmega tuple a ζ
    subst hω
    have hlt : h.1 < outer.params.depth := by
      rw [← outerTree.treeShape_depth_eq tuple a]; exact h.2
    set h' : Fin outer.params.depth := ⟨h.1, hlt⟩ with hh'
    -- `leafEvalOf σ (omegaToLeaf (readerOmega ω)) h = (proj a σ ω).1 (pointSpec …)`.
    rw [← hLaw tuple a σ ω h']
    rw [outerTree.proj_eq_leaf tuple a σ ω, hσ ω]
    -- now reduce `(g ω).1 (pointSpec …)` to `na (nodeAt …)` by cases on selection.
    by_cases hex : ∃ f, Selected (outerTree.readerOmega tuple ω) f
    · -- selected: `g ω = choose`, an `na`-consistent selected message.
      rw [hg]; simp only [dite_eq_left hex]
      exact hnode (outerTree.readerOmega tuple ω) hex.choose hex.choose_spec h'
    · -- not selected: `g ω = leafProj a σ₀ ω`, the recovered interpolant of `na`.
      rw [hg]; simp only [dite_eq_right hex]
      rw [← outerTree.proj_eq_leaf tuple a σ₀ ω, hLaw tuple a σ₀ ω h']
      exact hσ₀ (outerTree.omegaToLeaf tuple a (outerTree.readerOmega tuple ω)) _
  · -- (ii) leafProj control on selected labels.
    intro ξ f hsel
    rw [hσ ξ, hg]
    have hex : ∃ f', Selected (outerTree.readerOmega tuple ξ) f' := ⟨f, hsel⟩
    simp only [dite_eq_left hex]
    exact hfun (outerTree.readerOmega tuple ξ) hex.choose f hex.choose_spec hsel

/-- The §16 geometry-extraction datum `Lemma93GeometryExtractionData` over the §9.6-selected
§9.1 outer and §9.2 inner algorithms (`section96GeometryOuter`, `section96GeometryInner`): the
domain and value equivalences, the edge-query geometry, the inner codewords, and the reading,
tree-consistency and outer-completion laws (Lemma 16.1, Proposition 16.4). -/
noncomputable def section96GeometryExtractionData_of
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    Lemma93GeometryExtractionData
      (section96GeometryOuter family sel ldDataOuter)
      (section96GeometryOuterTree family sel ldDataOuter)
      (section96GeometryInner family sel ldDataInner) where
  innerSourceEquiv := section96GeometryInnerSourceEquiv family sel ldDataOuter ldDataInner
  innerValueEquiv := section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner
  -- `inner.targetEvalValueEquiv` is tuple-independent (structure
  -- field `targetEvalValueEquiv_tupleIndep`, the inner counterpart of the outer
  -- `lemma91_step3_targetEvalValueEquiv_eq`), pick any tuple (`sourcePointNonempty`) and compose
  -- `inner.targetEvalValueEquiv tuple0 ≫ innerValueEquiv ≫ outerTree.valueEquiv`.
  targetValueEquiv :=
    ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv
        (fun _ _ => Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty)).trans
      ((section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner).trans
        (section96GeometryOuterTree family sel ldDataOuter).valueEquiv)
  targetPointNonempty := by
    rw [← Fintype.card_pos_iff,
      (section96GeometryInner family sel ldDataInner).targetDomain_card_coherent]
    exact pow_pos (lt_trans one_pos
      (section96GeometryInner family sel ldDataInner).target.one_lt_fieldCard) _
  omegaNonempty := section96GeometryInner_omegaNonempty family sel ldDataInner
  innerMsgToOuterTarget :=
    FunctionDomain.decodedEquivOfEq
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain family sel ldDataOuter ldDataInner)
  -- `edgeQueriedPoint tuple b slot`: take the `slot`-th incoming edge `e`
  -- of `b` (depth-1 slot↔degRight via `section96OuterSlotEquiv`, edge via
  -- `section96OuterIncomingEnum`), then `innerSourceEquiv.symm` of the outer ancestor point at
  -- `(left e, omegaToLeaf (readerOmega (label e)), 0)` (depth 1, so `h = 0`).
  edgeQueriedPoint := fun tuple b slot =>
    let e := (section96OuterIncomingEnum family sel ldDataOuter tuple b
      (section96OuterSlotEquiv family sel ldDataOuter slot)).1
    (section96GeometryInnerSourceEquiv family sel ldDataOuter ldDataInner).symm
      ((section96GeometryOuterTree family sel ldDataOuter).pointSpec tuple
        (((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.left e)
        ((section96GeometryOuterTree family sel ldDataOuter).omegaToLeaf tuple
          (((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.left e)
          ((section96GeometryOuterTree family sel ldDataOuter).readerOmega tuple
            (((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.label e)))
        ⟨0, by rw [(section96RunOuterProducer family sel ldDataOuter).depth_eq]; norm_num⟩)
  -- `edgePathSlot tuple e_out h`: the incoming-fiber index of `e_out` at
  -- `right e_out` (via `section96OuterIncomingEnum`), lifted back to `Fin (degRight*depth)`,
  -- where the depth is 1.
  edgePathSlot := fun tuple e_out _h =>
    (section96OuterSlotEquiv family sel ldDataOuter).symm
      ((section96OuterIncomingEnum family sel ldDataOuter tuple
        (((section96GeometryOuter family sel ldDataOuter).instanceOf tuple).evalGraph.graph.right e_out)).symm
        ⟨e_out, rfl⟩)
  -- Pick a fixed inner B-vertex `b₀ tuple` (from `uniformBNonempty` via
  -- `bEquiv.symm`); the inner eval slot is `inner.eval (b₀ tuple) σ j`.  b-independence
  -- (`targetEvalPoints_bIndep`, via `eval_targetEvalPoints`) makes this equal `inner.eval b σ j`
  -- for all b, as shown in `innerEvalAtSlot_eq`.
  innerEvalAtSlot := fun tuple σ j =>
    ((section96GeometryInner family sel ldDataInner).instanceOf tuple).evalGraph.base.eval
      (((section96GeometryInner family sel ldDataInner).uniform.bEquiv tuple).symm
        (Classical.choice (section96GeometryInner family sel ldDataInner).uniformBNonempty)) σ j
  -- Reading identity: the inner codeword
  -- `innerCodeword f tupleD' b_out` is the outer B-vertex codeword `C_{B_out}(b_out)` transported
  -- into `inner.sourceDomain` (which is `outer.targetDomain` by the domain equality
  -- `section96GeometryInner_sourceDomain_eq_outer_targetDomain`), via `encodedEquivOfEq`.  The
  -- outer codeword is `outerChosenCB` (chosen from the §9.1 construction's encoding property).
  innerCodeword := fun f tupleD' b_out =>
    FunctionDomain.encodedEquivOfEq
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain
        family sel ldDataOuter ldDataInner).symm
      (outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f b_out)
  innerEvalAtSlot_eq := by
    -- Both `innerEvalAtSlot tuple σ j` (= `inner.eval (b₀ tuple) σ j`) and
    -- `inner.eval b σ j` reduce via `eval_targetEvalPoints` to `targetEvalValueEquiv tuple (σ.1
    -- (targetEvalPoints tuple · j))`; `targetEvalPoints_bIndep` equates the two query points.
    intro tuple b σ j
    rw [(section96GeometryInner family sel ldDataInner).eval_targetEvalPoints tuple
        (((section96GeometryInner family sel ldDataInner).uniform.bEquiv tuple).symm
          (Classical.choice (section96GeometryInner family sel ldDataInner).uniformBNonempty)) σ j,
      (section96GeometryInner family sel ldDataInner).eval_targetEvalPoints tuple b σ j,
      (section96GeometryInner family sel ldDataInner).targetEvalPoints_bIndep tuple
        (((section96GeometryInner family sel ldDataInner).uniform.bEquiv tuple).symm
          (Classical.choice (section96GeometryInner family sel ldDataInner).uniformBNonempty)) b j]
  innerMsgToOuterTarget_value := by
    intro fin p
    -- With `e` the domain equality, `innerMsgToOuterTarget = decodedEquivOfEq e`, and
    -- `innerSourceEquiv = pointEquivOfEq e`, `innerValueEquiv = valueEquivOfEq e`,
    -- so the law is exactly `FunctionDomain.decodedEquivOfEq_apply`.
    simp only [section96GeometryInnerSourceEquiv, section96GeometryInnerValueEquiv]
    exact FunctionDomain.decodedEquivOfEq_apply _ fin p
  -- `edgeQueriedPoint` at `(right e_out, edgePathSlot e_out h)` recovers
  -- `e_out` (the slot/incoming-enum roundtrip cancels), and depth 1 forces the recovered `h = 0`
  -- to equal the given `h`, matching the outer `pointSpec` on the RHS.
  edgeQueriedPoint_spec := by
    intro tuple e_out h
    -- Cancel the slot roundtrip, then the incoming-enum roundtrip, recovering `e_out`; the only
    -- residual is the ancestor depth `0` vs the given `h` (depth 1 ⇒ `Fin 1` subsingleton).
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    congr 2
  -- By definition `targetValueEquiv = inner.targetEvalValueEquiv tuple0 ≫
  -- innerValueEquiv ≫ outerTree.valueEquiv`; tuple-independence rewrites `tuple0 ↦ tupleIn`.
  targetValueEquiv_factors := by
    intro tupleIn x
    show (section96GeometryOuterTree family sel ldDataOuter).valueEquiv
        ((section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner)
          ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv
            (fun _ _ => Classical.choice
              (section96GeometryInner family sel ldDataInner).sourcePointNonempty) x)) = _
    rw [(section96GeometryInner family sel ldDataInner).targetEvalValueEquiv_tupleIndep
      (fun _ _ => Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty)
      tupleIn]
  -- Reading identity law:
  -- `valueEquiv (innerValueEquiv (C_in.1 (innerSourceEquiv.symm (targetEvalPoints b q))))
  --   = f (tuple q)`.
  -- `innerCodeword` is `encodedEquivOfEq e.symm (outerChosenCB)` (`e` the domain equality), so by
  -- the encoded/decoded transport lemmas (`encodedEquivOfEq_decoded`, `decodedEquivOfEq_apply`)
  -- the transports through `e.symm` cancel against `innerSourceEquiv`/`innerValueEquiv` (the
  -- forward `pointEquivOfEq`/`valueEquivOfEq` of `e`), reducing the LHS to
  -- `valueEquiv (C_{B_out}(b).1 (targetEvalPoints b q))` = `f (tuple q)` by `outerChosenCB_reads`.
  innerCodeword_reads := by
    intro f tupleD' b_out q
    classical
    -- An incoming edge of `b_out` (right-regular: `degRight > 0`).
    have hedge := (section96OuterIncomingEnum family sel ldDataOuter tupleD' b_out
      ⟨0, (section96GeometryOuter family sel ldDataOuter).params.degRight_pos⟩).2
    -- Cancel the domain-equality transports against `innerValueEquiv`/`innerSourceEquiv`,
    -- reducing the inner codeword's evaluation to the outer one; then apply the outer reads law.
    show (section96GeometryOuterTree family sel ldDataOuter).valueEquiv
        ((FunctionDomain.valueEquivOfEq _)
          ((FunctionDomain.encodedToDecoded _
              (FunctionDomain.encodedEquivOfEq _
                (outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f b_out))).1
            ((FunctionDomain.pointEquivOfEq _).symm _))) = _
    rw [innerCodewordTransport_eval
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain
        family sel ldDataOuter ldDataInner)
      (outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f b_out)
      ((section96GeometryOuterTree family sel ldDataOuter).targetEvalPoints tupleD' b_out q)]
    exact outerChosenCB_reads (section96GeometryOuter family sel ldDataOuter)
      (section96GeometryOuterTree family sel ldDataOuter) tupleD' f b_out q
      _ hedge
  -- Tree consistency: prefix nodes carry the outer sat
  -- node-values, and the final level carries the chosen B-codeword at the inner
  -- point.  The outer satisfaction law supplies prefix consistency;
  -- `outerChosenCB_leaf_welldef` makes the final-level values well-defined.
  innerCodeword_treeConsistent := by
    intro f tupleD' a_out a_in
    classical
    have hlaw : RMRRTreeReaderGraphLabelEvalLaw
        (section96GeometryOuter family sel ldDataOuter)
        (section96GeometryOuterTree family sel ldDataOuter) :=
      section96GeometryOuterTree_graphLabelEvalLaw family sel ldDataOuter
    -- An outgoing edge of `a_out` (left-regular: `degLeft > 0`) to witness `sat a_out (CA a_out)`.
    have he0left :
        ((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.left
          ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out
            ⟨0, (section96GeometryOuter family sel ldDataOuter).params.degLeft_pos⟩).1 = a_out :=
      ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out
        ⟨0, (section96GeometryOuter family sel ldDataOuter).params.degLeft_pos⟩).2
    -- Outer sat of the chosen A-codeword ⟹ tree-consistency of its `leafEvalOf` table.
    have hsat := outerChosenCA_sat (section96GeometryOuter family sel ldDataOuter) tupleD' f
      ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out
        ⟨0, (section96GeometryOuter family sel ldDataOuter).params.degLeft_pos⟩).1
    rw [he0left] at hsat
    have hconsistent :
        TreeConsistent ((section96GeometryOuterTree family sel ldDataOuter).treeShape tupleD' a_out)
          ((section96GeometryOuterTree family sel ldDataOuter).leafEvalOf tupleD' a_out
            (FunctionDomain.encodedToDecoded
              ((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').SigmaA
              (outerChosenCA (section96GeometryOuter family sel ldDataOuter) tupleD' f a_out))) :=
      ((section96GeometryOuterTree family sel ldDataOuter).sat_treeSat_iff tupleD' a_out _).mp hsat
    -- `nv₀` covers depths `0 .. depth-1`; override the depth-`depth` (leaf) nodes for condition 2.
    set nv₀ := hconsistent.nodeVal with hnv0
    -- The value carrier `𝔽 = outer.targetDomain.Value` is nonempty (a decoded inner message
    -- evaluated at a source point, transported through `innerValueEquiv`).
    have : Nonempty (section96GeometryOuter family sel ldDataOuter).targetDomain.Value :=
      ⟨(section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner)
        ((Classical.choice
            (section96GeometryInner family sel ldDataInner).sourceDecodedNonempty).1
          (Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty))⟩
    -- The per-leaf final value (paper `σ₂(ξ_out)`): pick any outgoing edge of `a_out` whose reader
    -- leaf is `ξ`; value = `innerValueEquiv (C_in(right e).1 (pointAssoc a_in))`.  Well-defined by
    -- `outerChosenCB_leaf_welldef`.
    set leafVal : ((section96GeometryOuterTree family sel ldDataOuter).treeShape tupleD' a_out).Leaf →
        (section96GeometryOuter family sel ldDataOuter).targetDomain.Value :=
      fun ξ =>
        if hex : ∃ e, ((section96GeometryOuter family sel ldDataOuter).instanceOf
              tupleD').evalGraph.graph.left e = a_out ∧
            (section96GeometryOuterTree family sel ldDataOuter).omegaToLeaf tupleD' a_out
              ((section96GeometryOuterTree family sel ldDataOuter).readerOmega tupleD'
                (((section96GeometryOuter family sel ldDataOuter).instanceOf
                  tupleD').evalGraph.graph.label e)) = ξ then
          (section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner)
            ((FunctionDomain.encodedToDecoded
                (section96GeometryInner family sel ldDataInner).sourceDomain
                (FunctionDomain.encodedEquivOfEq
                  (section96GeometryInner_sourceDomain_eq_outer_targetDomain
                    family sel ldDataOuter ldDataInner).symm
                  (outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f
                    (((section96GeometryOuter family sel ldDataOuter).instanceOf
                      tupleD').evalGraph.graph.right hex.choose)))).1
              ((section96GeometryInner family sel ldDataInner).uniform.pointAssoc a_in))
        else Classical.arbitrary _ with hleafVal
    -- Combined node value: leaf nodes (depth = treeShape.depth) carry `leafVal`, prefixes `nv₀`.
    refine ⟨fun node =>
      if hd : node.1.1 = ((section96GeometryOuterTree family sel ldDataOuter).treeShape
          tupleD' a_out).depth then
        leafVal (fun j => node.2 ⟨j.1, by rw [hd]; exact j.2⟩)
      else nv₀ node, ?_, ?_⟩
    · -- Condition 1 (prefix levels).
      intro i_out _xi_in h
      simp only
      -- `e_out = (outEdges a_out i_out).1`; its left endpoint is `a_out`.
      have hleft :
          ((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.left
            ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out i_out).1
              = a_out :=
        ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out i_out).2
      -- Outer depth is `1`, so `h.1 = 0` and the prefix node sits strictly above the leaf level.
      have hdepth1 : (section96GeometryOuter family sel ldDataOuter).params.depth = 1 :=
        (section96RunOuterProducer family sel ldDataOuter).depth_eq
      have hh0 : h.1 = 0 := by have hb := h.2; omega
      -- Reduce the edge-query expression `edgeQueriedPoint b_out (edgePathSlot e_out h)`, which
      -- cancels to the point
      -- `innerSourceEquiv.symm (pointSpec a_out (omegaToLeaf (readerOmega (label e_out))) ⟨0⟩)`.
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [section96GeometryInnerValueEquiv, section96GeometryInnerSourceEquiv]
      -- RHS: the prefix node sits at depth `h.1 < depth`, so the combined nodeVal picks `nv₀`.
      have hnodeDepth :
          ¬ (((section96GeometryOuterTree family sel ldDataOuter).treeShape tupleD' a_out).nodeAt
                ((section96GeometryOuterTree family sel ldDataOuter).omegaToLeaf tupleD' a_out
                  ((section96GeometryOuterTree family sel ldDataOuter).readerOmega tupleD'
                    (((section96GeometryOuter family sel ldDataOuter).instanceOf
                      tupleD').evalGraph.graph.label
                      (((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out)
                        i_out).1)))
                ⟨h.1, by rw [(section96GeometryOuterTree family sel ldDataOuter).treeShape_depth_eq
                  tupleD' a_out]; exact Nat.lt_succ_of_lt h.2⟩).1.1 =
            ((section96GeometryOuterTree family sel ldDataOuter).treeShape tupleD' a_out).depth := by
        simp only [RegularTreeShape.nodeAt]
        rw [(section96GeometryOuterTree family sel ldDataOuter).treeShape_depth_eq tupleD' a_out]
        omega
      rw [dite_eq_right hnodeDepth]
      -- LHS: replace `left e_out` with `a_out`, then cancel the domain-equality transport.
      rw [show
          ((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.left
              (((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out) i_out).1
            = a_out from hleft,
        innerCodewordTransport_eval
          (section96GeometryInner_sourceDomain_eq_outer_targetDomain
            family sel ldDataOuter ldDataInner)
          (outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f
            (((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.right
              (((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out) i_out).1))
          _,
        outerChosenCB_pointSpec_eq_leafEvalOf (section96GeometryOuter family sel ldDataOuter)
          (section96GeometryOuterTree family sel ldDataOuter) hlaw tupleD' f a_out
          (((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out) i_out).1
          hleft ⟨0, by rw [hdepth1]; norm_num⟩,
        hnv0, hconsistent.nodeVal_spec]
      -- The `nodeAt` indices agree (both at depth `h.1 = 0`).
      congr 2
      · ext1; simp only; omega
    · -- Condition 2 (final level).
      intro i_out
      simp only
      -- `e_out`'s left endpoint is `a_out`.
      have hleft :
          ((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.left
            ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out i_out).1
              = a_out :=
        ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out i_out).2
      set ξleaf := (section96GeometryOuterTree family sel ldDataOuter).omegaToLeaf tupleD' a_out
        ((section96GeometryOuterTree family sel ldDataOuter).readerOmega tupleD'
          (((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.label
            (((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out) i_out).1))
        with hξleaf
      -- RHS: the leaf node sits at depth `= depth`, so the combined nodeVal picks `leafVal`, and
      -- the reconstructed leaf argument is `ξleaf` (the depth-`depth` node's prefix is the leaf).
      rw [dite_eq_left (by simp only [RegularTreeShape.nodeAt])]
      -- Replace the reconstructed leaf by `ξleaf` (the `Fin` bound is proof-irrelevant and the
      -- prefix is the leaf).
      conv_rhs => rw [show
        (leafVal fun j => (((section96GeometryOuterTree family sel ldDataOuter).treeShape
              tupleD' a_out).nodeAt ξleaf
              ⟨((section96GeometryOuterTree family sel ldDataOuter).treeShape tupleD' a_out).depth,
                Nat.lt_succ_self _⟩).2 ⟨j.1, j.2⟩) = leafVal ξleaf from by
        congr 1]
      -- Unfold `leafVal` at `ξleaf`: the witness exists (`e_out`), and by label-leaf
      -- well-definedness the chosen B-codeword matches `C_{B_out}(right e_out)`.
      have hex : ∃ e, ((section96GeometryOuter family sel ldDataOuter).instanceOf
            tupleD').evalGraph.graph.left e = a_out ∧
          (section96GeometryOuterTree family sel ldDataOuter).omegaToLeaf tupleD' a_out
            ((section96GeometryOuterTree family sel ldDataOuter).readerOmega tupleD'
              (((section96GeometryOuter family sel ldDataOuter).instanceOf
                tupleD').evalGraph.graph.label e)) = ξleaf :=
        ⟨((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out i_out).1,
          hleft, hξleaf.symm⟩
      simp only [hleafVal, dite_eq_left hex]
      -- The well-definedness: `outerChosenCB (right hex.choose) = outerChosenCB (right e_out)`.
      have hwd :
          outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f
              (((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.right
                hex.choose) =
            outerChosenCB (section96GeometryOuter family sel ldDataOuter) tupleD' f
              (((section96GeometryOuter family sel ldDataOuter).instanceOf tupleD').evalGraph.graph.right
                ((section96GeometryOuterTree family sel ldDataOuter).outEdges tupleD' a_out i_out).1) :=
        outerChosenCB_leaf_welldef (section96GeometryOuter family sel ldDataOuter)
          (section96GeometryOuterTree family sel ldDataOuter) tupleD' f a_out _ _
          hex.choose_spec.1 hleft (by rw [hex.choose_spec.2, hξleaf])
      rw [hwd]
  -- Satisfaction step (Proposition 16.4).  The σ is the per-label
  -- function-space realizer of the committed family `g` (`leafProjSurj`, inherited from the §10
  -- RM-LPR function-space `Σ_A = Ω̄ → SigmaA` through §8.6 and §13), with the uncovered
  -- labels filled by the constant message `targetConstantMsg (nodeVal root)` (RM
  -- completion).  The projection is per-label, `proj a σ ξ = g ξ =
  -- innerMsgToOuterTarget f` on selected ξ, not a single default.  `sat` holds because at depth 1
  -- every leaf's root value equals the common `nodeVal(root)`: by `hnode` on selected leaves and
  -- by `hconstMsg` on the rest.  This is `section96OuterCompletion_generic`.
  outerCompletion :=
    section96OuterCompletion_generic
      (section96GeometryOuter family sel ldDataOuter)
      (section96GeometryOuterTree family sel ldDataOuter)
      (section96GeometryInner family sel ldDataInner).sourceDomain
      (section96GeometryInnerSourceEquiv family sel ldDataOuter ldDataInner)
      (section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner)
      (FunctionDomain.decodedEquivOfEq
        (section96GeometryInner_sourceDomain_eq_outer_targetDomain family sel ldDataOuter ldDataInner))
      (by
        intro fin p
        simp only [section96GeometryInnerSourceEquiv, section96GeometryInnerValueEquiv]
        exact FunctionDomain.decodedEquivOfEq_apply _ fin p)
      ((section96OuterData_of family sel ldDataOuter).targetConstantMsg)
      ((section96OuterData_of family sel ldDataOuter).targetConstantMsg_apply)
      (lemma91OuterTreeReader_leafProjSurj
        (section96GeometryOuter family sel ldDataOuter)
        (section96RunOuterProducer family sel ldDataOuter).depth_eq
        (section96OuterData_of family sel ldDataOuter))
      (section96GeometryOuterTree_graphLabelEvalLaw family sel ldDataOuter)
      (fun tuple => (section96OuterData_of family sel ldDataOuter).readerOmega_surjective tuple)
      (fun tuple a => ((section96OuterData_of family sel ldDataOuter).omegaToLeafEquiv tuple a).surjective)
      ⟨(section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner)
        ((Classical.choice
            (section96GeometryInner family sel ldDataInner).sourceDecodedNonempty).1
          (Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty))⟩
      (section96RunOuterProducer family sel ldDataOuter).depth_eq

/-- The §16 composed value transport is the identity on `F` up to `HEq`.
`section96GeometryExtractionData_of.targetValueEquiv` is the 3-fold composite
`inner.targetEvalValueEquiv tuple0 ≫ innerValueEquiv ≫ outerTree.valueEquiv`, each factor a pure
`F`-transport: the inner `targetEvalValueEquiv`
(`section96GeometryInner_targetEvalValueEquiv_apply_heq`), the `innerValueEquiv` (a
`valueEquivOfEq` cast), and the outer tree reader's `valueEquiv`
(`section96GeometryOuterTree_valueEquiv_apply_heq`).  So the composite carries every value to an
`HEq`-equal one; this is the hypothesis `houterValueEquiv` of the
statements in `PCP.MRTwoQuery.Statements.ProducerExternals`. -/
theorem section96GeometryExtractionData_of_targetValueEquiv_apply_heq
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (x : (section96GeometryInner family sel ldDataInner).targetDomain.Value) :
    HEq ((section96GeometryExtractionData_of family sel ldDataOuter ldDataInner).targetValueEquiv x) x := by
  -- Unfold the 3-fold composite and chain the three component HEq-identities.
  show HEq
    ((section96GeometryOuterTree family sel ldDataOuter).valueEquiv
      ((section96GeometryInnerValueEquiv family sel ldDataOuter ldDataInner)
        ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv
          (fun _ _ => Classical.choice
            (section96GeometryInner family sel ldDataInner).sourcePointNonempty) x))) x
  refine HEq.trans
    (section96GeometryOuterTree_valueEquiv_apply_heq family sel ldDataOuter _) ?_
  refine HEq.trans
    (valueEquivOfEq_apply_heq
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain family sel ldDataOuter ldDataInner) _) ?_
  exact section96GeometryInner_targetEvalValueEquiv_apply_heq family sel ldDataInner _ x

/--
Assemble `Lemma161CompositionInput` from the §9.3 geometry data.

Builds the §16 composition input over the concrete §9.1/§9.2 algorithms `outer`/`inner`
from the bundle's geometry data:
* `outerTree := lemma91OuterTreeReader outer data.outer_depth_eq_one data.outerData`,
* `innerTree := lemma92InnerTreeReader inner data.innerData`,
* `geometry := lemma93CompositionGeometry outer outerTree inner data.geometryData`,
and copies the §16 matching side conditions.  Every Definition 7.5 law is proved inside the
tree-reader/geometry constructors. -/
noncomputable def section96CompositionInput_of
    {outer : RMRRConstructionAlgorithm} {inner : RMRPRConstructionAlgorithm}
    (data : Section96CompositionData outer inner) :
    Lemma161CompositionInput where
  outer := outer
  outerTree := lemma91OuterTreeReader outer data.outer_depth_eq_one data.outerData
  inner := inner
  innerTree := lemma92InnerTreeReader inner data.innerData
  geometry :=
    lemma93CompositionGeometry outer
      (lemma91OuterTreeReader outer data.outer_depth_eq_one data.outerData) inner
      data.geometryData
  inner_source_eq := data.inner_source_eq
  outer_same_field := data.outer_same_field
  inner_target_same_field := data.inner_target_same_field
  inner_tupleArity_eq := data.inner_tupleArity_eq
  inner_tupleCount_eq := data.inner_tupleCount_eq
  outer_depth_le_decoding := data.outer_depth_le_decoding
  b₁ := data.b₁
  b₂ := data.b₂
  b₁_ge_one := data.b₁_ge_one
  b₂_ge_one := data.b₂_ge_one
  inner_list_bound := data.inner_list_bound
  composed_deltaMin_lt_one := data.composed_deltaMin_lt_one

/-- The §16-composition input assembled by `section96CompositionInput_of` has its `outer`
graph definitionally equal to the supplied concrete §9.1 algorithm, so the `produced_outer`
witness in `Section96Lemma93RealizationInputs` is `rfl`. -/
@[simp] theorem section96CompositionInput_of_outer
    {outer : RMRRConstructionAlgorithm} {inner : RMRPRConstructionAlgorithm}
    (data : Section96CompositionData outer inner) :
    (section96CompositionInput_of data).outer = outer := rfl

/-- The §16-composition input assembled by `section96CompositionInput_of` has its `inner`
graph definitionally equal to the supplied concrete §9.2 algorithm. -/
@[simp] theorem section96CompositionInput_of_inner
    {outer : RMRRConstructionAlgorithm} {inner : RMRPRConstructionAlgorithm}
    (data : Section96CompositionData outer inner) :
    (section96CompositionInput_of data).inner = inner := rfl

/-- The exact §9.3-output target dimension (power-reduction value), in terms of `input`.
The §9.2 inner algorithm's target dimension is `4·⌈log₂((j+1)·d_in+1)⌉` with `j = k + T(Δ)`
(the §16 one-tuple inner arity) and `d_in = 4·⌈log₂((k+1)d+1)⌉` (the §9.1 outer-target encoding
degree, `d = input.source.encodingDegree`).  Chains the §9.1/§9.2 target identities
(`target_dimension_eq_powerReduction`, `target_dimension_eq_encodingDegree`) and the §16
matching facts (`inner_source_eq`, `inner_tupleArity_eq`, `outer_depth_eq_one`,
`outer_degRight_eq`, `sourceProfile_eq`, `tupleArity_eq`) to compute the inner target dimension
exactly.  The §9.4 Hadamard-arity budget uses this value as a lower bound. -/
theorem section96Lemma93RealizationInputs_target_dimension_powerReduction
    {profile : RightDegreeReductionProfile}
    {outerInput : Lemma91OuterRMRRConstructionInput 12 profile}
    {innerInput : Lemma92InnerRMRPRConstructionInput 12 profile}
    {source : ReedMullerDomainProfile} {tupleArity Delta : ℕ}
    (outerOutput : Lemma91OuterRMRRConstructionOutput 12 profile outerInput)
    (innerOutput : Lemma92InnerRMRPRConstructionOutput 12 profile innerInput)
    (data : Section96CompositionData outerOutput.algorithm innerOutput.algorithm)
    (sourceProfile_eq : outerOutput.algorithm.source = source)
    (tupleArity_eq : outerOutput.algorithm.tupleArity = tupleArity)
    (outer_degRight_eq : outerOutput.algorithm.params.degRight = profile.T Delta) :
    innerOutput.algorithm.target.dimension =
      4 * Nat.clog 2
        ((tupleArity + profile.T Delta + 1) *
            (4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1)) + 1) := by
  -- inner arity `j = k + T(Δ)`:  inner.tupleArity = outer.tupleArity + degRight·depth.
  have hj : innerOutput.algorithm.tupleArity = tupleArity + profile.T Delta := by
    rw [data.inner_tupleArity_eq, data.outer_depth_eq_one, tupleArity_eq, outer_degRight_eq,
      Nat.mul_one]
  -- inner encoding degree `d_in = 4·⌈log₂((k+1)d+1)⌉`:
  --   inner.source = outer.target, and outer.target.encodingDegree = outer.target.dimension
  --   = 4·⌈log₂((outer.tupleArity+1)·outer.source.encodingDegree+1)⌉.
  have hdin : innerOutput.algorithm.source.encodingDegree =
      4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) := by
    have hpr : outerOutput.algorithm.target.encodingDegree =
        4 * Nat.clog 2 ((outerOutput.algorithm.tupleArity + 1) *
          outerOutput.algorithm.source.encodingDegree + 1) := by
      rw [← outerOutput.target_dimension_eq_encodingDegree,
        outerOutput.target_dimension_eq_powerReduction, outerOutput.tupleArity_eq,
        outerOutput.source_eq]
    rw [data.inner_source_eq, hpr, tupleArity_eq, sourceProfile_eq]
  -- inner target dimension = 4·⌈log₂((inner.tupleArity+1)·inner.source.encodingDegree+1)⌉.
  have hprod : innerOutput.algorithm.target.dimension =
      4 * Nat.clog 2 ((innerOutput.algorithm.tupleArity + 1) *
        innerOutput.algorithm.source.encodingDegree + 1) := by
    rw [innerOutput.target_dimension_eq_powerReduction, innerOutput.tupleArity_eq,
      innerOutput.source_eq]
  rw [hprod, hj, hdin]

/--
Constructs `Section96Lemma93RealizationInputs` over the concrete §9.1/§9.2 outputs.

Given the concrete construction outputs `outerOutput`/`innerOutput`
(`section96RunOuter/InnerProducer` at the §9.6-selected parameters), the §16 composition
geometry data over their `.algorithm` graphs (`data : Section96CompositionData …`), and
the Corollary 17 analytic and structural matching facts, this assembles the
`Section96Lemma93RealizationInputs` record.

The `produced_outer`/`produced_inner` witnesses are `rfl`: the composition is
`section96CompositionInput_of data`, whose `outer`/`inner` are `outerOutput.algorithm`/
`innerOutput.algorithm` by construction (since `data` is over those algorithms).  Feeding
the result into `section96Lemma93Realization` yields a concrete
`Lemma93CompositionRealization` at the §9.6-selected `input`.

The inputs are: the geometry of the two constructions, in `data`'s three bundle fields; the
low-degree-test list-decoding data (Theorem 18), inside `outerOutput`/`innerOutput`; and the
Corollary 17 analytic matching facts (`target_dimension_bound`, `size_bound`, `block_bound`,
`deltaMin_bound`, `listMax_polynomial`), taken as arguments. -/
noncomputable def section96Lemma93RealizationInputs_of
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile
        sel.toOuterRealization.fst)
    (innerOutput :
      Lemma92InnerRMRPRConstructionOutput 12 family.toRightDegreeReductionProfile
        sel.toInnerRealization.fst)
    (data : Section96CompositionData outerOutput.algorithm innerOutput.algorithm)
    (algorithm_sourceDomain_eq :
      (lemma161_rmRightReader_composition (section96CompositionInput_of data)).some.algorithm.sourceDomain =
        input.sourceDomain)
    (sourceProfile_eq : outerOutput.algorithm.source = input.source)
    (target_fieldCard_eq : innerOutput.algorithm.target.fieldCard = input.source.fieldCard)
    (target_dimension_eq_encodingDegree :
      innerOutput.algorithm.target.dimension = innerOutput.algorithm.target.encodingDegree)
    (target_dimension_bound :
      ∃ C : ℝ, 0 < C ∧
        (innerOutput.algorithm.target.dimension : ℝ) ≤
          C *
            (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
              PCP.logNatSize
                (Nat.clog 2 (input.source.encodingDegree + 2) + 2)))
    (tupleArity_eq : outerOutput.algorithm.tupleArity = input.tupleArity)
    (tupleCount_eq : outerOutput.algorithm.tupleCount = input.tupleCount)
    (outer_degLeft_eq :
      outerOutput.algorithm.params.degLeft =
        family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ))
    (outer_degRight_eq :
      outerOutput.algorithm.params.degRight = family.toRightDegreeReductionProfile.T input.Delta)
    (inner_degLeft_eq :
      innerOutput.algorithm.params.degLeft =
        family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ))
    (inner_degRight_eq :
      innerOutput.algorithm.params.degRight = family.toRightDegreeReductionProfile.T input.Delta)
    (size_bound :
      ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
        ((outerOutput.algorithm.params.size * innerOutput.algorithm.params.size : ℕ) : ℝ) ≤
          C *
            (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
            Real.rpow (input.source.fieldCard : ℝ) η *
            Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
            (input.Delta : ℝ) ^ (4 : ℕ))
    (block_bound :
      ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
        ((outerOutput.algorithm.params.degLeft * innerOutput.algorithm.params.block : ℕ) : ℝ) ≤
          C *
            Real.rpow
              ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
                input.Delta : ℕ) : ℝ) c *
            PCP.logNatSize input.source.fieldCard)
    (deltaMin_bound :
      FinalRMRRDeltaBoundWitness
        (lemma161DeltaMin data.b₁ data.b₂
          outerOutput.algorithm.quality.deltaMin innerOutput.algorithm.quality.deltaMin
          outerOutput.algorithm.target.decodingDegree outerOutput.algorithm.target.fieldCard)
        input.source.decodingDegree input.tupleArity input.source.fieldCard
        input.subfieldCard input.source.dimension input.Delta)
    (listMax_polynomial :
      PolynomialListBoundWitness
        (fun δ => lemma161ListMax data.b₁ data.b₂
          outerOutput.algorithm.quality.listMax.bound δ)) :
    Section96Lemma93RealizationInputs family sel input where
  composition := section96CompositionInput_of data
  outerOutput := outerOutput
  innerOutput := innerOutput
  produced_outer := rfl
  produced_inner := rfl
  algorithm_sourceDomain_eq := algorithm_sourceDomain_eq
  sourceProfile_eq := sourceProfile_eq
  target_fieldCard_eq := target_fieldCard_eq
  target_dimension_eq_encodingDegree := target_dimension_eq_encodingDegree
  target_decodingDegree_le := by
    change innerOutput.algorithm.target.decodingDegree ≤ input.source.decodingDegree
    have houter :
        outerOutput.algorithm.target.decodingDegree ≤ input.source.decodingDegree := by
      have hsrc : sel.toOuterRealization.fst.source = input.source := by
        rw [← outerOutput.source_eq]
        exact sourceProfile_eq
      rw [outerOutput.target_decodingDegree_eq]
      exact (Nat.div_le_self _ _).trans (by rw [hsrc])
    calc
      innerOutput.algorithm.target.decodingDegree
          ≤ sel.toInnerRealization.fst.source.decodingDegree := by
            rw [innerOutput.target_decodingDegree_eq]
            exact Nat.div_le_self _ _
      _ = innerOutput.algorithm.source.decodingDegree := by
            rw [← innerOutput.source_eq]
      _ = outerOutput.algorithm.target.decodingDegree := by
            rw [data.inner_source_eq]
      _ ≤ input.source.decodingDegree := houter
  target_dimension_ge_four := innerOutput.target_dimension_ge_four
  target_dimension_ge_powerReduction := by
    -- `composition.inner = innerOutput.algorithm` (`section96CompositionInput_of_inner`), and the
    -- inner target dimension is exactly the power-reduction value (helper lemma).
    show 4 * Nat.clog 2
        ((input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1) ≤
      innerOutput.algorithm.target.dimension
    rw [section96Lemma93RealizationInputs_target_dimension_powerReduction
      outerOutput innerOutput data sourceProfile_eq tupleArity_eq outer_degRight_eq]
  target_dimension_eq_powerReduction := by
    -- `composition.inner = innerOutput.algorithm` (`section96CompositionInput_of_inner`); the
    -- inner target dimension equals the power-reduction value (helper lemma).
    show innerOutput.algorithm.target.dimension =
      4 * Nat.clog 2
        ((input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta + 1) *
            (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) + 1)
    exact section96Lemma93RealizationInputs_target_dimension_powerReduction
      outerOutput innerOutput data sourceProfile_eq tupleArity_eq outer_degRight_eq
  target_dimension_bound := target_dimension_bound
  tupleArity_eq := tupleArity_eq
  tupleCount_eq := tupleCount_eq
  outer_depth_eq := data.outer_depth_eq_one
  outer_degLeft_eq := outer_degLeft_eq
  outer_degRight_eq := outer_degRight_eq
  inner_degLeft_eq := inner_degLeft_eq
  inner_degRight_eq := inner_degRight_eq
  size_bound := size_bound
  block_bound := block_bound
  deltaMin_bound := deltaMin_bound
  listMax_polynomial := listMax_polynomial

namespace Section96Lemma93RealizationInputs

/-- The §9.1 outer construction output used in the §9.3 composition has the original source
profile. -/
theorem outerOutput_source_eq_input
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.outerOutput.algorithm.source = input.source := by
  rw [← data.produced_outer]
  exact data.sourceProfile_eq

/-- The §9.1 outer construction output keeps the original tuple arity `k`. -/
theorem outerOutput_tupleArity_eq_input
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.outerOutput.algorithm.tupleArity = input.tupleArity := by
  rw [← data.produced_outer]
  exact data.tupleArity_eq

/-- The §9.1 outer construction output keeps the original tuple count `N`. -/
theorem outerOutput_tupleCount_eq_input
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.outerOutput.algorithm.tupleCount = input.tupleCount := by
  rw [← data.produced_outer]
  exact data.tupleCount_eq

/-- The §9.1 outer construction output has depth one, as required before the §16 composition. -/
theorem outerOutput_depth_eq_one
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.outerOutput.algorithm.params.depth = 1 := by
  rw [← data.produced_outer]
  exact data.outer_depth_eq

/-- The §9.1 outer construction output has left degree `T(Delta)^2`. -/
theorem outerOutput_degLeft_eq_T_sq
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.outerOutput.algorithm.params.degLeft =
      family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ) := by
  rw [← data.produced_outer]
  exact data.outer_degLeft_eq

/-- The §9.1 outer construction output has right degree `T(Delta)`. -/
theorem outerOutput_degRight_eq_T
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.outerOutput.algorithm.params.degRight =
      family.toRightDegreeReductionProfile.T input.Delta := by
  rw [← data.produced_outer]
  exact data.outer_degRight_eq

/-- The paper's §9.3 domain matching: the §9.2 inner source is the §9.1 outer target. -/
theorem innerOutput_source_eq_outerOutput_target
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.source = data.outerOutput.algorithm.target := by
  rw [← data.produced_inner, ← data.produced_outer]
  exact data.composition.inner_source_eq

/-- The §9.2 inner construction output is invoked at arity `k + T(Delta)`. -/
theorem innerOutput_tupleArity_eq_input_add_T
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.tupleArity =
      input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta := by
  calc
    data.innerOutput.algorithm.tupleArity =
        data.composition.inner.tupleArity := by
      rw [data.produced_inner]
    _ =
        data.composition.outer.tupleArity +
          data.composition.outer.params.degRight * data.composition.outer.params.depth :=
      data.composition.inner_tupleArity_eq
    _ =
        input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta * 1 := by
      rw [data.tupleArity_eq, data.outer_degRight_eq, data.outer_depth_eq]
    _ = input.tupleArity + family.toRightDegreeReductionProfile.T input.Delta := by
      rw [Nat.mul_one]

/-- The §9.2 inner construction output is the one-tuple construction used in Lemma 9.3. -/
theorem innerOutput_tupleCount_eq_one
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.tupleCount = 1 := by
  rw [← data.produced_inner]
  exact data.composition.inner_tupleCount_eq

/-- The §9.2 inner target returns to the original field cardinality. -/
theorem innerOutput_target_fieldCard_eq_input
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.target.fieldCard = input.source.fieldCard := by
  rw [← data.produced_inner]
  exact data.target_fieldCard_eq

/-- The final §9.3 target has equal dimension and encoding degree. -/
theorem innerOutput_target_dimension_eq_encodingDegree
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.target.dimension =
      data.innerOutput.algorithm.target.encodingDegree := by
  rw [← data.produced_inner]
  exact data.target_dimension_eq_encodingDegree

/-- The §9.2 inner construction output has left degree `T(Delta)^2`. -/
theorem innerOutput_degLeft_eq_T_sq
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.params.degLeft =
      family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ) := by
  rw [← data.produced_inner]
  exact data.inner_degLeft_eq

/-- The §9.2 inner construction output has right degree `T(Delta)`. -/
theorem innerOutput_degRight_eq_T
    {family : BipartiteExpanderFamily}
    {sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile}
    {input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Section96Lemma93RealizationInputs family sel input) :
    data.innerOutput.algorithm.params.degRight =
      family.toRightDegreeReductionProfile.T input.Delta := by
  rw [← data.produced_inner]
  exact data.inner_degRight_eq

end Section96Lemma93RealizationInputs


end

end
end PCP.MRTwoQuery
